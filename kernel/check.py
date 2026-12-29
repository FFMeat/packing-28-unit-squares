"""Offline Lean build and named module replay for the minimum theorem."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import argparse
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import inputs as proof
from inputs import need, file_hash, sha

TOOL = 'leanprover/lean4:v4.36.0'
THEOREM = 'Sq28.squares_in_squares_28'
SAFE = {'propext', 'Classical.choice', 'Quot.sound'}
REQUIRED = {
    proof.ROOT: {THEOREM},
    'CheckKernel28': {THEOREM, 'Kernel28.Consumer.fromPublicStatement'},
    'PlainStatement': {'Independent28.endpoint'},
}
PROPOSITION = 'd72ee11f7fb1c5bd8744e0b223e9fae941ab2b5f93c0a09663987f8672f836b7'
CLIENT_HASHES = {
    'CheckKernel28': '8498b241a67b79d0163c03b4b57cdcd3be82bf3e03af38149e94050f67c03c20',
    'PlainStatement': 'b38aff5c59024f9a73de43d1a5742cd3fa5f76216fbc9ba563d8306dd740994c',
}


def statement():
    old = (HERE.parent / 'lean/Sq28/Solution.lean').read_text()
    header = 'theorem squares_in_squares_28 :\n'
    formula = old.split(header)[1].split(' :=\n', 1)[0]
    need(sha(formula.encode()) == PROPOSITION, 'reference statement')
    new = (HERE / 'CoreGoal159.lean').read_text()
    need(new.count('public ' + header + formula + ' := by\n') == 1, 'changed proposition')
    for name, h in CLIENT_HASHES.items():
        need(file_hash(HERE / (name + '.lean')) == h, ('changed client', name))
    copy = (HERE / 'PlainStatement.lean').read_bytes()
    original = (HERE.parent / 'audit/PlainStatement.lean').read_bytes()
    need(copy.replace(b'import CoreGoal159\n', b'import Sq28.Solution\n', 1) == original,
         'the downstream statement changed')
    print('Same minimum criterion as v1.1', PROPOSITION, flush=True)


def environment(lib, dest):
    """Use one pinned toolchain. Do not put the older proof on LEAN_PATH."""
    env = os.environ.copy()
    for k in ('LEAN_SRC_PATH', 'LEAN_PATH', 'LEAN_SYSROOT', 'ELAN_TOOLCHAIN',
              'LAKE_PACKAGES_DIR'):
        env.pop(k, None)
    env['LEAN_NUM_THREADS'] = '1'

    def capture(*args):
        return sp.check_output(args, cwd=HERE, text=True, env=env).strip()

    def checkout(folder, revision):
        cmd = ('git', '--no-optional-locks', '-C', folder)
        need(capture(*cmd, 'rev-parse', 'HEAD') == revision, ('revision', folder))
        need(not capture(*cmd, 'status', '--short'), ('modified checkout', folder))

    need((HERE / 'lean-toolchain').read_text().strip() == TOOL, 'toolchain file')
    tools = Path(capture('lean', '--print-prefix')) / 'bin'
    need(proof.LEAN in capture(tools / 'lean', '--version'), 'Lean revision')
    need((tools / 'leanchecker').is_file(), 'leanchecker')
    checkout(lib, proof.MATHLIB)
    packages = json.loads((lib / 'lake-manifest.json').read_bytes())['packages']
    need(len(packages) == 8, 'package count')
    paths = [dest, lib / '.lake/build/lib/lean']
    for pkg in packages:
        sub = lib / '.lake/packages' / pkg['name']
        checkout(sub, pkg['rev'])
        path = sub / '.lake/build/lib/lean'
        if path.is_dir():
            paths.append(path)
    need(all(p.is_dir() and os.pathsep not in str(p) for p in paths), 'library path')
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    return tools, env


def inspect(k, log, reports, replay):
    need(not re.search(r'error:|warning:|sorry|_native[.]', log), ('diagnostic', k))
    if replay:
        need(log.strip() == 'replaying ' + k, ('replay', k))
        return
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    none = re.findall(r"'([^']+)' does not depend on any axioms", log)
    need(len(rows) + len(none) == reports, ('axiom report count', k))
    found = set()
    for name, values in rows:
        axioms = {s.strip() for s in values.split(',') if s.strip()}
        need(axioms <= SAFE, ('additional axiom', name))
        if axioms == SAFE:
            found.add(name)
    need(REQUIRED.get(k, set()) <= found, ('missing final axiom report', k))


def source(out, k):
    return out / proof.source_name(k)


def unpack(out, k, scratch):
    src = source(out, k).read_bytes()
    names = proof.literal_names(src)
    if names:
        data = (out / proof.data_name(k)).read_bytes()
        folder = scratch / '.local/kernel28/payload'
        folder.mkdir(parents=True)
        for name, value in proof.literals(names, data):
            with (folder / (name + '.bin')).open('xb') as f:
                f.write(value)
    cwd = scratch / 'work/lean'
    cwd.mkdir(parents=True)
    return cwd


def objects(out, k, module):
    suffix = ['.olean']
    if module.modular:
        suffix.extend(['.olean.server', '.olean.private', '.ir', '.ir.sig'])
    base = out / 'lib' / k.replace('.', '/')
    return [base.with_suffix(s) for s in suffix]


def receipt(out, k, module):
    hashes = [file_hash(p) for p in objects(out, k, module)]
    for phase in ('build', 'check'):
        raw = (out / 'logs' / (k + '.' + phase)).read_bytes()
        inspect(k, raw.decode('utf-8'), module.reports, phase == 'check')
        hashes.append(sha(raw))
    return {'key': module.key, 'files': hashes}


def compile_one(out, tools, env, k, module):
    obj = objects(out, k, module)[0]
    obj.parent.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=out / 'tmp') as tmp:
        cwd = unpack(out, k, Path(tmp))
        commands = [
            ('build', [tools / 'lean', '-j1', '-R', out / 'src', '-o', obj, source(out, k)]),
            ('check', [tools / 'leanchecker', '-v', k]),
        ]
        for phase, cmd in commands:
            path = out / 'logs' / (k + '.' + phase)
            with path.open('wb') as log:
                rc = sp.run(cmd, cwd=cwd, env=env, stdout=log, stderr=sp.STDOUT)
            need(rc.returncode == 0, ('failed', k, phase, path))
            inspect(k, path.read_text(), module.reports, phase == 'check')
    dest = out / 'logs' / (k + '.json')
    tmp = dest.with_suffix('.new')
    tmp.write_bytes(proof.encoded(receipt(out, k, module)) + b'\n')
    tmp.replace(dest)


def existing(out, modules):
    """Reuse only this user's completed modules, including their dependency chain."""
    done = set()
    permitted = set()
    for k, m in modules.items():
        permitted.update(objects(out, k, m))
        path = out / 'logs' / (k + '.json')
        if path.is_file():
            need(set(m.deps) <= done, ('unverified prerequisite', k))
            need(json.loads(path.read_bytes()) == receipt(out, k, m), ('stale receipt', k))
            done.add(k)
    for p in (out / 'lib').rglob('*'):
        need(not p.is_symlink() and (p.is_dir() or p in permitted), ('foreign object', p))
    return done


def schedule(out, tools, env, modules, jobs):
    done = existing(out, modules)
    print('Reused', len(done), flush=True)
    reach = {}
    heavy = set()
    for i, (k, m) in enumerate(modules.items()):
        mask = 1 << i
        for d in m.deps:
            mask |= reach[d]
        reach[k] = mask
        if bin(mask).count('1') > 200 or k in REQUIRED:
            heavy.add(k)
    pending = {k: set(m.deps) for k, m in modules.items() if k not in done}
    active = {}
    with ThreadPoolExecutor(jobs) as executor:
        while pending or active:
            if not heavy.intersection(active.values()):
                for k in list(pending):
                    if len(active) == jobs:
                        break
                    if not pending[k] <= done:
                        continue
                    if k in heavy and active:
                        continue
                    del pending[k]
                    task = executor.submit(compile_one, out, tools, env, k, modules[k])
                    active[task] = k
                    if k in heavy:
                        break
            need(active, 'no eligible module')
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                k = active.pop(task)
                task.result()
                done.add(k)
                print(len(done), 'built and replayed', k, flush=True)
    need(existing(out, modules) == set(modules), 'incomplete receipts')


def on_disk(out):
    for path in sorted((out / 'src').rglob('*.lean')):
        k = '.'.join(path.relative_to(out / 'src').with_suffix('').parts)
        if k in proof.CLIENTS:
            continue
        data = out / proof.data_name(k)
        yield k, path.read_bytes(), data.read_bytes() if data.exists() else b''


def restore(folder, out):
    return proof.verify(proof.series(proof.assets(folder)), out)


def add_clients(out, modules, fresh):
    for k in proof.CLIENTS:
        path = source(out, k)
        if fresh:
            with path.open('xb') as dest:
                dest.write((HERE / (k + '.lean')).read_bytes())
        need(file_hash(path) == CLIENT_HASHES[k], ('changed client', k))
        m = proof.analyze(k, path.read_bytes(), b'')
        need(m.deps == [proof.ROOT], ('client imports', k))
        m.complete({proof.ROOT: proof.ENDPOINT})
        modules[k] = m


def run(args):
    statement()
    if args.statement:
        print('PASS. statement comparison only. No Lean run.')
        return
    if args.verify_only:
        restore(args.inputs, None)
        print('PASS. inputs only. No Lean run.')
        return

    out = args.out.resolve()
    stamp = out / 'ready.json'
    identity = proof.encoded([proof.GRAPH, file_hash(HERE / 'inputs.py'), file_hash(Path(__file__))])
    if args.resume:
        need(stamp.read_bytes() == identity, 'incompatible or incomplete restoration')
        need(not any(p.is_symlink() for p in out.rglob('*')), 'symlink in build tree')
    else:
        out.mkdir()
        for name in ('tmp', 'lib', 'logs'):
            (out / name).mkdir()
    tools, env = environment(args.mathlib.resolve(), out / 'lib')
    modules = proof.verify(on_disk(out)) if args.resume else restore(args.inputs, out)
    add_clients(out, modules, not args.resume)
    if not args.resume:
        stamp.write_bytes(identity)
    schedule(out, tools, env, modules, args.jobs)
    proof.verify(on_disk(out))
    add_clients(out, modules, False)
    statement()
    for k in REQUIRED:
        print((out / 'logs' / (k + '.build')).read_text().strip())
        print((out / 'logs' / (k + '.check')).read_text().strip())
    print('PASS. kernel minimum. 9786 proof modules and 2 clients built and replayed.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--statement', action='store_true', help='compare the theorem text only')
    mode.add_argument('--verify-only', action='store_true', help='verify the inputs without Lean')
    mode.add_argument('--resume', action='store_true', help='continue your own interrupted build')
    parser.add_argument('--inputs', type=Path, help='directory containing all release assets')
    parser.add_argument('--mathlib', type=Path, help='pinned Mathlib checkout')
    parser.add_argument('--out', type=Path, help='new output directory, or your own tree for --resume')
    parser.add_argument('--jobs', type=int, default=1, help='maximum parallel modules')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('positive --jobs required')
    if not args.statement and not args.resume and not args.inputs:
        parser.error('--inputs required')
    if not args.statement and not args.verify_only and not (args.mathlib and args.out):
        parser.error('--mathlib and --out required')
    if args.resume and args.inputs:
        parser.error('--resume uses your verified local files, omit --inputs')
    run(args)


if __name__ == '__main__':
    main()
