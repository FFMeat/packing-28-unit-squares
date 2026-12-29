"""Data format and input identity for the 28-square minimum.

Only the standard library is needed here. Hashing the inputs is a consistency
test. Checking the mathematical argument also requires Lean and leanchecker.
"""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
GRAPH = '6e95d106f31a8882c7a3474ad9dc320f33de9bbfb9eaa7c3e2bebc9a4173d75a'
ENDPOINT = '73ec8606466da87c9a28faf1a2ac714400cc28ce22ad7d44e6cf4f57a1f3735e'
ROOT = 'CoreGoal159'
LOCAL = re.compile(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*')
IMPORT = re.compile(r'^(?:public )?(?:meta )?import (?:all )?([\w.]+)\s*$', re.M)
EXTERNAL = {'Lean', 'Mathlib', 'Init', 'Batteries', 'Qq', 'Aesop',
            'ProofWidgets', 'Plausible', 'ImportGraph'}
BIN = re.compile(r'payload%\s+"([A-Za-z0-9_-]+)"')
FORBIDDEN = re.compile(
    r'\b(?:sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|'
    r'partial|sorryAx|run_tac)\b|\+native\b|Lean[.]ofReduce|trustCompiler')
CLIENTS = ('CheckKernel28', 'PlainStatement')


def need(test, reason):
    if not test:
        raise ValueError(str(reason))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(obj):
    return json.dumps(obj, sort_keys=True).encode('ascii')


def tag(obj):
    return sha(encoded(obj))


def file_hash(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(2**20), b''):
            h.update(block)
    return h.hexdigest()


def literal_names(src):
    return sorted(set(BIN.findall(src.decode('utf-8'))))


def literals(names, data):
    """One little-endian uint32 byte length and that many bytes per name."""
    view = memoryview(data)
    cursor = 0
    for name in names:
        need(cursor + 4 <= len(view), 'missing length')
        n = int.from_bytes(view[cursor:cursor + 4], 'little')
        cursor += 4
        need(n <= 2**25 and cursor + n <= len(view), 'invalid literal size')
        yield name, view[cursor:cursor + n]
        cursor += n
    need(cursor == len(view), 'excess literal data')


@dataclass
class Module:
    deps: list
    reports: int
    modular: bool
    prefix: object
    key: str = ''

    def complete(self, keys):
        # Continue the hash at the one remaining field of the JSON array.
        h = self.prefix.copy()
        h.update(encoded([(k, keys[k]) for k in self.deps]) + b']')
        self.key = h.hexdigest()
        return self.key


def analyze(name, src, data):
    s = src.decode('utf-8')
    need(LOCAL.fullmatch(name) and name.split('.')[0] not in EXTERNAL, name)
    need(not name.startswith('Sq28.Replay') and name != 'Sq28.Solution', name)
    need(not FORBIDDEN.search(s), ('unexpected construct', name))
    deps = IMPORT.findall(s)
    need(len(deps) == len(re.findall(r'^(?:public )?(?:meta )?import ', s, re.M)), name)
    local = [d for d in deps if d.split('.')[0] not in EXTERNAL]
    reports = len(re.findall(r'^\s*#print axioms ', s, re.M))
    hashes = [(k, sha(b)) for k, b in literals(literal_names(src), data)]
    # Hash [Lean, Mathlib, name, source hash, literal hashes, import hashes].
    # Avoid retaining millions of small hashes while waiting for imports.
    head = encoded([LEAN, MATHLIB, name, sha(src), hashes, []])
    return Module(local, reports, s.startswith('module\n'), hashlib.sha256(head[:-3]))


def ordered(modules, root):
    keys = {}
    active = set()

    def visit(k):
        if k in keys:
            return
        need(k in modules and k not in active, ('missing or cyclic import', k))
        active.add(k)
        for d in modules[k].deps:
            visit(d)
        active.remove(k)
        keys[k] = modules[k].complete(keys)

    visit(root)
    need(keys.keys() == modules.keys(), 'unreachable sources')
    return keys


def source_name(k):
    return 'src/' + k.replace('.', '/') + '.lean'


def data_name(k):
    return 'data/' + k.replace('.', '/') + '.bin'


def tar_records(stream):
    """Read a stream of regular files without using tar extraction paths."""
    with tarfile.open(mode='r|', fileobj=stream, bufsize=2**18) as archive:
        it = iter(archive)

        def read(entry):
            need(entry is not None and entry.type == tarfile.REGTYPE and
                 not entry.pax_headers and 0 < entry.size <= 2**29, 'invalid member')
            f = archive.extractfile(entry)
            with f:
                raw = f.read()
            need(len(raw) == entry.size, 'truncated member')
            return raw

        for member in it:
            match = re.fullmatch(r'src/([A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)*)\.lean',
                                 member.name)
            need(match, 'expected a Lean source')
            k = match[1].replace('/', '.')
            src = read(member)
            data = b''
            if literal_names(src):
                member = next(it, None)
                need(member is not None and member.name == data_name(k), ('missing data', k))
                data = read(member)
            yield k, src, data


def assets(folder):
    rows = []
    for line in (HERE / 'SHA256SUMS').read_text().splitlines():
        h, name = line.split('  ')
        need(re.fullmatch('[0-9a-f]{64}', h) and
             name == 'kernel28-%02d.tar.zst' % (len(rows) + 1), 'asset manifest')
        f = folder / name
        need(f.is_file() and not f.is_symlink() and file_hash(f) == h, ('SHA-256', name))
        rows.append(f)
    need(rows, 'empty manifest')
    return rows


def read_part(path):
    with subprocess.Popen(['zstd', '-qdc', '--', str(path)], stdout=subprocess.PIPE) as p:
        try:
            yield from tar_records(p.stdout)
            while p.stdout.read(2**20):
                pass
        finally:
            p.stdout.close()
        need(p.wait() == 0, ('zstd', path))


def series(paths):
    yield from indexed((p.name, read_part(p)) for p in paths)


def indexed(parts):
    catalogue = (HERE / 'MODULES.tsv').read_text().splitlines()
    need(catalogue[0] == 'part\tmodule\tsource_bytes\tliterals\tsource_sha256', 'table heading')
    rows = iter(catalogue[1:])
    for i, (name, records) in enumerate(parts, 1):
        need(name == 'kernel28-%02d.tar.zst' % i, 'part order')
        print('Reading', name, flush=True)
        for k, src, data in records:
            row = f'{i:02d}\t{k}\t{len(src)}\t{len(literal_names(src))}\t{sha(src)}'
            need(next(rows, None) == row, ('catalogue', k))
            yield k, src, data
    need(next(rows, None) is None, 'missing module')


def verify(records, out=None):
    """Check the exact theorem graph. Optionally restore into a new directory."""
    modules = {}
    count = size = 0
    copies = {p.stem: p for p in (HERE / 'reading').glob('*.lean')}
    copies.update({k: HERE / (k + '.lean') for k in (ROOT, 'Literal')})
    for k, src, data in records:
        need(k not in modules, ('duplicate source', k))
        modules[k] = analyze(k, src, data)
        if k in copies:
            need(src == copies.pop(k).read_bytes(), ('reference copy', k))
        count += len(literal_names(src))
        size += len(src)
        if out is not None:
            for name, raw in [(source_name(k), src), (data_name(k), data)]:
                if raw:
                    f = out / name
                    f.parent.mkdir(exist_ok=True, parents=True)
                    with f.open('xb') as target:
                        target.write(raw)
    need(not copies, 'inspection copy outside graph')
    keys = ordered(modules, ROOT)
    need((len(keys), count, size) == (9786, 4484226, 989270914), 'inventory')
    need(sum(m.reports for m in modules.values()) == 178501, 'report count')
    need(keys[ROOT] == ENDPOINT and tag(keys) == GRAPH, 'changed proof inputs')
    print('Verified inputs', len(keys), tag(keys), flush=True)
    return {k: modules[k] for k in keys}
