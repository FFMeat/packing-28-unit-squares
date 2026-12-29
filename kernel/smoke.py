"""Small installation check. This does not verify the packing theorem."""
import argparse
import io
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check
import inputs
from inputs import need


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('accepted a negative control')


def sample(out):
    # Use the actual elaborator, including its large-number path.
    n = (1 << 512) + 3
    buf = n.to_bytes(65, 'little')
    data = len(buf).to_bytes(4, 'little') + buf
    src = ('module\npublic import Literal\n'
           f'public theorem sample28 : (payload% "probe_28" : Nat) = {n} := rfl\n'
           '#print axioms sample28\n').encode()
    client = b'import Probe28\nexample := sample28\n#print axioms sample28\n'
    records = [('Literal', (HERE / 'Literal.lean').read_bytes(), b''),
               ('Probe28', src, data), ('UseProbe28', client, b'')]
    raw = io.BytesIO()
    with tarfile.open(mode='w', fileobj=raw, format=tarfile.USTAR_FORMAT) as archive:
        for k, source, group in records:
            for path, body in [(inputs.source_name(k), source), (inputs.data_name(k), group)]:
                if body:
                    member = tarfile.TarInfo(path)
                    member.size = len(body)
                    archive.addfile(member, io.BytesIO(body))
    path = out / 'probe.tar.zst'
    path.write_bytes(subprocess.check_output(['zstd', '-qc'], input=raw.getvalue()))
    got = list(inputs.read_part(path))
    need(got == records, 'example decode')
    modules = {}
    for k, source, group in got:
        modules[k] = inputs.analyze(k, source, group)
        check.source(out, k).write_bytes(source)
        if group:
            (out / inputs.data_name(k)).write_bytes(group)
    keys = inputs.ordered(modules, 'UseProbe28')
    want = inputs.tag([inputs.LEAN, inputs.MATHLIB, 'Probe28', inputs.sha(src),
                       [('probe_28', inputs.sha(buf))], [('Literal', keys['Literal'])]])
    need(keys['Probe28'] == want, 'example key')
    reject(inputs.analyze, 'Probe28', src, data[:-1])
    reject(inputs.analyze, 'Probe28', src, data + b'\0')
    reject(check.inspect, 'Probe28', 'replaying AnotherModule\n', 0, True)
    reject(check.inspect, 'Probe28', "'sample28' depends on axioms: [extra]", 1, False)
    return modules


def change_one_bit(out, tools, env):
    # The file is well formed. Only the arithmetic value is wrong.
    path = out / inputs.data_name('Probe28')
    body = bytearray(path.read_bytes())
    body[4] ^= 1
    path.write_bytes(body)
    with TemporaryDirectory(dir=out / 'tmp') as tmp:
        cwd = check.unpack(out, 'Probe28', Path(tmp))
        result = subprocess.run([tools / 'lean', '-j1', '-R', out / 'src',
                                 check.source(out, 'Probe28')], cwd=cwd, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    need(result.returncode != 0 and 'type mismatch' in result.stdout.lower() and
         'rfl' in result.stdout, 'expected Lean to reject the changed numeral')
    print('Lean rejected a one-bit change to the sample numeral.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, required=True)
    args = parser.parse_args()
    check.statement()
    with TemporaryDirectory() as tmp:
        out = Path(tmp).resolve()
        for name in ('src', 'data', 'lib', 'logs', 'tmp'):
            (out / name).mkdir()
        tools, env = check.environment(args.mathlib.resolve(), out / 'lib')
        modules = sample(out)
        check.schedule(out, tools, env, modules, 1)
        check.schedule(out, tools, env, modules, 1)
        log = out / 'logs/Probe28.check'
        log.write_text('replaying AnotherModule\n')
        reject(check.existing, out, modules)
        change_one_bit(out, tools, env)
    print('PASS. small installation test only. No packing theorem checked.')


if __name__ == '__main__':
    main()
