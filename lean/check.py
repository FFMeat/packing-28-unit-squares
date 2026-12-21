"""Offline, single-worker rebuild against the installed, pinned Mathlib."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import finite

PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
TOOL = 'leanprover/lean4:v4.36.0'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def inputs():
    return {'.'.join(p.relative_to(ROOT).with_suffix('').parts):p for p in
            [ROOT/'Sq28.lean',*sorted((ROOT/'Sq28').rglob('*.lean'))]}

def fingerprint(paths):
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(hashlib.sha256(path.read_bytes()).hexdigest().encode())
        digest.update(b'  '+path.relative_to(ROOT).as_posix().encode()+b'\n')
    return digest.hexdigest()

def check(mathlib, output, mode):
    env = os.environ.copy()
    for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','ELAN_TOOLCHAIN','LAKE_PACKAGES_DIR']:
        env.pop(key,None)
    env['LEAN_NUM_THREADS']='1'
    def run(*args,show=False):
        proc=subprocess.run(args,text=True,capture_output=True,env=env,cwd=ROOT)
        if show or proc.returncode:
            print(proc.stdout,end='',flush=True)
            print(proc.stderr,end='',file=sys.stderr,flush=True)
        proc.check_returncode()
        return proc.stdout
    def git(p,*args):
        return run('git','--no-optional-locks','-C',str(p),*args).strip()
    require((ROOT/'lean-toolchain').read_text().strip()==TOOL,'project toolchain')
    require((mathlib/'lean-toolchain').read_text().strip()==TOOL,'Mathlib toolchain')
    require(git(mathlib,'rev-parse','HEAD')==PIN,'Mathlib revision')
    require(not git(mathlib,'status','--short'),'Mathlib worktree')
    packages=json.loads((mathlib/'lake-manifest.json').read_text())['packages']
    require(len(packages)==8,'dependency count')
    for dep in packages:
        p=mathlib/'.lake/packages'/dep['name']
        require(git(p,'rev-parse','HEAD')==dep['rev'] and not git(p,'status','--short'),dep['name'])
    require(LEAN in run('lean','+'+TOOL,'--version',show=True),'Lean revision')
    lib=run('lake','+'+TOOL,'-d',str(mathlib),'env','printenv','LEAN_PATH').strip()
    require(str(mathlib/'.lake/build/lib/lean') in lib.split(os.pathsep),'library path')
    env['LEAN_PATH']=str(output)+os.pathsep+lib
    files=inputs()
    tests=sorted((ROOT/'tests').glob('*.lean'))
    require({'Canonical','Cover','Global','Boundary','Original'}<={t.stem for t in tests},'missing tests')
    def sources():
        return [*inputs().values(),*(ROOT/'tests').glob('*.lean'),
                ROOT/'lean-toolchain',ROOT/'check.py',ROOT/'finite.py']
    start_hash=fingerprint(sources())
    print('Mode',mode,'source SHA-256',start_hash,flush=True)
    reports={'Sq28','Sq28.Proofs'}
    wiring={'Sq28','Sq28.Results','Sq28.Solution'}
    for module in reports:
        require(all(not line.strip() or line.startswith(('import ', '#print axioms '))
                    for line in files[module].read_text().splitlines()),
                ('unexpected umbrella content',module))
    def review(content,module):
        require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b',content),
                ('review proof dependency',module))
        if module in finite.NATIVE:
            require(content==finite.NATIVE[module],('unexpected evaluation statement',module))
        else:
            require('+native' not in content,('unlisted evaluation',module))
    for name,path in files.items():
        review(path.read_text(),name)
    for test in tests:
        review(test.read_text(),test.stem)
    built=set()
    shared=None
    start=time.monotonic()
    def build(module):
        nonlocal shared
        if module in built:
            return
        source=files[module]
        content=source.read_text()
        for dep in re.findall(r'^import (Sq28\.\S+)\s*$',content,re.M):
            build(dep)
        print('Checking',module,round(time.monotonic()-start,2),flush=True)
        flags=[]
        if mode!='kernel' and module in finite.CORE:
            flags.extend(['-c',str(output/(module+'.c'))])
        if module in finite.NATIVE:
            require(set(finite.CORE)<=built,'missing computational modules')
            if shared is None:
                shared=finite.compile_shared(run,TOOL,output)
            flags.append('--load-dynlib='+str(shared))
        olean=output/source.relative_to(ROOT).with_suffix('.olean')
        olean.parent.mkdir(parents=True,exist_ok=True)
        log=run('lean','+'+TOOL,'-j1','-M2200' if module in finite.NATIVE else '-M3800','-DwarningAsError=true',*flags,'-R','.',
                '-o',str(olean),str(source.relative_to(ROOT)),show=True)
        if module in finite.NATIVE:
            finite.audit(module, log)
        if module in reports:
            finite.audit_reports(module,content,log)
        built.add(module)

    if mode=='finite':
        for m in finite.NATIVE:
            build(m)
        require(set(finite.NATIVE)<=built,'incomplete evaluations')
    else:
        build('Sq28.Proofs')
        require(files.keys()-built==set(finite.NATIVE)|wiring,
                ('unexpected module set',files.keys()-built))
        for test in tests:
            print('Testing',test.name,flush=True)
            log=run('lean','+'+TOOL,'-j1','-M3800','-DwarningAsError=true',
                    '-R','.',str(test.relative_to(ROOT)),show=True)
            require(all(ds<=finite.BASE for _,ds in finite.deps(log)),test.name)
        if mode=='full':
            build('Sq28')
            require(built==files.keys(),('incomplete build',files.keys()-built))

    if mode!='kernel':
        print('Auditing types of',len(finite.NATIVE),'native declarations.',flush=True)
        finite.inspect_types(run,TOOL,output)

    # Each invocation gets a fresh process. Umbrellas contain only imports
    # and reports. Prefixes would otherwise include child modules as well.
    replayed=set()
    for name in sorted(built-reports):
        require(not any(k.startswith(name+'.') for k in built),'overlapping prefix')
        replay=run('leanchecker','+'+TOOL,'-v',name,show=True)
        require(re.findall(r'^replaying (\S+)',replay,re.M)==[name],'kernel replay list')
        replayed.add(name)
    require(replayed==built-reports,'incomplete replay')
    require(fingerprint(sources())==start_hash,'inputs changed during verification')
    print('PASS.',mode,'rebuild of',len(built),'modules. Replayed',len(replayed),
          'modules. Native evaluations',len(built & finite.NATIVE.keys()),
          'elapsed',round(time.monotonic()-start,2),'seconds.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib',type=Path,default=Path.home()/'.local'/'share/lean/mathlib4/v4.36.0')
    parser.add_argument('--out',type=Path,help='keep the output in a new directory')
    stages=parser.add_mutually_exclusive_group()
    stages.add_argument('--finite',action='store_const',dest='mode',const='finite',
                        help='only recompute the finite evaluation facts and their imports')
    stages.add_argument('--kernel',action='store_const',dest='mode',const='kernel',
                        help='only the general proofs, construction, certificates and tests')
    parser.set_defaults(mode='full')
    options=parser.parse_args()
    if options.out:
        options.out.mkdir(parents=True,exist_ok=False)
        check(options.mathlib.resolve(),options.out.resolve(),options.mode)
    else:
        with TemporaryDirectory() as name:
            check(options.mathlib.resolve(),Path(name).resolve(),options.mode)
