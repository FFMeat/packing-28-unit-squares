#!/usr/bin/env python3
"""Replay a different implementation of the global geometry, including refinement."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from solver.instances import inputs

N = 9094
REF = 8958
# Each retry starts again from the full angle space and the original labels.
# No geometric data from a prior run are carried over.
PLAN = [('coarse', 221, 12), ('focus', 451, 15), ('medium', 511, 16),
        ('fine', 551, 19), ('mixed', 651, 22), ('extra', 1001, 24)]

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def run(opt):
    require(__debug__ and sys.version_info >= (3,10), 'Python 3.10+ without -O')
    work = opt.work.resolve()
    work.mkdir(exist_ok=False, parents=True)
    program = work / 'second'
    header, rows = inputs()
    require(len(rows)==N and [int(r.split()[0]) for r in rows]==list(range(N)), 'case list')
    print('Input SHA-256', hashlib.sha256((header+''.join(rows)).encode('ascii')).hexdigest(), flush=True)
    args = [os.environ.get('CXX','c++'),'-std=c++17','-Wall','-Wextra','-O3']
    if opt.sanitize:
        args += ['-O2','-fsanitize=undefined','-fno-sanitize-recover=all']
    subprocess.run([*args,str(ROOT/'audit/second.cpp'),'-o',str(program)],check=True,cwd=ROOT)
    def check(ids, cmd, name):
        data = header + ''.join(rows[i] for i in ids)
        path = work / (name+'.txt')
        with path.open('x') as out, (work/(name+'.err')).open('x') as err:
            subprocess.run([str(program),*cmd],cwd=ROOT,stdout=out,stderr=err,
                           input=data,text=True,check=True)
        output = path.read_text().splitlines()
        require(len(output)==len(ids),'wrong output count')
        result = []
        for idx,line in zip(ids,output):
            sid,status,n = line.split()
            require(int(sid)==idx and 1<=int(n)<=1000000,'invalid record')
            if '--refine' in cmd:
                require(idx==REF and status=='REFINED' and n=='1','refinement failed')
            else:
                require(status in ('OPEN','LOCAL' if idx==REF else 'EMPTY'),line)
                require(status=='OPEN' or int(n)%2==1,'incomplete tree')
            result.append((idx,status,int(n)))
        return result

    prefix = ['--plain'] if opt.plain else []
    check([REF],['--refine','--trace',*prefix],'refine')
    require(check([REF],['--nodes','92',*prefix],'cutoff')==[(REF,'OPEN',92)],'cutoff control')
    print('Refinement and cutoff control passed',flush=True)
    active = [0,5000,8000,REF,9093] if opt.quick else list(range(N))
    original = active[:]
    ledger = {}
    with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        for grid,limit,sweeps in PLAN:
            if not active:
                break
            ids = active
            cmd = ['--grid',grid,'--nodes',str(limit),'--sweeps',str(sweeps),*prefix]
            tasks = [pool.submit(check, ids[k::opt.jobs], cmd, grid+str(k))
                     for k in range(min(opt.jobs,len(ids)))]
            rec = sorted(item for task in tasks for item in task.result())
            require([t[0] for t in rec]==ids,'ID mismatch')
            active = []
            for idx,status,n in rec:
                if status=='OPEN':
                    active.append(idx)
                else:
                    require(idx not in ledger,'duplicate ID')
                    ledger[idx] = (status,n,grid,limit,sweeps)
            print(grid,len(rec),'classes',sum(t[2] for t in rec),'nodes',len(active),'open',flush=True)
    if active:
        (work/'open.txt').write_text(''.join(f'{i}\n' for i in active))
    with (work/'ledger.txt').open('x') as f:
        for i,r in sorted(ledger.items()):
            print(i,*r,file=f)
    require(sorted(ledger)==original and not active,('unresolved IDs',active))
    print('Final',Counter(v[0] for v in ledger.values()),sum(v[1] for v in ledger.values()),'nodes')
    print('Sample only' if opt.quick else 'PASS. Second geometry run checked every case.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--work',type=Path,required=True,help='new output directory')
    parser.add_argument('--quick',action='store_true')
    parser.add_argument('--plain',action='store_true',help='disable compression of separating directions')
    parser.add_argument('--sanitize',action='store_true')
    start=time.monotonic()
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error('--jobs must be at least 1')
    run(options)
    print('Elapsed',round(time.monotonic()-start,1),'s')
