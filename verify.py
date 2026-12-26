#!/usr/bin/env python3
"""Offline verifier for packing 28 closed unit squares, with free rotations."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from solver.instances import inputs
from ellsworth import require

DATA=ROOT/'proof'
N=9094
CAPTURE=8958

def preflight():
    require(__debug__ and sys.version_info >= (3,10),'Python 3.10+ without -O required')
    for name in ('rack.py','ellsworth.py','stress.py'):
        subprocess.run([sys.executable,'-IB',str(ROOT/name)],check=True,cwd=ROOT)
    header,cases=inputs()
    require(len(cases)==N and [int(s.split()[0]) for s in cases]==list(range(N)),'case numbering')
    digest=hashlib.sha256((header+''.join(cases)).encode('ascii')).hexdigest()
    print('Verified full input SHA-256',digest,flush=True)
    return header,cases

def plan(routes,grids):
    require(isinstance(routes,list) and len(routes)>0,'missing routes')
    used=set()
    result=[]
    for j,line in enumerate(routes):
        g=line['grid']
        require(g in grids and g!='bridge', 'unknown grid')
        ids=line['ids']
        require(type(ids)==list and all(type(i)==int and 0<=i<N for i in ids),'bad index')
        require(len(set(ids))==len(ids) and used.isdisjoint(ids),'overlapping routes')
        require((not ids)==(j==0),'the first route is the default')
        used.update(ids)
        for name,hi in [('rounds',200),('limit',1000000),('method',1)]:
            require(type(line[name])==int and (0 if name=='method' else 1)<=line[name]<=hi,'invalid search parameter')
        result.append((line,ids))
    result[0]=(result[0][0],sorted(set(range(N))-used))
    require(sorted(i for _,ids in result for i in ids)==list(range(N)),'incomplete plan')
    for g,edges in grids.items():
        require(5<=len(edges)<=257 and all(type(e)==int for e in edges),'bad grid')
        require(0==edges[0] and edges[-1]<=8192 and sorted(set(edges))==edges,'bad cover')
    return result

def read_output(text,ids):
    parsed=[]
    for line in text.splitlines():
        v=line.split()
        require(len(v)==9,'bad record')
        idx,status=int(v[0]),v[1]
        nodes,depth,captures,sweeps,calls,cuts,kills=map(int,v[2:])
        require(status in {'EMPTY','OPEN','LOCAL'} and 0<nodes<=1000000 and
                0<=depth<80 and 0<=captures<=nodes and 0<=kills<=calls and
                0<=cuts<=calls and sweeps>=0,'invalid output')
        if status!='OPEN':
            require(nodes%2==1 and
                    (idx==CAPTURE)==(status=='LOCAL')==(captures>0),'wrong conclusion')
        parsed.append((idx,status,nodes,depth,captures,line))
    require([r[0] for r in parsed]==ids,'missing, extra, or permuted case')
    return parsed

def compile_engine(target,sanitize):
    flags=['-std=c++17','-O3','-Wall','-Wextra']
    if sanitize:
        flags+=['-O2','-fsanitize=undefined','-fno-sanitize-recover=all']
    compiler=os.environ.get('CXX','c++')
    print(subprocess.check_output([compiler,'--version'],text=True).splitlines()[0],*flags,flush=True)
    subprocess.run([compiler,*flags,str(DATA/'geometry.cpp'),'-o',str(target)],check=True)

def payload(header,cases,g,line,ids,bridge=0):
    return (header+' '.join(map(str,[g[-1],len(g)-1,*g]))+'\n'+
            f"{line['rounds']} {line['limit']} {line['method']} {bridge} {len(ids)}\n"+
            ''.join(cases[i] for i in ids))

def run(options,output):
    header,cases=preflight()
    grids=json.loads((DATA/'grids.json').read_text())
    routes=plan(json.loads((DATA/'routes.json').read_text()),grids)
    engine=output/'check'
    compile_engine(engine,options.sanitize)
    data=payload(header,cases,grids['bridge'],dict(rounds=100,limit=1,method=0),[CAPTURE],1)
    res=subprocess.run([str(engine)],input=data,capture_output=False,stdout=subprocess.PIPE,text=True,check=True)
    require(res.stdout.startswith('bridge OK:') and len(res.stdout.splitlines())==1,'bridge failed')
    print(res.stdout,end='',flush=True)
    if options.quick:
        selection={0,7651,7883,8685,CAPTURE}
    else:
        selection=set(range(N))
    rows=[]
    def worker(item):
        step,slot,line,ids=item
        data=payload(header,cases,grids[line['grid']],line,ids)
        path=output/f'step{step}-{slot}.txt'
        with path.open('x') as f:
            subprocess.run([str(engine)],input=data,stdout=f,text=True,check=True)
        return read_output(path.read_text(),ids)
    tasks=[]
    for step,(line,ids) in enumerate(routes):
        active=sorted(selection.intersection(ids))
        for slot in range(min(options.jobs,len(active))):
            tasks.append((step,slot,line,active[slot::options.jobs]))
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        for task,part in zip(tasks,pool.map(worker,tasks)):
            print('Verified',task[2]['grid'],task[1],len(part),'classes,',
                  sum(x[2] for x in part),'nodes,',sum(x[1]=='OPEN' for x in part),'open',flush=True)
            rows.extend(part)
    rows.sort()
    require([r[0] for r in rows]==sorted(selection),'incomplete replay')
    opens=[r[0] for r in rows if r[1]=='OPEN']
    if options.ledger:
        with options.ledger.open('x') as f:
            for r in rows:
                f.write(r[-1]+'\n')
    print('Nodes',sum(r[2] for r in rows),'depth',max(r[3] for r in rows),
          'captures',sum(r[4] for r in rows),flush=True)
    print(dict(Counter(r[1] for r in rows)),flush=True)
    require(not opens,('inconclusive cases',opens))
    require([r[0] for r in rows if r[1]=='LOCAL']==[CAPTURE],'reference case missing')
    if options.quick:
        print('Sample checks passed. The sample cannot establish global optimality.')
    else:
        print('PASS. All 9,094 classes checked. Only 8958 reaches the local theorem.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--sanitize',action='store_true')
    parser.add_argument('--quick',action='store_true',help='smoke test only')
    parser.add_argument('--ledger',type=Path,help='create a new text file with sorted results')
    parser.add_argument('--work',type=Path,help='keep the engine and partial outputs in a new directory')
    options=parser.parse_args()
    if options.jobs < 1:
        parser.error('--jobs must be at least 1')
    if options.ledger and (options.ledger.exists() or not options.ledger.absolute().parent.is_dir()):
        parser.error('--ledger must be a new file in an existing directory')
    start=time.monotonic()
    if options.work:
        options.work.mkdir(parents=True,exist_ok=False)
        run(options,options.work.resolve())
    else:
        with TemporaryDirectory() as t:
            run(options,Path(t))
    print('Elapsed',round(time.monotonic()-start,1),'s')
