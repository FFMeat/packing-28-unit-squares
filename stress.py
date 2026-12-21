"""Contact-point proof of local uniqueness, following Gold14526 #1260.

All input checks are exact. SciPy is used only by optional --generate.
"""
from pathlib import Path
from itertools import combinations, product
from fractions import Fraction as Q
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ellsworth import P, C, S, D, W, M, H, pattern, sign, mag, require, LO

B=10**10
T=10**7
NVAR=3*28
TARGET=Path(__file__).parent/'proof'/'stress.json'
G=2*D*M  # coordinates of all material points use this denominator
DEN=D*G  # signed projections use this denominator
def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]
def neg(a):
    return (-a[0],-a[1])
def diff(a,b):
    return (a[0]-b[0],a[1]-b[1])
def rot(a):
    return -a[1],a[0]
def four(a):
    return [a,rot(a),neg(a),neg(rot(a))]
def near(z):
    # Certify |coefficient - integer/B| < 1/B.
    q=round(z(LO)*B/DEN(LO))
    require(sign(DEN-mag(z*B-DEN*q))>0,'rounding')
    return q

def rows():
    require(sign(DEN)>0,'scale')
    tiles=pattern()
    axis=(D,P(0))
    centers=[(2*D*x,2*D*y) for x,y,_ in tiles]
    normals=[four((C,S) if tilt else axis) for _,_,tilt in tiles]
    corners=[]
    for z,(u,v,*_) in zip(centers,normals):
        corners.append([tuple(x+M*(a*y+b*w) for x,y,w in zip(z,u,v))
                        for a,b in product((-1,1),repeat=2)])
    def inside(i,p):
        return all(sign(DEN-2*dot(n,diff(p,centers[i])))>=0 for n in normals[i])
    def make(i,j,n,p):
        # Normal points from i to j, or outward at a wall.
        row={}
        for k,di in [(i,-1),(j,1)]:
            if k is None:continue
            require(inside(k,p),'material point')
            row[3*k]=di*near(n[0]*G)
            row[3*k+1]=di*near(n[1]*G)
            row[3*k+2]=di*near(dot(n,rot(diff(p,centers[k]))))
        return row,9 if j is None else 125    # units of 1/25
    for i in range(28):
        for n in four(axis):
            for p in corners[i]:
                if sign(dot(n,p)-H*2*D*D)==0:
                    yield make(i,None,n,p)
    for i,j in combinations(range(28),2):
        diff_c=diff(centers[j],centers[i])
        radius=DEN if tiles[i][2]==tiles[j][2] else D*M*(D+W)
        gaps=[(dot(n,diff_c)-radius,n) for n in normals[i]+normals[j]]
        tight=[n for gap,n in gaps if sign(gap)==0]
        if not tight or len(set(tight))!=1:continue
        # Only use pairs whose other candidate normals have gap <= -1/10.
        if any(sign(gap)!=0 and sign(10*gap+DEN)>0 for gap,n in gaps):continue
        n=tight[0]
        used=[]
        for p in corners[i]+corners[j]:
            if any(all(sign(z)==0 for z in diff(p,q)) for q in used):continue
            if inside(i,p) and inside(j,p):
                yield make(i,j,n,p)
                used.append(p)

def generate(data):
    import os
    for k in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS'):
        os.environ[k]='1'
    import numpy as np
    from scipy.optimize import linprog
    a=np.zeros((len(data),NVAR))
    for j,(row,_) in enumerate(data):
        for k,v in row.items():a[j,k]=v/B
    out=[]
    for v in np.vstack([np.eye(NVAR),-np.eye(NVAR)]):
        r=linprog([cost/25 for _,cost in data],A_eq=a.T,b_eq=v,method='highs-ds',
                  options={'threads':1,'primal_feasibility_tolerance':1e-9})
        require(r.success,'linear program')
        out.append([[i,round(float(w)*T)] for i,w in enumerate(r.x) if round(float(w)*T)])
    return out

def check(data,dual,report=False):
    require(len(data)==116 and len(dual)==2*NVAR,'size')
    worst=rmax=bmax=wmax=0
    for j,cert in enumerate(dual):
        acc=[0]*NVAR
        acc[j%NVAR]=(-1 if j<NVAR else 1)*T*B
        slack=expense=walls=0
        for k,w in cert:
            require(type(k)==type(w)==int and 0<=k<len(data) and w>=0,'multiplier')
            row,cost=data[k]
            expense+=w*cost
            if cost==9:
                walls+=w
            slack+=w*len(row)
            for i,x in row.items():
                acc[i]+=w*x
        # Divide through by h>0, using h <= 1/250 and cost in 25ths.
        residual=sum(map(abs,acc))+slack
        r=Q(residual,T*B)
        b=Q(expense,T*25)
        w=Q(walls,2*T)
        rmax,bmax,wmax=max(rmax,r),max(bmax,b),max(wmax,w)
        factor=r+b/250
        worst=max(factor,worst)
        require(factor<1,('no contraction',j,factor))
    # Allow either wall to move out by eps/2. This adds at most w*eps.
    require(rmax<Q(1,10000) and bmax<232 and wmax<10,'stability constants')
    if report:
        print('residual, quadratic and board coefficients',rmax,bmax,wmax)
    h=Q(1,250)
    eps=Q(54,10**7)
    for target in (760,66,55):
        d=1-Q(1,10000)-232*h
        require(d>0 and 10*eps<d*Q(target,10**6),'stability iteration')
        h=Q(target,10**6)
    require(10<Q(1014,100)*(1-Q(1,10000)-232*h),'linear stability')
    return worst

if __name__=='__main__':
    data=list(rows())
    if sys.argv[1:]==['--generate']:
        dual=generate(data)
        check(data,dual)
        with TARGET.open('x') as f:
            json.dump(dual,f,separators=(',',':'))
            f.write('\n')
    dual=json.loads(TARGET.read_text())
    worst=check(data,dual,report=True)
    print('rows',len(data),'wall',sum(cost==9 for _,cost in data),'signed bounds',len(dual))
    print('largest contraction factor',worst,'< 1, decimal',float(worst))
    dual[0]=[]
    try:
        check(data,dual)
    except ValueError as e:
        require(e.args[0][0]=='no contraction','unexpected control failure')
    else:
        raise ValueError('empty constraint accepted')
    print('empty-row control refused')
