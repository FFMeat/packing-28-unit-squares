"""Exact reconstruction of David Ellsworth's 28-square design. No CAS needed."""
from fractions import Fraction as Q
from itertools import combinations, zip_longest
from functools import lru_cache
from math import atan
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import rack

class P(tuple):
    """Integer polynomial, low term first."""
    def __new__(cls, seq):
        if isinstance(seq,int):
            seq=[seq]
        a=list(seq)
        while a and not a[-1]:
            a.pop()
        return super().__new__(cls,a)
    def __add__(self,b):
        return P(i+j for i,j in zip_longest(self,P(b),fillvalue=0))
    __radd__=__add__
    def __neg__(self):
        return P(-i for i in self)
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        b=P(b)
        out=[0]*(len(self)+len(b))
        for i,x in enumerate(self):
            for j,y in enumerate(b):
                out[i+j]+=x*y
        return P(out)
    __rmul__=__mul__
    def __call__(self,x):
        y=0
        for a in reversed(self):
            y=y*x+a
        return y

def require(b, context):
    if not b:
        raise ValueError(context)

t=P([0,1])
C,S,D=1-t*t,2*t,1+t*t
W=C+S
N=3*D+4*C+3*S                    # L=N/W
A=N-2*W                           # L/2 - 1 = A/(2W)
R=2*C-S-D                         # q=R/(2D)
f=A*D*D-W*((2*D+R)*C+(4*D-R)*S)
M=2*W*D*D                         # common scale for centered positions
H=N*D*D                           # scaled board half-side

def bounds(poly,a,b):
    lo=hi=0
    for c in reversed(poly):
        lo,hi=c+lo*(a if lo>=0 else b),c+hi*(b if hi>=0 else a)
    return lo,hi

def isolate():
    a,b=Q(27,100),Q(28,100)
    g=P(k*f[k] for k in range(1,len(f)))
    lo,hi=bounds(g,a,b)
    require((lo>0 or hi<0) and f(a)*f(b)<0,'isolation')
    for _ in range(128):
        mid=(a+b)/2
        if f(a)*f(mid)<=0:
            b=mid
        else:
            a=mid
    return a,b

LO,HI=isolate()

@lru_cache(None)
def sign(p):
    lo,hi=bounds(p,LO,HI)
    if lo>0: return 1
    if hi<0: return -1
    # Pseudodivision. Only use this path for identities at the root.
    r=p
    while len(r)>=len(f):
        r=r*f[-1]-P([0]*(len(r)-len(f))+[r[-1]])*f
    require(not r,('uncertain sign',p))
    return 0

def mag(p):
    return p if sign(p)>=0 else -p

def rot(x,y,k):
    for _ in range(k):
        x,y=-y,x
    return x,y

def pattern():
    tiles=[]
    for k in range(4):
        for i,j in [(0,0),(1,0),(2,0),(0,1)]:
            tiles.append((*rot((2*i+1)*W*D*D-H,(2*j+1)*W*D*D-H,k),False))
        for i,j in [(-1,0),(-2,0),(-1,1)]:
            a,b=(2*i+1)*D-R,(2*j+1)*D-R
            tiles.append((*rot(W*(a*C-b*S),W*(a*S+b*C),k),True))
    return tiles

def check(tiles):
    require(len(tiles)==28 and sign(W)>0 and sign(D)>0,'frame')
    contacts=0
    for x,y,tilt in tiles:
        for u in (x,-x,y,-y):
            d=sign(2*D*(H-u)-M*(W if tilt else D))
            require(d>=0,'wall')
            contacts+=(d==0)
    for i,j in combinations(range(28),2):
        x,y,u=tiles[i]
        a,b,v=tiles[j]
        # A separation normal is a unit frame vector. Width sum = 1
        # for parallel frames, or (1+cos+sin)/2 for mixed frames.
        rad=M*(2*D if u==v else D+W)
        s=max(sign(2*mag(dx*(x-a)+dy*(y-b))-rad)
              for tilt in {u,v} for dx,dy in ([(C,S),(-S,C)] if tilt else [(D,P(0)),(P(0),D)]))
        require(s>=0,('overlap',i,j))
        contacts+=(s==0)
    return contacts

def values():
    mid=(LO+HI)/2
    for x,y,tilt in pattern():
        yield float(x(mid)/M(mid)),float(y(mid)/M(mid)),2*atan(float(mid)) if tilt else 0.

def owners():
    # Use the actual 5.82445 rack, centered. Return all nearest ties.
    labels=[]
    for x,y,tilt in pattern():
        u,v=(C,S) if tilt else (D,P(0))
        best=None
        for idx,(a,b) in enumerate(rack.marks()):
            dx,dy=x*rack.S-M*a,y*rack.S-M*b
            r,s=mag(u*dx+v*dy),mag(u*dy-v*dx)
            z=r if sign(r-s)>=0 else s
            if best is None or sign(z-best)<0:
                best=z
                ids=[idx]
            elif sign(z-best)==0:
                ids.append(idx)
        require(sign(2*best-D*M*rack.S)<0,'no mark')
        labels.append(ids)
    return labels

if __name__=='__main__':
    print('t polynomial',tuple(f))
    l=Q('5.8244446166740592969')
    h=Q('5.8244446166740592971')
    require(sign(l.denominator*N-l.numerator*W)>0 and
            sign(h.denominator*N-h.numerator*W)<0,'side enclosure')
    g=P(0)
    den=P(1)
    for c in (1,-24,212,-812,1025,882,-1615):
        g=g*N+c*den
        den=den*W
    require(sign(g)==0,'registered polynomial')
    tiles=pattern()
    print('exact contacts',check(tiles))
    bad=tiles.copy()
    bad[1]=bad[0]
    try:
        check(bad)
    except ValueError as e:
        require(e.args[0]==('overlap',0,1),'wrong negative control')
    else:
        raise AssertionError('overlap accepted')
    print('closest labels',owners())
