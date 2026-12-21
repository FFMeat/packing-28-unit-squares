"""Certify a 32-mark cover for the 28-square problem using only exact integers."""
from itertools import combinations, pairwise
from math import comb
from fractions import Fraction as Q

S = 1_000_000
L = 5_824_450
# Midpoint of the board is the origin. Coordinates are in millionths.
def marks():
    rows = []
    for r, count in enumerate((5,6,5,5,6,5)):
        y = 933000 + min(r,5-r)*876000 - L//2
        if r >= 3:
            y = -y
        rows.extend(((2*j-count+1)*478500, y) for j in range(count))
    return rows

def check_direction(k, N, pts, size=L, r=499200):
    # u=(C*x+D*y)/E, v=(-D*x+C*y)/E. Store coordinates multiplied by E.
    C, D, E = N*N-k*k, 2*N*k, N*N+k*k
    # At the actual angle, half-width >= midpoint half-width - 1/(2N).
    H = size*E//2 - max(S*E//2, (S*(C+D)*N-S*E)//(2*N))
    T = (H*(C+D)+E-1)//E
    h = E*r
    rays = sorted((C*y-D*x, C*x+D*y) for x,y in pts)
    cuts = {-T,T}
    for v,u in rays:
        cuts.update(a for a in (u-h,u+h) if -T<a<T)
    # Test the two axes of the center domain in both signs. Any one of these
    # separations suffices. Equality preserves the disjoint open interiors.
    def gap(l,z,b,t):
        if b>=t:
            return
        if (C*l-D*t >= E*H or C*z-D*b <= -E*H or
            D*l+C*b >= E*H or D*z+C*t <= -E*H):
            return
        raise ValueError(('uncovered open rectangle', k,N,l,z,b,t,E))
    for l,z in pairwise(sorted(cuts)):
        b = -T
        for v,u in rays:
            if u-h <= l and z <= u+h:
                gap(l,z,b,min(T,v-h))
                b = max(b,v+h)
        gap(l,z,b,T)

def cover(pts, N=4096):
    if not (len(pts)==len(set(pts))==32):
        raise ValueError("precondition: len(pts)==len(set(pts))==32")
    if not ({(-x,y) for x,y in pts} == set(pts)):
        raise ValueError("precondition: {(-x,y) for x,y in pts} == set(pts)")
    if not (all(max(abs(x),abs(y)) < L//2 for x,y in pts)):
        raise ValueError("precondition: all(max(abs(x),abs(y)) < L//2 for x,y in pts)")
    if not (L%2==0):
        raise ValueError("precondition: L%2==0")
    if not (499200*(N+1) < 499500*N):
        raise ValueError("precondition: 499200*(N+1) < 499500*N")
    k=0
    while (2*N+2*k-1)**2 <= 8*N*N:
        check_direction(k,N,pts)
        k+=1
    return k

def permutations(pts):
    return [[pts.index((sx*x,sy*y)) for x,y in pts]
            for sx in (1,-1) for sy in (1,-1)]

def cases(pts):
    perms=permutations(pts)
    reps={}
    for case in combinations(range(len(pts)),4):
        key=min(tuple(sorted(p[i] for i in case)) for p in perms)
        reps[key]=reps.get(key,0)+1
    if not (sum(reps.values())==comb(32,4)):
        raise ValueError("precondition: sum(reps.values())==comb(32,4)")
    return reps

def controls(pts):
    # Both reflections are retained, so this tests the sweep itself.
    bad=[(x,y if x or abs(y)<1900000 else (1 if y>0 else -1)) for x,y in pts]
    try:
        cover(bad)
    except ValueError as e:
        if e.args[0][0]!='uncovered open rectangle':
            raise
    else:
        raise ValueError('negative control passed')

    # wlo2's exact data/boards.json, in hundred-thousandths.
    # Direct scaling misses a square of slope 1/2 with center (0.85,1.43).
    scale=Q(L,S)/Q(570712,100000)
    x,y=Q(85,100),Q(143,100)
    if 4*min(x,y,Q(L,S)-x,Q(L,S)-y)**2 < Q(9,5):
        raise ValueError('control tile outside board')
    for j,n in enumerate((5,6,5,5,6,5)):
        h=(90000,177000,264000)[min(j,5-j)]
        for i in range(n):
            dx=x-scale*Q(285356+(2*i-n+1)*47750,100000)
            dy=y-scale*Q(h if j<3 else 570712-h,100000)
            if max(abs(2*dx+dy),abs(2*dy-dx))**2 <= Q(5,4):
                raise ValueError('scaled rack hit')

if __name__=='__main__':
    pts=marks()
    print('certified directions',cover(pts))
    reps=cases(pts)
    print('cases',sum(reps.values()),'representatives',len(reps))
    controls(pts)
    print('negative controls passed')
