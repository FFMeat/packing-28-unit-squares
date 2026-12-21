"""Generate the exact census and positive control for the geometry checkers."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import rack
import ellsworth as E

def inputs():
    pts=rack.marks()
    assert rack.cover(pts)==1698
    rack.controls(pts)
    cases=list(rack.cases(pts))
    E.check(E.pattern())
    owners=E.owners()
    assert len(cases)==9094 and cases[8958]==(7,12,19,24)
    assert len(owners)==28 and all(len(row)==1 for row in owners)
    assert set(row[0] for row in owners)==set(range(32))-set(cases[8958])
    upright={i for (_,_,tilt),[i] in zip(E.pattern(),owners) if not tilt}
    assert upright=={*range(6),10,15,16,21,*range(26,32)}
    assert 270676 < 10**6*E.LO < 10**6*E.HI < 270677
    references=[]
    for (x,y,_),owner in zip(E.pattern(),owners):
        xy=[]
        for v in (x,y):
            q=round(v(E.LO)*10**6/E.M(E.LO))
            assert E.sign(E.M-E.mag(v*10**6-E.M*q))>0
            xy.append(q)
        references.append((owner[0],*xy))
    header='32\n'+''.join(f'{x} {y}\n' for x,y in pts)
    header+=''.join(f'{i} {x} {y}\n' for i,x,y in references)
    return header,[f'{i} {a} {b} {c} {d}\n' for i,(a,b,c,d) in enumerate(cases)]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('requires assertions')
    head,rows=inputs()
    print(head+''.join(rows),end='')
