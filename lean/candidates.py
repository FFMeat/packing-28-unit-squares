"""Convert search hints to Lean literals. This script has no proof authority."""
import argparse
import json
from pathlib import Path
import sys

DIR=Path(__file__).resolve().parent
ROOT=DIR.parent
sys.path.insert(0,str(ROOT))
import stress as S
import ellsworth as E

def contacts():
    zero=E.P(0)
    dirs=S.four((E.D,zero))+S.four((E.C,E.S))
    names='X Y NX NY U W NU NW'.split()
    centers=[(2*E.D*x,2*E.D*y) for x,y,_ in E.pattern()]
    normals=[S.four((E.C,E.S) if tilt else (E.D,zero)) for _,_,tilt in E.pattern()]
    def inside(i,p):
        return all(E.sign(S.DEN-2*S.dot(n,S.diff(p,centers[i])))>=0 for n in normals[i])
    def corner(k,r):
        z=centers[k]
        u,v=normals[k][0],normals[k][1]
        a,b=[(1,1),(-1,1),(-1,-1),(1,-1)][r]
        return tuple(w+E.M*(a*x+b*y) for w,x,y in zip(z,u,v))
    for row,cost in S.rows():
        ids=sorted({i//3 for i in row})
        i=ids[0]
        j=ids[1] if len(ids)>1 else None
        found=None
        for d,n in enumerate(dirs):
            if row[3*i]!=-S.near(n[0]*S.G) or row[3*i+1]!=-S.near(n[1]*S.G):
                continue
            for k in ids:
                for r in range(4):
                    p=corner(k,r)
                    if j is None and E.sign(S.dot(n,p)-E.H*2*E.D*E.D)!=0:
                        continue
                    if not all(inside(v,p) for v in ids):
                        continue
                    if all(row[3*v+2]==(1 if v==j else -1)*S.near(S.dot(n,S.rot(S.diff(p,centers[v]))))
                           for v in ids):
                        found=(i,j,names[d],k,r)
        if found is None or (j is None)!=(cost==9):
            raise ValueError(row)
        yield found

def contact_source():
    data=list(contacts())
    if len(data)!=116:
        raise ValueError(len(data))
    rows=[f'  ⟨{i},'+('none' if j is None else f'some {j}')+f',.{n},{k},{r}⟩'
          for i,j,n,k,r in data]
    return '''import Sq28.Contacts

/-! Hints produced by candidates.py. Every contact is verified below. -/
namespace Sq28
abbrev RowId := Fin 116

def contactHints : Array Contact := #[
'''+',\n'.join(rows)+''']

def contactAt (k : RowId) : Contact :=
  contactHints[k.val]'(by change k.val < 116; exact k.isLt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem checked_contacts : ∀ k : RowId, (contactAt k).checked = true := by
  decide +kernel

end Sq28
'''

def dual_source():
    groups=json.loads((ROOT/'proof/stress.json').read_text())
    if len(groups)!=168:
        raise ValueError(len(groups))
    lines=['import Sq28.Dual','import Mathlib.Tactic.FinCases','',
           '/-! Rational multiplier hints with denominator 10^7. The six tests per',
           'tile check three coordinates and both signs, using exact integers. -/',
           'namespace Sq28.Combination','','set_option maxRecDepth 8192',
           'set_option maxHeartbeats 20000000','']
    def show(ls):
        chunks=['('+str(r)+','+str(w)+')' for r,w in ls]
        return '['+',\n   '.join(','.join(chunks[k:k+7])
                                for k in range(0,len(chunks),7))+']'
    for i in range(28):
        for j in range(3):
            for b in [True,False]:
                ls=groups[i*3+j+(0 if b else 84)]
                lines.append(f'private def hint{i}_{j}_{int(b)} : List Hint :=\n  '+show(ls))
        lines.extend(['',f'private def select{i} (j : Component) (b : Bool) : List Hint :=',
          f'  if j.val = 0 then (if b then hint{i}_0_1 else hint{i}_0_0)',
          f'  else if j.val = 1 then (if b then hint{i}_1_1 else hint{i}_1_0)',
          f'  else (if b then hint{i}_2_1 else hint{i}_2_0)','',
          f'private theorem accept{i} : ∀ j b, accepts {i} j b (select{i} j b) = true := by',
          '  decide +kernel',''])
    lines.extend(['theorem checked_signed : AllSigned := by','  intro i j b','  fin_cases i'])
    for i in range(28):
        lines.append(f'  · exact ⟨select{i} j b,accept{i} j b⟩')
    lines.extend(['','end Sq28.Combination',''])
    return '\n'.join(lines)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true',help='create new files, refuse to replace')
    args=p.parse_args()
    for name,text in [('ContactData',contact_source()),('DualData',dual_source())]:
        target=DIR/'Sq28'/(name+'.lean')
        if args.write and not target.exists():
            with target.open('x') as f:
                f.write(text)
        if target.read_text()!=text:
            raise ValueError('drift in '+str(target))
        print(name,'matches')

if __name__=='__main__':
    main()
