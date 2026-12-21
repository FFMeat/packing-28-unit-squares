"""Recompute the label census and route coverage for the 27 evaluation statements.

The geometric proof and finite results still require Lean.
No results ledger, solver, witness generator or Lean project Python is imported.
Run with Python 3.10 or later.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import json
import re


BASE = {"propext", "Classical.choice", "Quot.sound"}
GRIDS = ("coarse", "focus", "medium", "fine", "mixed", "extra")
PINNED = "fd61e6b2c191a878585ec8e5d65f766b2e6ba1fccd9c6c7831dfb36916166f2d"
PARTS = ("Integer", "Fixed", "Clip", "Cap", "Propagate", "Search")
MODS = ("Bridge", *(f"Band{n:02d}" for n in range(21)), *(g.title() for g in GRIDS[1:]))


def need(condition, msg):
    if not condition:
        raise ValueError(msg)


def one(pattern, body):
    hits = re.findall(pattern, body, re.S)
    need(len(hits) == 1, pattern)
    return hits[0]


def nums(body):
    need(re.fullmatch(r"[\d,\s]+", body), "non-numeric array")
    return list(map(int, body.strip().split(",")))


def declarations(name):
    goal = ("bridgeTest" if name == "Bridge" else
            f"runRoute .coarse {name.lower()}.toArray.flatten" if name.startswith("Band") else
            f"runRoute .{name.lower()} canonicalMasks")
    return ("import Sq28.Routes\n\nnamespace Sq28.Discrete\n\n"
            f"theorem passed{name} : {goal} = true := by decide +native\n\n"
            f"end Sq28.Discrete\n\n#print axioms Sq28.Discrete.passed{name}\n")


def expected_census(marks):
    need(len(marks) == len(set(marks)) == 32, "marker count")
    symmetries = [[marks.index((sx*x, sy*y)) for x, y in marks]
                  for sx in (-1, 1) for sy in (-1, 1)]
    full = 2**32-1
    merged = Counter()
    for holes in combinations(range(32), 4):
        rep = min(tuple(sorted(f[k] for k in holes)) for f in symmetries)
        merged[rep] += 1
    need(sum(merged.values()) == 35960 and len(merged) == 9094, "orbit count")
    return [full - sum(1 << k for k in q) for q in sorted(merged)], dict(Counter(merged.values()))


def inputs(root):
    lean = root/"lean"/"Sq28"
    texts = {p.stem:p.read_text() for p in lean.glob("*.lean")}
    data, routes, cases = (texts[x] for x in ["DiscreteData","Routes","DiscreteCases"])
    records = one(r"def markData : Array Z2 := #\[([^\]]+)\]", data)
    marks = [(int(x),int(y)) for x,y in re.findall(r"\((-?\d+),\s*(-?\d+)\)",records)]
    expected, mult = expected_census(marks)
    arrays = re.findall(r"def maskBlock(\d\d) : Array ℕ := #\[(.*?)\]",cases,re.S)
    need([k for k,_ in arrays]==[f"{n:02d}" for n in range(72)],"mask block names")
    blocks = [nums(b) for _,b in arrays]
    need(list(map(len,blocks)) == [128]*71+[6], "block sizes")
    order = one(r"def maskBlocks : Array \(Array ℕ\) := #\[(.*?)\]",cases)
    need(re.findall(r"maskBlock(\d\d)",order) == [k for k,_ in arrays],"mask block order")
    actual = [m for a in blocks for m in a]
    need(expected == actual and all(m.bit_count()==28 for m in actual),"census")
    ref = (2**32-1) - sum(1<<k for k in (7,12,19,24))
    need(actual.index(ref)==8958, "reference mask")
    bands = re.findall(r"def band(\d\d) : List \(Array ℕ\) := \[(.*?)\]",routes,re.S)
    need([i for i,_ in bands] == [f"{n:02d}" for n in range(21)],"band list")
    groups = [[int(k) for k in re.findall(r"maskBlock(\d\d)",b)] for _,b in bands]
    need([k for g in groups for k in g]==list(range(72)), "missing or overlapping bands")
    all_bands = one(r"def bands : List \(List \(Array ℕ\)\) := \[(.*?)\]", routes)
    need(re.findall(r"band(\d\d)", all_bands) == [i for i,_ in bands], "all bands order")
    need("def canonicalMasks : Array ℕ := maskBlocks.flatten\n" in cases, "mask flatten")
    need("def refMask (i : Label) : Bool := !(i.val == 7 || i.val == 12 || i.val == 19 || i.val == 24)\n" in data
         and "def enabled (mask : ℕ) (i : Label) : Bool := mask.testBit i.val\n" in data, "mask meanings")
    grid_file = json.loads((root/"proof/grids.json").read_text())
    need(set(grid_file) == set(GRIDS)|{"bridge"}, "grid names")
    for k, mesh in grid_file.items():
        q, cuts = one(rf"def {k} : Grid := ⟨(\d+), #\[(.*?)\]⟩",data)
        need(nums(cuts)==mesh and mesh==sorted(set(mesh)) and mesh[0]==0 and
             int(q)==mesh[-1]>0, "bad grid: "+k)
    route_file = json.loads((root/"proof/routes.json").read_text())
    need([d["grid"] for d in route_file]==list(GRIDS), "route names")
    order = one(r"def selectRoute .*?:=\n(.*?)def runRoute", routes)
    need(re.findall(r"if m ∈ (\w+)Set then \.(\w+) else",order)==[(g,g) for g in GRIDS[1:]]
          and order.strip().endswith(".coarse"),"route selection")
    need("batch k.grid k.plan (ms.filter fun m => decide (selectRoute m = k))\n" in routes,
         "route filtering")
    need(all(x in texts["Batch"] for x in [
        "(List.finRange 32).all fun i => enabled m i == refMask i\n",
        "(classify t (enabled m) refPos (isRef m) plan).isSome\n",
        "inputOK c &&\n    let t := table c\n    ms.all (testOne t plan)\n",
        "let c := source bridge\n  inputOK c && refineCheck (table c) refMask upright refPos\n",
    ]), "batch conditions")
    assigned={}
    batches={}
    for row in route_file:
        k = row["grid"]
        method = ["false","true"][row["method"]]
        rule = f"| .{k} => ⟨{method}, {row['rounds']}, {row['limit']}⟩"
        need(routes.count(rule)==1 and routes.count(f"| .{k} => Sq28.Discrete.{k}\n")==1,"route plan")
        if k=="coarse":
            need(not row["ids"],"default route")
            continue
        declared=nums(one(rf"def {k}Set : List ℕ := \[(.*?)\]",routes))
        need(declared==[actual[i] for i in row["ids"]],"route input "+k)
        for m in declared:
            need(m not in assigned,"repeated non-default mask")
            assigned[m]=k
        batches[k.title()]=declared
    need(len(assigned)==113,"non-default total")
    for j,group in enumerate(groups):
        batches[f"Band{j:02d}"] = [m for k in group for m in blocks[k] if m not in assigned]
    need(Counter(actual)==Counter(m for arr in batches.values() for m in arr),"incomplete schedule")
    need(all(batches.values()),"empty run")
    for name in MODS:
        need(texts["Replay"+name]==declarations(name), "unrecognized native proposition "+name)
    closure = set()
    def visit(n):
        if n in closure:return
        closure.add(n)
        s=texts[n]
        need(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|partial|extern|implemented_by|eval|run_tac|run_cmd|macro|elab)\b",s),
             "audit executable or proof override in "+n)
        need(s.count("+native")==int(n.startswith("Replay")), "unlisted native use "+n)
        for dep in re.findall(r"^import Sq28\.(\S+)$",s,re.M):visit(dep)
    for name in MODS:visit("Replay"+name)
    need(len(closure)==39, "finite dependency count "+str(len(closure)))
    h=hashlib.sha256()
    for n in sorted(closure):
        h.update((n+"\0"+texts[n]+"\0").encode())
    need(set(PARTS).issubset(closure), "computational modules")
    need(h.hexdigest()==PINNED, "finite source changed since independent review")
    return dict(orbit_sizes=mult,total=len(actual),routes=dict(Counter(assigned.get(m,"coarse") for m in actual)),
                batches={k:len(v) for k,v in batches.items()},reference=next(k for k,v in batches.items() if ref in v),
                lean_files=sorted(closure),dependency_digest=h.hexdigest())
