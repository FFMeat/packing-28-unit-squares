"""Audit the statement, coverage and log of a complete Sq28 build.

Uses only Python's standard library and the independent census in audit_finite.
This program compares records. It cannot replace a full check.py run.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_finite as finite

need = finite.need
UMBRELLAS = {"Sq28", "Sq28.Proofs"}
FINAL = """Discrete.case_checks Discrete.verified Discrete.all_results Discrete.bridge_result
global_reduction least_side s28_eq s28_bounds uniqueness stability
Original.count_tilts Original.optimal_tilts Original.optimum Original.criterion
Original.minimum squares_in_squares_28""".split()
PROOFS = """upper_bound axis_separation local_rigidity Global.global_of_results
Discrete.search_sound Original.admissible_iff Original.statement_of_least""".split()
KEY = "Sq28.squares_in_squares_28"
ALL = set(finite.MODS)


def names(source):
    return re.findall(r"^#print axioms (\S+)\s*$",source,re.M)


def inspect(root):
    core = finite.inputs(root)
    lean = root/"lean"
    paths = [lean/"Sq28.lean",*sorted((lean/"Sq28").rglob("*.lean"))]
    tests = sorted((lean/"tests").glob("*.lean"))
    deps = [*paths,*tests,lean/"lean-toolchain",lean/"check.py",lean/"finite.py"]
    fingerprint=sha256()
    for f in sorted(deps):
        need(f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(lean.resolve()),f)
        rel=f.relative_to(lean).as_posix()
        fingerprint.update((sha256(f.read_bytes()).hexdigest()+"  "+rel+"\n").encode())
    sources = {".".join(f.relative_to(lean).with_suffix("").parts):f.read_text() for f in paths}
    imports = {}
    for mod,s in sources.items():
        need(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|extern|implemented_by|elab|run_tac|run_cmd|syntax|macro|skipKernelTC|ofReduceBool|ofReduceNat)\b",s),mod)
        need(s.count("+native")==int(mod.startswith("Sq28.Replay")),mod)
        need(not re.search(r"^\s*#(eval|reduce|run|compile)",s,re.M),mod)
        if mod in UMBRELLAS:
            need(all(not line.strip() or line.startswith(("import Sq28.","#print axioms Sq28."))
                     for line in s.splitlines()),mod)
        imported = re.findall(r"^import (\S+)\s*$",s,re.M)
        need(all(t in sources or t.startswith("Mathlib.") for t in imported),mod+" imports")
        imports[mod]=[t for t in imported if t in sources]

    def reach(mod):
        seen=set()
        def add(m):
            if m in seen:return
            seen.add(m)
            for i in imports[m]:add(i)
        add(mod)
        return seen

    need(reach("Sq28")==set(sources),"unreachable file")
    native = {"Sq28.Replay"+x for x in ALL}
    need(reach("Sq28.Proofs").isdisjoint(native),"conditional proof imports replay")
    need(reach("Sq28.Solution")>=native,"final proof omits replay")
    need(set(names(sources["Sq28"]))=={"Sq28."+s for s in FINAL},"final coverage")
    need(set(names(sources["Sq28.Proofs"]))>={"Sq28."+s for s in PROOFS},"core reports")
    need(all(len(names(sources[k]))==len(set(names(sources[k]))) for k in UMBRELLAS),"repeated report")
    need({"Canonical.lean","Cover.lean","Global.lean","Boundary.lean","Original.lean"}<={p.name for p in tests},"tests")
    post = sources["Sq28.Solution"]
    theorem = finite.one(r"theorem squares_in_squares_28\s*:(.*?)\s*:=\s*Original.statement_of_least",post)
    signature = sha256("".join(theorem.split()).encode()).hexdigest()
    need(signature=="ad17fd1b168b6f7137812d85004b1420b8658a928218607ff327f13b864518d5", "re-review geometric statement")
    printed = [k for v in sources.values() for k in names(v)]
    for p in tests:
        for k in names(p.read_text()):
            if k in {"all_quad","to_canonical","normalize"} and p.name == "Canonical.lean":
                k="Sq28.Global."+k
            need(k.startswith("Sq28."),"review shortened test name")
            printed.append(k)
    return dict(fingerprint=fingerprint.hexdigest(),statement=signature,
                dependency_digest=core["dependency_digest"],modules=sorted(sources),
                expected_reports=printed,tests=[x.name for x in tests])


def required(k):
    if k.startswith("Sq28.Discrete.passed"):
        v=k.removeprefix("Sq28.Discrete.passed")
        need(v in ALL,k)
        used={v}
    elif k in {"Sq28.Discrete.case_checks","Sq28.Discrete.all_results"}:
        used = ALL-{"Bridge"}
    elif k == "Sq28.Discrete.bridge_result":
        used = {"Bridge"}
    elif k.removeprefix("Sq28.") in FINAL or k=="Independent28.endpoint":
        used = ALL
    else:
        used = set()
    return {"Sq28.Discrete.passed"+m+"._native.decide.ax_1_1" for m in used}


def verify_deps(log,expected):
    lines=re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]", log,re.S)
    lines += [(q,"") for q in re.findall(r"'(\S+)' does not depend on any axioms",log)]
    need(Counter(k for k,_ in lines)==Counter(expected),"unexpected, duplicate or missing report")
    for k,vals in lines:
        names=[v.strip() for v in vals.split(",")] if vals else []
        need(len(names)==len(set(names)), "repeated dependency of "+k)
        need(set(names)-finite.BASE==required(k),"additional trust differs for "+k)
    return {k:sorted(s.strip() for s in v.split(",")) for k,v in lines if k==KEY}


def expected_types():
    imports=["import Sq28.Replay"+m for m in finite.MODS]
    body=[]
    for m in finite.MODS:
        fact="Sq28.Discrete.passed"+m+"._native.decide.ax_1_1"
        goal=finite.declarations(m).split(f"theorem passed{m} : ")[1].split(" := by")[0]
        body.extend(["#print "+fact,f"example : decide ({goal}) = true := {fact}"])
    return "\n".join(imports+["","open Sq28.Discrete"]+body)+"\n"


def printed_type(m):
    fact="Sq28.Discrete.passed"+m+"._native.decide.ax_1_1"
    goal=finite.one(r"theorem passed\w+ : (.*?) := by",finite.declarations(m))
    return f"axiom {fact} : decide ({goal.replace('runRoute .','runRoute Route.')}) = true"


def check_types(text,mods=finite.MODS):
    expected="\n".join(printed_type(m) for m in mods)
    need("".join(text.split())=="".join(expected.split()),"native goal printout")


def generated_c(output):
    expected={"Sq28."+part+".c" for part in finite.PARTS}
    actual={p.name for p in output.glob("*.c")}
    need(actual==expected, "C outputs")
    receipt={}
    for name in sorted(expected):
        f=output/name
        need(f.is_file() and not f.is_symlink() and f.stat().st_size>0, f)
        blob=f.read_bytes()
        need(blob.startswith(("// Lean compiler output\n// Module: "+name[:-2]+"\n").encode()), name)
        receipt[name]=sha256(blob).hexdigest()
    return receipt


def verify_build(report,output,parallel):
    modules={".".join(p.relative_to(output).with_suffix("").parts)
             for p in output.rglob("*.olean") if not p.is_symlink() and p.stat().st_size>0}
    need(modules==set(report["modules"]), "olean outputs")
    types=output/"Inspect.lean"
    need(not types.is_symlink() and types.read_text()==expected_types(), "native type tests")
    c=generated_c(output)
    if parallel:
        need(c==generated_c(parallel), "C programs differ across clean builds")
    return dict(oleans=len(modules),type_examples=len(finite.MODS),generated_c=c,
                compare_parallel=bool(parallel))


def verify(report,path):
    log=path.read_text()
    need(not re.search(r"(^|:\d+:\d+: )(error:|warning:|Traceback)",log,re.M),"bad diagnostics")
    need(re.findall(r"^Mode full source SHA-256 (\w+)$",log,re.M)==[report["fingerprint"]],"source digest")
    header=r"Lean \(version 4[.]36[.]0, [^\n]+, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release\)"
    need(re.fullmatch(header,log.splitlines()[0]), "toolchain header")
    expected=report["modules"]
    need(Counter(re.findall(r"^Checking (\S+)",log,re.M))==Counter(expected),"build set")
    need(Counter(re.findall(r"^replaying (\S+)",log,re.M))==Counter(set(expected)-UMBRELLAS),"replay set")
    need(Counter(re.findall(r"^Testing (\S+)",log,re.M))==Counter(report["tests"]),"regression set")
    audit = "Auditing types of 27 native declarations."
    need(log.splitlines().count(audit)==1,"missing declaration audit")
    before,after=log.split(audit)
    need("\nreplaying " not in before and "\nChecking " not in after,"audit order")
    check_types(after.split("\nreplaying ",1)[0])
    receipt = verify_deps(log,report["expected_reports"])
    finish=finite.one(r"PASS\. full rebuild of (\d+) modules\. Replayed (\d+) modules\. Native evaluations (\d+) elapsed ([0-9.]+) seconds\.",log)
    need(list(map(int,finish[:3]))==[len(expected),len(expected)-len(UMBRELLAS),len(ALL)],"completion counts")
    need(re.search(r"^PASS\. full rebuild of .+ elapsed [0-9.]+ seconds\.\Z",log.rstrip(),re.M),"unexpected trailer")
    need(0<float(finish[-1])<float("inf"),"time")
    return dict(seconds=float(finish[-1]),axioms=receipt[KEY],log_sha256=sha256(path.read_bytes()).hexdigest())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("tree",type=Path)
    p.add_argument("--log",type=Path)
    p.add_argument("--downstream",type=Path)
    p.add_argument("--build",type=Path)
    p.add_argument("--parallel",type=Path)
    a=p.parse_args()
    need(a.build or not a.parallel, "missing build")
    out=inspect(a.tree)
    need(out["fingerprint"]=="fa9969cb90ebc3084d0912e131b796ed1289e140d371b774652166261da4530f","expected packaged sources")
    if a.log:
        out["verified"]=verify(out,a.log)
    if a.build:
        out["artifacts"]=verify_build(out,a.build,a.parallel)
    if a.downstream:
        report=a.downstream.read_text()
        need(not re.search(r"(^|: )(error|warning)\b|Traceback",report,re.M),"downstream diagnostics")
        verify_deps(report,["Independent28.endpoint"])
        out["downstream_checked"]=True
    for k in ("modules","expected_reports"):
        out[k]=len(out[k])
    print(json.dumps(out,indent=2,sort_keys=True))
