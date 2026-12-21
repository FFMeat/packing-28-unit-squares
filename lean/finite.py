"""Build only Lean-generated C and audit the isolated evaluation declarations."""
import re
import sys
def targets():
    yield 'Bridge', 'bridgeTest'
    for i in range(21):
        yield f'Band{i:02d}', f'runRoute .coarse band{i:02d}.toArray.flatten'
    for route in ('focus', 'medium', 'fine', 'mixed', 'extra'):
        yield route.title(), f'runRoute .{route} canonicalMasks'

def statements():
    for name,goal in targets():
        yield 'Replay'+name, f"""import Sq28.Routes

namespace Sq28.Discrete

theorem passed{name} : {goal} = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passed{name}
"""

CORE = ['Sq28.'+s for s in ('Integer','Fixed','Clip','Cap','Propagate','Search')]
NATIVE = {'Sq28.'+m:text for m,text in statements()}
BASE = {'propext','Classical.choice','Quot.sound'}

def proof_name(module):
    return 'Sq28.Discrete.passed'+module.removeprefix('Sq28.Replay')

def extra(module):
    return proof_name(module)+'._native.decide.ax_1_1'

def deps(log):
    for name,values in re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]",log,re.S):
        yield name,set(re.split(r',\s*',values.strip()))
    for name in re.findall(r"'(\S+)' does not depend on any axioms",log):
        yield name,set()

def audit(module,log):
    rows=list(deps(log))
    actual=dict(rows)
    if len(rows)!=1 or set(actual)!={proof_name(module)}:
        raise ValueError(('missing report',module,actual))
    if actual[proof_name(module)]-BASE!={extra(module)}:
        raise ValueError(('unexpected additional trust',module,actual))

def final_reports():
    all_evals = {extra(m) for m in NATIVE}
    bridge = {extra('Sq28.ReplayBridge')}
    cases = all_evals - bridge
    reports = {
        'Sq28.Discrete.case_checks': cases,
        'Sq28.Discrete.all_results': cases,
        'Sq28.Discrete.bridge_result': bridge,
    }
    for name in ('Discrete.verified', 'global_reduction', 'least_side', 's28_eq',
                 's28_bounds', 'uniqueness', 'stability', 'Original.count_tilts', 'Original.optimal_tilts',
                 'Original.optimum', 'Original.criterion', 'Original.minimum',
                 'squares_in_squares_28'):
        reports['Sq28.'+name] = all_evals
    return reports

def audit_reports(module,content,log):
    names = re.findall(r'^#print axioms (\S+)',content,re.M)
    rows = list(deps(log))
    if len(names) != len(set(names)) or len(rows) != len(names) or set(dict(rows)) != set(names):
        raise ValueError(('incomplete reports',module,names,list(dict(rows))))
    if module == 'Sq28.Proofs':
        expected = dict.fromkeys(names,set())
        if not {'Sq28.upper_bound','Sq28.s28_of_checks',
                'Sq28.Original.admissible_iff','Sq28.Original.statement_of_least'} <= expected.keys():
            raise ValueError('missing core reports')
    else:
        expected = final_reports()
        if set(names) != expected.keys():
            raise ValueError(('missing final reports',expected.keys() ^ set(names)))
    for name,ds in rows:
        if ds-BASE != expected[name]:
            raise ValueError(('unexpected additional trust',name,(ds-BASE) ^ expected[name]))

def inspect_types(run,tool,out):
    """Inspect compiler declarations in isolation. The proof modules never import this file."""
    lines=['import '+module for module in NATIVE]
    lines.extend(['','open Sq28.Discrete'])
    for name,goal in targets():
        decl=extra('Sq28.Replay'+name)
        lines.extend(['#print '+decl,
                      f'example : decide ({goal} = true) = true := {decl}'])
    source=out/'Inspect.lean'
    with source.open('x') as f:
        f.write('\n'.join(lines)+'\n')
    run('lean','+'+tool,'-j1','-M2200','-DwarningAsError=true','-R',str(out),str(source),show=True)

def compile_shared(run,tool,out):
    """Use the regular Lean C backend, using only C just emitted in this build."""
    objects=[]
    for m in CORE:
        c=out/(m+'.c')
        obj=out/(m+'.o')
        run('leanc','+'+tool,'-O3','-DLEAN_EXPORTING','-fPIC','-c',str(c),'-o',str(obj))
        objects.append(str(obj))
    name='libSq28'+('.dylib' if sys.platform=='darwin' else '.so')
    path=out/name
    run('leanc','+'+tool,'-shared','-o',str(path),*objects)
    return path
