"""Generate closed Lean regression examples from exact source and proposed AST.
This generator is not a trusted production transport. The Lean source checker
must independently consume the original source and the exact checked TBox.
"""
from pathlib import Path
import json
from ast_checker import check
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from owl_fragment import parse
from tests.test_bridge import BASE, NARY, doc, WINDOW

ROOT=Path(__file__).resolve().parent

def slean(s):
    # ASCII fixtures only. Non-printable gaps are encoded by Char.ofNat,
    # not by JSON's \u escape (which is not a Lean string escape).
    if any(ord(c)<32 and c not in '\n\t' or ord(c)>126 for c in s):
        return '(String.mk ((['+', '.join(str(ord(c)) for c in s)+'] : List Nat).map Char.ofNat))'
    return json.dumps(s,ensure_ascii=True)

def ls(xs): return '['+', '.join(xs)+']'

def term(e):
    op,*a=e
    return '(.'+op+(' '+ ' '.join(str(x) if type(x) is int else term(x) for x in a) if a else '')+')'

def typed_term(e): return term(e)

def generate():
    out=['import OntologyInputBridge','','namespace OntologyAssurance.OWL.InputBridge.Regression',
         'open OntologyAssurance.OWL.InputBridge', 'set_option maxRecDepth 10000','set_option maxHeartbeats 5000000','']
    cases={p.stem:p.read_bytes().decode('utf-8') for p in sorted((ROOT.parent/'data').glob('*.ofn'))}
    cases.update({'Nary':NARY,'Base':BASE,'Empty':doc(WINDOW)})
    for name,source in cases.items():
        c=check(source,parse(source)); n=len(c.names)
        out += [f'def source{name} : String := {slean(source)}',
                f'def names{name} : List String := {ls(map(slean,c.names))}',
                f'def stmts{name} : List (Statement {n}) := {ls(map(term,c.statements))}',
                f'def gaps{name} : List String := {ls(map(slean,c.gaps))}',
                f'def expected{name} : List (Axiom {n}) := {ls(map(typed_term,c.compiled()))}',
                f'theorem accept{name} : check source{name} names{name} stmts{name} gaps{name} = true := by decide',
                f'theorem compile{name} : compileTBox stmts{name} = expected{name} := by decide',
                f'#print axioms accept{name}',f'#print axioms compile{name}','']
    c=check(NARY,parse(NARY)); ts=c.tokens(); j=next(i for i in range(1,len(ts)) if ts[i-1]==':B' and ts[i]=='ObjectUnionOf'); gaps=list(c.gaps); gaps[j]=''
    out += ['-- Exact-text and semantic drift; both are valid documents on their own.',
            'theorem rejectDrift : check sourceB_drift namesB stmtsB gapsB = false := by decide',
            'theorem rejectExtra : check (sourceBase ++ "junk") namesBase stmtsBase gapsBase = false := by decide',
            'theorem rejectMissingGap : check sourceBase namesBase stmtsBase (gapsBase.drop 1) = false := by decide',
            'theorem rejectDuplicateClass : check sourceBase ["A", "A", "C"] stmtsBase gapsBase = false := by decide',
            'theorem rejectWrongWindow : check sourceBase namesBase ((.windowDecl : Statement 3) :: stmtsBase) gapsBase = false := by decide',
            'theorem rejectInvalidGroup : SurfaceExpr.valid (.andMore (.atom 0) (.atom 1) : SurfaceExpr 3) = false := by decide',
            f'def mergedSource : String := {slean(NARY.replace(":B ObjectUnionOf",":BObjectUnionOf"))}',
            f'def mergedGaps : List String := {ls(map(slean,gaps))}',
            'theorem rejectMergedTokens : check mergedSource namesNary stmtsNary mergedGaps = false := by decide',
            '#print axioms rejectDrift', '#print axioms rejectExtra', '#print axioms rejectMissingGap', '#print axioms rejectDuplicateClass', '#print axioms rejectWrongWindow', '#print axioms rejectInvalidGroup','#print axioms rejectMergedTokens','',
            'end OntologyAssurance.OWL.InputBridge.Regression','']
    return '\n'.join(out)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args=p.parse_args()
    target=ROOT/'lean'/'OntologyInputBridgeRegression.lean'
    data=generate().encode('utf-8')
    if args.check:
        if target.read_bytes()!=data: raise SystemExit("Fixed Lean fixtures do not reproduce")
        print("Fixed Lean fixtures: exact byte match")
    else:
        target.write_bytes(data)
