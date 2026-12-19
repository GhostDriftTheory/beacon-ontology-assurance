"""Create separate OWL source files and certificate/expected-result manifest."""
from pathlib import Path
from copy import deepcopy
import json
import argparse
from ast_checker import check, PREFIX
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from owl_fragment import parse
from tests.test_bridge import BASE,WINDOW,decl,eval_ref
from fixture_documents import documents

ROOT=Path(__file__).resolve().parent
def witness(c):
    return json.loads(json.dumps({'names':c.names,'statements':c.statements,'gaps':c.gaps}))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    OUT = parser.parse_args().output.resolve()
    OUT.mkdir(parents=True, exist_ok=True)
    records=[]
    def add(source,cert,accept,truth=None):
        id=f'Doc{len(records):03d}'
        (OUT/(id+'.ofn')).write_bytes(source.encode('utf-8'))
        row={'id':id,'certificate':cert,'accept':accept}
        if truth is not None:row['truth']=truth
        records.append(row)
    for name,source in documents():
        ast=parse(source); c=check(source,ast); truth=[]
        for row in range(2**len(c.names)):
            env={s:bool((row>>i)&1) for i,s in enumerate(c.names)}
            truth.append(sum(int(eval_ref(ax,env))<<i for i,ax in enumerate(ast['axioms'])))
        add(source,witness(c),True,truth)
    good=witness(check(BASE,parse(BASE)))
    malformed=[
        BASE.replace('ObjectIntersectionOf','ObjectUnionOf'),
        BASE.replace(':A :B',':B :A'),
        BASE.replace('ObjectIntersectionOf','Object IntersectionOf'),
        BASE.replace(':A :B',': A :B'),
        BASE.replace(':A :B',':AB'),
        BASE.replace(':A :B',':A'),
        BASE.replace(':A :B',':A :B :C'),
        BASE.replace(':A :B',':A :Z'),
        BASE.replace('EquivalentClasses','SubClassOf'),
        BASE.replace('EquivalentClasses','DisjointClasses'),
        BASE.replace('ObjectIntersectionOf','ObjectSomeValuesFrom'),
        BASE.replace(WINDOW,''), BASE.replace(WINDOW,WINDOW+WINDOW),
        BASE.replace(WINDOW,'Declaration(NamedIndividual(:other))'),
        BASE.replace(decl('B'),decl('A')), BASE.replace(decl('B'),''),
        BASE.replace(decl('B'),decl('B')+decl('D')),
        BASE.replace(decl('B'),decl('window')), BASE.replace(decl('A'),decl('a-b')),
        BASE[:-1], BASE+')', BASE+'junk', BASE+'\x00', BASE+'\u00a0',
        BASE.replace('Ontology(', 'Ontology(Import(:External)'),
        BASE.replace('Ontology(', 'Ontology(ClassAssertion(:A :window)'),
        BASE.replace('Ontology(', 'Ontology(#comment\n'),
        BASE.replace(PREFIX,PREFIX.rstrip('\n')+'\r\n'),
        BASE.replace('urn:beacon-ontology-assurance#','urn:other#'),
        BASE.replace('Ontology','ontology'), BASE.replace('Ontology','OntologyX'),
        BASE.replace(WINDOW,'Declaration(ObjectProperty(:window))'),
        BASE.replace('ObjectIntersectionOf(:A :B)','ObjectComplementOf(:A :B)'),
    ]
    assert len(malformed)==33
    for s in malformed:add(s,good,False)
    def edit(f):
        c=deepcopy(good); f(c); add(BASE,c,False)
    edit(lambda c:c['names'].__setitem__(1,'A'))
    edit(lambda c:c['names'].reverse())
    edit(lambda c:c['names'].pop())
    edit(lambda c:c['statements'].insert(0,['windowDecl']))
    edit(lambda c:c['statements'].pop())
    edit(lambda c:c['statements'][-1][2].__setitem__(0,'or2'))
    edit(lambda c:c['statements'][-1][2].__setitem__(0,'andMore'))
    edit(lambda c:c['gaps'].pop())
    edit(lambda c:c['gaps'].__setitem__(0,'junk'))
    edit(lambda c:c['statements'][-1][1].__setitem__(1,5))
    edit(lambda c:c['statements'][0].__setitem__(1,3))
    assert len(records)==304
    (OUT/'cases.json').write_text(json.dumps(records,ensure_ascii=True,separators=(',',':'))+'\n')
    print('Generated 260 accepted / 44 rejected fixture pairs')
if __name__=='__main__':main()
