"""Deterministic published, boundary and generated OWL document corpus."""
from pathlib import Path
from random import Random
from tests.test_bridge import BASE,NARY,WINDOW,decl,doc

ROOT=Path(__file__).resolve().parent

def documents():
    for p in sorted((ROOT.parent/'data').glob('*.ofn')):
        yield p.stem,p.read_bytes().decode('utf-8')
    boundary=[NARY,BASE,doc(WINDOW),doc(WINDOW+decl('A')),
              doc(decl('A')+'\t'+decl('B')+'\r\n'+WINDOW+'\v\fSubClassOf(:A:B)')+'\t ',
              doc(decl('A')+WINDOW+'EquivalentClasses(:A ObjectComplementOf(ObjectComplementOf(:A)))'),
              doc(decl('A')+WINDOW+'EquivalentClasses(:A :A)EquivalentClasses(:A :A)')]
    for i,s in enumerate(boundary):yield f'Boundary{i}',s
    rng=Random(20261219); names=['A','B','C']
    def gen(depth):
        if depth==0 or rng.randrange(4)==0:return ':'+rng.choice(names)
        op=rng.choice(['ObjectComplementOf','ObjectIntersectionOf','ObjectUnionOf'])
        n=1 if op=='ObjectComplementOf' else rng.randrange(2,5)
        return op+'('+rng.choice([' ','\n','\t']).join(gen(depth-1) for _ in range(n))+')'
    for i in range(250):
        stmts=[decl(n) for n in names]+[WINDOW]
        stmts += [rng.choice(['EquivalentClasses','SubClassOf'])+'('+gen(3)+' '+gen(3)+')' for _ in range(rng.randrange(1,5))]
        rng.shuffle(stmts)
        yield f'Generated{i:03d}',doc('\n'.join(stmts))
