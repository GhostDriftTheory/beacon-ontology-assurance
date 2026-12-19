"""Regression for the exact retrieved parser and independent Python mirror.
Not a substitute for Lean kernel checking of OntologyInputBridge.lean.
"""
from copy import deepcopy
from itertools import product
from pathlib import Path
import hashlib
import random
import sys
import unittest
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT.parent))
from ast_checker import check, Rejected, PREFIX, Certificate
from owl_fragment import parse

HASHES = {
    '../owl_fragment.py':'298926ba7761e9969a0894aba558422133ac8f88',
    '../data/A.ofn':'c4e944566b6ed8753ff75f6731fcb38d2e401508',
    '../data/B.ofn':'e20e583cb18456ce8b00700bc413facea3c30cae',
    '../data/B_drift.ofn':'083c20c631552b9f805ec4359e392cedbfd7fc95',
}

def blob_sha(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read_source(p): return p.read_bytes().decode('utf-8')
def doc(body): return PREFIX+'Ontology('+body+')'
WINDOW = 'Declaration(NamedIndividual(:window))'
def decl(s): return 'Declaration(Class(:'+s+'))'
BASE = doc(decl('A')+decl('B')+decl('C')+WINDOW+'EquivalentClasses(:C ObjectIntersectionOf(:A :B))')
NARY = doc(decl('A')+'SubClassOf(ObjectIntersectionOf(:A :B ObjectUnionOf(:A :C :B)) ObjectComplementOf(:C))'+WINDOW+decl('B')+decl('C')+'EquivalentClasses(:C ObjectUnionOf(:A :B :C :A))')

# Direct n-ary reference semantics; deliberately not derived from compile_expr.
def eval_ref(e, env):
    if type(e) is str: return env[e]
    op,*a=e
    if op=='not': return not eval_ref(a[0],env)
    if op=='and': return all(eval_ref(x,env) for x in a)
    if op=='or': return any(eval_ref(x,env) for x in a)
    if op=='eq': return eval_ref(a[0],env)==eval_ref(a[1],env)
    if op=='implies': return not eval_ref(a[0],env) or eval_ref(a[1],env)
    raise AssertionError(op)

def eval_typed(e, bits):
    op,*a=e
    if op=='atom': return bits[a[0]]
    if op=='neg': return not eval_typed(a[0],bits)
    x,y=(eval_typed(t,bits) for t in a)
    return {'inter':x and y, 'union':x or y, 'equiv':x==y, 'sub':not x or y}[op]

class Bridge(unittest.TestCase):
    def check_semantics(self, source):
        ast=parse(source); cert=check(source,ast); tbox=cert.compiled()
        self.assertEqual(cert.reconstructed(),source)
        self.assertEqual(tuple(ast['classes']),cert.names)
        count=0
        for bits in product((False,True),repeat=len(cert.names)):
            env=dict(zip(cert.names,bits))
            self.assertEqual(tuple(eval_ref(a,env) for a in ast['axioms']),tuple(eval_typed(a,bits) for a in tbox))
            count+=1
        return count

    def test_01_exact_source_hashes(self):
        for p,sha in HASHES.items(): self.assertEqual(blob_sha((ROOT/p).read_bytes()),sha,p)
        print('exact_git_blob_checks=4')

    def test_02_published_documents(self):
        cases=[read_source(p) for p in sorted((ROOT.parent/'data').glob('*.ofn'))]
        count=sum(self.check_semantics(s) for s in cases)
        self.assertEqual(count,2304)
        print('published_documents=3; published_assignment_checks=2304')

    def test_03_nary_order_and_whitespace(self):
        cases=[NARY,BASE,doc(WINDOW),doc(WINDOW+decl('A')),
               doc(decl('A')+'\t'+decl('B')+'\r\n'+WINDOW+'\v\fSubClassOf(:A:B)')+'\t ',
               doc(decl('A')+WINDOW+'EquivalentClasses(:A ObjectComplementOf(ObjectComplementOf(:A)))'),
               doc(decl('A')+WINDOW+'EquivalentClasses(:A :A)EquivalentClasses(:A :A)')]
        print(f'boundary_valid_documents={len(cases)}; boundary_assignment_checks={sum(self.check_semantics(s) for s in cases)}')

    def test_04_reject_invalid_source(self):
        ast=parse(BASE)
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
        for s in malformed:
            with self.subTest(s=s), self.assertRaises(Rejected): check(s,ast)
        print(f'source_vs_fixed_ast_rejections={len(malformed)}')

    def test_05_reject_ast_tampering(self):
        ast=parse(BASE)
        bad=[]
        def edit(f):
            a=deepcopy(ast); f(a); bad.append(a)
        edit(lambda a:a['classes'].reverse())
        edit(lambda a:a['classes'].append('D'))
        edit(lambda a:a['classes'].append('A'))
        edit(lambda a:a['classes'].append('window'))
        edit(lambda a:a['classes'].append('A-B'))
        edit(lambda a:a['classes'].append('Ａ'))
        edit(lambda a:a['classes'].append(1))
        edit(lambda a:a['classes'].pop())
        edit(lambda a:a['axioms'].clear())
        edit(lambda a:a['axioms'].append(a['axioms'][0]))
        edit(lambda a:a['axioms'][0].__setitem__(0,'implies'))
        edit(lambda a:a['axioms'][0].__setitem__(1,'B'))
        edit(lambda a:a['axioms'][0].__setitem__(2,['or','A','B']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['and','B','A']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['and','A']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['and','A','B','C']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['and','A','Z']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['not','A','B']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['unknown','A','B']))
        edit(lambda a:a['axioms'][0].__setitem__(2,['eq','A','B']))
        edit(lambda a:a['axioms'][0].__setitem__(2,False))
        edit(lambda a:a['axioms'][0].__setitem__(2,[]))
        edit(lambda a:a.__setitem__('extra',True))
        bad += [None,[],{'classes':[]}, {'classes':'A','axioms':[]}]
        for a in bad:
            with self.subTest(a=a), self.assertRaises(Rejected): check(BASE,a)
        print(f'ast_tamper_rejections={len(bad)}')

    def test_06_generated_valid_documents(self):
        rng=random.Random(20261219)
        names=['A','B','C']
        def gen(depth):
            if depth==0 or rng.randrange(4)==0: return ':'+rng.choice(names)
            op=rng.choice(['ObjectComplementOf','ObjectIntersectionOf','ObjectUnionOf'])
            n=1 if op=='ObjectComplementOf' else rng.randrange(2,5)
            return op+'('+rng.choice([' ','\n','\t']).join(gen(depth-1) for _ in range(n))+')'
        count=0
        for _ in range(250):
            stmts=[decl(n) for n in names]+[WINDOW]
            stmts += [rng.choice(['EquivalentClasses','SubClassOf'])+'('+gen(3)+' '+gen(3)+')' for _ in range(rng.randrange(1,5))]
            rng.shuffle(stmts)
            count+=self.check_semantics(doc('\n'.join(stmts)))
        self.assertEqual(count,2000)
        print('generated_valid_documents=250; generated_assignment_checks=2000')

    def test_07_accepted_original_but_intentionally_narrowed(self):
        for s in [BASE+'\u00a0', BASE+'\x1c', BASE.replace('Ontology(', 'Ontology\u2003(')]:
            ast=parse(s)  # original Python accepts Unicode whitespace
            with self.assertRaises(Rejected): check(s,ast)
        print('intentional_ascii_scope_rejections=3')

    def test_08_gap_witness_tamper(self):
        c=check(BASE,parse(BASE)); g=list(c.gaps); g[0]='hidden'
        for gaps in [tuple(g),c.gaps[:-1],c.gaps+('',)]:
            with self.assertRaises(Rejected): Certificate(c.names,c.statements,gaps).reconstructed()
        # legal whitespace modification still changes the exact original text
        g=list(c.gaps); g[0]=' '
        self.assertNotEqual(Certificate(c.names,c.statements,tuple(g)).reconstructed(),BASE)
        # A proposed AST must not reinterpret a merged identifier as two tokens.
        a=check(NARY,parse(NARY)); ts=a.tokens(); j=next(i for i in range(1,len(ts)) if ts[i-1]==':B' and ts[i]=='ObjectUnionOf')
        g=list(a.gaps); g[j]=''
        with self.assertRaises(Rejected): Certificate(a.names,a.statements,tuple(g)).reconstructed()
        merged=NARY.replace(':B ObjectUnionOf',':BObjectUnionOf')
        with self.assertRaises(Rejected): check(merged,parse(NARY))
        with self.assertRaises(ValueError): parse(merged)
        print('gap_tamper_checks=4; lexical_merge_rejections=3')

    def test_09_false_pass_counterexample(self):
        a=read_source(ROOT/'../data/A.ofn'); ast=parse(a); bad=deepcopy(ast)
        bad['axioms'][0][2][0]='or'
        def possible(spec):
            out=set()
            for bits in product((False,True),repeat=len(spec['classes'])):
                env=dict(zip(spec['classes'],bits))
                if not env['Concurrent'] and all(eval_ref(x,env) for x in spec['axioms']):
                    out.add(int(env['SourceA'])+int(env['SourceB']))
            return out
        self.assertEqual(possible(ast),{0,1}); self.assertEqual(possible(bad),{0})
        with self.assertRaises(Rejected): check(a,bad)
        # Actual source change is admissible, but must not reuse the old AST.
        drift=a.replace('ObjectIntersectionOf','ObjectUnionOf')
        self.assertEqual(check(drift,parse(drift)).reconstructed(),drift)
        with self.assertRaises(Rejected): check(drift,ast)
        print('strict_goal_counterexample=HOLD_to_false_PASS; rejected_mismatches=2')

    def test_10_resource_limits(self):
        with self.assertRaises(Rejected): check(BASE+' '*1000000,parse(BASE))
        ast=parse(BASE); expr='A'
        for _ in range(130): expr=['not',expr]
        ast['axioms'][0][2]=expr
        with self.assertRaises(Rejected): check(BASE,ast)
        print('resource_limit_rejections=2')

if __name__=='__main__': unittest.main(verbosity=2)
