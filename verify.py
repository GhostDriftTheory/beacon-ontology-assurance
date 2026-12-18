"""Exhaustive finite diagnostic; no performance/real-world claim."""
from assurance import *
from dataclasses import replace
import unittest
from owl_fragment import parse, PREFIX


def run_diagnostics():
    all_live = list(subsets(IDS))
    results = {'all_evidence_subsets': len(all_live), 'thresholds': POLICIES, 'ontologies': {}, 'checks': {}}
    ref_checks = 0
    compiled_checks = 0
    numeric_checks = 0
    tables = {}
    for name in DATA['ontologies']:
        raw = list(worlds(name))
        profiles = compile_profiles(name, raw)
        assert profiles
        table = {}
        counts = {rule: dict.fromkeys(('PASS','FAIL','HOLD','INCONSISTENT'), 0) for rule in POLICIES}
        for live in all_live:
            actual = reference_values(name, live, raw)
            compressed = projected_values(profiles, live)
            assert actual == compressed, (name, live, actual, compressed)
            ref_checks += 1
            for rule, q in POLICIES.items():
                ref = verdict(actual, q)
                assert verdict(compressed, q) == ref
                counts[rule][ref] += 1
                table[(live, rule)] = ref
                compiled_checks += 1
                # Independent direct numerical one-step oracle: x1=(c*d,0), x0=0.
                # For any positive d, the first transition has no matrix term.
                for d in (1, 2, 7):
                    states = [(c*d, 0) for c in actual]
                    limit = (3 if rule == 'wide' else 1) * d
                    good = {all(2*abs(x) <= limit for x in state) for state in states}
                    assert ref == {frozenset(): 'INCONSISTENT', frozenset({True}): 'PASS',
                                   frozenset({False}): 'FAIL', frozenset({False,True}): 'HOLD'}[frozenset(good)]
                    numeric_checks += 1
        tables[name] = (profiles, table)
        results['ontologies'][name] = {'primitive_assignments': 2**len(DATA['ontologies'][name]['classes']),
                                     'satisfying_full_models': len(raw), 'joint_profiles': len(profiles), 'maximal_joint_profiles': len(maximal_profiles(profiles)), 'verdict_counts': counts}
    # Exhaustive theorem diagnostic on every relation over 2 values x 4 evidence masks.
    # Exact possible-value responses are identical iff canonical antichains agree.
    universe = list(product(range(2),range(4)))
    relations = list(subsets(universe))
    signatures = []
    for rel in relations:
        maximal = maximal_profiles(rel)
        response = tuple(frozenset(c for c,m in rel if m & k == k) for k in range(4))
        reduced = tuple(frozenset(c for c,m in maximal if m & k == k) for k in range(4))
        assert response == reduced
        signatures.append((maximal,response))
    for a,b in product(signatures,repeat=2):
        assert (a[0]==b[0]) == (a[1]==b[1])
    results['checks']['arbitrary_profile_relations'] = len(relations)
    results['checks']['antichain_context_checks'] = len(relations)*4
    results['checks']['antichain_equivalence_relation_pairs'] = len(relations)**2
    # Goal-relative canonical antichains: three candidate values and one evidence ID.
    # Includes examples where a middle candidate is invisible to BOTH threshold goals.
    def goal_signature(rel, threshold):
        return maximal_profiles(frozenset((int(c <= threshold),m) for c,m in rel))
    def goal_response(rel, threshold, k):
        return frozenset(c <= threshold for c,m in rel if m & k == k)
    goal_relations = list(subsets(list(product(range(3), range(2)))))
    goal_pairs = []
    removal_checks = 0
    for rel in goal_relations:
        summaries = tuple(goal_signature(rel,q) for q in POLICIES.values())
        responses = tuple(goal_response(rel,q,k) for q in POLICIES.values() for k in range(2))
        reduced = tuple(frozenset(bool(v) for v,m in summary if m & k == k)
                        for summary in summaries for k in range(2))
        assert responses == reduced
        for summary in summaries:
            for v,m in summary:
                assert not any(v==v2 and m & m2 == m for v2,m2 in summary-{(v,m)})
                removal_checks+=1
        goal_pairs.append((summaries,responses))
    for a,b in product(goal_pairs,repeat=2):
        assert (a[0]==b[0]) == (a[1]==b[1])
    results['checks']['goal_maximal_context_rule_checks'] = len(goal_relations)*len(POLICIES)*2
    results['checks']['goal_maximal_relation_pairs'] = len(goal_relations)**2
    results['checks']['goal_essential_maximal_masks'] = removal_checks
    a,b = {(0,0),(2,0)}, {(0,0),(1,0),(2,0)}
    assert a!=b and all(goal_signature(a,q)==goal_signature(b,q) for q in POLICIES.values())
    for name,(profiles,table) in tables.items():
        for rule,q in POLICIES.items():
            summary=goal_signature(profiles,q)
            for live in all_live:
                k=mask(live)
                assert frozenset(bool(v) for v,m in summary if m & k == k) == goal_response(profiles,q,k)
    results['checks']['goal_summary_ontology_context_rule_checks']=compiled_checks
    assert tables['A'][0] == tables['B'][0]
    assert tables['A'][1] == tables['B'][1]
    results['checks']['equivalent_schema_context_rule_checks'] = len(tables['A'][1])
    changes = [(k,v,tables['B_drift'][1][k]) for k,v in tables['A'][1].items() if v != tables['B_drift'][1][k]]
    assert changes
    results['checks']['semantic_drift_different_verdicts'] = len(changes)
    results['checks']['semantic_drift_total_context_rule_checks'] = len(tables['A'][1])
    results['checks']['full_vs_projected_candidate_set_checks'] = ref_checks
    results['checks']['full_vs_projected_verdict_checks'] = compiled_checks
    results['checks']['direct_one_step_numeric_verdict_checks'] = numeric_checks
    profiles = tables['A'][0]
    def v(name, live, rule): return verdict(projected_values(tables[name][0], live), POLICIES[rule])
    cases = {
        'unknown_not_false': [v('A', (), 'wide'), v('A', (), 'strict')],
        'joint_only_wide_strict': [v('A', ('joint_primary',), 'wide'), v('A', ('joint_primary',), 'strict')],
        'drift_joint_only_wide_strict': [v('B_drift', ('joint_primary',), 'wide'), v('B_drift', ('joint_primary',), 'strict')],
        'independent_supports': [v('A', ('joint_primary','joint_backup'), 'wide'), v('A', ('joint_backup',), 'wide'),v('A', (), 'wide')],
        'contradictory_irrelevant_tag': v('A', ('joint_primary','tag_true','tag_false'), 'wide'),
        'joint_violation': v('A', ('joint_violation',), 'wide'),
        'idle_proof': v('A', ('idle_certificate',), 'strict'),
    }
    assert cases == {'unknown_not_false':['HOLD','HOLD'], 'joint_only_wide_strict':['PASS','HOLD'],
                     'drift_joint_only_wide_strict':['PASS','PASS'], 'independent_supports':['PASS','PASS','HOLD'],
                     'contradictory_irrelevant_tag':'INCONSISTENT','joint_violation':'FAIL','idle_proof':'PASS'}
    ss = list(sorted(s) for s in minimal_supports(profiles, ('joint_primary','joint_backup','left_clear','right_clear','idle_certificate'), 'wide'))
    assert {frozenset(s) for s in ss} == {frozenset({x}) for x in ('joint_primary','joint_backup','left_clear','right_clear','idle_certificate')}
    strict_ss = list(sorted(s) for s in minimal_supports(profiles, ('joint_primary','joint_backup','left_clear','right_clear','idle_certificate'), 'strict'))
    assert {frozenset(s) for s in strict_ss} == {frozenset({'idle_certificate'}),frozenset({'left_clear','right_clear'})}
    # Exact classification *before* acquiring sensor values; check pair separator independently by partition.
    sensor_results = {}
    sensor_checks = 0
    for rule,q in POLICIES.items():
        avail = ('left','right','joint','idle')
        partitions = []
        for sub in subsets(avail):
            output = {}
            for l,r in product((False,True), repeat=2):
                obs = tuple(sensor_outcomes(l,r)[o] for o in sorted(sub))
                output.setdefault(obs,set()).add(l+r <= q)
            if all(len(values)==1 for values in output.values()): partitions.append(sub)
            sensor_checks+=1
        minimal = {s for s in partitions if not any(x < s for x in partitions)}
        assert set(separating_sensors(q)) == minimal
        sensor_results[rule] = sorted(sorted(s) for s in minimal)
    assert sensor_results == {'wide': [['joint'], ['left','right']], 'strict': [['idle'], ['left','right']]}
    # Marginal factorization is unsound for exactness: admits impossible simultaneous interventions.
    compatible = [semantic('A',w) for w in worlds('A') if not semantic('A',w)['joint']]
    marginal = {int(l)+int(r) for l in {s['left'] for s in compatible} for r in {s['right'] for s in compatible}}
    actual = reference_values('A', ('joint_primary',))
    assert actual == {0,1} and marginal == {0,1,2}
    results['counterexamples'] = cases | {'correlated_joint_actual_c':sorted(actual),'independent_marginals_c':sorted(marginal)}
    results['minimal_actual_supports'] = {'wide':sorted(ss),'strict':sorted(strict_ss)}
    results['minimal_worst_case_sensor_sets'] = sensor_results
    results['checks']['sensor_subset_partition_checks'] = sensor_checks
    # Upstream exact window constants, not an independent proof of upstream dynamics.
    C,D=6304775962688,38307648433896
    assert 6*C<D and 3*C+2*D<=3*D
    results['upstream_residual_arithmetic']={'C':C,'D':D,'six_C_less_than_D':True,'three_C_plus_two_D_le_three_D':True}
    # Context binding and responsibility continuity.
    x = Context('A','wide','window-1','operator-1',0,('joint_primary',))
    packet=issue(x); assert packet['verdict']=='PASS' and receive(x,packet)
    old = x
    ledger=Ledger(); ledger.update(x,packet)
    x=replace(x,generation=1,live=()); hold=issue(x); assert hold['verdict']=='HOLD'
    ledger.update(x, hold); duty=next(iter(ledger.open))
    assert not ledger.close(duty,'operator-1',True,x.binding())
    x=replace(x,generation=2,ontology='B',live=('joint_backup',)); good=issue(x)
    assert good['verdict']=='PASS'; ledger.update(x,good)
    assert duty in ledger.open and not receive(x,packet)
    gates=dict.fromkeys(('attribution','authority','approval','authenticity','execution','effect','resource'),True)
    assert not ledger.finalizable(gates)
    assert not ledger.close(duty,'operator-2',True,x.binding())
    assert not ledger.close(duty,'operator-1',False,x.binding())
    assert not ledger.close(duty,'operator-1',True,old.binding())
    assert ledger.close(duty,'operator-1',True,x.binding())
    assert ledger.finalizable(gates) and duty in ledger.closed
    assert not ledger.finalizable(gates | {'effect':False})
    assert not receive(x, good | {'verdict':'FAIL'})
    for change in ({'scope':'other'},{'owner':'other'},{'generation':3},{'ontology':'A'}, {'rule':'strict'},{'live':()}):
        assert not receive(replace(x,**change),good)
    results['lifecycle'] = {'sequence':['PASS','HOLD','PASS'], 'duty_survives_restoration_and_schema_change':True,
                            'authorized_explicit_closure_required':True,'independent_gates_required':True,
                            'stale_tampered_and_changed_scope_rejected':True}
    results['lean_verification'] = 'SEE_LEAN_VERIFICATION.json (separate Lean audit)'
    results['limitations'] = ['synthetic Boolean one-window ontology fragment','restricted OWL 2 class fragment only; no general OWL reasoner or sensor authenticity proof','no runtime or cost advantage measured']
    return results


class Diagnostics(unittest.TestCase):
    def test_owl_fragment(self):
        for name,spec in DATA['ontologies'].items():
            self.assertEqual(parse((ROOT/'data'/f'{name}.ofn').read_text()),{k:spec[k] for k in ('classes','axioms')})
        with self.assertRaises(ValueError): parse(PREFIX+'\nOntology(Declaration(NamedIndividual(:window)) Import(:external))')
        with self.assertRaises(ValueError): parse(PREFIX+'\nOntology(Declaration(NamedIndividual(:window)) EquivalentClasses(:X ObjectSomeValuesFrom(:p :X)))')
        with self.assertRaises(ValueError): parse(PREFIX+'\nOntology(Declaration(NamedIndividual(:window)) EquivalentClasses(:X :Y))')
    def test_invalid_input(self):
        with self.assertRaises(KeyError): evaluate('unknown', {})
        with self.assertRaises(ValueError): evaluate(['not','left','right'], {})
        with self.assertRaises(ValueError): mask(('missing',))
        with self.assertRaises(ValueError): mask(('joint_primary','joint_primary'))
        with self.assertRaises(ValueError): Context('missing','wide','scope','owner',0,())
    def test_lifecycle_rejects_owner_and_replay(self):
        x=Context('A','wide','scope','owner',1,('joint_primary',)); ledger=Ledger(); ledger.update(x,issue(x))
        with self.assertRaises(ValueError): ledger.update(x,issue(x))
        y=replace(x,generation=2,owner='stranger')
        with self.assertRaises(ValueError): ledger.update(y,issue(y))
        y=replace(x,generation=2)
        with self.assertRaises(ValueError): ledger.update(y,issue(x))

if __name__ == '__main__':
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(Diagnostics)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful(): raise SystemExit(1)
    print(json.dumps(run_diagnostics(),indent=2,sort_keys=True))
