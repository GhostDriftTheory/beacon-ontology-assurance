"""Research fixture: finite named-window class-membership semantics.
Not a general OWL parser, certificate authority, or production authorizer.
"""
from dataclasses import dataclass, asdict
from itertools import product, combinations
from pathlib import Path
import hashlib
import json
from owl_fragment import parse as parse_owl

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / 'data/ontologies.json').read_text())
# OWL 2 Functional Syntax documents are inputs. The expected AST in JSON is a checked
# transparent manifest; unsupported content or divergent semantics is rejected.
for _name, _spec in DATA['ontologies'].items():
    _parsed = parse_owl((ROOT / 'data' / (_name + '.ofn')).read_text())
    if any(_parsed[k] != _spec[k] for k in ('classes','axioms')):
        raise ValueError('OWL source and checked manifest disagree: '+_name)
    _spec.update(_parsed)

CATALOG = DATA['catalog']
IDS = tuple(e['id'] for e in CATALOG)
POLICIES = DATA['policy']
ROLES = {'left', 'right', 'joint', 'idle', 'tag'}


def evaluate(expr, env):
    if isinstance(expr, str):
        return env[expr]  # missing symbols are errors, never false by default
    if not isinstance(expr, list) or not expr:
        raise ValueError(f'invalid expression {expr!r}')
    op, *args = expr
    if op == 'not' and len(args) == 1:
        return not evaluate(args[0], env)
    if op in {'eq', 'implies'} and len(args) == 2:
        a, b = (evaluate(x, env) for x in args)
        return a == b if op == 'eq' else not a or b
    if op in {'and', 'or'} and len(args) >= 2:
        vals = [evaluate(x, env) for x in args]
        return all(vals) if op == 'and' else any(vals)
    raise ValueError(f'unsupported expression {expr!r}')


def worlds(name):
    spec = DATA['ontologies'][name]
    names = spec['classes']
    mapping = spec['mapping']
    if len(set(names)) != len(names) or set(mapping) != ROLES or not set(mapping.values()) <= set(names):
        raise ValueError('invalid classes or mapping')
    for bits in product((False, True), repeat=len(names)):
        raw = dict(zip(names, bits))
        if all(evaluate(a, raw) for a in spec['axioms']):
            yield raw


def semantic(name, world):
    return {k: world[v] for k, v in DATA['ontologies'][name]['mapping'].items()}


def count(sem):
    return int(sem['left']) + int(sem['right'])


def subsets(xs):
    xs = tuple(xs)
    for n in range(len(xs)+1):
        for sub in combinations(xs, n):
            yield frozenset(sub)


def verdict(values, threshold):
    possible = {v <= threshold for v in values}
    return {frozenset(): 'INCONSISTENT', frozenset({True}): 'PASS',
            frozenset({False}): 'FAIL', frozenset({False, True}): 'HOLD'}[frozenset(possible)]


def mask(live):
    live = tuple(live)
    if len(set(live)) != len(live) or not set(live) <= set(IDS):
        raise ValueError('unknown or duplicate evidence IDs')
    return sum(1 << IDS.index(e) for e in live)


def reference_values(name, live, raw_worlds=None):
    """Strong finite reference: interpret every relevant class expression on full models."""
    mask(live)
    raw_worlds = worlds(name) if raw_worlds is None else raw_worlds
    records = [e for e in CATALOG if e['id'] in live]
    return frozenset(count(s) for w in raw_worlds for s in [semantic(name, w)]
                     if all(evaluate(e['assertion'], s) for e in records))


def compile_profiles(name, raw_worlds=None):
    """Projection retains the joint c/acceptance truth signature, not separate marginals."""
    raw_worlds = worlds(name) if raw_worlds is None else raw_worlds
    profiles = set()
    for w in raw_worlds:
        s = semantic(name, w)
        bits = sum(1 << i for i, e in enumerate(CATALOG) if evaluate(e['assertion'], s))
        profiles.add((count(s), bits))
    return frozenset(profiles)


def projected_values(profiles, live):
    required = mask(live)
    return frozenset(c for c, accepted in profiles if accepted & required == required)


def maximal_profiles(profiles):
    """Canonical per-value maximal accepted-evidence masks for positive subset retention.
    This is not valid for arbitrary future new evidence or negative selection queries.
    """
    return frozenset((c,m) for c,m in profiles if not any(
        c == d and m != n and m & n == m for d,n in profiles))


def minimal_supports(profiles, live, rule):
    """Inclusion-minimal surviving subsets of actual evidence, not a sensor schedule."""
    if verdict(projected_values(profiles, live), POLICIES[rule]) != 'PASS':
        return []  # no positive support issued for non-pass full context
    supports = []
    for sub in subsets(sorted(live)):
        if not any(s <= sub for s in supports) and verdict(projected_values(profiles, sub), POLICIES[rule]) == 'PASS':
            supports.append(sub)
    return supports


def sensor_outcomes(left, right):
    return {'left': left, 'right': right, 'joint': left and right, 'idle': not(left or right)}


def separating_sensors(threshold, available=('left', 'right', 'joint', 'idle')):
    """Worst-case exact classification; sensors ideal, deterministic, same acquisition cost not assumed."""
    pairs = list(product((False, True), repeat=2))
    cross = [(a, b) for a in pairs for b in pairs if (sum(a) <= threshold) != (sum(b) <= threshold)]
    result = []
    for sub in subsets(available):
        if any(old <= sub for old in result):
            continue
        if all(any(sensor_outcomes(*a)[o] != sensor_outcomes(*b)[o] for o in sub) for a, b in cross):
            result.append(sub)
    return result


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


@dataclass(frozen=True)
class Context:
    ontology: str
    rule: str
    scope: str
    owner: str
    generation: int
    live: tuple

    def __post_init__(self):
        if self.ontology not in DATA['ontologies'] or self.rule not in POLICIES:
            raise ValueError('unsupported ontology or rule')
        if not self.scope or not self.owner or type(self.generation) is not int or self.generation < 0 or not isinstance(self.live, tuple):
            raise ValueError('invalid scope, owner, generation or live evidence')
        mask(self.live)
        if self.live != tuple(sorted(self.live)):
            raise ValueError('live evidence must be canonical')

    def binding(self):
        return digest({'context': asdict(self), 'ontology_body': DATA['ontologies'][self.ontology],
                       'catalog': CATALOG, 'policies': POLICIES, 'numerical_contract': DATA['numerical_contract'],
                       'format': 'finite-ground-class-ontology-v1', 'evaluator': 'projection-v1'})


def issue(ctx):
    profiles = compile_profiles(ctx.ontology)
    values = projected_values(profiles, ctx.live)
    return {'binding': ctx.binding(), 'values': sorted(values), 'verdict': verdict(values, POLICIES[ctx.rule])}


def receive(ctx, packet):
    """Compare current full binding and independently recomputed payload; not a signed attestation."""
    return issue(ctx) == packet


@dataclass(frozen=True)
class Duty:
    scope: str
    rule: str
    born_generation: int
    original_binding: str
    owner: str


class Ledger:
    """Small sequential fixture; full authorized lineage is an upstream dependency.
    Authorization here is an external Boolean premise, not a production control.
    """
    def __init__(self):
        self.open = set()
        self.closed = set()
        self.current = None

    def update(self, ctx, packet):
        if not receive(ctx, packet):
            raise ValueError('stale or tampered packet')
        if self.current and (ctx.scope != self.current.scope or ctx.generation <= self.current.generation
                             or ctx.owner != self.current.owner):
            raise ValueError('wrong scope, non-increasing generation, or unauthorized owner change')
        self.current = ctx
        if packet['verdict'] != 'PASS':
            self.open.add(Duty(ctx.scope, ctx.rule, ctx.generation, ctx.binding(), ctx.owner))

    def close(self, duty, actor, authorized, target_binding):
        ctx = self.current
        if (ctx is None or duty not in self.open or authorized is not True or actor != duty.owner
                or ctx.scope != duty.scope or ctx.rule != duty.rule or ctx.owner != actor
                or target_binding != ctx.binding() or issue(ctx)['verdict'] != 'PASS'):
            return False
        self.open.remove(duty)
        self.closed.add(duty)
        return True

    def finalizable(self, independent_gates):
        required = {'attribution', 'authority', 'approval', 'authenticity', 'execution', 'effect', 'resource'}
        return (self.current is not None and not self.open and issue(self.current)['verdict'] == 'PASS'
                and set(independent_gates) == required and all(v is True for v in independent_gates.values()))
