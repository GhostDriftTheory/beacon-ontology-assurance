"""Independent reconstruction checker. No dependency on owl_fragment.parse.
Research prototype: ASCII whitespace only, exact fixed prefix + LF.
Never treat the Python result alone as a Lean-verified production guarantee.
"""
from dataclasses import dataclass
from string import ascii_letters, digits

PREFIX = 'Prefix(:=<urn:beacon-ontology-assurance#>)\n'
WHITE = ' \t\n\r\v\f'
MAX_CHARS = 1_000_000
MAX_DEPTH = 128

class Rejected(ValueError):
    pass

def need(cond, why):
    if not cond:
        raise Rejected(why)

def needs_separator(left, right):
    return (bool(left) and bool(right) and left[-1] in ascii_letters + digits
            and right[0] in ascii_letters + digits)

def valid_name(s):
    return (type(s) is str and bool(s) and s[0] in ascii_letters
            and all(c in ascii_letters + digits for c in s[1:]))

# Surface certificate retains grouping. andMore/orMore add an operand to a
# right-hand tail of the same operator, rather than adding nested parentheses.
def surface(expr, indices, depth=0):
    need(depth <= MAX_DEPTH, 'expression depth limit')
    if type(expr) is str:
        need(expr in indices, 'undeclared atom')
        return ('atom', indices[expr])
    need(type(expr) is list and len(expr) >= 2 and type(expr[0]) is str, 'invalid expression')
    op, *args = expr
    if op == 'not':
        need(len(args) == 1, 'not arity')
        return ('neg', surface(args[0], indices, depth+1))
    need(op in ('and', 'or') and len(args) >= 2, 'unsupported operator or arity')
    # Bound right-spine recursion as well as original nesting.
    need(depth + len(args) - 1 <= MAX_DEPTH, 'n-ary arity limit')
    es = [surface(a, indices, depth+j+1) for j,a in enumerate(args)]
    last = (op+'2', es[-2], es[-1])
    for a in reversed(es[:-2]):
        last = (op+'More', a, last)
    return last

def expr_tokens(e, names):
    op, *a = e
    if op == 'atom': return [':'+names[a[0]]]
    if op == 'neg': return ['ObjectComplementOf','('] + expr_tokens(a[0],names) + [')']
    keyword = 'ObjectIntersectionOf' if op.startswith('and') else 'ObjectUnionOf'
    if op.endswith('2'):
        return [keyword,'('] + expr_tokens(a[0],names) + expr_tokens(a[1],names) + [')']
    return [keyword,'('] + expr_tokens(a[0],names) + expr_tokens(a[1],names)[2:]

def stmt_tokens(s, names):
    op, *a = s
    if op == 'classDecl': return ['Declaration','(','Class','(',':'+names[a[0]],')',')']
    if op == 'windowDecl': return ['Declaration','(','NamedIndividual','(',':window',')',')']
    return ['SubClassOf' if op == 'sub' else 'EquivalentClasses','('] + expr_tokens(a[0],names) + expr_tokens(a[1],names) + [')']

def compile_expr(e):
    """Tuple mirror of Lean OWL.Expr; n-ary groups fold right."""
    op, *a = e
    if op == 'atom': return e
    if op == 'neg': return ('neg', compile_expr(a[0]))
    return ('inter' if op.startswith('and') else 'union', compile_expr(a[0]), compile_expr(a[1]))

def compile_tbox(ss):
    return tuple((s[0], compile_expr(s[1]), compile_expr(s[2])) for s in ss if s[0] in ('sub','equiv'))

@dataclass(frozen=True)
class Certificate:
    names: tuple
    statements: tuple
    gaps: tuple

    def tokens(self):
        return ['Ontology','('] + [t for s in self.statements for t in stmt_tokens(s,self.names)] + [')']

    def compiled(self):
        return compile_tbox(self.statements)

    def reconstructed(self):
        ts = self.tokens()
        need(len(self.gaps)==len(ts)+1, 'gap count')
        need(all(type(g) is str and all(c in WHITE for c in g) for g in self.gaps),'non-whitespace gap')
        need(all(g or not needs_separator(a,b) for a,b,g in zip(ts,ts[1:],self.gaps[1:])),
             'merged lexical tokens')
        return PREFIX + ''.join(g+t for g,t in zip(self.gaps,ts)) + self.gaps[-1]

class Cursor:
    def __init__(self, source):
        need(type(source) is str and len(source) <= MAX_CHARS, 'source type or size limit')
        need(source.startswith(PREFIX), 'fixed prefix + LF required')
        self.source, self.i, self.gaps, self.prev = source, len(PREFIX), [], ""

    def whitespace_end(self):
        j = self.i
        while j < len(self.source) and self.source[j] in WHITE:
            j += 1
        return j

    def peek(self, token):
        return self.source.startswith(token, self.whitespace_end())

    def take(self, token):
        j = self.whitespace_end()
        need(self.source.startswith(token,j), f'expected {token!r} at character {j}')
        need(j > self.i or not needs_separator(self.prev,token), 'merged lexical tokens')
        self.gaps.append(self.source[self.i:j])
        self.i = j+len(token)
        self.prev = token

    def finish(self):
        j = self.whitespace_end()
        need(j == len(self.source), 'trailing or unsupported text')
        self.gaps.append(self.source[self.i:j])

def check(source, ast):
    """Reconstruct full original source from proposed AST; return witness or reject.
    Source order of declarations vs axioms is retained in the witness. Within
    each AST list the order must agree exactly. No expression parsing occurs.
    """
    need(type(ast) is dict and ast.keys() == {'classes','axioms'}, 'invalid AST keys')
    names, axioms = ast['classes'], ast['axioms']
    need(type(names) is list and type(axioms) is list, 'invalid AST containers')
    need(all(valid_name(n) and n != 'window' for n in names), 'invalid class name')
    need(len(set(names)) == len(names), 'duplicate class')
    indices = {n:i for i,n in enumerate(names)}
    tbox = []
    for a in axioms:
        need(type(a) is list and len(a)==3 and type(a[0]) is str and a[0] in ('eq','implies'), 'invalid axiom')
        tbox.append(('equiv' if a[0]=='eq' else 'sub',surface(a[1],indices),surface(a[2],indices)))
    cur = Cursor(source)
    cur.take('Ontology'); cur.take('(')
    ss = []; i = j = windows = 0
    # Every iteration consumes one complete expected statement. The only
    # lookahead is the declaration type; expressions are never parsed here.
    while not cur.peek(')'):
        if cur.peek('Declaration'):
            cur.take('Declaration'); cur.take('(')
            if cur.peek('Class'):
                need(i < len(names), 'unexpected class declaration')
                s = ('classDecl',i); i += 1
            else:
                need(windows == 0, 'duplicate window declaration')
                s = ('windowDecl',); windows += 1
            for t in stmt_tokens(s,names)[2:]: cur.take(t)
        else:
            need(j < len(tbox), 'unexpected axiom or unsupported construct')
            s = tbox[j]; j += 1
            for t in stmt_tokens(s,names): cur.take(t)
        ss.append(s)
    cur.take(')'); cur.finish()
    need(i == len(names) and j == len(tbox) and windows == 1, 'missing declaration or axiom')
    cert = Certificate(tuple(names),tuple(ss),tuple(cur.gaps))
    need(cert.reconstructed() == source, 'source reconstruction mismatch')
    return cert
