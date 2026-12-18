"""Parser for a deliberately closed OWL 2 Functional Syntax fragment.
No general OWL support. Reject every construct not in this grammar.
"""
import re

PREFIX = 'Prefix(:=<urn:beacon-ontology-assurance#>)'


def parse(text):
    if not text.startswith(PREFIX+'\n'):
        raise ValueError('only the declared prefix is supported')
    body = text[len(PREFIX):]
    pattern = re.compile(r'\s*([A-Za-z][A-Za-z0-9]*|:[A-Za-z][A-Za-z0-9]*|[()])')
    toks=[]; i=0
    while body[i:].strip():
        m=pattern.match(body,i)
        if not m: raise ValueError(f'unsupported syntax at {i}')
        toks.append(m.group(1)); i=m.end()
    pos=0
    def take(want=None):
        nonlocal pos
        if pos>=len(toks): raise ValueError('unexpected end')
        x=toks[pos]; pos+=1
        if want is not None and x!=want: raise ValueError(f'expected {want}, got {x}')
        return x
    def peek(): return toks[pos] if pos<len(toks) else None
    def name():
        x=take()
        if not x.startswith(':'): raise ValueError('expected declared local IRI')
        return x[1:]
    def expr():
        if peek() and peek().startswith(':'): return name()
        op=take(); take('(')
        if op=='ObjectComplementOf': args=[expr()]; kind='not'
        elif op in {'ObjectIntersectionOf','ObjectUnionOf'}:
            args=[]
            while peek()!=')': args.append(expr())
            if len(args)<2: raise ValueError('at least two operands required')
            kind='and' if op=='ObjectIntersectionOf' else 'or'
        else: raise ValueError(f'unsupported class expression {op}')
        take(')'); return [kind,*args]
    take('Ontology'); take('(')
    classes=[]; axioms=[]; individuals=[]
    while peek()!=')':
        op=take(); take('(')
        if op=='Declaration':
            kind=take(); take('('); x=name(); take(')')
            if kind=='Class': classes.append(x)
            elif kind=='NamedIndividual': individuals.append(x)
            else: raise ValueError('unsupported declaration')
        elif op in {'EquivalentClasses','SubClassOf'}:
            # Only binary axioms are admitted, by design.
            axioms.append(['eq' if op=='EquivalentClasses' else 'implies',expr(),expr()])
        else: raise ValueError(f'unsupported axiom {op}')
        take(')')
    take(')')
    if pos!=len(toks) or individuals!=['window'] or len(classes)!=len(set(classes)) or 'window' in classes:
        raise ValueError('expected exactly one declared window, unique classes and end of document')
    def names(x):
        if isinstance(x,str): yield x
        else:
            for a in x[1:]: yield from names(a)
    if not set(n for a in axioms for n in names(a))<=set(classes):
        raise ValueError('undeclared class')
    return {'classes':classes,'axioms':axioms}
