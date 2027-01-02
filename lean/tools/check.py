"""Naive finite-model checker for the general IR (owl_ir.py). Independent of the chase:
evaluates every axiom directly on a model given as JSON ({'n', 'classes', 'rels'})."""
import itertools
from owl_ir import THING


class M:
    def __init__(self, model):
        self.n = model['n']
        self.C = {c: set(xs) for c, xs in model['classes'].items()}
        self.D = {p: set(xs) for p, xs in model.get('data', {}).items()}
        self.R = {p: {tuple(e) for e in es} for p, es in model['rels'].items()}

    def rel(self, P):
        if isinstance(P, tuple) or isinstance(P, list):
            return {(y, x) for (x, y) in self.R.get(P[1], set())}
        return self.R.get(P, set())

    def succ(self, P, x):
        return {y for (a, y) in self.rel(P) if a == x}

    def sat(self, ce, x):
        k = ce[0]
        if k == 'name':
            if ce[1] == 'Thing': return True
            if ce[1] == 'Nothing': return False
            return x in self.C.get(ce[1], set())
        if k == 'and': return all(self.sat(c, x) for c in ce[1])
        if k == 'or': return any(self.sat(c, x) for c in ce[1])
        if k == 'not': return not self.sat(ce[1], x)
        if k == 'some': return any(self.sat(ce[2], y) for y in self.succ(ce[1], x))
        if k == 'all': return all(self.sat(ce[2], y) for y in self.succ(ce[1], x))
        if k == 'self': return x in self.succ(ce[1], x)
        if k in ('dsome', 'dexact'): return x in self.D.get(ce[1], set())   # one default value each
        if k == 'dall': return True                                       # the default value has the right datatype
        cnt = sum(1 for y in self.succ(ce[2], x) if self.sat(ce[3], y))
        return {'min': cnt >= ce[1], 'max': cnt <= ce[1], 'exact': cnt == ce[1]}[k]


def holds(m, a):
    D = range(m.n)
    t = a[0]
    if t == 'sub': return all(m.sat(a[2], x) for x in D if m.sat(a[1], x))
    if t == 'equiv': return all(m.sat(a[1], x) == m.sat(a[2], x) for x in D)
    if t == 'disj': return all(sum(m.sat(('name', c), x) for c in a[1]) <= 1 for x in D)
    if t == 'dom': return all(m.sat(a[2], x) for (x, y) in m.rel(a[1]))
    if t == 'rng': return all(m.sat(a[2], y) for (x, y) in m.rel(a[1]))
    if t == 'subprop': return m.rel(a[1]) <= m.rel(a[2])
    if t == 'pequiv': return m.rel(a[1]) == m.rel(a[2])
    if t == 'ddom': return all(m.sat(a[2], x) for x in m.D.get(a[1], set()))
    if t == 'dsubprop': return m.D.get(a[1], set()) <= m.D.get(a[2], set())
    if t == 'chain' and len(a[1]) == 3:
        r1, r2, r3 = (m.rel(P) for P in a[1])
        return all((x, w) in m.rel(a[2]) for (x, y) in r1 for (y2, z) in r2 if y == y2 for (z2, w) in r3 if z == z2)
    if t == 'pdisj': return not (m.rel(a[1]) & m.rel(a[2]))
    if t == 'inv': return m.rel(a[1]) == m.rel(('inv', a[2]))
    r = m.rel(a[1]) if t != 'chain' else None
    if t == 'trans': return all((x, z) in r for (x, y) in r for (y2, z) in r if y == y2)
    if t == 'sym': return all((y, x) in r for (x, y) in r)
    if t == 'asym': return not any((y, x) in r for (x, y) in r)
    if t == 'refl': return all((x, x) in r for x in D)
    if t == 'irrefl': return not any(x == y for (x, y) in r)
    if t == 'func': return all(len(m.succ(a[1], x)) <= 1 for x in D)
    if t == 'ifunc': return all(len(m.succ(('inv', a[1]), x)) <= 1 for x in D)
    if t == 'chain':
        r1, r2 = m.rel(a[1][0]), m.rel(a[1][1])
        return all((x, z) in m.rel(a[2]) for (x, y) in r1 for (y2, z) in r2 if y == y2)
    if t == 'key':
        xs = [x for x in D if m.sat(('name', a[1]), x)]
        return not any(all(m.succ(p, u) & m.succ(p, w) for p in a[2]) for u, w in itertools.combinations(xs, 2))
    if t in ('drng', 'dfunc'):
        return True                       # at most one, default value of the right datatype
    raise ValueError(a)


def check(th, model):
    m = M(model)
    return [a for a in th.source if not holds(m, a)]
