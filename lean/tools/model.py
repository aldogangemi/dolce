"""Build a finite model of DUL in which every class is inhabited (a chase with witness reuse),
and check it against every axiom with a direct finite-semantics evaluator."""
import sys, os, json, itertools, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ir import IR

ir = IR(sys.argv[1])
CLASSES = [c for c in ir.classes if c != 'Thing']
OP = ir.oprops
AX = ir.ax


class Clash(Exception):
    pass


class M:
    def __init__(self):
        self.n = 0
        self.lab = []                    # list of sets of class names
        self.R = {p: set() for p in OP}  # p -> set of (x,y)
        self.origin = []

    def new(self, classes, why):
        self.lab.append(set(classes) | {'Entity'})
        self.origin.append(why)
        self.n += 1
        return self.n - 1

    def succ(self, p, x):
        return [b for (a, b) in self.R[p] if a == x]


def sat(m, ce, x):
    k = ce[0]
    if k == 'name': return ce[1] == 'Thing' or ce[1] in m.lab[x]
    if k == 'and': return all(sat(m, c, x) for c in ce[1])
    if k == 'or': return any(sat(m, c, x) for c in ce[1])
    if k == 'some': return any(sat(m, ce[2], y) for y in m.succ(ce[1], x))
    if k == 'all': return all(sat(m, ce[2], y) for y in m.succ(ce[1], x))
    if k == 'self': return (x, x) in m.R[ce[1]]
    if k == 'card': return len(set(m.succ(ce[2], x))) == ce[1]
    if k == 'minq': return len({y for y in m.succ(ce[2], x) if sat(m, ce[3], y)}) >= ce[1]
    raise ValueError(ce)


def pe(m, p):
    if isinstance(p, tuple): return {(b, a) for (a, b) in m.R[p[1]]}
    return m.R[p]


def check(m, keys=True):
    """Return list of violated axioms (finite-model semantics)."""
    bad = []
    D = range(m.n)
    for a in AX:
        t = a[0]
        ok = True
        if t == 'sub': ok = all(sat(m, a[2], x) for x in D if sat(m, ('name', a[1]), x))
        elif t == 'equiv': ok = all(sat(m, ('name', a[1]), x) == sat(m, a[2], x) for x in D)
        elif t == 'disj': ok = not any(a[1] in m.lab[x] and a[2] in m.lab[x] for x in D)
        elif t == 'dom': ok = all(sat(m, a[2], x) for (x, y) in m.R[a[1]])
        elif t == 'rng': ok = all(sat(m, a[2], y) for (x, y) in m.R[a[1]])
        elif t == 'subprop': ok = m.R[a[1]] <= m.R[a[2]]
        elif t == 'inv': ok = m.R[a[1]] == {(y, x) for (x, y) in m.R[a[2]]}
        elif t == 'trans':
            r = m.R[a[1]]; ok = all((x, z) in r for (x, y) in r for (y2, z) in r if y == y2)
        elif t == 'sym': r = m.R[a[1]]; ok = all((y, x) in r for (x, y) in r)
        elif t == 'asym': r = m.R[a[1]]; ok = not any((y, x) in r for (x, y) in r)
        elif t == 'refl': ok = all((x, x) in m.R[a[1]] for x in D)
        elif t == 'chain':
            r1, r2 = pe(m, a[1][0]), pe(m, a[1][1])
            ok = all((x, z) in m.R[a[2]] for (x, y) in r1 for (y2, z) in r2 if y == y2)
        elif t == 'key':
            if keys:
                C, ps = a[1], a[2]
                xs = [x for x in D if C in m.lab[x]]
                for u, w in itertools.combinations(xs, 2):
                    if all(set(m.succ(p, u)) & set(m.succ(p, w)) for p in ps): ok = False
        elif t in ('ddom', 'drng', 'dsubprop'):
            ok = True   # data properties are empty in the model
        else:
            raise ValueError(a)
        if not ok: bad.append(a)
    return bad


# ---- saturation (deterministic consequences) ----
def add_ce(m, ce, x, agenda):
    """Make ce true at x where it is a 'positive' conjunctive requirement; record existentials."""
    k = ce[0]
    if k == 'name':
        if ce[1] != 'Thing' and ce[1] not in m.lab[x]:
            m.lab[x].add(ce[1]); return True
        return False
    if k == 'and':
        ch = False
        for c in ce[1]: ch |= add_ce(m, c, x, agenda)
        return ch
    if k == 'all':
        ch = False
        for y in m.succ(ce[1], x): ch |= add_ce(m, ce[2], y, agenda)
        return ch
    if k == 'self':
        if (x, x) not in m.R[ce[1]]: m.R[ce[1]].add((x, x)); return True
        return False
    if k in ('some', 'or', 'card', 'minq'):
        if not sat(m, ce, x): agenda.append((x, ce))
        return False
    raise ValueError(ce)


def saturate(m):
    """Apply all Horn-like rules to fixpoint; return pending existential/disjunctive needs."""
    while True:
        ch = False
        agenda = []
        for a in AX:
            t = a[0]
            if t == 'sub':
                for x in range(m.n):
                    if a[1] in m.lab[x]: ch |= add_ce(m, a[2], x, agenda)
            elif t == 'equiv':
                for x in range(m.n):
                    if a[1] in m.lab[x]: ch |= add_ce(m, a[2], x, agenda)
                    elif sat(m, a[2], x): m.lab[x].add(a[1]); ch = True
            elif t == 'dom':
                for (x, y) in list(m.R[a[1]]): ch |= add_ce(m, a[2], x, agenda)
            elif t == 'rng':
                for (x, y) in list(m.R[a[1]]): ch |= add_ce(m, a[2], y, agenda)
            elif t == 'subprop':
                new = m.R[a[1]] - m.R[a[2]]
                if new: m.R[a[2]] |= new; ch = True
            elif t == 'inv':
                p, q = a[1], a[2]
                for (x, y) in list(m.R[p]):
                    if (y, x) not in m.R[q]: m.R[q].add((y, x)); ch = True
                for (x, y) in list(m.R[q]):
                    if (y, x) not in m.R[p]: m.R[p].add((y, x)); ch = True
            elif t == 'trans':
                r = m.R[a[1]]
                new = {(x, z) for (x, y) in r for (y2, z) in r if y == y2} - r
                if new: r |= new; ch = True
            elif t == 'sym':
                r = m.R[a[1]]
                new = {(y, x) for (x, y) in r} - r
                if new: r |= new; ch = True
            elif t == 'refl':
                new = {(x, x) for x in range(m.n)} - m.R[a[1]]
                if new: m.R[a[1]] |= new; ch = True
            elif t == 'chain':
                r1, r2 = pe(m, a[1][0]), pe(m, a[1][1])
                new = {(x, z) for (x, y) in r1 for (y2, z) in r2 if y == y2} - m.R[a[2]]
                if new: m.R[a[2]] |= new; ch = True
        # clashes
        for a in AX:
            if a[0] == 'disj':
                for x in range(m.n):
                    if a[1] in m.lab[x] and a[2] in m.lab[x]: raise Clash(('disj', a, x))
            if a[0] == 'asym':
                r = m.R[a[1]]
                for (x, y) in r:
                    if (y, x) in r: raise Clash(('asym', a, x, y))
            if a[0] == 'sub' and a[2][0] == 'card':
                for x in range(m.n):
                    if a[1] in m.lab[x] and len(set(m.succ(a[2][2], x))) > a[2][1]: raise Clash(('card', a, x))
        if not ch:
            # recompute agenda freshly at fixpoint
            agenda = []
            for a in AX:
                if a[0] in ('sub', 'equiv'):
                    for x in range(m.n):
                        if a[1] in m.lab[x]: add_ce(m, a[2], x, agenda)
            return [(x, ce) for (x, ce) in agenda if not sat(m, ce, x)]


def named_of(ce):
    """Named classes a fresh witness for ce should get (conjunctive part)."""
    k = ce[0]
    if k == 'name': return [ce]
    if k == 'and': return [c for c in ce[1]]
    return [ce]


def try_apply(m, f):
    m2 = copy.deepcopy(m)
    try:
        f(m2)
        saturate(m2)
        return m2
    except Clash:
        return None


def fulfil(m, x, ce):
    k = ce[0]
    cands = []
    if k == 'or':
        for c in ce[1]:
            cands.append(lambda mm, c=c: add_ce_strict(mm, c, x))
    elif k in ('some', 'minq'):
        p, c, need = (ce[1], ce[2], 1) if k == 'some' else (ce[2], ce[3], ce[1])
        have = [y for y in m.succ(p, x) if sat(m, c, y)]
        def mk(mm, p=p, c=c, cnt=need - len(have)):
            for _ in range(cnt):
                y = mm.new([], f"witness {p} of {x}")
                mm.R[p].add((x, y))
                add_ce_strict(mm, c, y)
        # 1) reuse an existing element that already satisfies c (only for single witnesses)
        if need - len(have) == 1:
            exist = [y for y in range(m.n) if y != x and sat(m, c, y)]
            exist.sort(key=lambda y: len(m.lab[y]))
            for y in exist[:6]:
                cands.append(lambda mm, y=y, p=p: mm.R[p].add((x, y)))
        cands.append(mk)
    elif k == 'card':
        p = ce[2]
        exist = [y for y in range(m.n) if y != x]
        cands.append(lambda mm, p=p: mm.R[p].add((x, mm.new([], f"card witness {p} of {x}"))))
    else:
        raise ValueError(ce)
    for f in cands:
        m2 = try_apply(m, f)
        if m2 is not None:
            return m2
    raise Clash(('cannot fulfil', x, ce))


def add_ce_strict(m, ce, x):
    ag = []
    add_ce(m, ce, x, ag)
    # existentials inside a witness are handled by the main loop


def build():
    m = M()
    for c in CLASSES:
        m.new([c], f"seed {c}")
    pending = saturate(m)
    steps = 0
    while pending:
        steps += 1
        # prefer functional-ish (card) and specific needs first
        pending.sort(key=lambda t: (0 if t[1][0] == 'card' else 1, t[0]))
        x, ce = pending[0]
        m = fulfil(m, x, ce)
        pending = saturate(m)
        if steps > 5000: raise RuntimeError('no convergence')
    return m


def minimise(m):
    """Greedy: try merging pairs of elements with identical needs? (skipped) Return as is."""
    return m


if __name__ == '__main__':
    m = build()
    bad = check(m)
    print('elements', m.n, 'violations', len(bad))
    for b in bad[:20]: print('  ', b)
    inhabited = [c for c in CLASSES if any(c in l for l in m.lab)]
    print('inhabited classes', len(inhabited), '/', len(CLASSES))
    print('edges', sum(len(r) for r in m.R.values()))
    json.dump({'n': m.n, 'classes': {c: sorted(x for x in range(m.n) if c in m.lab[x]) for c in CLASSES},
               'rels': {p: sorted(map(list, m.R[p])) for p in OP}, 'origin': m.origin},
              open(sys.argv[2], 'w'))
