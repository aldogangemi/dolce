"""Incremental chase with journaling: builds a finite model of DUL in which every class is
inhabited. Output: model.json. The model is re-checked by model.check() (naive evaluator) and,
independently, by the Lean kernel."""
import sys, os, json
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ir import IR
import model as naive   # reuse the naive checker (module parses argv[1] too)

ir = naive.ir
CLASSES, OP, AX = naive.CLASSES, naive.OP, naive.AX


class Clash(Exception):
    pass


subL = defaultdict(list)
equivs = []
disj = defaultdict(set)
dom, rng = defaultdict(list), defaultdict(list)
sup, invp = defaultdict(list), defaultdict(list)
sym, trans, refl, asym = set(), set(), set(), set()
chains = []
cardmax = defaultdict(list)   # C -> [(p, n)]
for a in AX:
    t = a[0]
    if t == 'sub' and a[1] != 'Thing':
        subL[a[1]].append(a[2])
        if a[2][0] == 'card': cardmax[a[1]].append((a[2][2], a[2][1]))
    elif t == 'equiv': subL[a[1]].append(a[2]); equivs.append((a[1], a[2]))
    elif t == 'disj': disj[a[1]].add(a[2]); disj[a[2]].add(a[1])
    elif t == 'dom': dom[a[1]].append(a[2])
    elif t == 'rng': rng[a[1]].append(a[2])
    elif t == 'subprop': sup[a[1]].append(a[2])
    elif t == 'inv': invp[a[1]].append(a[2]); invp[a[2]].append(a[1])
    elif t == 'sym': sym.add(a[1])
    elif t == 'trans': trans.add(a[1])
    elif t == 'refl': refl.add(a[1])
    elif t == 'asym': asym.add(a[1])
    elif t == 'chain': chains.append((a[1], a[2]))


class Model:
    def __init__(self):
        self.n = 0
        self.lab = []
        self.out = defaultdict(lambda: defaultdict(set))   # p -> x -> {y}
        self.inn = defaultdict(lambda: defaultdict(set))   # p -> y -> {x}
        self.log = []
        self.origin = []
        self.work = []
        self.extra = defaultdict(list)

    # -- primitive mutations (journaled) --
    def new(self, why):
        x = self.n
        self.n += 1
        self.lab.append(set())
        self.origin.append(why)
        self.log.append(('new',))
        self.addlab(x, 'Entity')
        for p in refl: self.addedge(p, x, x)
        return x

    def addlab(self, x, C):
        if C == 'Thing' or C in self.lab[x]: return
        for D in disj[C]:
            if D in self.lab[x]: raise Clash(('disj', x, C, D))
        self.lab[x].add(C)
        self.log.append(('lab', x, C))
        self.work.append(('lab', x, C))

    def addedge(self, p, x, y):
        if y in self.out[p][x]: return
        if p in asym and x in self.out[p][y] or (p in asym and x == y): raise Clash(('asym', p, x, y))
        self.out[p][x].add(y); self.inn[p][y].add(x)
        self.log.append(('edge', p, x, y))
        self.work.append(('edge', p, x, y))

    def mark(self): return len(self.log)

    def rollback(self, mk):
        while len(self.log) > mk:
            e = self.log.pop()
            if e[0] == 'extra':
                self.extra[e[1]].pop()
            elif e[0] == 'new':
                self.n -= 1; self.lab.pop(); self.origin.pop()
            elif e[0] == 'lab':
                self.lab[e[1]].discard(e[2])
            else:
                _, p, x, y = e
                self.out[p][x].discard(y); self.inn[p][y].discard(x)
        self.work = []

    def succ(self, p, x):
        if isinstance(p, tuple): return self.inn[p[1]][x]
        return self.out[p][x]

    def pred(self, p, y):
        if isinstance(p, tuple): return self.out[p[1]][y]
        return self.inn[p][y]

    # -- semantics --
    def sat(self, ce, x):
        k = ce[0]
        if k == 'name': return ce[1] == 'Thing' or ce[1] in self.lab[x]
        if k == 'and': return all(self.sat(c, x) for c in ce[1])
        if k == 'or': return any(self.sat(c, x) for c in ce[1])
        if k == 'some': return any(self.sat(ce[2], y) for y in self.out[ce[1]][x])
        if k == 'all': return all(self.sat(ce[2], y) for y in self.out[ce[1]][x])
        if k == 'self': return x in self.out[ce[1]][x]
        if k == 'card': return len(self.out[ce[2]][x]) == ce[1]
        if k == 'minq': return sum(1 for y in self.out[ce[2]][x] if self.sat(ce[3], y)) >= ce[1]

    def impose(self, ce, x):
        """Deterministic part of making ce true at x."""
        k = ce[0]
        if k == 'name': self.addlab(x, ce[1])
        elif k == 'and':
            for c in ce[1]: self.impose(c, x)
        elif k == 'all':
            for y in sorted(self.out[ce[1]][x]): self.impose(ce[2], y)
        elif k == 'self': self.addedge(ce[1], x, x)
        # some/or/card/minq: nondeterministic, handled by needs()

    def edge_all(self, ce, p, x, y):
        """A new p-edge x->y: propagate universal restrictions of ce (holding at x)."""
        if ce[0] == 'all' and ce[1] == p: self.impose(ce[2], y)
        elif ce[0] == 'and':
            for c in ce[1]: self.edge_all(c, p, x, y)

    def fix(self):
        while True:
            while self.work:
                w = self.work.pop()
                if w[0] == 'lab':
                    _, x, C = w
                    for ce in subL[C]: self.impose(ce, x)
                    for (p, n) in cardmax[C]:
                        if len(self.out[p][x]) > n: raise Clash(('card', x, p))
                else:
                    _, p, x, y = w
                    for ce in dom[p]: self.impose(ce, x)
                    for ce in rng[p]: self.impose(ce, y)
                    for q in sup[p]: self.addedge(q, x, y)
                    for q in invp[p]: self.addedge(q, y, x)
                    if p in sym: self.addedge(p, y, x)
                    if p in trans:
                        for z in sorted(self.out[p][y]): self.addedge(p, x, z)
                        for v in sorted(self.inn[p][x]): self.addedge(p, v, y)
                    for (ps, q) in chains:
                        p1, p2 = ps
                        b1 = p1[1] if isinstance(p1, tuple) else p1
                        b2 = p2[1] if isinstance(p2, tuple) else p2
                        # edge as p1-step (a,b): a=x,b=y if direct; a=y,b=x if inverse
                        if b1 == p:
                            a, b = ((y, x) if isinstance(p1, tuple) else (x, y))
                            for c in sorted(self.succ(p2, b)): self.addedge(q, a, c)
                        if b2 == p:
                            b, c = ((y, x) if isinstance(p2, tuple) else (x, y))
                            for a in sorted(self.pred(p1, b)): self.addedge(q, a, c)
                    for C in sorted(self.lab[x]):
                        for ce in subL[C]: self.edge_all(ce, p, x, y)
                    for C in sorted(self.lab[x]):
                        for (q, n) in cardmax[C]:
                            if len(self.out[q][x]) > n: raise Clash(('card', x, q))
            # equivalences right-to-left (global re-evaluation)
            for C, ce in equivs:
                for x in range(self.n):
                    if C not in self.lab[x] and self.sat(ce, x): self.addlab(x, C)
            if not self.work: return

    def needs(self):
        res = []
        def visit(ce, x):
            k = ce[0]
            if k == 'and':
                for c in ce[1]: visit(c, x)
            elif k == 'all':
                for y in sorted(self.out[ce[1]][x]): visit(ce[2], y)
            elif k in ('some', 'minq'):
                p, c, need = (ce[1], ce[2], 1) if k == 'some' else (ce[2], ce[3], ce[1])
                got = sum(1 for y in self.out[p][x] if self.sat(c, y) or c in self.extra[y])
                if got < need: res.append((x, ce))
            elif k in ('or', 'card'):
                if not self.sat(ce, x): res.append((x, ce))
        for x in range(self.n):
            for C in sorted(self.lab[x]):
                for ce in subL[C]: visit(ce, x)
            for ce in self.extra[x]: visit(ce, x)
        return res


def attempt(m, f):
    mk = m.mark()
    try:
        f(); m.fix(); return True
    except Clash:
        m.rollback(mk); return False


def fulfil(m, x, ce):
    k = ce[0]
    if k == 'or':
        for c in ce[1]:
            if attempt(m, lambda c=c: m.impose(c, x)): return
        raise Clash(('or', x, ce))
    if k in ('some', 'minq'):
        p, c, need = (ce[1], ce[2], 1) if k == 'some' else (ce[2], ce[3], ce[1])
        have = sum(1 for y in m.out[p][x] if m.sat(c, y) or c in m.extra[y])
        missing = need - have
        if any(q == p for C in m.lab[x] for (q, _) in cardmax[C]):
            for y in sorted(m.out[p][x]):
                if attempt(m, lambda y=y: m.impose(c, y)):
                    if c[0] != 'name': m.extra[y].append(c); m.log.append(('extra', y))
                    return
        if missing == 1:
            # reuse: elements already satisfying c, fewest labels first
            cands = [y for y in range(m.n) if m.sat(c, y) and y not in m.out[p][x]]
            cands.sort(key=lambda y: (len(m.lab[y]), y))
            for y in cands[:8]:
                if attempt(m, lambda y=y: m.addedge(p, x, y)): return
        def fresh():
            for _ in range(missing):
                y = m.new(f"witness of {k} {p} for element {x}")
                m.addedge(p, x, y); m.impose(c, y)
                if c[0] not in ('name',):
                    m.extra[y].append(c); m.log.append(('extra', y))
        if attempt(m, fresh): return
        raise Clash(('some', x, ce))
    if k == 'card':
        p = ce[2]
        cands = [y for y in range(m.n) if y != x]
        def fresh():
            y = m.new(f"witness of exactly-{ce[1]} {p} for element {x}")
            m.addedge(p, x, y)
        if attempt(m, fresh): return
        raise Clash(('card', x, ce))


def build(order, scenario=None):
    m = Model()
    for c in order:
        attempt(m, lambda c=c: m.addlab(m.new(f"seed {c}"), c))
    # optional named elements and edges ({"elements": {name: [classes]}, "edges": [[prop, a, b]]})
    m.scenario = {}
    for name, cs in (scenario or {}).get('elements', {}).items():
        m.scenario[name] = m.new(f"scenario {name}")
        for c in cs: m.addlab(m.scenario[name], c)
    for p, x, y in (scenario or {}).get('edges', []): m.addedge(p, m.scenario[x], m.scenario[y])
    m.fix()
    steps = 0
    while True:
        nd = m.needs()
        if not nd: break
        # card first, then minq, then the rest by element
        nd.sort(key=lambda t: ({'or': 0, 'minq': 1, 'some': 2, 'card': 3}[t[1][0]], t[0], repr(t[1])))
        x, ce = nd[0]
        fulfil(m, x, ce)
        steps += 1
        if steps % 50 == 0: print('step', steps, 'n', m.n, 'needs', len(nd), 'edges', sum(len(v) for p in m.out for v in m.out[p].values()), x, ce, flush=True)
        if steps > 20000: raise RuntimeError('no convergence')
    return m


def to_naive(m):
    nm = naive.M()
    nm.n = m.n
    nm.lab = [set(l) for l in m.lab]
    for p in OP:
        nm.R[p] = {(x, y) for x in m.out[p] for y in m.out[p][x]}
    nm.origin = m.origin
    return nm


if __name__ == '__main__':
    import time
    t0 = time.time()
    m = build(CLASSES, json.load(open(sys.argv[3])) if len(sys.argv) > 3 else None)
    print('built in %.1fs' % (time.time() - t0), 'elements', m.n)
    nm = to_naive(m)
    bad = naive.check(nm)
    print('violations', len(bad))
    for b in bad[:20]: print('  ', b)
    inh = [c for c in CLASSES if any(c in l for l in nm.lab)]
    print('inhabited', len(inh), '/', len(CLASSES), [c for c in CLASSES if c not in inh])
    print('edges', sum(len(r) for r in nm.R.values()))
    json.dump({'n': nm.n, 'classes': {c: sorted(x for x in range(nm.n) if c in nm.lab[x]) for c in CLASSES},
               'rels': {p: sorted(map(list, nm.R[p])) for p in OP}, 'origin': nm.origin,
               **({'scenario': m.scenario} if m.scenario else {})},
              open(sys.argv[2], 'w'))
