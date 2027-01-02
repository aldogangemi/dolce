"""A deterministic chase over the general IR of owl_ir.py: builds a finite model in which every
named class is inhabited. It only proposes a model; check.py re-checks it naively and the
Lean kernel checks it independently.

Supported: everything owl_ir.py produces (named-class left-hand sides only, which is all the
sources use). Usage:
  python3 tools/chase2.py SRC1.owl,SRC2.owl[,...] OUT.json [--universal C1,C2] [--bridge BRIDGE.py]
--universal: classes every element belongs to (DUL entails Entity ≡ Thing).
--bridge: a Python file defining AXIOMS, a list of extra IR axioms (the DUL <-> DOLCE bridge).
"""
import sys, os, json, argparse
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from owl_ir import OWLIR, THING, owl_axiom


SPREAD = False
DEEP = False        # look-ahead through superclasses when choosing a disjunct or a witness


class Clash(Exception):
    pass


def frz(ce):
    """Hashable form of a class expression."""
    if isinstance(ce, list):
        return tuple(frz(c) for c in ce)
    if isinstance(ce, tuple):
        return tuple(frz(c) for c in ce)
    return ce


def base(p):
    return p[1] if isinstance(p, tuple) else p


def flip(p):
    return p[1] if isinstance(p, tuple) else ('inv', p)


def dlabel(p):
    """Data properties are chased as unary labels: '§p' means "has a (default) value for p"."""
    return '§' + p


def lower(axioms):
    """Rewrite the constructs the chase does not handle natively: property equivalences, chains of
    three properties (via an auxiliary property), complex left-hand sides (via an auxiliary class)
    and data properties (via labels). Auxiliary names contain '§' or start with 'aux_'."""
    out, aux = [], {}

    def ce(c):
        if isinstance(c, (list, tuple)) and c:
            if c[0] in ('dsome', 'dexact'):
                return ('name', dlabel(c[1]))
            if c[0] == 'dall':
                return THING                     # the default value is in the range; checked by the Lean kernel
            if c[0] in ('and', 'or'):
                return (c[0], [ce(x) for x in c[1]])
            if c[0] == 'not':
                return ('not', ce(c[1]))
            if c[0] in ('some', 'all'):
                return (c[0], c[1], ce(c[2]))
        return c
    for i, a in enumerate(axioms):
        t = a[0]
        if t == 'pequiv':
            out += [('subprop', a[1], a[2]), ('subprop', a[2], a[1])]
        elif t == 'chain' and len(a[1]) == 3:
            x, k = f"aux_{a[2]}", 2
            while x in aux:                  # several chains of three into the same property
                x, k = f"aux_{a[2]}_{k}", k + 1
            aux[x] = [a[1][0], a[1][1]]
            out += [('chain', a[1][:2], x), ('chain', [x, a[1][2]], a[2])]
        elif t == 'sub' and a[1][0] != 'name':
            C = ('name', f"§lhs{i}")
            out += [('equiv', C, ce(a[1])), ('sub', C, ce(a[2]))]
        elif t in ('sub', 'equiv'):
            out.append((t, a[1], ce(a[2])))
        elif t == 'ddom':
            out.append(('sub', ('name', dlabel(a[1])), ce(a[2])))
        elif t == 'dsubprop':
            out.append(('sub', ('name', dlabel(a[1])), ('name', dlabel(a[2]))))
        else:
            out.append(a)
    return out, aux


def has_all(ce):
    return ce[0] == 'all' or (ce[0] in ('and', 'or') and any(has_all(c) for c in ce[1]))


class Theory:
    def __init__(self, classes, oprops, axioms, universal=()):
        self.source = axioms               # as written, for the independent re-check
        axioms, self.aux_props = lower(axioms)
        self.classes, self.oprops, self.ax = classes, oprops, axioms
        self.universal = list(universal)
        self.sup = defaultdict(list)       # C -> [ce]
        self.equivs = []                   # (C, ce): ce -> C
        self.lazy = []                     # the same, when ce has a ∀ (true of anything without successors): settled last
        self.disj = defaultdict(set)
        self.dom, self.rng = defaultdict(list), defaultdict(list)
        self.psup = defaultdict(list)      # p -> [P] (P may be inverse)
        self.sym, self.trans, self.refl, self.asym, self.irrefl = set(), set(), set(), set(), set()
        self.func, self.ifunc = set(), set()
        self.pdisj = defaultdict(set)      # p -> properties disjoint with p
        self.chains = []
        self.keys = []
        for a in axioms:
            t = a[0]
            if t in ('sub', 'equiv'):
                assert a[1][0] == 'name', a
                C = a[1][1]
                if a[2] != THING and C != 'Thing':
                    self.sup[C].append(frz(a[2]))
                if t == 'equiv':
                    if a[2][0] == 'name':
                        self.sup[a[2][1]].append(('name', C))
                    elif has_all(a[2]):
                        self.lazy.append((C, frz(a[2])))
                    else:
                        self.equivs.append((C, frz(a[2])))
            elif t == 'disj':
                for c in a[1]:
                    for d in a[1]:
                        if c != d: self.disj[c].add(d)
            elif t == 'dom': self.dom[a[1]].append(frz(a[2]))
            elif t == 'rng': self.rng[a[1]].append(frz(a[2]))
            elif t == 'subprop':
                P, Q = a[1], a[2]
                if isinstance(P, tuple):    # P⁻ ⊑ Q  ==  p ⊑ Q⁻
                    P, Q = P[1], flip(Q)
                self.psup[P].append(Q)
            elif t == 'inv':
                self.psup[a[1]].append(('inv', a[2])); self.psup[a[2]].append(('inv', a[1]))
            elif t in ('sym', 'trans', 'refl', 'asym', 'irrefl', 'func', 'ifunc'):
                getattr(self, {'sym': 'sym', 'trans': 'trans', 'refl': 'refl', 'asym': 'asym',
                               'irrefl': 'irrefl', 'func': 'func', 'ifunc': 'ifunc'}[t]).add(a[1])
            elif t == 'chain':
                assert len(a[1]) == 2, a
                self.chains.append((tuple(frz(p) for p in a[1]), a[2]))
            elif t == 'pdisj':
                self.pdisj[a[1]].add(a[2]); self.pdisj[a[2]].add(a[1])
            elif t == 'key':
                self.keys.append((a[1], a[2]))
            elif t in ('ddom', 'drng', 'dsubprop', 'dfunc'):
                pass                         # data properties stay empty in the models
            else:
                raise ValueError(a)

    def supers(self, C):
        """C with its named superclasses."""
        if not hasattr(self, '_sup'): self._sup = {}
        if C not in self._sup:
            seen, todo = {C}, [C]
            while todo:
                for ce in self.sup[todo.pop()]:
                    for c in (ce[1] if ce[0] == 'and' else [ce]):
                        if c[0] == 'name' and c[1] not in seen: seen.add(c[1]); todo.append(c[1])
            self._sup[C] = seen
        return self._sup[C]


class Model:
    def __init__(self, th):
        self.th = th
        self.n = 0
        self.lab = []
        self.req = []                      # obligations (class expressions) per element
        self.out = defaultdict(lambda: defaultdict(set))
        self.inn = defaultdict(lambda: defaultdict(set))
        self.log, self.work, self.origin = [], [], []
        self.dirty = set()

    # ---- journaled mutations ----
    def new(self, why):
        x = self.n
        self.n += 1
        self.lab.append(set()); self.req.append(set()); self.origin.append(why)
        self.log.append(('new',))
        for C in self.th.universal: self.addlab(x, C)
        for p in self.th.refl: self.addedge(p, x, x)
        self.dirty.add(x)
        return x

    def addlab(self, x, C):
        if C == 'Thing' or C in self.lab[x]: return
        if C == 'Nothing': raise Clash(('nothing', x))
        for D in self.th.disj[C]:
            if D in self.lab[x]: raise Clash(('disj', x, C, D))
        self.lab[x].add(C)
        self.log.append(('lab', x, C)); self.work.append(('lab', x, C)); self.dirty.add(x)

    def addreq(self, x, ce):
        if ce in self.req[x]: return False
        self.req[x].add(ce)
        self.log.append(('req', x, ce)); self.dirty.add(x)
        return True

    def addedge(self, p, x, y):
        if isinstance(p, tuple):
            return self.addedge(p[1], y, x)
        if y in self.out[p][x]: return
        th = self.th
        if p in th.asym and (x in self.out[p][y] or x == y): raise Clash(('asym', p, x, y))
        if any(y in self.out[q][x] for q in th.pdisj.get(p, ())): raise Clash(('pdisj', p, x, y))
        if p in th.irrefl and x == y: raise Clash(('irrefl', p, x))
        if p in th.func and self.out[p][x]: raise Clash(('func', p, x, y))
        if p in th.ifunc and self.inn[p][y]: raise Clash(('ifunc', p, x, y))
        self.out[p][x].add(y); self.inn[p][y].add(x)
        self.log.append(('edge', p, x, y)); self.work.append(('edge', p, x, y))
        self.dirty.add(x); self.dirty.add(y)

    def mark(self): return len(self.log)

    def rollback(self, mk):
        while len(self.log) > mk:
            e = self.log.pop()
            if e[0] == 'new':
                self.n -= 1; self.lab.pop(); self.req.pop(); self.origin.pop()
            elif e[0] == 'lab': self.lab[e[1]].discard(e[2])
            elif e[0] == 'req': self.req[e[1]].discard(e[2])
            else:
                _, p, x, y = e
                self.out[p][x].discard(y); self.inn[p][y].discard(x)
        self.work = []
        self.dirty = {x for x in self.dirty if x < self.n}

    # ---- semantics ----
    def succ(self, P, x):
        return self.inn[P[1]][x] if isinstance(P, tuple) else self.out[P][x]

    def sat(self, ce, x):
        k = ce[0]
        if k == 'name': return ce[1] == 'Thing' or ce[1] in self.lab[x]
        if k == 'and': return all(self.sat(c, x) for c in ce[1])
        if k == 'or': return any(self.sat(c, x) for c in ce[1])
        if k == 'not': return not self.sat(ce[1], x)
        if k == 'some': return any(self.sat(ce[2], y) for y in self.succ(ce[1], x))
        if k == 'all': return all(self.sat(ce[2], y) for y in self.succ(ce[1], x))
        if k == 'self': return x in self.succ(ce[1], x)
        cnt = sum(1 for y in self.succ(ce[2], x) if self.sat(ce[3], y))
        return {'min': cnt >= ce[1], 'max': cnt <= ce[1], 'exact': cnt == ce[1]}[k]

    def impose(self, ce, x):
        k = ce[0]
        if k == 'name': self.addlab(x, ce[1])
        elif k == 'and':
            for c in ce[1]: self.impose(c, x)
        elif k == 'self': self.addedge(ce[1], x, x)
        elif k == 'all':
            if self.addreq(x, ce):
                for y in sorted(self.succ(ce[1], x)): self.impose(ce[2], y)
        elif k == 'exact':
            self.addreq(x, ('min',) + ce[1:]); self.addreq(x, ('max',) + ce[1:])
        else:
            self.addreq(x, ce)            # some, or, not, min, max: checked or fulfilled later

    def on_edge(self, p, x, y):
        """Propagate universal restrictions held at either end of a new p-edge x->y."""
        for ce in list(self.req[x]):
            if ce[0] == 'all' and ce[1] == p: self.impose(ce[2], y)
        for ce in list(self.req[y]):
            if ce[0] == 'all' and ce[1] == ('inv', p): self.impose(ce[2], x)

    def fix(self):
        th = self.th
        while True:
            while self.work:
                w = self.work.pop()
                if w[0] == 'lab':
                    _, x, C = w
                    for ce in th.sup[C]: self.impose(ce, x)
                else:
                    _, p, x, y = w
                    for ce in th.dom[p]: self.impose(ce, x)
                    for ce in th.rng[p]: self.impose(ce, y)
                    for Q in th.psup[p]: self.addedge(Q, x, y)
                    if p in th.sym: self.addedge(p, y, x)
                    if p in th.trans:
                        for z in sorted(self.out[p][y]): self.addedge(p, x, z)
                        for v in sorted(self.inn[p][x]): self.addedge(p, v, y)
                    for (P1, P2), q in th.chains:
                        # the new edge as a P1-step a->b: then b -P2-> c gives q(a, c)
                        if base(P1) == p:
                            a, b = (y, x) if isinstance(P1, tuple) else (x, y)
                            for c in sorted(self.succ(P2, b)): self.addedge(q, a, c)
                        if base(P2) == p:
                            b, c = (y, x) if isinstance(P2, tuple) else (x, y)
                            for a in sorted(self.succ(flip(P1), b)): self.addedge(q, a, c)
                    self.on_edge(p, x, y)
            # equivalences right-to-left, on elements touched since the last check
            near = self.near()
            for C, ce in th.equivs:
                for x in near:
                    if C not in self.lab[x] and self.sat(ce, x): self.addlab(x, C)
            if not self.work:
                self.check_negative(near)
                return

    def near(self):
        s = set(self.dirty)
        for x in list(self.dirty):
            for p in self.out:
                s |= self.out[p][x]; s |= self.inn[p][x]
        return sorted(s)

    def check_negative(self, near):
        for x in near:
            for ce in self.req[x]:
                if ce[0] in ('not', 'max') and not self.sat(ce, x): raise Clash(('neg', x, ce))
                if ce[0] == 'or' and not any(self.possible(c, x) for c in ce[1]): raise Clash(('or', x, ce))
        for C, ps in self.th.keys:
            xs = [x for x in range(self.n) if C in self.lab[x]]
            for i, u in enumerate(xs):
                for w in xs[i + 1:]:
                    if all(self.out[p][u] & self.out[p][w] for p in ps): raise Clash(('key', C, u, w))
        self.dirty = set()

    def possible(self, ce, x):
        """Cheap look-ahead: False only if ce can no longer hold at x (a disjoint label)."""
        if ce[0] == 'name' and DEEP:
            return not any(self.th.disj[D] & self.lab[x] for D in self.th.supers(ce[1]))
        if ce[0] == 'name':
            return ce[1] != 'Nothing' and not (self.th.disj[ce[1]] & self.lab[x])
        if ce[0] == 'and':
            return all(self.possible(c, x) for c in ce[1])
        if ce[0] == 'not' and ce[1][0] == 'name':
            return ce[1][1] not in self.lab[x]
        return True

    def ok(self, ce, x):
        """ce holds at x, or is already an obligation of x that the chase will fulfil."""
        if ce[0] == 'and':
            return all(self.ok(c, x) for c in ce[1])
        if ce[0] == 'exact':
            return self.ok(('min',) + ce[1:], x) and self.ok(('max',) + ce[1:], x)
        return ce in self.req[x] or self.sat(ce, x)

    def needs(self):
        res = []
        for x in range(self.n):
            for ce in sorted(self.req[x], key=repr):
                k = ce[0]
                if k == 'or' and not self.sat(ce, x): res.append((x, ce))
                elif k in ('some', 'min'):
                    P, c, need = (ce[1], ce[2], 1) if k == 'some' else (ce[2], ce[3], ce[1])
                    if sum(1 for y in self.succ(P, x) if self.ok(c, y)) < need: res.append((x, ce))
        return res


def attempt(m, f):
    mk = m.mark()
    try:
        f(); m.fix(); return True
    except Clash:
        m.rollback(mk); return False


def capped(m, P, x):
    """Does x already carry a max/func restriction on P or on a super-property of P?"""
    th = m.th
    ups, todo = set(), [P]
    while todo:
        Q = todo.pop()
        if Q in ups: continue
        ups.add(Q)
        b = base(Q)
        todo += [Q2 if not isinstance(Q, tuple) else flip(Q2) for Q2 in th.psup[b]]
    for Q in ups:
        if (not isinstance(Q, tuple) and Q in th.func) or (isinstance(Q, tuple) and Q[1] in th.ifunc):
            return True
        if any(ce[0] == 'max' and ce[2] == Q for ce in m.req[x]):
            return True
    return False


def fulfil(m, x, ce):
    k = ce[0]
    if k == 'or':
        for c in ce[1]:
            if attempt(m, lambda c=c: m.impose(c, x)): return
        raise Clash(('or', x, ce))
    P, c, need = (ce[1], ce[2], 1) if k == 'some' else (ce[2], ce[3], ce[1])
    have = sum(1 for y in m.succ(P, x) if m.ok(c, y))
    missing = need - have
    if capped(m, P, x):
        # prefer giving an existing P-successor the filler
        for y in sorted(m.succ(P, x)):
            if not m.ok(c, y) and attempt(m, lambda y=y: m.impose(c, y)): return
    if missing == 1:
        cands = [y for y in range(m.n) if m.ok(c, y) and y not in m.succ(P, x) and y not in m.reserved]
        if k == 'some' and c == THING and not isinstance(P, tuple):
            # any successor will do, so take one that is already in the range: others would be relabelled
            cands = [y for y in cands if all(m.sat(r, y) for r in m.th.rng[P])]
        if SPREAD:      # share witnesses evenly, which keeps cliques (e.g. co-participation) small
            cands.sort(key=lambda y: (len(m.succ(flip(P), y)), len(m.lab[y]), y))
        else:
            cands.sort(key=lambda y: (len(m.lab[y]), y))
        if DEEP and not isinstance(P, tuple):      # candidates already in the range of P first
            cands.sort(key=lambda y: not all(m.sat(r, y) for r in m.th.rng[P]))
        for y in cands[:10]:
            if attempt(m, lambda y=y: m.addedge(P, x, y)): return
    def fresh():
        for _ in range(missing):
            y = m.new(f"witness of {k} {P} for element {x}")
            m.addedge(P, x, y); m.impose(c, y)
    if attempt(m, fresh): return
    raise Clash(('cannot fulfil', x, ce))


def seed_scenario(m, sc):
    """Add a named scenario first: {"elements": {name: [classes]}, "edges": [[prop, a, b]]}.
    Names listed under "reserved" are never reused as witnesses for other elements.
    Distinct names become distinct elements, so the model witnesses that the pattern is consistent."""
    ids = {}
    def f():
        for name, cs in sc['elements'].items():
            ids[name] = m.new(f"scenario {name}")
            for C in cs: m.addlab(ids[name], C)
        for P, a, b in sc['edges']: m.addedge(P, ids[a], ids[b])
    if not attempt(m, f): raise RuntimeError('scenario clashes')
    return ids


def settle_lazy(m):
    """Definitions C ≡ A ⊓ ∀P.D: an element that satisfies the right-hand side joins C or, if C clashes,
    gets a P-successor outside D. Returns True if the model changed."""
    for C, ce in m.th.lazy:
        for x in range(m.n):
            if C in m.lab[x] or not m.sat(ce, x): continue
            if attempt(m, lambda: m.addlab(x, C)): return True
            al = ce if ce[0] == 'all' else next(c for c in ce[1] if c[0] == 'all')
            def escape():
                y = m.new(f"outside {al[2]} for element {x}")
                m.addedge(al[1], x, y); m.impose(('not', al[2]), y)
            if not attempt(m, escape): raise Clash(('lazy', x, C))
            return True
    return False


def build(th, order, scenario=None):
    m = Model(th)
    m.reserved = set()
    failed = []
    for C in order:
        if not attempt(m, lambda C=C: m.addlab(m.new(f"seed {C}"), C)):
            failed.append(C)
    if scenario:
        m.scenario = seed_scenario(m, scenario)
        m.reserved = {m.scenario[x] for x in scenario.get('reserved', [])}
    steps = 0
    while True:
        nd = m.needs()
        if not nd:
            if settle_lazy(m): continue
            break
        nd.sort(key=lambda t: ({'some': 0, 'or': 1, 'min': 2}[t[1][0]], t[0], repr(t[1])))
        x, ce = nd[0]
        fulfil(m, x, ce)
        steps += 1
        if steps % 100 == 0:
            print('step', steps, 'n', m.n, 'needs', len(nd), flush=True)
        if steps > 50000: raise RuntimeError('no convergence')
    return m, failed


def load(srcs, bridge=None, universal=()):
    ir = OWLIR(srcs)
    ax = list(ir.ax)
    classes, oprops = list(ir.classes), list(ir.oprops)
    if bridge:
        ns = {}
        exec(open(bridge).read(), ns)
        ax += ns['AXIOMS']
        oprops += [p for p in ns.get('PROPERTIES', []) if p not in oprops]
    return ir, Theory(classes, oprops, ax, universal)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('srcs'); ap.add_argument('out')
    ap.add_argument('--universal', default='')
    ap.add_argument('--bridge', default=None)
    ap.add_argument('--scenario', default=None, help='JSON file of named elements and edges to seed first')
    ap.add_argument('--spread', action='store_true', help='prefer witnesses with few incoming edges')
    ap.add_argument('--deep', action='store_true', help='look through superclasses before choosing a disjunct or a witness')
    a = ap.parse_args()
    SPREAD, DEEP = a.spread, a.deep
    import time
    t0 = time.time()
    ir, th = load(a.srcs.split(','), a.bridge, [u for u in a.universal.split(',') if u])
    order = [c for c in th.classes if c != 'Thing']
    import json as _json
    sc = _json.load(open(a.scenario)) if a.scenario else None
    if sc: th.irrefl |= set(sc.get('irreflexive', []))   # Lean-only: properties to keep irreflexive in this model
    m, failed = build(th, order, sc)
    print('built in %.1fs' % (time.time() - t0), 'elements', m.n, 'seeds that clashed:', failed)
    rels = {p: sorted([x, y] for x in m.out[p] for y in m.out[p][x]) for p in th.oprops}
    data = {p: sorted(x for x in range(m.n) if dlabel(p) in m.lab[x]) for p in ir.dprops}
    aux = {p: dict(chain=c, edges=sorted([x, y] for x in m.out[p] for y in m.out[p][x])) for p, c in th.aux_props.items()}
    model = {'n': m.n, 'classes': {c: sorted(x for x in range(m.n) if c in m.lab[x]) for c in order},
             'rels': rels, 'origin': m.origin}
    if any(data.values()): model['data'] = data
    if aux: model['aux'] = aux
    if sc: model['scenario'] = m.scenario
    import check
    bad = check.check(th, model)
    print('violations', len(bad))
    for b in bad[:20]: print('  ', owl_axiom(b))
    print('uninhabited', [c for c in order if not model['classes'][c]])
    print('edges', sum(len(v) for v in rels.values()))
    json.dump(model, open(a.out, 'w'))
