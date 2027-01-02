"""Check instance data against a set of ontologies with a rule closure (a subset of OWL 2 RL plus self restrictions).

Every clash it reports is a real inconsistency (each rule is sound); the absence of clashes does not prove consistency.
Rules: class and property hierarchies, domain, range, inverses, symmetry, transitivity, chains, intersections and universal
restrictions on the right, equivalent classes, self restrictions; clashes from DisjointClasses and AllDisjointClasses.

Usage: python3 -I check_data.py [--explain N] [--json OUT] -o NAME=onto1,onto2,... [-o NAME2=...] DATA...
Each data file is closed by itself (one catalogue record per file), so individuals shared between files are not joined."""
import argparse, collections, json, os, sys
import rdflib
from rdflib import BNode, Literal, OWL, RDF, RDFS, URIRef
from rdflib.collection import Collection

KIND = {OWL.NamedIndividual, OWL.Class, OWL.Ontology, OWL.ObjectProperty, OWL.DatatypeProperty, RDFS.Class}


def load(f):
    g = rdflib.Graph()
    g.parse(f, format='xml' if f.endswith(('.owl', '.rdf')) else 'nt' if f.endswith('.nt') else 'turtle')
    return g


class Rules:
    def __init__(self, files):
        g = rdflib.Graph()
        for f in files:
            for t in load(f):
                g.add(t)
        dd = lambda: collections.defaultdict(list)
        self.sub, self.sp, self.dom, self.rng, self.inv, self.ch1, self.ch2 = (dd() for _ in range(7))
        self.allv, self.allp, self.selfs, self.dis = dd(), dd(), dd(), collections.defaultdict(set)
        self.trans = set(g.subjects(RDF.type, OWL.TransitiveProperty))
        for p in g.subjects(RDF.type, OWL.SymmetricProperty):
            self.inv[p].append(p)
        for a, b in g.subject_objects(OWL.inverseOf):
            if isinstance(a, URIRef) and isinstance(b, URIRef):
                self.inv[a].append(b); self.inv[b].append(a)
        for a, b in g.subject_objects(RDFS.subPropertyOf):
            if isinstance(a, URIRef) and isinstance(b, URIRef): self.sp[a].append(b)
        for a, b in g.subject_objects(OWL.equivalentProperty):
            self.sp[a].append(b); self.sp[b].append(a)
        for p, c in g.subject_objects(OWL.propertyChainAxiom):
            l = list(Collection(g, c))
            if len(l) == 2 and all(isinstance(x, URIRef) for x in l):
                self.ch1[l[0]].append((l[1], p)); self.ch2[l[1]].append((l[0], p))
        for p, c in g.subject_objects(RDFS.domain): self.dom[p] += self.rhs(g, c)
        for p, c in g.subject_objects(RDFS.range): self.rng[p] += self.rhs(g, c)
        for a, b in g.subject_objects(RDFS.subClassOf):
            if isinstance(a, URIRef): self.sub[a] += self.rhs(g, b)
        for a, b in g.subject_objects(OWL.equivalentClass):
            if isinstance(a, URIRef): self.sub[a] += self.rhs(g, b)
            if isinstance(b, URIRef): self.sub[b] += self.rhs(g, a)
        for a, b in g.subject_objects(OWL.disjointWith):
            if isinstance(a, URIRef) and isinstance(b, URIRef):
                self.dis[a].add(b); self.dis[b].add(a)
        for x in g.subjects(RDF.type, OWL.AllDisjointClasses):
            l = [c for c in Collection(g, g.value(x, OWL.members)) if isinstance(c, URIRef)]
            for a in l: self.dis[a] |= set(l) - {a}
        self.obj = set(g.subjects(RDF.type, OWL.ObjectProperty))
        self.terms = {s for s in g.subjects(RDF.type, None) if isinstance(s, URIRef)}

    def rhs(self, g, c):
        """The named classes and the restrictions that membership in c entails."""
        if isinstance(c, URIRef): return [] if c == OWL.Thing else [c]
        i = g.value(c, OWL.intersectionOf)
        if i: return [y for x in Collection(g, i) for y in self.rhs(g, x)]
        p = g.value(c, OWL.onProperty)
        if isinstance(p, URIRef):
            v = g.value(c, OWL.allValuesFrom)
            if v is not None:
                r = [x for x in self.rhs(g, v) if isinstance(x, URIRef)]
                return [('all', p, x) for x in r]
            if g.value(c, OWL.hasSelf): return [('self', p)]
        return []

    def close(self, triples):
        why, types, out, into = {}, collections.defaultdict(set), collections.defaultdict(lambda: collections.defaultdict(set)), \
            collections.defaultdict(lambda: collections.defaultdict(set))
        univ = collections.defaultdict(lambda: collections.defaultdict(set))
        todo = []

        def add(t, r, *prem):
            if t not in why:
                why[t] = (r,) + prem; todo.append(t)

        for s, p, o in triples:
            if isinstance(o, Literal): continue
            if p == RDF.type and o in KIND: continue
            add((s, p, o), 'data')
        while todo:
            t = todo.pop(); s, p, o = t
            if p == RDF.type:
                types[s].add(o)
                for c in self.sub.get(o, ()):
                    if isinstance(c, URIRef): add((s, RDF.type, c), 'class', t)
                    elif c[0] == 'self': add((s, c[1], s), 'self', t)
                    else:
                        univ[s][c[1]].add((c[2], t))
                        for y in list(out[s][c[1]]): add((y, RDF.type, c[2]), 'only', t, (s, c[1], y))
                continue
            out[s][p].add(o); into[o][p].add(s)
            for q in self.sp.get(p, ()): add((s, q, o), 'subproperty', t)
            for q in self.inv.get(p, ()): add((o, q, s), 'inverse', t)
            for c in self.dom.get(p, ()):
                if isinstance(c, URIRef): add((s, RDF.type, c), 'domain', t)
            for c in self.rng.get(p, ()):
                if isinstance(c, URIRef): add((o, RDF.type, c), 'range', t)
            for c, r in list(univ[s][p]): add((o, RDF.type, c), 'only', r, t)
            for q, r in self.ch1.get(p, ()):
                for z in list(out[o][q]): add((s, r, z), 'chain', t, (o, q, z))
            for q, r in self.ch2.get(p, ()):
                for z in list(into[s][q]): add((z, r, o), 'chain', (z, q, s), t)
            if p in self.trans:
                for z in list(out[o][p]): add((s, p, z), 'transitive', t, (o, p, z))
                for z in list(into[s][p]): add((z, p, o), 'transitive', (z, p, s), t)
        clash = [(x, a, b) for x, cs in types.items() for a in cs for b in self.dis.get(a, ()) if b in cs and a < b]
        return why, types, clash


def short(u):
    for m in ('https://w3id.org/arco/ontology/', 'https://w3id.org/italia/onto/', 'http://www.ontologydesignpatterns.org/ont/dul/',
              'http://www.ontologydesignpatterns.org/ont/', 'https://w3id.org/arco/resource/', 'https://w3id.org/arco/', str(RDF)):
        if str(u).startswith(m): return str(u)[len(m):]
    return str(u)


def explain(why, t, ind=2, seen=None):
    seen = set() if seen is None else seen
    r = why[t]
    print(' ' * ind + ' '.join(map(short, t)), f'[{r[0]}]')
    if t in seen: return
    seen.add(t)
    for q in r[1:]: explain(why, q, ind + 2, seen)


def main():
    a = argparse.ArgumentParser()
    a.add_argument('-o', action='append', required=True); a.add_argument('--explain', type=int, default=0)
    a.add_argument('--json')
    a.add_argument('--count', default='', help='comma-separated class IRIs: count the individuals inferred to be in them'); a.add_argument('data', nargs='+')
    a = a.parse_args()
    res = {}
    D = {}
    for f in a.data:
        try: D[f] = list(load(f))
        except Exception as e: print('not parsed:', f, str(e).splitlines()[0][:100])
    print(len(D), 'files,', sum(map(len, D.values())), 'triples')
    for o in a.o:
        name, fs = o.split('=', 1)
        R = Rules(fs.split(','))
        bad, kinds, n, shown = {}, collections.Counter(), 0, 0
        cnt = {URIRef(c): [0, 0] for c in a.count.split(',') if c}
        for f, ts in D.items():
            why, types, clash = R.close(ts)
            n += len(why)
            for c in cnt:
                k = sum(1 for x, cs in types.items() if c in cs and why[(x, RDF.type, c)][0] != 'data')
                cnt[c][0] += k; cnt[c][1] += k > 0
            if clash:
                bad[os.path.basename(f)] = len({x for x, _, _ in clash})
                # the most general disjoint pairs only
                for p in {tuple(map(short, c[1:])) for c in clash}: kinds[p] += 1
                if shown < a.explain:
                    x, c, d = min(clash, key=lambda c: len(c[1]) + len(c[2])); shown += 1
                    print('  example', os.path.basename(f)); explain(why, (x, RDF.type, c)); explain(why, (x, RDF.type, d))
        res[name] = {'inferred': {short(c): v for c, v in cnt.items()}, 'closure': n, 'inconsistent': bad, 'pairs': {' / '.join(k): v for k, v in kinds.most_common()}}
        print(f'{name}: closure {n} facts; {len(bad)} of {len(D)} files inconsistent')
        for c, v in cnt.items(): print(f'    {v[0]} individuals in {v[1]} files are inferred {short(c)} and not typed so in the data')
        for k, v in kinds.most_common(12): print('   ', v, 'files:', ' / '.join(k))
    if a.json: json.dump(res, open(a.json, 'w'), indent=1)


if __name__ == '__main__':
    main()
