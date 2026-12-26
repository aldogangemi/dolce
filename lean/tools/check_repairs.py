"""Check ../framester/proposed-repairs.ru: for each finding, a small set of facts that should be possible.
HermiT must reject the facts with the current schema and accept them with the repaired one; facts that
should stay impossible (guards) must be rejected by both. The preposition and PropBank individuals are left out.
Usage: python3 tools/check_repairs.py CLASSPATH   (the classpath holds the compiled Unsat.java and HermiT 1.4.5)"""
import concurrent.futures as cf
import os
import subprocess
import sys
import tempfile
import rdflib
from rdflib import OWL, RDF, RDFS, URIRef

HERE = os.path.dirname(os.path.abspath(__file__))
F = os.path.join(HERE, '..', '..', 'framester')
ROOT = os.path.join(HERE, '..', '..')
SRC = [os.path.join(F, x) for x in (
    'situation.ttl classification.ttl description.ttl dns.ttl participation.ttl copart.ttl special.ttl semiotics.ttl '
    'skos.rdf wn.ttl fn.ttl vn.ttl prep.ttl own2dul.ttl pb.ttl metanet.ttl').split()]
DUL = [os.path.join(ROOT, 'DUL.owl'), os.path.join(ROOT, 'd0.owl'), os.path.join(F, 'framester-DUL-alignment.ttl')]
P = """@prefix : <urn:test:> . @prefix fs: <https://w3id.org/framester/schema/> . @prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix fn: <https://w3id.org/framester/framenet/tbox/> . @prefix po: <https://w3id.org/framester/prep/prepont/> .
@prefix o2d: <http://www.ontologydesignpatterns.org/ont/own3/own2dul.owl#> . @prefix dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#> .
@prefix cla: <http://www.ontologydesignpatterns.org/cp/owl/classification.owl#> . @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
"""
NOT = lambda s, p, o: f'[] a owl:NegativePropertyAssertion ; owl:sourceIndividual {s} ; owl:assertionProperty {p} ; owl:targetIndividual {o} .\n'
NOTC = lambda s, c: f'{s} a [ a owl:Class ; owl:complementOf {c} ] .\n'
TYPE = '<https://w3id.org/framester/schema/rdf_type_proxy>'      # merge_framester.py's stand-in for rdf:type
# name -> (needs the DUL alignment, facts)
POSSIBLE = {
    'F1 a semantic role is a concept': (0, ':buyer a fs:SemanticRole , cla:Concept .'),
    'F1 a semantic role is a DUL role': (1, ':buyer a fs:SemanticRole , dul:Role .'),
    'F2 an occurrence is an instance of a frame': (0, f':purchase a fs:FrameOccurrence ; {TYPE} :Commerce_buy . :Commerce_buy a fs:Frame .'),
    'F4 a synset has distinct d0 and DUL classes': (0, ':dog o2d:d0 :Organism_d0 ; o2d:dul :Organism_dul . :Organism_d0 owl:differentFrom :Organism_dul .'),
    'F5 excluding elements do not subsume': (0, ':a fn:excludes :b . ' + NOT(':a', 'fs:subsumes', ':b') + NOT(':b', 'fs:subsumes', ':a')),
    'F5 a sub-element does not subsume back': (0, ':super fn:hasSubFE :sub . ' + NOT(':sub', 'fs:subsumes', ':super')),
    'F6 a frame with a semantic type is no relation': (0, ':f a fn:Frame ; fn:hasSemType :t . ' + NOTC(':f', 'fs:BinaryProjection')),
    'F7 a selectional type classifies and the role is no frame': (0, ':buyer a fs:SemanticRole ; fs:unarySelection :sentient . :john cla:isClassifiedBy :sentient . ' + NOTC(':buyer', 'fs:Frame')),
    'F8 one sense, two prepositions': (0, ':s po:oprep :beneath , :underneath . :beneath owl:differentFrom :underneath .'),
}
GUARD = {
    'a sub-element is subsumed': (0, ':a fn:hasSubFE :b . ' + NOT(':a', 'fs:subsumes', ':b')),
    'a frame projection is still a used concept': (0, ':f a fs:Frame ; fs:unaryProjection :c . ' + NOT(':f', '<http://www.ontologydesignpatterns.org/cp/owl/description.owl#usesConcept>', ':c')),
    'an entity typed by a frame projection plays a role in the frame': (0, ':x cla:isClassifiedBy :c . :c fs:unaryProjectionOf :f . ' + NOT(':x', 'fs:playsRoleIn', ':f')),
    'a frame is no concept': (0, ':f a fs:Frame , cla:Concept .'),
}


def consistent(cp, d, name, base, facts):
    g = rdflib.Graph(); g += base
    t = rdflib.Graph().parse(data=P + facts, format='turtle')
    for x in {y for y in t.all_nodes() if str(y).startswith('urn:test:')}:
        t.add((x, RDF.type, OWL.NamedIndividual))
    g += t
    f = os.path.join(d, name); g.serialize(f, format='xml')
    out = subprocess.run(['java', '-cp', cp, 'Unsat', 'hermit', f, 'consistency'], capture_output=True, text=True, timeout=300)
    if 'consistent=true' in out.stdout: return True
    if 'consistent=false' in out.stdout or 'Inconsistent' in out.stdout + out.stderr: return False
    raise RuntimeError(name + out.stdout[-500:] + out.stderr[-1500:])


def main():
    cp = sys.argv[1]
    d = tempfile.mkdtemp()
    now = rdflib.Graph().parse(os.path.join(F, 'framester.owl'), format='xml')
    new = rdflib.Graph(); new += now
    new.update(open(os.path.join(F, 'proposed-repairs.ru')).read())
    print('triples removed', len(now - new), 'added', len(new - now))
    assert len(now - new) == 7 and len(new - now) == 1, 'an axiom to delete is not in the schema'
    base = {}
    for tag, g in (('now', now), ('new', new)):
        p = os.path.join(d, tag + '.owl'); g.serialize(p, format='xml')
        for al in (0, 1):
            q = os.path.join(d, f'{tag}{al}.owl')
            subprocess.run([sys.executable, os.path.join(HERE, 'merge_framester.py'), q] + SRC + (DUL if al else []) + [p], check=True, stdout=subprocess.DEVNULL)
            base[tag, al] = rdflib.Graph().parse(q, format='xml')
    jobs, bad = {}, 0
    everything = ' '.join(f for _, f in POSSIBLE.values())
    with cf.ThreadPoolExecutor(3) as ex:
        i = 0
        for kind, tests, want in (('possible', POSSIBLE, (False, True)), ('guard', GUARD, (False, False)),
                                  ('all together', {'every fact above, in one graph': (1, everything)}, (False, True))):
            for n, (al, facts) in tests.items():
                i += 1
                jobs[kind, n] = want, [ex.submit(consistent, cp, d, f'{i}{tag}.owl', base[tag, al], facts) for tag in ('now', 'new')]
        for (kind, n), (want, fs) in jobs.items():
            got = tuple(f.result() for f in fs)
            bad += got != want
            print('ok ' if got == want else 'BAD', f'{kind:12} {n}: consistent now={got[0]} repaired={got[1]}', flush=True)
    sys.exit(bool(bad))


main()
