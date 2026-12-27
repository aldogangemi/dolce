"""Check the readings intended for Framester against the schema, with HermiT 1.4.5. POSSIBLE facts must be
consistent with it, IMPOSSIBLE ones (negations of what it should entail) inconsistent. OPEN facts are intended
but inconsistent, because of one DUL axiom; they are checked with and without it.
The preposition, PropBank and MetaNet individuals are left out.
Usage: python3 tools/check_intended.py CLASSPATH   (the classpath holds the compiled Unsat.java and HermiT 1.4.5)"""
import concurrent.futures as cf
import os
import subprocess
import sys
import tempfile
import rdflib
from rdflib import OWL, RDF, RDFS

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
F = os.path.join(ROOT, 'framester')
SRC = [os.path.join(ROOT, 'DUL.owl'), os.path.join(ROOT, 'd0.owl')] + [os.path.join(F, x) for x in (
    'situation.ttl semiotics.ttl skos.rdf wn.ttl fn.ttl vn.ttl prep.ttl own2dul.ttl pb.ttl metanet.ttl framester.owl').split()]
D = rdflib.Namespace('http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#')
P = """@prefix : <urn:test:> . @prefix fs: <https://w3id.org/framester/schema/> . @prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix fn: <https://w3id.org/framester/framenet/tbox/> . @prefix po: <https://w3id.org/framester/prep/prepont/> .
@prefix o2d: <http://www.ontologydesignpatterns.org/ont/own3/own2dul.owl#> . @prefix dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
"""
NOT = lambda s, p, o: f'[] a owl:NegativePropertyAssertion ; owl:sourceIndividual {s} ; owl:assertionProperty {p} ; owl:targetIndividual {o} .\n'
NOTC = lambda s, c: f'{s} a [ a owl:Class ; owl:complementOf {c} ] .\n'
TYPE = '<https://w3id.org/framester/schema/rdf_type_proxy>'      # merge_framester.py's stand-in for rdf:type
POSSIBLE = {
    'a role is a DUL concept and a frame': ':buyer a fs:SemanticRole , dul:Concept , fs:Frame .',
    'an occurrence is an instance of a frame': f':purchase a fs:FrameOccurrence ; {TYPE} :Commerce_buy . :Commerce_buy a fs:Frame .',
    'a role has three distinct selections': ':buyer a fs:SemanticRole ; fs:unarySelection :s1 , :s2 , :s3 . [] a owl:AllDifferent ; owl:distinctMembers ( :s1 :s2 :s3 ) .',
    'a synset has distinct d0 and DUL classes': ':dog o2d:d0 :c1 ; o2d:dul :c2 . :c1 owl:differentFrom :c2 .',
    'excluding elements do not subsume': ':a fn:excludes :b . ' + NOT(':a', 'fs:subsumes', ':b') + NOT(':b', 'fs:subsumes', ':a'),
    'a frame with a semantic type is no binary projection': ':f a fn:Frame ; fn:hasSemType :t . ' + NOTC(':f', 'fs:BinaryProjection'),
    'one sense, two prepositions': ':s po:oprep :beneath , :underneath . :beneath owl:differentFrom :underneath .',
    'an event has one participant': ':walk a dul:Event ; dul:hasParticipant :john ; a [ a owl:Restriction ; owl:onProperty dul:hasParticipant ; owl:maxCardinality 1 ] .',
}
IMPOSSIBLE = {
    'a role is no concept': ':r a fs:SemanticRole . ' + NOTC(':r', 'dul:Concept'),
    'a frame used as a type is no concept': f':o {TYPE} :f . :f a fs:Frame . ' + NOTC(':f', 'dul:Concept'),
    'a sub-element is not subsumed': ':super fn:hasSubFE :sub . ' + NOT(':super', 'fs:subsumes', ':sub'),
    'a selection is no projection of its role': ':r fs:unarySelection :c . ' + NOT(':c', 'fs:projectionOf', ':r'),
    "a frame element's selectional semantic type is no selection": ':r fs:selectionalSemType :c . ' + NOT(':r', 'fs:unarySelection', ':c'),
    'the buyer plays no role in the frame': ':x dul:isClassifiedBy :r . :r fs:semanticRoleOf :f . ' + NOT(':x', 'fs:playsRoleIn', ':f'),
    'participants of one event are not in the same setting': ':e dul:hasParticipant :a , :b . ' + NOT(':a', 'dul:sameSettingAs', ':b'),
}
OPEN = {
    'one role classifies an object and an event': ':theme a fs:SemanticRole . :john a dul:Object ; dul:isClassifiedBy :theme . :walk a dul:Event ; dul:isClassifiedBy :theme .',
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
    q = os.path.join(d, 'merged.owl')
    subprocess.run([sys.executable, os.path.join(HERE, 'merge_framester.py'), q] + SRC, check=True, stdout=subprocess.DEVNULL)
    now = rdflib.Graph().parse(q, format='xml')
    # without DUL's Object SubClassOf (isClassifiedBy only Role)
    new = rdflib.Graph(); new += now
    r = [o for o in now.objects(D.Object, RDFS.subClassOf)
         if (o, OWL.onProperty, D.isClassifiedBy) in now and (o, OWL.allValuesFrom, D.Role) in now]
    assert len(r) == 1
    new.remove((D.Object, RDFS.subClassOf, r[0])); new.remove((r[0], None, None))
    tests = [('possible', n, f, now, True) for n, f in POSSIBLE.items()] \
        + [('possible', 'all of these together', ' '.join(POSSIBLE.values()), now, True)] \
        + [('impossible', n, f, now, False) for n, f in IMPOSSIBLE.items()] \
        + [('open', n, f, now, False) for n, f in OPEN.items()] \
        + [('without the DUL axiom', n, f, new, True) for n, f in OPEN.items()]
    bad = 0
    with cf.ThreadPoolExecutor(3) as ex:
        fs = [ex.submit(consistent, cp, d, f'{i}.owl', g, f) for i, (_, _, f, g, _) in enumerate(tests)]
        for (k, n, _, _, want), r in zip(tests, fs):
            bad += r.result() != want
            print('ok ' if r.result() == want else 'BAD', f'{k:22} {n}: consistent={r.result()}', flush=True)
    sys.exit(bool(bad))


main()
