"""Check the readings intended for Framester against the schema, with HermiT 1.4.5. POSSIBLE facts must be
consistent with it, IMPOSSIBLE ones (negations of what it should entail) inconsistent.
The preposition, PropBank and MetaNet individuals are left out.
Usage: python3 tools/check_intended.py CLASSPATH   (the classpath holds the compiled Unsat.java and HermiT 1.4.5)"""
import concurrent.futures as cf
import os
import subprocess
import sys
import tempfile
import rdflib
from rdflib import OWL, RDF

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
F = os.path.join(ROOT, 'framester')
SRC = [os.path.join(ROOT, 'DUL.owl'), os.path.join(ROOT, 'd0.owl')] + [os.path.join(F, x) for x in (
    'situation.ttl semiotics.ttl skos.rdf wn.ttl fn.ttl vn.ttl prep.ttl own2dul.ttl pb.ttl metanet.ttl framester.owl').split()]
P = """@prefix : <urn:test:> . @prefix fs: <https://w3id.org/framester/schema/> . @prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix fn: <https://w3id.org/framester/framenet/tbox/> . @prefix po: <https://w3id.org/framester/prep/prepont/> .
@prefix o2d: <http://www.ontologydesignpatterns.org/ont/own3/own2dul.owl#> . @prefix dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#> .
@prefix sem: <http://www.ontologydesignpatterns.org/cp/owl/semiotics.owl#> . @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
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
    'one role classifies an object and an event': ':theme a fs:SemanticRole . :mary a dul:Object ; dul:isClassifiedBy :theme . :run a dul:Event ; dul:isClassifiedBy :theme .',
    'satisfying a selection is not playing the role': ':r2 a fs:SemanticRole ; fs:unarySelection :sentient . :anna dul:isClassifiedBy :sentient . ' + NOT(':anna', 'fs:playsRoleIn', ':r2'),
    'being buyer at a time does not classify the time or the role': ':cl a dul:Classification ; dul:includesEntity :carl ; dul:includesConcept :r3 ; dul:includesTime :t3 . :r3 a fs:SemanticRole . '
        + NOT(':t3', 'dul:isClassifiedBy', ':r3') + NOT(':r3', 'dul:isClassifiedBy', ':r3'),
    'a classification is a setting for a concept it does not classify by': ':cl4 a dul:Classification ; dul:isSettingFor :c4 . :c4 a dul:Concept . ' + NOT(':cl4', 'dul:includesConcept', ':c4'),
    'a photocopy manifests a physical page and realizes the same text': ':copy sem:isManifestationOf :page ; dul:realizes :text . :page a dul:PhysicalObject ; dul:realizes :text .',
    'a manifestation does not realize what it manifests': ':copy2 sem:isManifestationOf :page2 . :page2 a dul:PhysicalObject . ' + NOT(':copy2', 'dul:realizes', ':page2'),
    'an expression has another expression as its meaning': ':gloss a sem:Expression . :term sem:expresses :gloss .',
    'an information object expresses in DUL something that is no meaning': ':io dul:expresses :so . ' + NOTC(':so', 'sem:Meaning'),
    'an object overlaps a region': ':o1 a dul:Object ; dul:overlaps :area . :area a dul:Region .',
}
IMPOSSIBLE = {
    'a DUL information object is no semiotic information entity': ':i a dul:InformationObject . ' + NOTC(':i', 'sem:InformationEntity'),
    'an expression is no DUL information entity': ':i a sem:Expression . ' + NOTC(':i', 'dul:InformationEntity'),
    'a DUL information object is no semiotic expression': ':i a dul:InformationObject . ' + NOTC(':i', 'sem:Expression'),
    'a semiotic expression is no DUL information object': ':i a sem:Expression . ' + NOTC(':i', 'dul:InformationObject'),
    'a semiotic manifestation is no DUL realization': ':i a sem:Manifestation . ' + NOTC(':i', 'dul:InformationRealization'),
    'a photocopy does not denote what the page denotes': ':i sem:isManifestationOf :j . :j a dul:PhysicalObject ; sem:denotes :k . ' + NOT(':i', 'sem:denotes', ':k'),
    'an information object without realization': ':i a dul:InformationObject , [ a owl:Restriction ; owl:onProperty dul:isRealizedBy ; owl:maxCardinality 0 ] .',
    'a realization of a physical page': ':i dul:realizes :j . :j a dul:PhysicalObject .',
    'an information entity is neither object nor realization': ':i a dul:InformationEntity . ' + NOTC(':i', 'dul:InformationObject') + NOTC(':i', 'dul:InformationRealization'),
    'a DUL information object expresses no meaning': ':i a dul:InformationObject , [ a owl:Restriction ; owl:onProperty sem:expresses ; owl:maxCardinality 0 ] .',
    'a DUL realization is no semiotic manifestation': ':i a dul:InformationRealization . ' + NOTC(':i', 'sem:Manifestation'),
    'a realization is no manifestation of what it realizes': ':i dul:realizes :j . ' + NOT(':i', 'sem:isManifestationOf', ':j'),
    'a realization does not denote what its information object denotes': ':i dul:realizes :j . :j sem:denotes :k . ' + NOT(':i', 'sem:denotes', ':k'),
    'a DUL information object without reference or meaning': ':i a dul:InformationObject , [ a owl:Restriction ; owl:onProperty sem:denotes ; owl:maxCardinality 0 ] , '
        '[ a owl:Restriction ; owl:onProperty sem:hasInterpretant ; owl:maxCardinality 0 ] .',
    'a role is no concept': ':r a fs:SemanticRole . ' + NOTC(':r', 'dul:Concept'),
    'a frame used as a type is no concept': f':o {TYPE} :f . :f a fs:Frame . ' + NOTC(':f', 'dul:Concept'),
    'a sub-element is not subsumed': ':super fn:hasSubFE :sub . ' + NOT(':super', 'fs:subsumes', ':sub'),
    'a selection is no projection of its role': ':r fs:unarySelection :c . ' + NOT(':c', 'fs:projectionOf', ':r'),
    "a frame element's selectional semantic type is no selection": ':r fs:selectionalSemType :c . ' + NOT(':r', 'fs:unarySelection', ':c'),
    'the buyer plays no role in the frame': ':x dul:isClassifiedBy :r . :r fs:semanticRoleOf :f . ' + NOT(':x', 'fs:playsRoleIn', ':f'),
    'classified in a Classification, but not classified': ':cl dul:includesEntity :x ; dul:includesConcept :r . ' + NOT(':x', 'dul:isClassifiedBy', ':r'),
    'buyer at some time, but plays no role in the frame': ':cl dul:includesEntity :x ; dul:includesConcept :r ; dul:includesTime :t . :r fs:semanticRoleOf :f . ' + NOT(':x', 'fs:playsRoleIn', ':f'),
    'a classification includes no concept': ':cl a dul:Classification , [ a owl:Restriction ; owl:onProperty dul:includesConcept ; owl:maxCardinality 0 ] .',
    'participants of one event are not in the same setting': ':e dul:hasParticipant :a , :b . ' + NOT(':a', 'dul:sameSettingAs', ':b'),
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
    tests = [('possible', n, f, now, True) for n, f in POSSIBLE.items()] \
        + [('possible', 'all of these together', ' '.join(POSSIBLE.values()), now, True)] \
        + [('impossible', n, f, now, False) for n, f in IMPOSSIBLE.items()]
    bad = 0
    with cf.ThreadPoolExecutor(3) as ex:
        fs = [ex.submit(consistent, cp, d, f'{i}.owl', g, f) for i, (_, _, f, g, _) in enumerate(tests)]
        for (k, n, _, _, want), r in zip(tests, fs):
            bad += r.result() != want
            print('ok ' if r.result() == want else 'BAD', f'{k:10} {n}: consistent={r.result()}', flush=True)
    sys.exit(bool(bad))


main()
