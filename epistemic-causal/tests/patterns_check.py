"""Checks the alignments with Event-Model-F and with the causal pattern of Jaimini et al., on the published files. Usage:
python3 tests/patterns_check.py CLASSPATH EMF_DIR CAUSAL_PATTERN.ttl
EMF_DIR: events.semantic-multimedia.org/ontology/2010/12/05 of https://github.com/ascherp/ontologies
CAUSAL_PATTERN.ttl: causal-pattern.ttl of https://github.com/utkarshani/CausalPattern"""
import os
import subprocess
import sys
import tempfile
from rdflib import Graph, OWL, RDF, URIRef

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
java = lambda *a: subprocess.run(['java', '-cp', sys.argv[1], *a], stdout=subprocess.PIPE, text=True)
P = '''@prefix : <http://www.ontologydesignpatterns.org/ont/epistemiccausal/EpistemicCausal.owl#> . @prefix ex: <http://example.org/epistemic-causal/> .
@prefix dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#> .
'''
g = Graph()
for f in ('EpistemicCausal.ttl', '../DUL.owl', 'event-model-f-alignment.ttl', 'causal-pattern-alignment.ttl'):
    g.parse(os.path.join(ROOT, f), format='xml' if f.endswith('.owl') else 'turtle')
for m in ('causality', 'correlation'):
    g.parse(os.path.join(sys.argv[2], m + '.owl'), format='xml')
g.parse(sys.argv[3], format='turtle')
g.remove((None, OWL.imports, None))
for o in list(g.subjects(RDF.type, OWL.Ontology))[1:]:      # one ontology header is enough for the merge
    g.remove((o, None, None))
data = Graph().parse(os.path.join(ROOT, 'tests/patterns.ttl'))
for s in set(data.subjects()):
    data.add((s, RDF.type, OWL.NamedIndividual))
decl = Graph()
for t in (OWL.Class, OWL.ObjectProperty):
    for s in g.subjects(RDF.type, t):
        if isinstance(s, URIRef):
            decl.add((s, RDF.type, t))
yes = P + '''ex:causSit a :Causation . ex:corrSit a :Correlation . ex:sprinklerLaw a :Causality ; dul:isSettingFor ex:pavementWet .
  ex:todaysSlip a :Causation . ex:sprinklerToday dul:isClassifiedBy ex:sprinklerOn . ex:sprinklerOn a dul:EventType . ex:strong a :EffectWeight .'''
no = P + 'ex:sprinklerLaw a :Causation . ex:todaysSlip a :Causality . ex:causSit a :Correlation . ex:corrSit a :Causation .'
with tempfile.TemporaryDirectory() as d:
    def out(n, x):
        p = os.path.join(d, n + '.owl')
        x.serialize(p, format='xml')
        return p
    a = out('all', g + data)
    r = [java('Unsat', 'hermit', out('schema', g)), java('Profile', a),
         java('Entail', a, out('yes', decl + Graph().parse(data=yes)), out('no', decl + Graph().parse(data=no)))]
for x in r:
    print(x.stdout)
sys.exit(not ('consistent=true' in r[0].stdout and 'unsat ' not in r[0].stdout and 'OWL 2 DL: true' in r[1].stdout and r[2].returncode == 0))
