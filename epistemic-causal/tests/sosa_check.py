"""Checks sosa-alignment.ttl together with the W3C files. Usage:
python3 tests/sosa_check.py CLASSPATH SOSA.ttl SSN-DUL.ttl    (https://www.w3.org/ns/sosa/ and https://www.w3.org/ns/ssn/dul)"""
import os
import subprocess
import sys
import tempfile
from rdflib import Graph, OWL, RDF, URIRef

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
P = '''@prefix : <http://www.ontologydesignpatterns.org/ont/epistemiccausal/EpistemicCausal.owl#> . @prefix sosa: <http://www.w3.org/ns/sosa/> .
@prefix ex: <http://example.org/> . @prefix dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#> .
'''
base = Graph()
for f in ('EpistemicCausal.ttl', '../DUL.owl', 'sosa-alignment.ttl'):
    base.parse(os.path.join(ROOT, f), format='xml' if f.endswith('.owl') else 'turtle')
for f in sys.argv[2:]:
    base.parse(f, format='turtle')
base.remove((None, OWL.imports, None))
decl = Graph()
for t in (OWL.Class, OWL.ObjectProperty):
    for s in base.subjects(RDF.type, t):
        if isinstance(s, URIRef):
            decl.add((s, RDF.type, t))
data = P + '''ex:s a :EpistemicSensing ; :includesSensingEvent ex:o . ex:o a sosa:Observation ; sosa:madeBySensor ex:t ;
  sosa:hasFeatureOfInterest ex:cup ; sosa:usedProcedure ex:m . ex:o2 a sosa:Observation ; sosa:madeBySensor ex:t .'''
yes = P + 'ex:s :includesSensor ex:t ; :includesSensedEntity ex:cup ; :includesSensingMethod ex:m . ex:o a dul:Event .'
no = P + 'ex:o a :EpistemicStance . ex:o2 a :EpistemicStance .'
with tempfile.TemporaryDirectory() as d:
    fs = []
    for n, g in (('all', base + Graph().parse(data=data)), ('yes', decl + Graph().parse(data=yes)), ('no', decl + Graph().parse(data=no))):
        fs.append(os.path.join(d, n + '.owl'))
        g.serialize(fs[-1], format='xml')
    sys.exit(subprocess.run(['java', '-cp', sys.argv[1], 'Entail', *fs]).returncode)
