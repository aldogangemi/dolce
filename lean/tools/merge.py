"""Merge OWL files into one RDF/XML file without owl:imports (for HermiT runs offline).
Usage: python3 tools/merge.py OUT.owl IN1.owl IN2.owl ..."""
import sys
import rdflib
from rdflib import OWL

g = rdflib.Graph()
for p in sys.argv[2:]:
    g.parse(p, format='xml')
g.remove((None, OWL.imports, None))
g.serialize(sys.argv[1], format='xml')
