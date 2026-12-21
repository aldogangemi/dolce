import sys
from owlready2 import *
onto=get_ontology("file://"+sys.argv[1]).load()
with onto: sync_reasoner_hermit(infer_property_values=False, debug=0)
print("inconsistent classes:", list(default_world.inconsistent_classes()))
