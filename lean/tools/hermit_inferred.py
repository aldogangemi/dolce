import sys
from owlready2 import *
onto=get_ontology("file://"+sys.argv[1]).load()
def anc(c): return {a.name for a in c.ancestors() if isinstance(a, ThingClass)}
before={c.name: anc(c) for c in onto.classes()}
with onto: sync_reasoner_hermit(infer_property_values=False, debug=0)
for c in onto.classes():
    new = anc(c) - before[c.name]
    if new: print(c.name, '⊑', sorted(new))
print('equivalent_to:', [(c.name, [e for e in c.equivalent_to]) for c in onto.classes() if c.equivalent_to])
print('Thing equivalents:', [c.name for c in Thing.equivalent_to] if Thing.equivalent_to else None)
