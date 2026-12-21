"""Build the 2-element countermodel (hasPart / hasProperPart total on two elements) and save it.
Usage: python3 tools/preorder.py DUL.owl OUT.json"""
import sys, os, json
out = sys.argv[2]
sys.argv = [sys.argv[0], sys.argv[1]]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chase, model as naive
m = chase.Model()
a, b = m.new('a'), m.new('b')
for x in (a, b):
    for y in (a, b):
        m.addedge('hasProperPart', x, y)
m.fix()
assert not m.needs()
nm = chase.to_naive(m)
assert not naive.check(nm)
json.dump({'n': nm.n, 'classes': {c: sorted(x for x in range(nm.n) if c in nm.lab[x]) for c in chase.CLASSES},
           'rels': {p: sorted(map(list, nm.R[p])) for p in chase.OP}, 'origin': nm.origin}, open(out, 'w'))
print('preorder countermodel ok')
