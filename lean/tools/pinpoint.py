"""Find a minimal set of axioms that makes a class unsatisfiable, by deletion, with HermiT.
Usage: python3 tools/pinpoint.py SRC1.owl,SRC2.owl ClassName [WORKDIR]
ClassName is the IR name (prefixed, e.g. db_Quality). Prints the axioms of the core."""
import sys, os, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from owl_ir import OWLIR, owl_axiom, strip
from ir_to_owl import write, uri

CHECK = r'''
import sys
from owlready2 import *
onto = get_ontology("file://" + sys.argv[1]).load()
with onto: sync_reasoner_hermit(infer_property_values=False, debug=0)
bad = {c.iri for c in default_world.inconsistent_classes()}
print("UNSAT" if sys.argv[2] in bad else "SAT")
'''


def unsat(ir, axioms, cname, work):
    path = os.path.join(work, 'sub.owl')
    write(path, ir, axioms)
    r = subprocess.run([sys.executable, '-I', '-c', CHECK, path, str(uri(cname))],
                       capture_output=True, text=True, cwd=work, timeout=600)
    return 'UNSAT' in r.stdout


def core(ir, axioms, cname, work):
    assert unsat(ir, axioms, cname, work), 'class is satisfiable'
    keep = list(axioms)
    # coarse pass: drop chunks, then single axioms
    chunk = max(1, len(keep) // 8)
    while chunk >= 1:
        i = 0
        while i < len(keep):
            trial = keep[:i] + keep[i + chunk:]
            if unsat(ir, trial, cname, work):
                keep = trial
            else:
                i += chunk
        chunk //= 2
    return keep


if __name__ == '__main__':
    ir = OWLIR(sys.argv[1].split(','))
    work = sys.argv[3] if len(sys.argv) > 3 else tempfile.mkdtemp()
    for a in core(ir, ir.ax, sys.argv[2], work):
        print(owl_axiom(a))
