import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.io.File;
/** Entail ONT.owl EXPECTED.owl NOT_EXPECTED.owl [INCONSISTENT.owl ...]: ONT entails every assertion of the first file and
 *  none of the second, is consistent and coherent, and each further file is inconsistent. Files must hold no imports. */
public class Entail {
  static OWLOntology load(String f) throws Exception {
    return OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(f));
  }
  static OWLReasoner hermit(OWLOntology o) { return new org.semanticweb.HermiT.ReasonerFactory().createReasoner(o); }
  public static void main(String[] a) throws Exception {
    OWLReasoner r = hermit(load(a[0]));
    int bad = 0;
    if (!r.isConsistent()) { System.out.println("FAIL inconsistent: " + a[0]); System.exit(1); }
    for (OWLClass c : r.getUnsatisfiableClasses().getEntitiesMinusBottom()) { bad++; System.out.println("FAIL unsatisfiable " + c); }
    for (int i = 1; i <= 2; i++) {
      int n = 0;
      for (OWLLogicalAxiom x : (Iterable<OWLLogicalAxiom>) load(a[i]).logicalAxioms()::iterator) {
        n++;
        if (r.isEntailed(x) != (i == 1)) { bad++; System.out.println("FAIL " + (i == 1 ? "not entailed: " : "entailed: ") + x); }
      }
      System.out.println((i == 1 ? "expected entailments: " : "expected non-entailments: ") + n);
    }
    for (int i = 3; i < a.length; i++) {
      boolean c = hermit(load(a[i])).isConsistent();
      if (c) bad++;
      System.out.println((c ? "FAIL consistent: " : "inconsistent, as expected: ") + new File(a[i]).getName());
    }
    System.out.println(bad == 0 ? "OK" : bad + " failures");
    System.exit(bad == 0 ? 0 : 1);
  }
}
