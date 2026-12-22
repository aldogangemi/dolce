import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.io.File;
public class Subs {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[0]));
    OWLReasoner r = new org.semanticweb.HermiT.ReasonerFactory().createReasoner(o);
    r.precomputeInferences(InferenceType.CLASS_HIERARCHY);
    for (OWLClass c : o.getClassesInSignature()) {
      for (OWLClass d : r.getSuperClasses(c, false).getFlattened()) if (!d.isOWLThing()) System.out.println("SUB " + c.getIRI() + " " + d.getIRI());
      for (OWLClass d : r.getEquivalentClasses(c).getEntities()) if (!d.equals(c)) System.out.println("EQ " + c.getIRI() + " " + d.getIRI());
    }
  }
}
