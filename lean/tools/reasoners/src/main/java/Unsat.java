import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.io.File;
public class Unsat {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[1]));
    OWLReasonerFactory f = a[0].equals("hermit") ? new org.semanticweb.HermiT.ReasonerFactory()
        : openllet.owlapi.OpenlletReasonerFactory.getInstance();
    OWLReasoner r = f.createReasoner(o);
    System.out.println(a[0] + " consistent=" + r.isConsistent());
    if (a.length < 3 && r.isConsistent()) for (OWLClass c : r.getUnsatisfiableClasses().getEntitiesMinusBottom()) System.out.println("  unsat " + c.getIRI().getShortForm());
  }
}
