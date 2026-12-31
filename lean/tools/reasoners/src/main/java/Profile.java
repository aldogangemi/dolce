import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
public class Profile {
  public static void main(String[] a) throws Exception {
    OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(a[0]));
    OWLProfileReport r = new OWL2DLProfile().checkOntology(o);
    System.out.println("OWL 2 DL: " + r.isInProfile());
    for (OWLProfileViolation v : r.getViolations()) System.out.println("  " + v);
  }
}
