"""Apply the changes suggested in README.md (section on CLO) to a copy of ../clo, and check with HermiT 1.4.5 that the
result, with DUL, d0 and one named instance of every CLO class, is consistent. The files in ../clo are not changed.
Usage, from lean/: python3 tools/check_clo_proposals.py CLASSPATH   (compiled Unsat.java and HermiT 1.4.5)"""
import os, subprocess, tempfile
import rdflib,sys
from rdflib import *
from rdflib.collection import Collection
C='../clo/'
g=rdflib.Graph()
for f in('corelegal','normativepositions','legalili'): g.parse(C+f+'.owl')
clo=Namespace('http://www.ontologydesignpatterns.org/ont/clo/corelegal.owl#');np=Namespace('http://www.ontologydesignpatterns.org/ont/clo/normativepositions.owl#');dul=Namespace('http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#')
def some(p,c):
    b=BNode()
    for t in((RDF.type,OWL.Restriction),(OWL.onProperty,p),(OWL.someValuesFrom,c)): g.add((b,)+t)
    return b
# replace includesObject by isSettingFor for situations
n=0
for r,c in list(g.subject_objects(OWL.someValuesFrom)):
    if c in(clo.WillEvidence,clo.ConsciousnessEvidence) and g.value(r,OWL.onProperty)==dul.includesObject:
        g.set((r,OWL.onProperty,dul.isSettingFor)); n+=1
assert n==2
ch=BNode(); Collection(g,ch,[dul.includesEvent,dul.involvesAgent]); g.add((dul.includesAgent,OWL.propertyChainAxiom,ch))
g.add((clo.NaturalLegalFact,OWL.disjointWith,clo.HumanLegalFact))
g.add((clo.ExtenuatingCircumstance,RDFS.subClassOf,some(dul.hasSetting,clo.Crime)))
for a,b in(('Right','Duty'),('Privilege','NonRight'),('Power','Liability'),('Immunity','Disability')):
    A,B=(some(np['is%sTargetOf'%x],OWL.Thing) for x in(a,b))
    g.add((A,RDFS.subClassOf,B)); g.add((B,RDFS.subClassOf,A))
d=rdflib.Graph()
d+=g
for f in('../DUL.owl','../d0.owl'): d.parse(f)
d.remove((None,OWL.imports,None))
for s in list(d.subjects(RDF.type,OWL.Ontology)): d.remove((s,None,None))
d.remove((None,RDFS.comment,None)); d.remove((None,RDFS.label,None))
for c in set(g.subjects(RDF.type,OWL.Class)):
    if isinstance(c,URIRef): i=URIRef('urn:i:'+c.split('#')[1]+('L' if 'legalili' in c else '')); d.add((i,RDF.type,c)); d.add((i,RDF.type,OWL.NamedIndividual))
d.add((URIRef('urn:m'),RDF.type,OWL.Ontology)); 
f=os.path.join(tempfile.mkdtemp(),'patched.owl'); d.serialize(f,format='xml')
sys.exit(subprocess.call(['java','-cp',sys.argv[1],'Unsat','hermit',f,'consistency']))
