"""Tests of the EpistemicCausal module. Usage: python3 tests/run_tests.py [REASONER_CLASSPATH]
Without a class path: annotations, SHACL shapes and competency questions (needs rdflib and pyshacl).
With the class path of lean/tools/reasoners (after `mvn package dependency:copy-dependencies` there,
"target/classes:target/dependency/*"): also the OWL 2 DL profile and the entailments, with HermiT."""
import glob
import os
import subprocess
import sys
import tempfile
from rdflib import Graph, RDF, RDFS, OWL, URIRef
from rdflib.namespace import SH
from pyshacl import validate

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
failures = []


def check(ok, what):
    print('ok  ' if ok else 'FAIL', what)
    if not ok:
        failures.append(what)


def load(*names):
    g = Graph()
    for n in names:
        g.parse(os.path.join(ROOT, n), format='xml' if n.endswith('.owl') else 'turtle')
    g.remove((None, OWL.imports, None))
    return g


short = lambda x: str(x).split('#')[-1].split('/')[-1]
module, dul = load('EpistemicCausal.ttl'), load('../DUL.owl')

# Every class and property has an English label and a comment, and every DUL term used exists.
ents = {x for t in (OWL.Class, OWL.ObjectProperty) for x in module.subjects(RDF.type, t) if isinstance(x, URIRef)}
check(all(any(l.language == 'en' for l in module.objects(x, p)) for x in ents for p in (RDFS.label, RDFS.comment)), 'labels and comments')
used = {x for t in module for x in t if isinstance(x, URIRef) and 'DUL.owl#' in x}
check(not [x for x in used if (x, RDF.type, None) not in dul], f'{len(used)} DUL terms used, all declared in DUL')

# SHACL
onto, shapes = module + dul, load('shapes.ttl')
ok, _, text = validate(load('tests/examples.ttl'), shacl_graph=shapes, ont_graph=onto)
check(ok, 'examples conform to the shapes' + ('' if ok else '\n' + text))
bad = load('tests/nonconforming.ttl')
_, rep, _ = validate(bad, shacl_graph=shapes, ont_graph=onto)
got = set()
for r in rep.subjects(RDF.type, SH.ValidationResult):
    src = rep.value(r, SH.sourceShape)
    top = src if isinstance(src, URIRef) else next(shapes.subjects(SH.property, src), src)
    got.add((short(rep.value(r, SH.focusNode)), short(top)))
want = {(short(s), str(c)) for s, c in bad.subject_objects(RDFS.comment)}
check(got == want, f'{len(want)} violations found, and no other' + ('' if got == want else f': {got ^ want}'))

# Competency questions
ANSWERS = {
    'common_cause': {('weather', 'pressure', 'barometer', 'storm')},
    'unexplained_association': {('barometerAndStorms', 'pressure')},
    'sensor_disagreement': {('thermometer1', 'deg60', 'thermometer2', 'deg40', 'cupTemperature')},
    'interpretation_disagreement': {('voltage1', 'lab', 'deg60', 'technician', 'deg40')},
    'first_hand': {('dana', 'danasEyes'), ('smartSensor', 'smartSensor')},
    'disputed': {('checker', 'bob', 'plot'), ('eve', 'bob', 'plot')},
    'insincere': {('eve', 'bob', 'plot')},
    'no_evidence': {('eveOnPlot', 'bobOnPlot'), ('adaOnBob', 'bobOnPlot'), ('carolOnTheory', 'plotTheory')},
    'but_for': {('brickBreaksWindow', 'windowStaysIntact', 'impact'), ('vaccinePrevents', 'illness', 'vaccinated')},
    'backup_cause': {('suzyDidIt', 'billysThrow')},
    'explained_correlation': {('needleAndStorm', 'pressureFalls')},
    'mediators': {('sprinklerSlippery', 'wet')},
    'why': {('windowBreaks', 'brickFlies', 'impactBreaks', 'mechanics')},
}
head, *qs = open(os.path.join(ROOT, 'queries.rq')).read().split('\n#? ')
data = load('tests/examples.ttl')
check({q.split(' ')[0] for q in qs} == set(ANSWERS), 'every competency question has an expected answer')
for q in qs:
    name = q.split(' ')[0]
    rows = {tuple(map(short, r)) for r in data.query(head + '\n#' + q)}
    check(rows == ANSWERS[name], f'question {name}' + ('' if rows == ANSWERS[name] else f': {rows}'))

# Translations from and to the earlier patterns
P = 'http://example.org/epistemic-causal/'
head, *qs = open(os.path.join(ROOT, 'mappings.rq')).read().split('\n#? ')
maps = {q.split(' ')[0]: head + '\n#' + q for q in qs}
old = load('tests/patterns.ttl')
run = lambda name, g: g.query(maps[name]).graph
edges = lambda g: {(short(s), short(p), short(o)) for s, p, o in g if isinstance(s, URIRef) and isinstance(o, URIRef)}
new = Graph()
for name in maps:
    if name.startswith('from_'):
        new += run(name, old)
WANT = {('causSit', 'type', 'Causation'), ('causSit', 'includesCause', 'snappedPole'), ('causSit', 'includesEffect', 'outage'),
        ('causSit', 'includesJustification', 'physics'), ('corrSit', 'type', 'Correlation'), ('corrSit', 'includesCorrelate', 'outageA'),
        ('corrSit', 'includesCorrelate', 'outageB'), ('corrSit', 'includesJustification', 'samePole'),
        ('sprinklerLaw', 'type', 'Causality'), ('sprinklerLaw', 'includesCauseType', 'sprinklerOn'), ('sprinklerLaw', 'includesMediatorType', 'pavementWet'),
        ('sprinklerLaw', 'includesEffectType', 'pavementSlippery'), ('sprinklerLaw', 'hasEffectWeight', 'strong'),
        ('todaysSlip', 'type', 'Causation'), ('todaysSlip', 'includesCause', 'sprinklerToday'), ('todaysSlip', 'includesIntermediary', 'wetToday'),
        ('todaysSlip', 'includesEffect', 'slipperyToday')}
check(edges(new) == WANT, 'translation from the earlier patterns' + ('' if edges(new) == WANT else f': {edges(new) ^ WANT}'))
# Back again: the causations and causalities are recovered.
typed = new + Graph().parse(data='@prefix ex: <%s> . @prefix dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#> .\n' % P + ' '.join(
    f'ex:{x} a dul:Event .' for x in ('snappedPole', 'outage', 'sprinklerToday', 'wetToday', 'slipperyToday')))
f = run('from_f_causality', run('to_f_causality', typed))
check(edges(f) == {e for e in WANT if e[0] == 'causSit'}, f'Event-Model-F and back {edges(f)}')
j = run('to_causal_pattern', typed)
j = edges(run('from_causal_pattern_concrete', j) + run('from_causal_pattern_abstract', j))
check(j == {e for e in WANT if e[0] in ('sprinklerLaw', 'todaysSlip')} | {e for e in WANT if e[0] == 'causSit' and e[1] != 'includesJustification'},
      'causal pattern and back')

# Reasoner
if len(sys.argv) > 1:
    java = lambda *a: subprocess.run(['java', '-cp', sys.argv[1], *a], stdout=subprocess.PIPE, text=True)
    with tempfile.TemporaryDirectory() as d:
        def out(name, g):
            p = os.path.join(d, name + '.owl')
            # typed for the profile checker: every individual is declared
            for s in set(g.subjects()):
                if isinstance(s, URIRef) and 'example.org' in s:
                    g.add((s, RDF.type, OWL.NamedIndividual))
            g.serialize(p, format='xml')
            return p
        decl = Graph()
        for s in onto.subjects(RDF.type, OWL.ObjectProperty):
            decl.add((s, RDF.type, OWL.ObjectProperty))
        for s in onto.subjects(RDF.type, OWL.Class):
            if isinstance(s, URIRef):
                decl.add((s, RDF.type, OWL.Class))
        r = java('Profile', out('module', module + dul))
        check('OWL 2 DL: true' in r.stdout, 'OWL 2 DL profile, with DUL\n' + r.stdout)
        inc = [out(os.path.basename(f)[:-4], module + dul + load(os.path.relpath(f, ROOT))) for f in sorted(glob.glob(HERE + '/inconsistent/*.ttl'))]
        r = java('Entail', out('all', module + dul + data), out('entailed', decl + load('tests/entailed.ttl')),
                 out('not_entailed', decl + load('tests/not_entailed.ttl')), *inc)
        check(r.returncode == 0, 'HermiT\n' + r.stdout)
print(f'{len(failures)} failures' if failures else 'all tests passed')
sys.exit(bool(failures))
