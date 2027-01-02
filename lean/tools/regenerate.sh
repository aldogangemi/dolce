#!/bin/sh
# Regenerate every generated Lean file from ../DUL.owl and ../d0.owl. Run from lean/.
set -e
T=tools
python3 $T/gen_theory.py ../DUL.owl . dul "" 4.7.1
python3 $T/gen_theory.py ../d0.owl . d0 axiom_index.json 1.8
python3 $T/chase.py ../DUL.owl models/model_DUL.json models/scenario_DUL.json
python3 $T/chase.py ../DUL.owl,../d0.owl models/model_DUL_d0.json
python3 $T/preorder.py ../DUL.owl models/model_preorder.json
python3 $T/gen_model.py axiom_index.json models/model_DUL.json DUL/Model.lean Model full
python3 $T/gen_scenario.py models/model_DUL.json DUL.Model DUL/Scenario.lean
python3 $T/gen_model.py axiom_index.json,axiom_index_d0.json models/model_DUL_d0.json DUL/D0/Model.lean D0Model full
python3 $T/gen_model.py axiom_index.json models/model_preorder.json DUL/PreorderModel.lean PreorderModel mini
python3 $T/gen_ext_sat.py models/model_DUL.json models/model_DUL_d0.json DUL/ExtensionsSat.lean
# DOLCE branches (../dolce-branches) and the DUL-DOLCE bridge (../DUL-DOLCE-bridge.ttl)
python3 $T/gen_lean.py basic naryrel epistemic bridge
python3 $T/chase2.py ../dolce-branches/DOLCEbasic.owl models/model_dolce_basic.json
python3 $T/chase2.py ../dolce-branches/DOLCEbasic.owl,../dolce-branches/DOLCEnaryRel.owl models/model_dolce_naryrel.json
python3 $T/chase2.py ../dolce-branches/DOLCEbasic.owl,../dolce-branches/DOLCEnaryRel.owl,../dolce-branches/DOLCEepistemic.owl models/model_dolce_epistemic.json
python3 $T/chase2.py ../DUL.owl,../d0.owl,../dolce-branches/DOLCEbasic.owl,../dolce-branches/DOLCEnaryRel.owl,../dolce-branches/DOLCEepistemic.owl,../DUL-DOLCE-bridge.ttl models/model_bridge.json --universal Entity --scenario models/scenario_bridge.json
I=axiom_index_basic.json
python3 $T/gen_model2.py models/model_dolce_basic.json DOLCE/Basic/Model.lean DOLCE.Basic.Model DOLCE.Basic.TheoryDb $I
I=$I,axiom_index_naryrel.json
python3 $T/gen_model2.py models/model_dolce_naryrel.json DOLCE/NaryRel/Model.lean DOLCE.NaryRel.Model DOLCE.NaryRel.TheoryDn $I
I=$I,axiom_index_epistemic.json
python3 $T/gen_model2.py models/model_dolce_epistemic.json DOLCE/Epistemic/Model.lean DOLCE.Epistemic.Model DOLCE.Epistemic.TheoryDe $I
python3 $T/gen_model2.py models/model_bridge.json Bridge/Model.lean Bridge.Model Bridge.TheoryWithKeysBr axiom_index.json,axiom_index_d0.json,$I,axiom_index_bridge.json
# Framester 1.9.5 and its imports (../framester), with DUL 4.7.1 and d0
python3 $T/gen_lean.py fspatterns fsskos fswordnet fsframenet fslexica fscore
F=../framester
S=../DUL.owl,../d0.owl,$F/situation.ttl,$F/semiotics.ttl,$F/skos.rdf,$F/wn.ttl,$F/fn.ttl,$F/vn.ttl,$F/prep.ttl,$F/own2dul.ttl,$F/pb.ttl,$F/metanet.ttl,$F/framester.owl
python3 $T/chase2.py $S models/model_framester.json --universal Entity --spread --scenario models/scenario_framester.json
I=axiom_index.json,axiom_index_d0.json,axiom_index_fspatterns.json,axiom_index_fsskos.json,axiom_index_fswordnet.json,axiom_index_fsframenet.json,axiom_index_fslexica.json,axiom_index_fscore.json
python3 $T/gen_model2.py models/model_framester.json Framester/Core/Model.lean Framester.Core.Model Framester.Core.TheoryWithKeysFs $I
python3 $T/gen_prepdata.py models/model_framester.json
python3 $T/gen_scenario.py models/model_framester.json Framester.Core.Model Framester/Core/Scenario.lean
# Core Legal Ontology with Normative Positions and Legal ILI (../clo), with DUL 4.7.1 and d0
python3 $T/gen_lean.py clocore clopositions cloili
C=../clo
python3 $T/chase2.py ../DUL.owl,../d0.owl,$C/corelegal.owl,$C/normativepositions.owl,$C/legalili.owl models/model_clo.json --universal Entity --spread --scenario models/scenario_clo.json
python3 $T/gen_model2.py models/model_clo.json CLO/Model.lean CLO.Model CLO.TheoryWithKeysClo axiom_index.json,axiom_index_d0.json,axiom_index_clocore.json,axiom_index_clopositions.json,axiom_index_cloili.json
python3 $T/gen_scenario.py models/model_clo.json CLO.Model CLO/Scenario.lean
python3 $T/gen_clo.py models/model_clo.json
# Epistemic sensing, causation and causality (../epistemic-causal), with DUL 4.7.1
python3 $T/gen_lean.py epicausal
python3 $T/chase2.py ../DUL.owl,../epistemic-causal/EpistemicCausal.ttl models/model_epicausal.json --universal Entity --spread --scenario models/scenario_epicausal.json
python3 $T/gen_model2.py models/model_epicausal.json EpistemicCausal/Model.lean EpistemicCausal.Model EpistemicCausal.TheoryWithKeysEc axiom_index.json,axiom_index_epicausal.json
python3 $T/gen_scenario.py models/model_epicausal.json EpistemicCausal.Model EpistemicCausal/Scenario.lean
# ArCo Core 2.0 (../arco), as published and with the proposed fixes, with OntoPiA, DUL 4.7.1 and d0
# (../arco/sources/ontopia-extract.ttl comes from the OntoPiA files with tools/arco_imports.py)
python3 $T/gen_lean.py arcoonto arcocore arcopub arcofix arcodul
A=../arco
for v in published:Published:$A/sources/core.owl:pub proposed:Proposed:$A/core-fixed.owl:fix; do
  IFS=: read -r m D f x <<EOF
$v
EOF
  python3 $T/chase2.py ../DUL.owl,../d0.owl,$A/sources/ontopia-extract.ttl,$f,$A/arco-core-dul.ttl models/model_arco_$m.json --universal Entity,l0_Entity --spread --deep --scenario models/scenario_arco_$m.json
  python3 $T/gen_model2.py models/model_arco_$m.json ArCo/$D/Model.lean ArCo.$D.Model ArCo.$D.AlignedWithKeys axiom_index.json,axiom_index_d0.json,axiom_index_arcoonto.json,axiom_index_arcocore.json,axiom_index_arco$x.json,axiom_index_arcodul.json
  python3 $T/gen_scenario.py models/model_arco_$m.json ArCo.$D.Model ArCo/$D/Scenario.lean
done
