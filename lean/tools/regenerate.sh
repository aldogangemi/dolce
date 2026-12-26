#!/bin/sh
# Regenerate every generated Lean file from ../DUL.owl and ../d0.owl. Run from lean/.
set -e
T=tools
python3 $T/gen_theory.py ../DUL.owl . dul "" 4.5
python3 $T/gen_theory.py ../d0.owl . d0 axiom_index.json 1.7
python3 $T/chase.py ../DUL.owl models/model_DUL.json
python3 $T/chase.py ../DUL.owl,../d0.owl models/model_DUL_d0.json
python3 $T/preorder.py ../DUL.owl models/model_preorder.json
python3 $T/gen_model.py axiom_index.json models/model_DUL.json DUL/Model.lean Model full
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
# Framester 1.9.4 (proposed) and its imports (../framester), without DUL and joined to DUL 4.5 and d0 by a draft alignment
python3 $T/gen_lean.py fspatterns fsskos fswordnet fsframenet fslexica fscore fsaligned
F=../framester
S=$F/situation.ttl,$F/classification.ttl,$F/description.ttl,$F/dns.ttl,$F/participation.ttl,$F/copart.ttl,$F/special.ttl,$F/semiotics.ttl,$F/skos.rdf,$F/wn.ttl,$F/fn.ttl,$F/vn.ttl,$F/prep.ttl,$F/own2dul.ttl,$F/pb.ttl,$F/metanet.ttl,$F/framester.owl
python3 $T/chase2.py $S models/model_framester.json --scenario models/scenario_framester.json
python3 $T/chase2.py $S,../DUL.owl,../d0.owl,$F/framester-DUL-alignment.ttl models/model_framester_aligned.json --universal Entity --spread --scenario models/scenario_framester_aligned.json
I=axiom_index_fspatterns.json,axiom_index_fsskos.json,axiom_index_fswordnet.json,axiom_index_fsframenet.json,axiom_index_fslexica.json,axiom_index_fscore.json
python3 $T/gen_model2.py models/model_framester.json Framester/Core/Model.lean Framester.Core.Model Framester.Core.TheoryFs $I
python3 $T/gen_model2.py models/model_framester_aligned.json Framester/Aligned/Model.lean Framester.Aligned.Model Framester.Aligned.TheoryWithKeysFa axiom_index.json,axiom_index_d0.json,$I,axiom_index_fsaligned.json
python3 $T/gen_prepdata.py models/model_framester.json
