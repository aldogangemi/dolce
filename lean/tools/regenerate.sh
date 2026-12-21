#!/bin/sh
# Regenerate every generated Lean file from ../DUL.owl and ../d0.owl. Run from lean/.
set -e
T=tools
python3 $T/gen_theory.py ../DUL.owl . dul "" 4.4
python3 $T/gen_theory.py ../d0.owl . d0 axiom_index.json 1.7
python3 $T/chase.py ../DUL.owl models/model_DUL.json
python3 $T/chase.py ../DUL.owl,../d0.owl models/model_DUL_d0.json
python3 $T/preorder.py ../DUL.owl models/model_preorder.json
python3 $T/gen_model.py axiom_index.json models/model_DUL.json DUL/Model.lean Model full
python3 $T/gen_model.py axiom_index.json,axiom_index_d0.json models/model_DUL_d0.json DUL/D0/Model.lean D0Model full
python3 $T/gen_model.py axiom_index.json models/model_preorder.json DUL/PreorderModel.lean PreorderModel mini
python3 $T/gen_ext_sat.py models/model_DUL.json models/model_DUL_d0.json DUL/ExtensionsSat.lean
