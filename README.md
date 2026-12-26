# dolce
A new repository to manage DOLCE-UltraLite (DUL), DOLCE-Zero (d0) updates, and other future extensions.

## Lean 4 translation and verification

`lean/` contains a Lean 4 translation of DUL and d0 with machine-checked consistency, class
satisfiability, derived theorems and Lean-only mereology axioms. See [lean/README.md](lean/README.md).

`framester/` holds the Framester schema (1.9.3 plus proposed corrections, as 1.9.4) with its imports, a
draft alignment of its content patterns to DUL 4.5, and proposed repairs. Their Lean translation is in `lean/Framester/`.
