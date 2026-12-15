# external_openai

Verbatim copy (309 files, unmodified, headers kept) of the import closure of
`OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard` from github.com/openai/math
(lean/, commit 0a7d702, Apache-2.0; see NOTICE, LICENSE), built against their
toolchain (leanprover/lean4:v4.34.1) and their Mathlib pin (d13f23b7), with a
Mathlib-only lakefile.

Build (2026-12-14): `lake build OAI` -> `Build completed successfully (3352 jobs).`
(665 s incremental after cache; Mathlib from `lake exe cache get`).

`#print axioms OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`
-> `[propext, Classical.choice, Quot.sound]`.

Text scan of OAI/: no `sorry`, `native_decide`, `axiom`, `implemented_by`, `unsafe`.

`Ext/` (new, ours): circuit -> network translation and the Boolean distinctness
lower bound, stated in parallel with `DistinctLowerBound` in
`sort_vs_check/SortVsCheck/Distinct.lean`.
