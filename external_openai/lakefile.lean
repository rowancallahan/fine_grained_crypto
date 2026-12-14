import Lake
open Lake DSL

-- Verbatim copy of the import closure of OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard
-- from github.com/openai/math (lean/, commit 0a7d702), with only Mathlib as dependency
-- (same Mathlib revision as their lake-manifest.json).
package OAI where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib OAI where
  roots := #[`OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard]
  globs := #[.submodules `OAI]

lean_lib Ext where
  roots := #[`Ext.DistinctCircuit]
