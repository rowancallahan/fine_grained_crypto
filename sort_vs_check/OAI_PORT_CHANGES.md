# Port changes (Lean 4.34.1/old Mathlib -> 4.37.0-rc2/our Mathlib); proof-only, no statement changes
Reference: /home/user/fine_grained_crypto/external_openai. 21 files differ, 85 changed diff lines (`diff -r`).
Compiled with -DautoImplicit=false (as in reference lakefile; scratch lakefile.toml now sets it, plus lean_lib Ext).

- Sphere/Private/Preparation.lean, Sphere/Seam.lean, Sphere/Control/Reorder.lean, Sphere/Control/View.lean,
  Sphere/Surface/Cardinality.lean, Sphere/Plant/Decoded.lean, Sphere/Crossing/Form.lean, Routing/Round.lean:
  `Nat.strong_induction_on` case alternative renamed `h` -> `ind`.
- Transcript/Seats.lean, Shaving/FieldStage.lean (x2), Packing/Suffix.lean, Packing/TetherHost.lean, BatchDescent/Encoded.lean:
  `Nat.pow_pred_clog_lt_self` now takes explicit base `b` and no `1 < b` hypothesis.
- Spectrum/Constrained.lean: type-annotate binder in `hh.mono fun _ (h : _ ∈ V ∩ ⋂ i, C i) => ...` (elaboration order).
- Lookup/Scan.lean: removed trailing `funext ⟨x, y⟩; simp [Prod.ext_iff]` (`convert ... using 1` now closes the goal).
- Routing/Round.lean: replaced `by fun_prop` continuity side goals in near_open with explicit terms (let-bound subtype coercion no longer unifies).
- Routing/Control/Keys.lean: `ULift.ext _ _ h` -> `ULift.ext h` (signature change).
- Processor/Skip.lean: `serial_value` proof given via `have h := serial_rank (w := ..) (card proof) ..; exact h` (placeholder `ht` not synthesized).
- Sphere/General/Pruned.lean: `serial_rank _ _ (toLex i)` -> `serial_rank (w := P.width) (by simp [size, Inner]) (toLex i)`.
- Sphere/Print/Pins.lean (x2), Sphere/Print/Children/Traces.lean: `List.filterMap_congr` gained explicit list-equality arg: add `rfl`.
- Sphere/Print/Children/Traces.lean: add `import Batteries.Tactic.OpenPrivate` (for `open private`, no longer transitively imported).
- Assembly/Reset/Raw/Local.lean: `portOf _ _ _ _ _ _ Y ...` -> explicit args (HO unification looped in whnf).
- Ext/DistinctCircuit.lean: unchanged, builds as is.

Note: full `lake build` OOMs here (lake process ~12GB, shared 15GB limit), so modules were compiled in dependency order with
`lean -DautoImplicit=false -o X.olean -i X.ilean` via scratchpad/drv.py using the same LEAN_PATH as `lake env` (no lake traces written).

## Build note (lead)
`lake build OAI` / `lake build OAIExt` cannot run in this container: lake (v4.37.0-rc2) itself grows past 12 GB and is OOM-killed (not the lean processes). The port is verified by compiling every file with `lean -DautoImplicit=false -o …` in dependency order against this project's Mathlib (310/310 OK), then `OAIExt/DistinctCircuit.lean` and `OAIExt/Discharge.lean` the same way (`lake env lean -DautoImplicit=false -o .lake/build/lib/lean/OAIExt/X.olean -i … OAIExt/X.lean`). `#print axioms` of `OAI…manyList_full`, `OAIExt.distinct_lower_bound`, `SortVsCheck.distinctLowerBound_holds`, `SortVsCheck.sort_check_ratio_unbounded_proved`, `SortVsCheck.sorter_lower_proved`: `[propext, Classical.choice, Quot.sound]`. The main `lake build` (SortVsCheck, which does not import OAI/OAIExt) is unaffected.
