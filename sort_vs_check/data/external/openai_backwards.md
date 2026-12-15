# Toward the weakest useful explicit statement: sorter > 4N, single scale

Paths are relative to `OAI/LinearAlgebra/MatrixExponent/` in `external_openai/` (identical statements in `OAIMin/`). This is read-only analysis. Arithmetic is by hand and was not machine-checked. Targets: `OAIExtMin.distinct_lower_bound`, `SortVsCheck.Min.sorter_lower_proved` and `...sort_check_ratio_unbounded_proved` (`OAIExtMin/Discharge.lean:115-136`).

## 0. Correction to `openai_effective.md` / `openai_explicit.md` (it makes the numbers worse)

`Reduction.reset` (`Packing/Beat.lean:~113`) sets K = `resetPositions R Δ + 89·2^k + 1`. `resetPositions R Δ = 2·(card Hardware + …)` (`HostReset.lean:509`). `Hardware ⊇ R.V`, and R.V has ≥ 2·Y·w/3 elements because the ends have degree ≤ 3 (`TetherHost.lean:328-337`). Here Y = 2^y₀ is the rotor length.

So Y_K ≥ 2^y₀, hence P.H ≥ H₀ ≥ 2^y₀ and **B ≥ 2^y₀**. This is stronger than the earlier B ≥ 2^(2^238). The correct statements are:
* log₂(1/σ) ≥ y₀ ≥ n₀ ≈ 2^(7.6·10^8).
* w₀ ≥ 2^(2^(y₀)), i.e. log₂log₂ w₀ ≥ y₀.

Reason in plain words: a rotor of size 2^y₀ becomes a constant-size overhead term K that must be beaten by the per-round gain w^(−α).

## 1. Dependency map (top-down)

Labels: **E** = explicit; **NE-two** = two-scale `by_contra`; **NE-cpt** = compactness; **NE-thr** = ∀ᶠ threshold that is explicit in form but depends on NE data.

| # | lemma | file:line | status |
|---|---|---|---|
| 1 | `OAIExtMin.distinct_lower_bound` | `OAIExtMin/DistinctCircuit.lean` (uses circuit → Net, m ≤ 3s+2N+2 from `openai_distinct.md`) | E, given 2 |
| 2 | `Tagged.manyList_full` | `Tagged/Reduction.lean:348-379` | E except σ, W₁ (inputs from `Hard`) |
| 3 | `Tagged.transfer` | `Reduction.lean:277-327` | E. At t = 1 (v = 0): k = 1, j = 0, so **l ≤ 4·10^6·m** (not 2.6·10^11). It is a pure reduction. |
| 4 | `Tagged.parameters` | `Reduction.lean:29-78` | E, with w ≥ exp(453/σ) |
| 5 | `BatchDescent.hard` → `hard_of_descent` → `hard_of_resists` | `BatchDescent/Hard.lean:17`; `Processor/Resistance.lean:67`; `Diagonal/Broadcast.lean:556` | **NE-two** (`by_contra` l.557, `.exists` l.567-568) |
| 6 | `BatchDescent.descent` ← `compilation_of_encoded` ← `encoded_of_rules` | `Encoded.lean:80`; `Compilation.lean:783`; `Encoding.lean:855` | E given recipe constants; NE-thr (`reserve_parameters`, `Large`, `short_cost`) |
| 7 | `Packing.choose_rotor` ← `sequence_recipe` | `Beat.lean:200`; `Restore/Elect.lean:548` | **NE-two** (rotor at y₀, `frequent_tag` l.183) and NE-cpt (ρ = 1−1/(8b₆)) |
| 8 | `resists` ← `resists_of_programmable` ← `bounded_expansion` ← `cube_site` ← `powered_gadget` | `Resistance.lean:60`; `Broadcast.lean:813`; `AlphabetCode.lean:609`; `CubeGadget.lean:361`; `Spectrum/Gadget.lean:146` | **NE-cpt** (Tychonoff l.46; `strictComparison`) |
| 9 | `Processor.control` (k = 1361) | `Resistance.lean:24` | E (thresholds explicit in A's data) |
| 10 | `Scheme.diagonal` | `Broadcast.lean:487-498` | E, pure algebra |

### Which non-effective steps can be skipped if only a constant c·N, c > 4 fixed, is wanted

* **#8 (compactness). Not skippable.**
  * The Resists floor is C₀·N·d for the diagonal tensor U, with C₀ any constant. It needs the expansion A (n, h), which needs `cube_site`. `cube_site` needs `six_site`, b₆ and the Tychonoff step.
  * A fixed C₀ does not help: C₀ only changes L, not whether b₆ is needed.
  * To make it numeric one must supply an explicit restriction `sixDemand^(b·z) ≤ C·Σ_h Π supply^(h·z)` with Σh < 4b. That is a research step.
* **#5/#7 (two-scale). Not skippable by a single-scale argument.** Details in sections 2-3.
  * The ratio of the hypothetical verifier enters `descent` only as a loss factor ≤ w^(a/16) (`Encoded.lean:62-75`, lemma `cost`).
  * A constant ratio c′ ≤ w^(a/16) satisfies it, so the proof applies verbatim. It does not shorten the proof: the number of rounds J = ⌈4(k+1)/a⌉+1 = 10896·B+1 depends on k = 1361 and α, not on the target.
  * At best a constant-ratio verifier improves the per-round gain from w^(−a/2) to w^(−a)·c′·K, halving J. That does not help.
* **#3 (transfer).** Nothing to skip. The factor 4·10^6 is acceptable. The Hard floor would need C′ ≥ 4·10^6·(target) but C₀ is arbitrary.
* **#2/#4 (σ, W, η).** For a constant target the η-bookkeeping can be dropped: take distinctness at t = 1 and w ≥ W₁. This saves ~50 lines and none of the hard steps.

## 2. The counting mechanism, in plain language

* It is **not** a rank or gate-elimination count. It is a size-hierarchy diagonalization against networks with compressed wiring.
* (i) **Compression of wiring.** Any `Wide F D Cheap` network of ≤ C₀·N·d vertices can be rewritten (`prepare`, `fits_of_compact`, `Broadcast.lean:~815`) as a "scheme" over the expansion A. The scheme's wiring fits in a report of ≤ N·d bits. The expansion gadget (cube packets, from `cube_site`) gives selector length L·clog|I| ≤ h and total crossing cost L·Σcross < n·|Cube|·h. In other words, the description cost per vertex is below 1/L of a bit, for any tables and any wiring.
* (ii) **Diagonal evaluator.** U is a cheap tensor (N·w^1361, `Processor.control`) that, on a tape holding a report R, outputs the replay of the replacement computation. `Scheme.diagonal` (`Broadcast.lean:487-498`) derives from G.eval = power U d that the replay sum equals 1 and 0 at once. So no network of that size computes U.
* **Per vertex it lower-bounds:** the compressibility of the wiring. Each vertex contributes < 1/C₀ bit of description, so C₀·N vertices fit in an N-bit tape. A function that evaluates the tape cannot be that small.
* **Why XOR masking does not defeat it:** masking changes what values wires carry, not the graph, and the report is the graph (plus the labels from a small family). The diagonal argument uses only (a) the graph can be compressed and (b) U simulates it. A masked network is still a network of the same size with the same compressible wiring.
* The mechanism lower-bounds U, a diagonal function. The link from U to sorting is the Descent: a cheap tag/sort lets U be implemented with fewer vertices per round (loss w^(−α) per round), so cheap sorting would put U below C₀·N after J rounds.

### Single-scale test: does the mechanism give any bound above 4N directly?

* Resists floor on U: ≥ C₀·N.
* U's cost is spread over q long-sort invocations plus overhead. The proof does not isolate q. If one attributes U's whole N·w^1361 to q ≈ w^1360 sorts of cost ≈ N·w each (heuristic), then a single-scale argument gives sort ≥ (C₀·N − overhead)/q ≈ C₀·N/w^1360.
* For this to exceed 4N one needs C₀ ≥ 4·w^1360.
* But w₀(C₀) ≥ 2^n·16n·h with n = 2^(k_c) and k_c ≥ 320·b₆²·ln L, L ≈ 5.7·10^9·(3C₀+12)². With C₀ = 4·w^1360: ln L ≈ 2720·ln w, so n ≈ w^(8.7·10^5·b₆²) > w, while the threshold needs w ≥ 2^n. Self-defeating, at any explicit W₀.
* One Descent round improves this only by the factor w^α = w^(1/(4B)), which is ≈ 1 for any w < 2^(4B) with B ≥ 2^(y₀).
* The conversion from m (network size) to B2 gates is m ≤ 4s + 3N, and `tag_of_sort` loses about 2×: a sorter bound > 4N gates needs a tag floor of ≳ 41·N (hand estimate), so the demands only increase.

**Result: no single-scale explicit bound above 4N for distinctness or sorting follows, even at absurd W₀.**

## 3. Single-scale statement: reachable or not

Plainly: **no step can be skipped.** The weakest statement the proof does yield is the following disjunction, which is explicit in form but not in numerals. It is stated as a named open Prop:

```lean
-- c = 5, say. S_c(y): some B2 sorter on n=2^y keys of 2y bits has size ≤ c·(2y·2^y).
def SortCheap (c y : ℕ) : Prop :=
  ∃ S : Circuit (fullSignature 2 Bool) (2^y*(2*y)) (2^y*(2*y)),
    Sorts B2 S ∧ S.size ≤ c * (2*y*2^y)

-- Open Prop: TwoScaleNoCheapSorter (c : ℕ) (n₀ : ℕ) (W : ℕ → ℕ) :
--   ∀ y w, n₀ ≤ y → W y ≤ w → ¬ (SortCheap c y ∧ SortCheap c w)
```

* Meaning: at most one scale in the sequence n₀, W(n₀), W(W(n₀)), … can have a c-cheap sorter. Equivalently, for every w ≥ W(y) with y ≥ n₀: sorters at w have size > c·N_w, or sorters at y have size > c·N_y.
* n₀ and W are explicit functions only if b₆, K_s, X₁ and Y (all existential) are made explicit. With the existentials left in place, all that is derivable is ∃ n₀ W.
* From section 0, n₀ ≳ 2^(7.6·10^8) (b₆ = 1) and log₂log₂ W(y) ≥ y.
* It does not imply "∀ w ≥ W₀, sorter > 4N". It does not even imply the lower bound at any specific w. Pointwise it certifies w unless w is the first c-cheap scale ≥ n₀ (the unknown y₀ of `openai_effective.md` §1).

OAIMin lemmas to make effective (names as in `OAIMin/…`, same file:lines as above):
* `Tagged.manyList_full`, `Tagged.parameters`, `Tagged.transfer`: thresholds explicit.
* `Diagonal.hard_of_resists`: replace `by_contra` by the two-scale contrapositive.
* `BatchDescent.descent`, `compilation_of_encoded`, `Recipe.reserve_parameters`, `Recipe.parameters`, `replication`, `Exterior.limits`, `Horizon.large`, `allowance_small`, `short_cost`.
* `Packing.choose_rotor`, `sequence_recipe`, `Reduction.subrounds`, `Reduction.reset`, plus the `SubroundRule`/`ResetRule` bounds in `Restore/*`.
* `Processor.control`, `window`, `dispatch_scale`, `poly_bound`, `scales`, and `Diagonal.scales` (thresholds in A's data).
* **Not effectivizable without new mathematics:** `six_site`, `cube_site`, `powered_gadget`.

## 4. Summary

* Best explicit pair (1): none for sorting or distinctness. The explicit floor on U is C₀ = 4 from w₀ ≥ 2^(2^(9.2·10^3·b₆²)) (diagonal U only).
* Best explicit pair (2): constant above 4N is not obtainable at any W₀. A single-scale argument would need C₀ ≈ 4·w^1360, which is self-defeating.
* Best explicit pair (3): `TwoScaleNoCheapSorter` with n₀ ≈ 2^(7.6·10^8) (b₆ = 1), log₂log₂ W(y) ≥ y. Constants are existential, so no numerals W₀, ε are derivable.
* Verdict: "∀ w ≥ W₀ (explicit), every sorter > (1+ε)·checker" is **not** reachable from this proof, and no step can be skipped.
