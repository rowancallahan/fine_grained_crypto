# Explicit parameter from the OpenAI proof (read from the Lean source)

## (1) Quantifiers in the statement
`SortVsCheck.Min.sort_check_ratio_unbounded_proved` (`OAIExtMin/Discharge.lean:128`):
`∃ c η > 0, ∀ C' ≥ 0, ∀ᶠ w in atTop, ∃ K (checker, |K| ≤ 4·(2w·2^w)), ∀ S sorter, C'·|K| ≤ |S|`.
- The shape is fixed and explicit: n = 2^w keys of exactly 2w bits, i.e. key width = 2·log₂ n with n a power of 2.
- There is no range of w for a fixed n. The single parameter is w, and only "for all large w" is asserted.
- `sorter_lower_proved` (`Discharge.lean:143`) extends the sorter lower bound to n ≥ 2^w keys and k ≥ 2w bits. That bound is in terms of N = 2w·2^w, not n·k, so it does not give a ratio for n ≫ 2^w or k ≫ 2w.

## (2) Explicit vs non-explicit constants
- Explicit numerals:
  - c = 1/8 (`OAIExtMin/DistinctCircuit.lean:491`).
  - Checker size ≤ 4N.
  - Circuit-to-network conversion m ≤ 4s + 3N.
  - Sorter-to-distinctness overhead ≤ 4N (`distinct_extra_le`).
  - Inside OAI: k = 1361 (`Processor.control`), the transfer factor ≤ 4·10^6, J = 10896·B + 1, and the recipe constants.
- Non-explicit: η, from `BatchDescent.manyList_full`, and the threshold of `∀ᶠ w`. Both come from two sources:
  - Compactness: Tychonoff in `cube_site`/`powered_gadget`, constant b₆.
  - Two-scale `by_contra`: `hard_of_resists`, `choose_rotor`.
- Once the ratio M is fixed, the threshold w₀ is the only non-explicit quantity left.

## (3) Proved corollary, explicit ratio, only w₀ existential
`OAIExtMin/ExplicitRatio.lean`:
- `:18` `sort_check_ratio_nat (M : ℕ)`: ∃ w₀, ∀ w ≥ w₀, ∃ checker K for 2^w keys of 2w bits with |K| ≤ 4·2w·2^w, ∀ sorter S, M·|K| ≤ |S|.
- `:31` `sort_check_ratio_two`: the case M = 2.
- `:41` `sort_check_ratio_two_min`: ∃ w₀, ∀ w ≥ w₀, ∀ sorter S, ∃ checker K with 2·|K| ≤ |S|.

`#print axioms`: `[propext, Classical.choice, Quot.sound]`. No sorry.
Build: `lake build OAIExtMin` → `Build completed successfully (7067 jobs)` (lakefile now has `allowNonModules = true` as on main).
In the task's terms this is an explicit ratio R = 2 (any R ∈ ℕ) with an explicit relation k = 2·log₂ n, n = 2^w; only w₀ (equivalently n₀ = 2^w₀) is existential.

## (4) Explicit w₀ for ratio 2: not extractable
- The threshold comes from the two-scale `by_contra` in `hard_of_resists` (`Diagonal/Broadcast.lean:556`) and from the compactness constant b₆ (`six_site`/`cube_site`).
- The contradiction is non-constructive: it shows that not every scale can be cheap, but does not say from where on.
- So no numeral and no closed-form tower for w₀ follows, even an astronomically large one, without new mathematics (an explicit b₆ and a constructive replacement of the two-scale step). See `openai_backwards.md` §0, §3.
- The figures n₀ ≳ 2^(7.6·10^8) and log₂log₂ w₀ ≥ y₀ (with b₆ = 1) are lower estimates of how large any effective version must be. They are not upper bounds on w₀, and they assume b₆ = 1.
- In short, explicit: R, the shape (n, k) = (2^w, 2w), and the checker size 4N. Not explicit: w₀ and η.
