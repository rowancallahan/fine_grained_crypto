# OAI recheck: what the ported argument gives for fixed n, tiny n, and "in terms of w" (k2 lead)

Sources: `OAIExtMin/Discharge.lean`, `OAIExtMin/DistinctCircuit.lean`, `SortVsCheck/Distinct.lean`, `SortVsCheck/Monotone.lean`; earlier notes `data/external/openai_effective.md` (OE) and `explicit_ratio.md`.

## (1) Fixed n = 2^v, growing key width k: confirmed, the ratio decays like 1/k

`sorter_lower_proved` (`Discharge.lean:143-148`) states:

`∃ c η > 0, ∀ᶠ w, ∀ n k, 2^w ≤ n → 2w ≤ k → ∀ sorter S on n keys of k bits, c·N_w·w^η − 4·N_w ≤ |S|`, with N_w = 2w·2^w.

The proof (`sorter_lower_of_distinct`, `Monotone.lean:300`) restricts S to the 2^w × 2w sub-instance with `sorter_mono` (`Monotone.lean:283`). It then applies the distinctness bound at that one size (`DistinctCircuit.lean:485-489`, c = 1/8 at l.491). The right-hand side therefore depends only on w, never on n or k.

For n = 2^v the best usable choice is w = v, and only if v lies past the existential threshold of `∀ᶠ`. The bound is c·2v·2^v·v^η − 8v·2^v.
- It does not depend on k once k ≥ 2v.
- The checker costs ≤ 4nk = 4·2^v·k (`exists_checker_B2_linear`).
- So the sorter/checker ratio the theorem certifies is ≈ (c·v^η − 4)·2v / (4k), which decays like 1/k.
- It is also negative unless v^η > 4/c = 32. With η ≤ 10^(−10^52) (OE §3), that needs v astronomically large.

So the reading c·2v·2^v·v^η, independent of k, is correct, with two corrections:
- the −4N_w term is there too;
- it holds only for v ≥ w₀, where w₀ is non-explicit (OE §1).

## (2) No content for n = 3, or any n that does not grow

- **Where n → ∞ enters: in the statement itself.** `ComputesDistinct` and `DistinctLowerBound` (`DistinctCircuit.lean:466, 485`) are about 2^w keys of 2w bits. The OAI core `manyList_full` / `Tagged.Hard` (`OAI/.../Tagged/Hard.lean:11-14`) is about tagged permutations of 2^w items. So the number of keys is 2^w; w is not a key width that can be raised with n fixed.
- **It cannot have content at fixed n.** The claimed growth N·w^η is superlinear in the input size. For fixed n, sorting is linear in the key width, unconditionally. For n = 3: `sorter_of_checker` (`CheckToSort.lean:401`) together with the 8w − 5 checker (`JobCosts.lean:207`) gives SORT(3, w) ≤ 3·(8w − 5 + 4w) = 36w − 15 (best known 21w − 12). So no bound of the form N·f(w) with f → ∞ can be true at n = 3, and no step of the argument is meant to give one.
- **"In terms of w".** The only honest form is the one already stated: n = 2^w keys of k = 2w bits, so w = log₂ n = k/2. In terms of n alone it reads SORT(n, ≥ 2⌊log₂ n⌋) ≥ c·N·(log₂ n)^η − 4N, with N ≈ 2n log₂ n, for n ≥ 2^{w₀}. There is no version that is a function of the key width with n fixed.

## (3) Explicit sub-lemmas usable on their own

| lemma | file:line | statement | usable for small n? |
|---|---|---|---|
| `distinct_of_sorter` | `SortVsCheck/Distinct.lean:210` | for every n ≥ 2, w ≥ 1: DIST(n, w) ≤ SORT(n, w) + (n−1)(4w−3) + (n−2) | **Already proved, explicit, general (n, w).** But see the next paragraph. |
| `distinct_extra_le` | `Distinct.lean:253` | that overhead is ≤ 4·n·(2w) (width 2w) | arithmetic only |
| `net_of_circuit` | `DistinctCircuit.lean:451` | B2 circuit of size s → `Net` (matrix-exponent network) with v ≤ 2N + 4s | explicit, but only feeds `manyList_full`; no Boolean consequence |
| `realizes_of_circuit` | `DistinctCircuit.lean:469` | `Realizes` with m ≤ 4s + 3·listBits | same; fixed shape 2^w × 2w |
| tagged-permutation verifier reduction | OAI `Tagged/Reduction.lean:353` ff. | from `Hard` to the list bound | shape 2^w only; constants come from the `∀ᶠ` |

**Is "sorter ≥ distinctness − overhead" a usable explicit statement? Yes, but it is vacuous for n = 3.**
- The overhead (n−1)(4w−3) + (n−2) is essentially the checker's cost (8w − 5 at n = 3).
- DIST(3, w) ≤ 3·EQ + 2 = 3(2w−1) + 2 = 6w − 1, which is below the overhead 8w − 5 for w ≥ 2. So SORT(3, w) ≥ DIST(3, w) − (8w − 5) is ≤ 0.
- In general the reduction says something only when DIST(n, w) ≫ 4nw, i.e. superlinear distinctness. That again needs n → ∞.
- The cheap explicit small-n reduction is our TAG reduction (`TagReduction.lean`): CHECK(3, w) ≤ SORT(3, w+2) + 2. That is a better constant (2 instead of ≈ 4nw) and points the right way (sorter ≥ checker), but it also gives only linear bounds, because the target checker bounds are linear.

## (4) The two-scale conditional: not worth stating in Lean

What it would say (OE §1, §5): if a ζ-cheap tag verifier exists at some scale y₀ ≥ n₀ = 2^(5.6·10^8), then for every w ≥ w₀(y₀), every distinctness circuit on 2^w × 2w has size ≥ N·w^{η(y₀)}/6. Here:
- η(y₀) = 1/(480·B(y₀)), with B ≥ 2^(2^175) even in the best case;
- w₀(y₀) ≥ 2^(2^B(y₀)), so w₀ ≥ 2^2^2^175.

Its hypothesis is the negation of the alternative branch, so the pair of statements is just the original ∃ in Herbrand form.

Cost: 3-5k Lean lines for the symbolic version. Fully numeric constants need 10-20k lines plus a research step: an explicit replacement for the Tychonoff gadget `six_site`/`cube_site` (OE §2, items 22-23). The numbers are vacuous at every width where our bounds live.

Verdict: do not formalize. The explicit content worth having already exists:
- the ratio statement `sort_check_ratio_nat` (`OAIExtMin/ExplicitRatio.lean:18`): any M, existential w₀;
- `distinct_of_sorter`;
- the TAG reduction.
