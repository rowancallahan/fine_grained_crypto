# Where `BatchDescent.manyList_full` loses effectiveness (openai/math @0a7d702)

Paths are relative to `OAI/LinearAlgebra/MatrixExponent/` (`ME/`) in `external_openai/`. Line numbers were read from the sources and checked with `grep -n`. The closure was walked in Lean (4.34.1) with scripts in `/tmp/claude-0/s/601994350410/scratchpad/a1..a5.lean`. All numbers in section 3 are lower bounds obtained by reading the formulas in the proof and setting every existential input to its smallest legal value. They are hand arithmetic and were not machine-checked.

## 0. Verdict

* `#print axioms manyList_full` gives `[propext, Classical.choice, Quot.sound]`. The OAI closure has 0 axioms, 0 opaque and 0 sorry.
* The loss of effectiveness is **not just** "constants hidden in ∃ / ∀ᶠ". Most of those can be made explicit with work. The real obstruction is the logical shape of the proof (section 1).
* **An unconditional theorem "∀ w ≥ w0, every distinctness circuit has size ≥ c·N·f(w) − K" with numerals is NOT reachable from this proof.** This holds even if every constant is made explicit.
* What is reachable is a **two-scale conditional theorem**. Its parameters are (y₀, w) and all constants are explicit functions of y₀, but y₀ is an unbounded, unknowable input.
* Fully numeric constants would additionally need an explicit replacement of a Tychonoff/Strassen-spectrum gadget. That is research, not Lean plumbing.
* The resulting numbers are absurd: η ≤ 10^(−10^52) and w0 ≥ 2^2^2^175.

## 1. The decisive point: `¬Hard` is used at TWO scales, and the second depends on the first

`Hard F := ∃ σ>0, ∀ᶠ w, ∀ m, Net (tag w) m → 2^w·w·w^σ ≤ m` (`Tagged/Hard.lean:11-14`).

`bad : ¬Hard F` means: for every ε>0 there are infinitely many w with a "cheap" tagged-permutation verifier of size ≤ w^ε·2^w·w.

The proof of `Hard` (`hard_of_resists`, `Diagonal/Broadcast.lean:556-653`) uses `bad` at two places, at very different scales:

1. **Rotor, exponent ζ.** `Packing/Beat.lean:200-274` (`choose_rotor`) calls `frequent_tag` (l.183-190, a `by_contra!` on `¬Hard`). It picks some y₀ ≥ n₀ = u^{i₀} with a ζ-cheap verifier. The verifier is turned into a `Rotor R` of size ≈ 2^y₀ (`Rotor.of_tag`, l.251).
   * Then t = p·⌊log_u y₀⌋ (l.229) and c = 1 + 6·2^i. The dependence on y₀ runs through t and c.
   * `sequence_recipe` (`BatchDescent/Restore/Elect.lean:548-588`) builds the recipe P and the constants (P.b, P.n, P.H, K, d) from this rotor.
   * `encoded_of_rules` (`Encoding.lean:855-891`) and `compilation_of_encoded` (`Compilation.lean:783-857`) turn them into the Compilation constants K_c = 10^35(C+1) and a = 1/(2B).
2. **Descent scale w, exponent a/16.** `BatchDescent/Encoded.lean:80-113` (`descent`) calls `frequent_tags bad (a/16)` (`Dictionary.lean:378-384`, `by_contra!` at l.381). This gives a second cheap verifier at some w. That w must also satisfy ALL the `∀ᶠ` thresholds, which depend on y₀ through (P, K, B, κ). The proof then intersects the frequent set with the eventual set (`Broadcast.lean:567-568`, `.and_eventually … .exists`).

Consequences:

* The only constructive content is a Herbrand-style disjunction, with the answer determined by y₀ := the least ζ-cheap scale ≥ n₀.
  * (A) If no ζ-cheap scale ≥ n₀ exists, then `Hard(ζ)` holds from n₀. This is just the negation of the hypothesis, not a proof of anything.
  * (B) If y₀ exists, the proof shows that no w ≥ W(y₀) is σ(y₀)-cheap, where σ(y₀) = a(y₀)/16 ≈ 1/(32·B(y₀)).
* y₀ is not bounded by anything. B(y₀) grows doubly exponentially in t ≈ log₂(y₀)/3.2·10^6 (section 3), so σ(y₀) → 0 as y₀ → ∞. There is no uniform explicit σ and no uniform explicit w0.
* Hence (σ, w0) is only limit-computable, with one mind change ("guess A; switch when a cheap y₀ shows up"). It is not computable from the proof.
* Pointwise, hardness is certified at every scale w ≥ n₀ except at the ζ-cheap scales w in [y₀, W(y₀)) that have no ζ-cheap scale in [n₀, W⁻¹(w)]. That exceptional set is unknown. Its minimum y₀ can be arbitrarily large.
* y₀ cannot be reused as the descent scale w. The thresholds satisfy W(y) ≥ 2^B(y) ≫ y.
* Making the rotor unconditional is impossible too. An explicit verifier (Batcher, cost ~N·y²) has exponent 1, not ζ ≈ 10^-8. The docstring at `Beat.lean:201` says so itself: "Even an arbitrarily sparse sequence of good lengths suffices."

## 2. Every constant-producing step (file:line), effectivity, cost

Notation: b₆ = `b` of `six_site` (≥1, existential). K_s = `max k l + 1` in `sequence_recipe` (≥2, existential). B = 100(1+P.b+V+e) (`Compilation.lean:789`). n = cube dimension (existential, section 3).

| # | where | what is obtained / how | (a) explicit replacement | cost in Lean lines |
|---|---|---|---|---|
| 1 | `Tagged/Reduction.lean:353` | σ, W₁ by destructuring `h : Hard F` | take σ, W₁ as hypotheses of an explicit lemma | ~10 |
| 2 | `Reduction.lean:36,41` (`parameters`) | η := σ/15 (explicit). `∀ᶠ w` = `eventually_ge_atTop 5` plus `tendsto_rpow` for w^η ≥ 8^6·10^8 | w ≥ max(5, ⌈exp(453/σ)⌉); ln(8^6·10^8)=30.2, times 15 = 453 | ~30 |
| 3 | `Reduction.lean:52` (`exists_nat_pow_near`, k = l+1) and l.60-78 (j = 2k) | k, j | k = ⌊log₂(4A)⌋+2, j = 2k; fully explicit | ~20 |
| 4 | `Reduction.lean:355,357` | W from `eventually_atTop.mp`, w0 := W+3 | w0 = max(W₁, ⌈exp(453/σ)⌉) + 3 | ~20 |
| 5 | `Broadcast.lean:557` | **`by_contra bad`** | **not replaceable by a constant** (section 1) | contrapositive lemma ~150 |
| 6 | `Broadcast.lean:558` ← `Encoded.lean:85-88` | C = 4+10^12·K_c, α = a/2 | K_c = 10^35(C_enc+1), a = 1/(2B) | explicit once B is |
| 7 | `Broadcast.lean:559` ← `Resistance.lean:24-58` | k, δ from `Resists(2C)` | **k = 1361 is already explicit**: t=(Q+10)+2(Q+660), Q=q+8=10, k=max t 5+1. δ = 1/(64·n) (`Broadcast.lean:124`) | see 11-14 |
| 8 | `Broadcast.lean:562` (`exists_nat_gt`) | J | J = ⌊4(k+1)/a⌋+1 = 10896·B+1 | ~5 |
| 9 | `Broadcast.lean:565` | κ | κ = min(δ,1/40)/J = 1/(64·n·J) | ~5 |
| 10 | `Broadcast.lean:567-568` | `(Frequently ∧ Eventually).exists` picks w | need explicit w ≥ W(y₀) that is a(y₀)/16-cheap; this is where section 1 bites | in 5 |
| 11 | `Broadcast.lean:813-852` (`resists_of_programmable`), l.817 | `bounded_expansion F (52C)` gives n, h, A | needs an explicit cube gadget (step 17) | |
| 12 | `Broadcast.lean:113-124` (`scales`) | δ = 1/(4·16n) (explicit). `eventually_ge_atTop (T·K)`, T = 6144 + **2^n·h** + … | explicit: w ≥ T·K ≥ 2^n·16n·h | ~15 |
| 13 | `Processor/WindowSize.lean:138-142,226-263`; `DispatchSize.lean:316,361-433,738-792,844-883`; `Resistance.lean:24` | `window`, `dispatch_scale`, `scales`, `poly_bound`, `control`: all `∀ᶠ`. Thresholds are numerals (10^8, …) plus explicit functions of A (`PacketKernel.rate A`, `rowSize A`, `card A.I`) | `poly_bound` (isLittleO, l.316) becomes w ≥ 2kq·log₂(2kq). The rest is already `eventually_ge_atTop` of an explicit sum | 500-1000 for ∀ᶠ → ≥; +1-2k to bound A's data numerically |
| 14 | `Diagonal/Broadcast.lean:527-540` (`large`) | isLittleO: w^(k+1) ≤ 2^(w/40) | w ≥ ~ 40(k+1)·log₂ w, about 1.4·10^5 | ~40 |
| 15 | `Encoded.lean:28-60` (`short_cost`); `Encoded.lean:89` (`tendsto_rpow`) | w^(a/16) ≥ C+1 and (2+clog³)² ≤ w^ε | w ≥ (C+1)^(16/a) = exp(16·2B·ln(C+1)); similar for short_cost | ~60 |
| 16 | `Compilation.lean:788-798` | e from Encoded, B, L from `eventually_atTop.mp`; δ = min(κ,1/20) | L = explicit via items 17-19 | ~50 |
| 16a | `Compilation.lean:146-166` (`reserve_parameters`) ← `Plan.lean:738-769` (`parameters`) ← `Plan.lean:20-34` (`scales`) ← `Plan.lean:44-57` (`replication`, `exists_nat_gt` l.45) | j ≥ max(J, ⌊v/κ'⌋+1) with v = R+2B+P.n(P.H+5); 2^(Bj) ≤ w ≤ 2^(2Bj) | w ≥ 2^(B·j₀), j₀ ≈ v/κ' ≈ 128·n·J·v | ~100 |
| 16b | `Compilation.lean:168-184` (`reserve_limits`), `Exterior/Strips.lean:411-438` (`limits`), `Compilation.lean:706-712` (`shallow`) | `∀ᶠ j` via `replication` | j ≥ ~2·log₂(R·n·H·K) | ~60 |
| 17 | `Encoding.lean:858` (`exists_nat_gt P.C`); `Encoding.lean:261-274` (`large`), quadratic c·j² ≤ 2^j | C_enc, J₀ | C_enc = ⌈P.C⌉+1; J₀ ≥ (2B+3)·K (the `spare` field) | ~50 |
| 18 | `Encoding.lean:30-57` (`allowance_small`) | w^(1/10)… ≥ 10^38(C+1)·2 | w ≥ (2·10^38(C+1))^10 | ~20 |
| 19 | `Beat.lean:211-213` (`.exists` for p), l.222-223 (`eventually_atTop` for i₀), l.226 (`htag (u^i₀)` gives y₀) | p, i₀, y₀ | p minimal with ρ^p<1/4 (ρ = 1−1/(8b₆)), i₀ minimal with K₀(2ρ^p)^i<1/2; y₀ = **the cheap scale (unbounded, §1)** | ~150 |
| 20 | `Elect.lean:552-584`; `Beat.lean:311-326` (`Reduction.subrounds`, `fee`) | X_t, Y, H₀, K, d. `fee K ρ C = K+K²+⌈ρ+C+1⌉` iterated t times | X_{t+1} ≥ X_t², so P.H ≥ X_t² ≥ 2^(2^(t−2)) (assuming the Phase constants are ≥1) | symbolic ~300; numeric needs `Restore/*.lean` (2114 lines, 80+ `_bound` ∃-constants): 2-5k |
| 21 | `Elect.lean:489-495` (`SubroundRule`, `ResetRule`), proved in `Restore/Elect.lean:859` and `Restore/Rule.lean:679` | K (existential) | unfold the ~80 `_bound` lemmas (`Restore/Carry.lean`) | in 20 |
| 22 | `Spectral/CubeGadget.lean:93-103` (`six_site`) → `Spectrum/Gadget.lean:146-175` (`powered_gadget`) → `uniform_margin` l.27-57 (`compact_points`, **Tychonoff**, `elim_finite_subcover` l.46) and `strictComparison` (`Spectrum/Comparison.lean:213-257`, `compact_points` l.43-62) | **b₆, C, H non-extractable** | needs an explicit restriction `sixDemand^(b·z) ≤ C·Σ_h Π supply^(h·z)` with Σh < 4b | research; if it exists, ≥1-3k |
| 23 | `CubeGadget.lean:237-282` (`square`: κ_sq = 2−1/(80b₆²)) and l.352-359 (`cube_dimension`, `pow_unbounded_of_one_lt`) and l.361-386 (`cube_site`) | cube dimension n = 2^k, k ≥ 320·b₆²·ln L; L = 32·256²·(52(3C₀+12))²+1 | k_c ≥ 7.9·10^4·b₆² (see §3); plus `powered_gadget` again with D = cubeDemand^L | research, ≥2-5k |
| 24 | `AlphabetCode.lean:524-540` (`expansion`) and l.609-618 (`bounded_expansion`) | n, h, A, with L chosen from C | inherits 22-23 | included |

Other uses of `Exists.choose` / `Classical.choose` (67+32 in the closure) are inside data definitions such as `lookupSlot`, `describe` and `Controller.dispatch`. They pick networks or indices and not numeric constants. They are irrelevant to effectivity.

The seven interface Props that carry all the quantified constants (found by the script) are `Tagged.Hard`, `Diagonal.Descent`, `Diagonal.Resists`, `Diagonal.Programmable`, `Processor.ControlBound`, `BatchDescent.Compilation` and `BatchDescent.Encoded`. An effective version must replace each `∀ᶠ`/`∃ᶠ` in these seven by an explicit threshold function. Only 18 theorems in the closure state `∀ᶠ` directly. They are listed in items 2,4,12-18.

## 3. Resulting explicit constants (lower bounds on the cost, best case b₆ = 1, K_s = 2, every Phase constant ≥ 1)

* b_c = 131·(8+1)·(2700+1) = 3,184,479 (`Beat.lean:209`). ζ = 1/(b_c·p), p ≥ 11, so ζ ≤ 2.9·10^-8.
* K₀ = 250·(8 + b_c·p) ≈ 9·10^9. The rotor counter must satisfy t ≥ ln(2K₀)/ln(1/ρ) ≥ 23.6/0.1335, so **t ≥ 177** (about 190·b₆ in general).
  * The rotor scale satisfies y₀ ≥ 2^(b_c·t) ≥ 2^(5.6·10^8) =: n₀.
  * In general t ≈ log₂(y₀)/b_c.
* `fee` squares the constant at each of the t subrounds, so X_t ≥ 2^(2^(t−2)).
  * Hence P.H ≥ 2^(2^175), lane ≥ P.H (`Encoding.lean:230`), and **B ≥ 10³·(K_s+3)^5·lane ≥ 2^(2^175) ≈ 10^(1.4·10^52)**.
* a = 1/(2B), σ = a/16, and η = σ/15 = 1/(480·B). So **η ≤ 10^(−1.4·10^52)**, i.e. log₂(1/η) ≥ 2^175 ≈ 4.8·10^52.
  * By contrast, the "natural" bound without the squaring is 4^(t(K+2)), which is only ~10^920.
* **w0** has three contributions:
  * `parameters`: w^η ≥ 2.6·10^13 needs w ≥ exp(453/σ) = exp(14,500·B), so log₂ w0 ≥ 2^(2^175).
  * Compile side: w ≥ 2^(B·j₀) with j₀ ≈ 128·n·J·v ≈ n·B³·10^9. This is the same order or larger.
  * Resists side (`Broadcast.lean:123`): w ≥ T·K ≥ 2^n·16n·h with n = 2^(k_c) and k_c ≥ 320·b₆²·ln L ≥ 7.9·10^4·b₆² (ln L ≥ 246). This contributes only log₂log₂ w0 ≥ 7.9·10^4·b₆², far below the rotor part.
  * **Total: w0 ≥ 2^2^2^175** (a three-level tower topped by 175). No upper bound is derivable, because b₆, K_s and the Phase constants are unbounded.
* The theorem would then be asserted for N = 2w·2^w with w ≥ w0. No physical instance exists.
* Other explicit constants that come out fine: k_res = 1361, J = 10896·B+1, κ = 1/(64·n·J), C_desc = 4+10^12·K_c, K_c = 10^35·(C_enc+1).

## 4. Cost summary (Lean lines, rough)

| piece | symbolic constants (b₆, K_s, … kept as parameters) | numerals |
|---|---|---|
| Reduction layer (items 1-4) | 60-100 | same |
| Contradiction lemma, two-scale form (5, 8-10) | 150-250 | same |
| Compile side ∀ᶠ → thresholds (6, 15-18, 16a-b) | 1,000-2,000 | same |
| Rotor/recipe (19-20) | ~300 | 2-5k (unfold `Restore/*`) |
| Resists/Processor thresholds (11-14) | 500-1,000 | +1-2k (bound A's data) |
| Explicit gadgets (22-24) | not applicable | research; ≥2-5k if possible, feasibility unknown |
| **Total** | **≈3-5k lines** | **≈10-20k lines plus a research step** |

The symbolic version is the original theorem with `∃`/`∀ᶠ` turned into hypotheses. It has no numerals and no new content.

## 5. Conclusion for the AllDistinct theorem

* **Reachable (explicit constants, conditional).** For a B2 circuit of size s computing AllDistinct at width w with t = 1, the Net construction gives m ≤ 3s + 2N + 2 (see `openai_distinct.md` §2-3). `manyList_full` then gives N·w^η < m. For w^η ≥ 12 this yields s ≥ N·w^η/6. So c = 1/6, K = 0, f(w) = w^η.
  * Conditional form: "if a ζ-cheap tag verifier exists at some y₀ ≥ n₀, then for all w ≥ w0(y₀) every distinctness circuit has size ≥ N·w^(η(y₀))/6". Here η(y₀) = 1/(480·B(y₀)) and w0(y₀) ≥ 2^(2^B(y₀)).
  * The theorem is only usable if one first resolves the A/B dichotomy. If no ζ-cheap scale exists, take η = ζ/15 ≈ 2·10^-9 and w0 ≈ exp(1.6·10^10). That case is the hypothesis, not a result.
* **Not reachable.** "∀ w ≥ w0 (numeral): size ≥ c·N·f(w) − K" with numerals c, w0, K and an explicit f. The existential `∃ η>0 ∃ w0` (the form in `openai_distinct.md` §3) is all that a faithful use of this proof can state.
* **Honest numerics** if every obstacle in 22-23 were removed and a y₀ happened to sit at n₀: η ≈ 10^(−10^52), f(w) = w^η, w0 ≥ 2^2^2^175. This is vacuous for any w where our sorter/checker bounds are computed.
