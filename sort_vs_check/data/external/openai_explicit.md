# Largest fully explicit fragment of `manyList_full` (openai/math @0a7d702)

Paths are relative to `OAI/LinearAlgebra/MatrixExponent/` in `external_openai/`. This is read-only analysis. Numbers are hand arithmetic from the proof's formulas, with existential inputs at their minimum legal values (b₆ = 1, K_s = 2, Phase constants ≥ 1). Nothing here was machine-checked except the closure facts in `openai_effective.md`.

Notation, as in `openai_effective.md`:
* b₆ = `b` of `six_site`.
* B = 100(1+P.b+V+e).
* a = 1/(2B) and α = a/2.
* C_d = 4 + 10^12·K_c and K_c = 10^35(C_enc+1).
* N = 2^w.

## 1. Explicit lemmas on the chain, and what lower bound they give

None of the explicit lemmas gives a nontrivial lower bound on distinctness, sorting or checking. Every lower bound is routed through `Hard` or `Resists`.

| lemma | file:line | explicit content |
|---|---|---|
| `bit_cost` | `Tagged/Reduction.lean:254` | `Realizes (w+1) t m → t·2^w·(w+1) ≤ m`. This is the trivial bound m ≥ input bits. Since m = v + t·listBits, it gives v ≥ 0. |
| `transfer` | `Reduction.lean:277` (uses `small_tags` 5m, `tag_slices` 21·4^k·m, `sort_lift_iterate` 203021·4^k·4^j·m) | `Realizes (w+1) t m → ∃ l ≤ 10^6·4^k·4^j·m, tag-Net (w+v) of size l`. With 2^k ≤ 8A and j = 2k, the factor is ≤ 2.6·10^11·w^(6η). It is a pure reduction and gives a floor only if a floor on the tag-Net is supplied. |
| `lift_range`, `space`, `cube_le`, `fill`, `saving`, `allowance_value`, `cost` | `Reduction.lean:16`, `:337`; `Plan.lean:23`, `:59`; `Encoded.lean:62` | arithmetic only |
| `Resists` instance | `Diagonal/Bounds.lean:12-18`, proved at `Processor/Resistance.lean:60-65` | the only explicit linear floor (details below). It carries ∃ k δ ∀ᶠ in its statement, but k and δ are explicit. |
| `Descent` step | `Encoded.lean:80-113` (conditional on `¬Hard`) | explicit per-round gain (section 2) |
| everything else with `Net`/`Wide` | | upper-bound constructions (Batcher, sorters, `seed_size`) |

### The Resists floor, which is the only explicit linear floor

Statement: for every C₀ ≥ 4 and all w ≥ w₀(C₀), there is a tensor U_w on a tape of ≤ N bits (`Broadcast.lean:25`: `l+b+N/4 ≤ N`). U_w has Net size ≤ N·w^1361 and satisfies ∀ d ≤ N^δ, ∀ D² ≤ N, every `Wide F D Cheap` network for U_w^(⊗d) has size m > C₀·N·d.
* This is a circuit-size hierarchy: it separates size N·w^1361 from size C₀·N. It is not sorting, not distinctness, and not a function reachable from our problems.
* k = 1361 is explicit (`Resistance.lean:24-58`: t = 20 + 2·670 = 1360, k = t+1).
* δ = 1/(64n) with n = 2^(k_c) the cube dimension (`Broadcast.lean:123-124`).
* The constant C₀ is arbitrary, but it fixes L and hence the threshold:
  * L = 32·256²·(52(3C₀+12))²+1 (`AlphabetCode.lean:614`).
  * k_c ≥ 320·b₆²·ln L (`CubeGadget.lean:352-359`).
  * w₀(C₀) ≥ T·K ≥ 2^n·16n·h (`Broadcast.lean:123`, `T = 6144 + 2^n·h + …`).
* For C₀ = 4: ln L = 28.8, so k_c ≥ 9.2·10^3·b₆². Hence w₀ ≥ 2^(2^(9.2·10^3·b₆²)).
* b₆ is existential (Tychonoff, `Spectrum/Gadget.lean:46`). The numeral is therefore a lower bound only, and no w₀ is stateable.

Translation to B2 gates (m ≤ 4s + 3·wd a, wd a ≤ N): s > (C₀−3)·N/4 for U_w, for any fixed C₀.

Comparison with our bounds (n = 2^w keys, k = 2w bits, input bits nk = 2w·2^w, sorter 2nk+n−3, checker 4nk = 8w·2^w):
* The Resists floor is a fixed multiple of 2^w for a different function. Per input bit of sorting or checking it would be C₀/(8w), which is below 1.
* It can never reach a w-growing constant. Taking C₀ ≈ 32w makes k_c ≈ 320·b₆²·ln(w), so n ≈ w^(320·b₆²) > w, while the threshold needs w ≥ 2^n. This is circular.
* **It never exceeds the sorter or the checker, at any size.** At every size where our bounds are evaluated it is vacuous, because w₀ ≥ 2^(2^(9·10^3)).

Best explicit pair for (1): (C₀ = 4, w₀ ≥ 2^(2^(9.2·10^3·b₆²))) for the diagonal U_w, a hierarchy statement. For distinctness, sorting or checking the explicit floor is m ≥ input bits (c = 0 gates).

## 2. One round of Descent with explicit constants

Hypotheses of one round (`Encoded.lean:80-113`) at scale w:
* a cheap tag network at exponent a/16 (`frequent_tags`, `Dictionary.lean:378`);
* w ≥ 64;
* w^(a/16) ≥ C_d+1;
* `short_cost` and `Compilation(κ)`.

Conclusion: for any Net (a,b,U,v) with v+wd ≤ M and N ≤ M ≤ N^(21/20), there exist d ≤ N^κ and a Wide implementation of U^(⊗d) of size m ≤ C_d·d·(M·w^(−α) + wd a + wd b).

Combined with the Resists floor (Wide floor λ·N·t·d):
* One round gives the Net floor M > (λ/C_d − 1)·t·N·w^α.
* So the constant goes from c₀ = λ to c₁ = (λ/C_d − 1)·w^α. This needs λ > C_d (about 1.2·10^61 at y₀ = n₀) and w^α > 1.
* Resists supplies any λ. For c₁ > 4 with λ = 5·C_d one needs w^α ≥ ~2, i.e. w ≥ 2^(4B) (explicit: α = 1/(4B)).
* r rounds multiply the gain by w^(r·α/2). The constant exceeds 4 once w ≥ (5C_d)^(8B/r).
* The rounds cover U up to J = 10896·B+1 rounds. At that point the gain is w^1362 and contradicts v ≤ N·w^1361.

Blunt reading:
* The rounds are not unconditional. They require the cheap-tag hypothesis at w, which is the thing being refuted. The conclusion is always "if a cheap tag exists at w, then U needs ...", ending in ⊥.
* They bound the diagonal U, not distinctness.
* With B ≥ 2^(2^238) (t = 240 at b₆ = 1), r = 1 needs w ≥ 2^(~1300·B), and the contradiction needs r = J ≥ 2^(2^238+13) rounds. Nothing finite and explicit yields "constant above 4 on the checker".
* **Best (constant, w₀) for (2):** c₁ = (λ/C_d − 1)·w^α for U under the cheap-tag hypothesis, from w₀ ≥ 2^(4B) with B ≥ 2^(2^238). It is conditional and says nothing about distinctness.

## 3. Exact hypothesis, and the conditional theorem

The by_contra step needs less than "no cheap scale in [n₀, y₀)": it needs the **existence** of a cheap scale at y₀. It uses only two instances of `bad` (`Packing/Beat.lean:183-190` and `Dictionary.lean:378-384`). No other use of `¬Hard` appears on the chain.

```lean
def CheapAt (F) (ε : ℝ) (y : ℕ) : Prop :=
  ∃ m, Net F (Tagged.inputs y (word y)) .unit (Tagged.tag F y (word y)) m ∧
       (m : ℝ) ≤ (y : ℝ) ^ ε * 2 ^ y * y
-- A = C = 1 in frequent_tag's `.inr` case (Beat.lean:190)
-- Radix.Tag F y (y^1) m  =  Net F (inputs y (word y)) .unit (tag F y (word y)) m  (Radix/WideTag.lean:5)
-- p : ℕ, 0 < p, ρ^p < 1/4,  ρ = 1 - 1/(8 b₆)             (Beat.lean:211)
-- b_c = 131*9*2701 = 3184479 (Beat.lean:209);  ζ = 1/(b_c*p)  (Beat.lean:214)
-- i₀ : ∀ i ≥ i₀, 0 < i ∧ K₀*(2ρ^p)^i < 1/2,  K₀ = 250*(8 + b_c*p)   (Beat.lean:217-223)
-- u = 2^(b_c*p); n₀ = u^i₀                                (Beat.lean:224)
def Hyp (y₀ : ℕ) : Prop := n₀ ≤ y₀ ∧ CheapAt F ζ y₀
-- Conditional contradiction lemma, to be proved by re-running hard_of_resists with
-- the two `bad` calls replaced by Hyp y₀ and CheapAt F (a(y₀)/16) w:
theorem cond (y₀ w : ℕ) (h : Hyp y₀) (hw : W y₀ ≤ w) : ¬ CheapAt F (a y₀ / 16) w
```

Derived data (all computed from y₀ through t = p·⌊log_u y₀⌋):
* i = ⌊log_u y₀⌋ ≥ i₀, t = p·i, c = 1 + 6·2^i.
* r = 2·resetWidth(c, y₀) = 2(40(c + 2(⌈log₂ y₀⌉+1) + 1) + 1).
* X_t from `Reduction.subrounds` (`Beat.lean:311-326`, `fee K ρ C = K+K²+⌈ρ+C+1⌉`, so X_{t+1} ≥ X_t²).
* P.H = max(fee H₀ …, 4^(n(K+2)+K+2)) and lane = 20 + P.b + P.n·K + P.H + d (`Encoding.lean:230`).
* B = 100(1 + P.b + V + 5·result), with result ≥ 2·lane·(K+3)^5 (`Encoding.lean:231-232`).
* a = 1/(2B) and σ(y₀) = a/16 = 1/(32B).
* η(y₀) = σ/15 = 1/(480·B(y₀)).

Threshold formula (each term is a w-threshold used in the proof):
* w₀(y₀) = max of
  1. exp(453/σ) = exp(14500·B), from `parameters` (`Reduction.lean:41`);
  2. 2^(B·j₀) with j₀ ≈ 128·n·J·v, J = 10896·B+1, v = R+2B+P.n(P.H+5) (`Plan.lean:738-769`, `Compilation.lean:146-166`);
  3. 2^n·16n·h with n = 2^(k_c), k_c ≥ 320·b₆²·ln L(C_d) (`Broadcast.lean:123`);
  4. (C_d+1)^(16/a) (`Encoded.lean:89`) and the `short_cost` and `Large` thresholds (`Encoding.lean:261`).

Distinctness consequence (t = 1, from `openai_distinct.md` §2-3): size s ≥ N·w^η/6, with c = 1/6 and K = 0.

Concrete small y₀ (b₆ = 1, K_s = 2, the case where nothing blows up further):
* p = 60, i₀ = 4, t = 240.
* u = 2^(191,068,740) and ζ = 1/191,068,740 ≈ 5.2·10^-9.
* y₀ = n₀ = u⁴ = 2^(7.64·10^8).
* r ≈ 1.2·10^11 (from ⌈log₂ y₀⌉ ≈ 7.6·10^8), c = 97.
* C_enc ≈ 4r(t+1) ≈ 1.2·10^14, K_c ≈ 1.2·10^49, C_d ≈ 1.2·10^61.
* B ≥ 2^(2^238) ≈ 10^(1.7·10^71), so η ≤ 10^(−1.7·10^71).
* w₀ ≥ 2^(2^(2^238)).
* ln L(C_d) ≈ 285, so k_c ≈ 9·10^4·b₆². This is dwarfed by the rotor-side tower.

Caveats:
* Hyp y₀ for such a y₀ is a statement about the existence of a verifier of size ≤ y₀^ζ·2^y₀·y₀ at y₀ ≈ 2^(7.6·10^8). Its truth is unknown, and the theorem is vacuous if Hyp is false.
* b₆, K_s, X_1 and Y are existential inputs. The numerals above are lower bounds on B and w₀, not values. No upper bound is derivable without an explicit `six_site`/`cube_site` gadget and unfolding of the `Restore/*` bounds.
* The unconditional dichotomy is: either Hyp y₀ holds for y₀ = the least cheap scale ≥ n₀, or no cheap scale exists. This is the content of the proof. Neither branch gives numerals.
