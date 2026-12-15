# openai/math (HEAD 0a7d702): what manyList_full gives for B2 circuits for AllDistinct

All paths are relative to `lean/OAI/LinearAlgebra/MatrixExponent/` (abbrev `ME/`) in the clone. The analysis is read-only and nothing was built or run.

## 1. Definitions

- **Wires**, `ME/Network.lean` l.14-22, 40-43. `Wire := bit | unit | pair a b`, `Val a` is the type of values, and `wd` counts bits (bit=1, unit=0, pair=sum).
- **`Net`**, `Network.lean` l.58-71. `Net F a b (k : Val a → Val b → F) (m : ℕ)` is an inductive Prop. The last index `m` counts vertices only (docstring l.58, "excluding exterior wires").
  - `empty` has 0 vertices.
  - `table a b k (h : wd a + wd b ≤ 3)` is a single vertex. It is an arbitrary F-valued table on at most 3 bits, so 1-, 2- and 3-ary tensors are all allowed (l.61).
  - `par` and `comp` add vertex counts. `comp` sums over the shared bits.
  - `trace` allows internal cycles (l.66).
  - `pre` and `post` apply a `Rewire`, which costs 0. A `Rewire` is built from id, swap, assoc and unit.
  - Arbitrary permutations of exterior slots are free via `rewire_reindex` (`ME/Diagram/Permute.lean` l.138, `e : slots b ≃ slots a`).
- **Bits per word.** `word n` (l.73) is `pair bit (word n)`, so it has n bits. Word length is `2*w`.
- **Lists.** `tree w a` (l.77) is a complete binary tree of depth w with `2^w` leaves of type `a`. `lists w 0 = unit`, and `lists w (t+1) = pair (tree w (word (2*w))) (lists w t)` (l.85).
- **`distinctPower F w t`** (l.89-91). It is the product over the t lists of `if (flatten w x.1).Nodup then 1 else 0`. `flatten` (l.81) lists the leaves left to right, and `Nodup` is equality of `Val (word 2w)` values. So `Realizes` is about the t-fold tensor power of the distinctness indicator, as an F-valued function with output wire `.unit`. The bit order inside a word and the order of the words do not matter for Nodup, apart from using one fixed bijection for every word.
- **`Realizes`**, `Network.lean` l.93-94:
  `def Realizes F w t m := ∃ v, Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v ∧ m = v + t * listBits w`.
  So `m` is the number of trivalent vertices plus the number of exterior input bits. It counts vertices, not edges. By `wd_lists` (`Distinctness.lean` l.11), `wd (lists w t) = t * listBits w`.
- **`listBits`**, `ME/ListBounds.lean` l.14: `def listBits (w) : ℕ := 2 * w * 2 ^ w`. This is exactly N = 2w·2^w, as in your setup.
- **The two counts.** The theorem's `m` is v + N·t, where v is the vertex count. For t=1, v = m − N.

## 2. Circuit to network

**No such lemma exists in the repo.**

- `ME/CircuitCost.lean` is about ring circuits (`Integral.Build`, add/sub/mul over a CommRing). It is irrelevant.
- `ME/Coloring/Vector.lean` (`Circuit`, l.53) and `ME/Install/Weight.lean` (`BNet`, l.19) are wrappers around `DNet` that compose by `comp`. `BNet.comp` pays m+n with a full-width interface. Their `Depends.bnet` (l.188) gives a linear bound only for bounded-dependence functions: cost N_in + localCost R · N_out.
- Their sorting and distinctness network is built structurally and not from a generic DAG: Batcher via `DNet.comp/par` (`Batcher.lean`), compare-exchange (`CompareExchange.lean`), `pin` (`Distinctness.lean` l.~13-19). The only circuit-like fact used is the upper bound `seed_size` (`Distinctness.lean`, l.~33): ∃ m, Realizes F w 1 m ∧ m ≤ 2000·listBits·w².
- `DNet.dup/discard` (`FunctionNetwork.lean` l.187-199) cost wd a. They are not DAG-aware.
- `Net.trace` is used elsewhere (`Transcript/Seats.lean`, `Route/Graph.lean`), so cyclic wiring is available.

**Lemma we need (to be written by us).** Let C be a B2 circuit with N inputs, s gates (constants allowed as 0-input gates) and one output. Let F be any field, with the Boolean value b read as 1 or 0 in F. Let f : Val(bits N) → Bool be the function C computes. Then there is a `Net F (bits N) .unit (fun x _ => if f x then 1 else 0) v` with

  v ≤ s + (2s+1) + N + 1 = 3s + N + 2, and in fact v ≤ 3s + 2 + N − 2·N_used,

where N_used is the number of inputs that are used. Hence Realizes F w 1 m holds with m = v + N ≤ 3s + 2N + 2 (m ≤ 3s + 2 when every input is used).

*Construction and count.* One vertex per signal-graph element.
- Each gate g is a table on 3 bits (a,b,c) with value [c = g(a,b)]. wd = 3 + 0 (output `.unit`) is allowed. That is s vertices. A 0-input gate (a constant) is a 1-bit table, also 1 vertex.
- Each source (an input or a gate) of out-degree d ≥ 2 needs d−1 copy vertices. Each is an equality 3-tensor [x=y][x=z], which is 3 bits. Total copies ≤ Σ d − #{sources with d ≥ 1}. Total fan-out is Σ d ≤ 2s + 1, counting the pin as one more edge. Hence copies ≤ 2s + 1.
- An unused input needs a discard vertex (1-bit table of constant 1). That is at most N vertices, and at most N − N_used.
- The output is pinned to 1 by a unary table [x=1], which is 1 vertex (compare `pin` in `Distinctness.lean`).
- The wiring is `par` of all vertices followed by a free permutation (`rewire_reindex`) and `Net.trace` over the internal wires. Both are 0-cost. Because trace allows cycles, the order of the gates and the depth do not matter.
- Exterior input bits are each a slot of `lists w 1 = pair (tree w (word 2w)) unit`. Any bijection from the circuit's inputs to those slots is free (`rewire_reindex`, `Rewire.unit`).

The multiple fan-outs are fine: total fan-out ≤ 2s + 1, so the constants are α = 3 on s and β = 2 on N (m ≤ 3s + 2N + 2).

Gate semantics must match: B2 gates have 2 inputs, so the table is 3 bits. A gate with a repeated input (the same wire used twice) just takes 2 copies. This was already counted in Σ d ≤ 2s.

The one-hot encoding is [c=g(a,b)] ∈ {0,1} ⊂ F. The sum over internal bits then has exactly one nonzero term (the circuit's evaluation), independent of the characteristic. This is the same fact `DNet.comp` proves (`FunctionNetwork.lean` l.163-170). The cheapest formal proof is probably an induction over gates that builds a `DNet` with the "other" wires carried as exterior slots, then closes them with `trace`. Alternatively use `Net.dense` (`ME/Network/Dense.lean`) for local tables.

## 3. Does `DistinctLowerBound c η` follow?

- **t = 1 suffices.** The quantifier in `manyList_full` is `1 ≤ t`, `t ≤ 2^(w^(1+η))` (`Hard.lean` l.20-24). For t = 1 the second condition is `1 ≤ 2^(w^(1+η))`, which is true since the exponent is ≥ 0. We do not need the superpolynomial range of t.
- **Finite field.** `Finite F` is needed only for the hypothesis. Take F = ZMod 2, which is a Field with `Fact (Nat.Prime 2)` and is Finite. Boolean 0/1 tensors are fine over any field. The Net counts vertices, so there is no field-size dependence in the statement (`Tagged.Hard F`, `Tagged/Hard.lean` l.11-14, is the base hypothesis, discharged by `BatchDescent.hard`, `Hard.lean` l.15).
- **Size measure.** Vertices of trivalent tensors plus exterior bits. Our circuit size s (gate count) enters through m ≤ 3s + 2N + 2.
- **Derivation.** Let η be the one from `manyList_full F` (η > 0, taken once and for all, the same for all c). For large w, if D is a B2 circuit computing AllDistinct with size s, then `Realizes F w 1 m` holds with m ≤ 3s + 2N + 2. Therefore N·w^η < m ≤ 3s + 2N + 2. For large w we have w^η ≥ 6, so 2N + 2 ≤ (N w^η)/2 and thus s > (N w^η − 2N − 2)/3 ≥ N w^η / 6. So `DistinctLowerBound c η` holds with **c = 1/6** (any c < 1/3 works for larger w), with η as given by `manyList_full`, so we get ∃ η > 0, ∃ c > 0. The additive N terms are absorbed because w^η → ∞. In the "all inputs used" case m ≤ 3s + 2 gives c < 1/3 directly without absorbing anything beyond +2.
- **Caveats.** The eventually-quantifier matches ("∀ᶠ w"). The exact bit-order/word layout of our AllDistinct must be identified with `Nodup (flatten w x.1)` via a bijection of input slots. Inputs are free in the B2 model, so this is a re-indexing. `2^w` words of 2w bits matches `tree w (word (2*w))`.
- **Upper-bound sanity.** Their own upper bound (Batcher sorting plus adjacent test) is m ≤ 2000·N·w², so the true circuit complexity is between N·w^η and ~N·w².

## 4. Axioms, sorry, native_decide, build cost

- A scan (comments stripped) over the transitive OAI import closure of `BatchDescent/Hard.lean` found **no** `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `ofReduceBool`, `implemented_by`, `extern` or `decide +kernel` (script reading files only). The closure is **309 files, 168,333 lines**: 288 in `ME/`, and 21 in `OAI/LinearAlgebra/TensorSpectrum/`. External imports are only Mathlib and Lean core.
- The whole `lean/OAI` tree has non-comment hits of such keywords only in unrelated areas (AG, representation theory, ComparatorChallenges, Computability, ...). I did not trace them and they are not in the closure above. I did not run `#print axioms`.
- Caveat: the project claims a comparison with `formalization.yaml`/Comparator, so the headline statements are supposed to be axiom-clean. This was not verified by running Lean.
- **Toolchain.** `lean/lean-toolchain` = `leanprover/lean4:v4.34.1`, which matches ours.
- **Mathlib pin.** `lake-manifest.json`: mathlib rev `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **Full project.** `lakefile.lean` requires about 35 git packages, 59 manifest entries, with compatibility patches applied to checkouts. The source tree is 2.5 GB, and the whole project has 211,642 lean files in `lean/` (mostly OAI areas). Do not build it.
- **What we would build.** Copy the 309 closure files into a small package with only the Mathlib require (same rev), and use `lake exe cache get`. Expect a Mathlib download of about 4-6 GB of oleans (the Mathlib cache), and about 168k lines of local compilation of dense Lean. My estimate is 1-3 hours on a few cores and 1-2 GB for their oleans. Alternatively, stay on our current Mathlib pin if it is close to that rev, otherwise adaptation is likely, since this is a cutting-edge Mathlib.
- **Cheaper alternative.** Take `manyList_full` as a trusted hypothesis with the exact statement (`Hard.lean` l.20-24), and prove only the circuit-to-Net lemma against a copied copy of `Network.lean` (96 lines, Mathlib-only imports: `ListBounds.lean` imports only `Mathlib.Analysis.SpecialFunctions.Pow.Real`). That avoids building the 309 files for the lemma itself. Only the final link needs the real theorem.

## 5. Explicit values of η, σ and the w threshold (coordinator addition)

- **Result: σ and the base threshold are purely existential. η is explicit only as σ/15, and the extra threshold terms are explicit constants.**
- **σ in Lean** is the output of `Tagged.Hard F` (`Tagged/Hard.lean` l.11-14: `∃ σ > 0, ∀ᶠ w, ∀ m, Net ... → 2^w·w·w^σ ≤ m`). It is obtained by contradiction. `hard_of_resists` (`ME/Diagonal/Broadcast.lean` l.556-559) starts with `by_contra bad`, takes `C, α` from the descent and `k, δ` from `Resists` (all existential), and builds κ = min δ (1/40) / J. So σ depends on an unspecified descent constant α and a resistance exponent δ. There is no numeric value, and not even a recoverable bound, in the Lean tree. `BatchDescent.hard` (`BatchDescent/Hard.lean` l.15) is `Processor.hard_of_descent (descent ...)` (`Processor/Resistance.lean` l.67-69).
- **σ in the tex** (`obstruction.tex` l.54-58): "a constant σ>0, depending only on k". The tex also says to choose 0<η<σ (l.81) and defines γ from η. There is no value.
- **η in `manyList_full`**: `Tagged/Reduction.lean` l.31-36, `parameters`, sets `η := s / 15` where s is the σ from `Hard`. So η = σ/15 exactly, which is as non-constructive as σ. The tex's "0<η<σ" is replaced by η = σ/15 in Lean.
- **Threshold w₀ in `manyList_full`** (`Tagged/Reduction.lean` l.349-360). It is `max(W + 3, ...)`.
  - W comes from `hlower.and hparam` (l.354-356). `hlower` is the eventual bound from `Hard`, so W is again existential (no value).
  - `parameters` (l.41) requires w ≥ 5 and w^η ≥ 8^6 · 10^8 = 262144·10^8 ≈ 2.6·10^13, i.e. w ≥ (2.6·10^13)^(1/η). With η = σ/15 this is enormous but explicit in terms of σ.
  - So the w₀ is a function of the unknown σ and of W, and is existential.
- **Consequence for us.** `DistinctLowerBound c η` will be an existential statement: ∃ η > 0, ∃ c > 0 (c = 1/6 as computed in section 3), ∀ᶠ w. We cannot extract numerals for η or w₀ from their tree, so no concrete value should be stated in our project. The only explicit relations are η = σ/15 and the constants above.

## 6. EFFECTIVITY AUDIT (read-only; paths relative to `lean/OAI/LinearAlgebra/MatrixExponent/`)

### 6.1 Chain of lemmas for `∀ᶠ w` and `∃ η` in `manyList_full`

1. `BatchDescent/Hard.lean` l.20-24: `manyList_full F := Tagged.manyList_full (hard F)`. `hard F` is at l.15: `Processor.hard_of_descent (descent fun bad => compilation_of_encoded (encoded bad))`.
2. `Tagged/Reduction.lean` l.349-360: `manyList_full (h : Hard F)`. It unpacks `⟨σ, hs, hlower⟩ := h` (σ and the eventual bound W from `Hard`), then `⟨η, hη, hparam⟩ := parameters hs` and `⟨W, hW⟩ := eventually_atTop.mp (hlower.and hparam)`, and finally `filter_upwards [eventually_ge_atTop (W+3)]`. So w₀ = W+3.
3. `Tagged/Reduction.lean` l.31-43 (`parameters`): `η := s/15`. It takes the filter `w ≥ 5 ∧ w^η ≥ 8^6·10^8`. The rest of the proof then produces k, j with `4^k·4^j·10^8·(w+1)^η ≤ w^s`.
4. `Tagged/Hard.lean` l.11-14: `Hard F := ∃ σ>0, ∀ᶠ w, ∀ m, Net ... → 2^w·w·w^σ ≤ m`. This is where σ and the first eventual threshold are born.
5. `Processor/Resistance.lean` l.67-69: `hard_of_descent (h : Diagonal.Descent F (Cheap F K q)) := hard_of_resists (resists F K q) h`.
6. `Diagonal/Broadcast.lean` l.556-: `hard_of_resists (hr : Resists F L) (hd : Descent F L) : Tagged.Hard F := by by_contra bad`. It then gets `C, α` from `hd bad` (l.558) and `k, δ` from `hr (2*C)` (l.559). It sets `b := α/2`, `J` by `exists_nat_gt ((k+1)/b)` (l.562, so J is an explicit ceiling-type quantity), and `κ := min δ (1/40) / J` (l.565). Then the key step (l.567-568) is `((step κ hκ).and_eventually ((large hα k).and resist)).exists`. This takes a frequent set (∃ᶠ w, from `step`), intersects it with an eventual set, and extracts one witness w. A J-step iteration (l.577-) follows, with a contradiction at the end (`hstop : k+1 < J·b`, l.563).
7. The frequent set comes from `Diagonal/Bounds.lean` l.23-33 (`Descent`): `¬Hard F → ∃ C ≥ 4, ∃ α>0, ∀ κ>0, ∃ᶠ w, ...`. It is proved in `BatchDescent/Encoded.lean` l.82-96 (`descent`), where `C := 4 + 10^12·K` and `α := a/2`, with `K, a` from `Compilation` (`Encoded.lean` l.17-24). The frequency comes from `frequent_tags bad (hp : 0 < a/16)` (`BatchDescent/Dictionary.lean` l.378-384), which is `by_contra!` on `¬Hard`, i.e. `¬Hard` used at exponent ε = a/16.
8. `K, a` come from `compilation_of_encoded` (`BatchDescent/Compilation.lean` l.783-): `Q := c+2, R := Q+2c+10, V := R+c+5, B := 100(1+P.b+V+e)` and the explicit descent step `10^35·(C+1)`, `1/(2B)` (l.796). `Encoded F` comes from `encoded_of_rules` (`BatchDescent/Encoding.lean` l.855), which calls `sequence_recipe ht` (`BatchDescent/Restore/Elect.lean` l.548-): `∃ P K d ...`.
9. `sequence_recipe` uses `gadget_exists` (`Packing/FieldLift.lean` l.414, from `Tensor.six_packets F`, existential `⟨b, c, H, ...⟩`) and `choose_rotor (.inr ht)` (`Packing/Beat.lean` l.202-). `choose_rotor` uses `frequent_tag` (l.183-186): in the `¬Hard` case it takes `A = 1, C = 1` explicitly and uses `¬Hard` at exponent ζ = 1/(b·p), with `b = 131(D+1)(k+1)` and p from `tendsto_pow_atTop_nhds_zero_of_lt_one` (`.exists`, i.e. just some p with ρ^p < 1/4).
10. `Resists` (`Diagonal/Bounds.lean` l.12-18) is proved with `resists F K q` for `K = 50000, q = 2` (`BatchDescent/Encoded.lean` l.83), via `control` (`Processor/Resistance.lean` l.28-62). Its thresholds come from `window`, `dispatch_scale` and `eventually_ge_atTop 200`. These are `∀ᶠ` facts proved by filter manipulation. I did not trace the Lean for them to the end.

### 6.2 (i) Effective in principle?

- **Plain answer: as written, the proof is ineffective** (not extractable by evaluation, because σ, W and the Resists/Descent constants are produced by `obtain` from existentials and by `Filter.Eventually` / `.exists`).
- **It is not a compactness or limit-choice argument.** It is a finite contradiction. `¬Hard` is used at finitely many specific exponents (ζ = 1/(b·p) in the rotor, ε = a/16 in `frequent_tags`, and the final κ = min δ (1/40)/J), and the iteration has an explicit length J. The constants (A=C=1, K, a, δ, k) are existential outputs of earlier lemmas, but the dependency chain is a finite one. Exponent monotonicity ("bad at σ implies bad at larger σ") means one could take σ = the minimum of those finitely many exponents.
- **So an explicit η and w₀ could be extracted with real work**, by unfolding `six_packets`, `gadget_exists`, `window`/`dispatch_scale`/`control`, and every `∀ᶠ` along the chain. Without that work, no value of σ or η or w₀ is available. This is not a ~10-line change, since there are hundreds of files in the chain (309 in the closure).
- **Other existential steps:** p from `tendsto_pow_atTop_nhds_zero_of_lt_one` (`Beat.lean` l.211-213), W from `hlower`, and the `(large hα k)` threshold (`Broadcast.lean` l.527-540, via `isLittleO_rpow_exp_pos_mul_atTop`). These are all explicit-with-work quantities.

### 6.3 (ii) Rough magnitude if extracted

- **η.** η = σ/15 and σ ≤ ζ ≈ 1/(b·p) with `b = 131·(D+1)·(k+1)`, `D = 8^(degreePower^t)` (`Elect.lean` l.554) and `k = 8` (l.553). Even with the minimum D = 8 and p = 1, b ≥ 131·9·9 ≈ 10^4, so σ ≲ 10^-4 and **η ≲ 10^-5**. In reality D = 8^(degreePower^t) is a tower-like quantity in the rotor parameter t, which is existential. So η is probably far smaller than 10^-5 and I cannot bound it from below.
- **w₀.** `parameters` alone needs w^η ≥ 8^6·10^8 ≈ 2.6·10^13, i.e. w ≥ (2.6·10^13)^(1/η) = exp(30.2/η). With η ≤ 10^-5 this is **w₀ ≥ exp(3·10^6) ≈ 10^(1.3·10^6)** (and more with the real D and p). Further, `large` needs w^(k+1) ≤ 2^(w/40) and the gadget's other thresholds. So w₀ is at least 10^(10^6)-sized, and likely much worse (tower-sized in D, t).
- **No useful concrete threshold.** Nothing is concrete at w = 4, 8, 16, and the first w at which the theorem says something is astronomically large.

### 6.4 (iii) What does the t = 1 bound say at w = 4, 8, 16?

- **Nothing non-trivial.** The statement is `N·w^η < m` with `m = v + N` (`Network.lean` l.94). For any η ≲ 10^-5 and w ≤ 16, w^η ≤ 16^(10^-5) ≈ 1.00003, so it asserts only `v > 0.00003·N`. That is trivial, and in any case the theorem is not claimed for these w (∀ᶠ with w₀ ≥ 10^(10^6)).
- **Our bounds, for comparison.**

| w | n keys, k bits | N | sorter 2nk+n−3 | checker (n−1)(4k−3)+(n−2) |
|---|---|---|---|---|
| 4 | 16, 8 | 128 | 269 | 449 |
| 8 | 256, 16 | 4096 | 8445 | 15809 |
| 16 | 65536, 32 | 2^21 = 2097152 | 4259837 | 8257409 |

  The checker row is n−1 comparators of 4k−3 plus n−2 ANDs. Even converted through the lemma of section 2 (m ≤ 3s + 2N + 2), these sit above `N·w^η` for any η that could plausibly come from the theorem. The ratio sorter/N is about 2.1 / 2.1 / 2.03. An η up to about 0.26 (w=16) would still be below our bounds, but the theorem cannot supply such an η. Hence the theorem does not exceed our proved sorter or checker sizes at these w, and it cannot be used to certify them.
- **Net verdict.** The Lean statement is an asymptotic-only existential result (∃ η, ∀ᶠ w) with no explicit parameters in the tree and, by my estimate, a threshold far beyond any w where we compute. It gives no information about concrete sizes such as w ≤ 16.
