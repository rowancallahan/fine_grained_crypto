# OAI_SMALL: can the ported OpenAI proof be adapted to small numbers?

Date 2026-12-20. Read-only study. Nothing in Lean was changed or built.

Marks used on every claim:
- (read: X) = I read it in file X in this repo.
- (OE) = read in `data/external/openai_effective.md`. Its numbers are hand arithmetic by an earlier note. I did not recheck them.
- (computed) = output of `/tmp/claude-0/s/060627261387/scratchpad/oai/calc.py`.
- (inference) = my own reasoning, not checked by machine.
- (memory) = literature fact from memory, not looked up.

Notation. n keys of k bits, N = n·k input bits. OAI shape: n = 2^v, k = 2v.
CHECK(n,k) = (n−1)(4k−3) + (n−2) = 4nk − 2n − 4k + 1 (checker upper bound).
SLB(n,k) = 2nk + n − 3 (proved sorter lower bound).
Paths below are relative to `OAIMin/LinearAlgebra/MatrixExponent/` unless they start with `SortVsCheck/` or `OAIExtMin/`. Line numbers are those of the trimmed copy `OAIMin/`.

## 0. Short answer

- The proof is a speed-up argument against a diagonal (hierarchy) bound. It is not a direct argument about sorting. (read: `BatchDescent/Hard.lean:4-9`, `Diagonal/Bounds.lean:9-34`)
- The blocking link is `hard_of_resists` (`Diagonal/Broadcast.lean:551`) with its input `Descent`, built in `BatchDescent/Encoded.lean:78` (`descent`) from `choose_rotor` (`Packing/Beat.lean:201`) and `sequence_recipe` (`BatchDescent/Restore/Elect.lean:542`).
- That link has no finite form. It is a proof by contradiction over infinitely many scales. (read: `Broadcast.lean:552`, OE §1)
- Even with exponent 1 and every constant set to 1, the outer shell (sorter → distinctness → bound) needs v ≥ 6 for ratio > 1. That is n = 64 keys of 12 bits. (computed, §4)
- With the constants the Lean files actually have, and exponent 1, it needs v ≥ 64. With the real exponent it needs v above a tower. (computed, OE)
- For n ≤ 16, k ≤ 8 the OAI route gives nothing. My odds that any adaptation of it does: under 1% for the core, about 1–2% for the outer shell alone. (inference)

## 1. Map of the proof

Chain, top to bottom. "Loss" is what the link costs in the final bound.

| # | link | file:line | what it does | loss | intrinsic or artefact |
|---|---|---|---|---|---|
| 1 | `sorter_mono` | `SortVsCheck/Monotone.lean:283` | A sorter for (n,k) gives a sorter for (n',k') with n' ≤ n, k' ≤ k, no extra gates. | None in gates. But the bound then depends only on the small shape. Ratio decays like 1/k for fixed n. (read: `OAI_RECHECK.md` §1) | Intrinsic to padding. Wide keys are padding in this proof, not a source of hardness. (inference) |
| 2 | `distinct_of_sorter` | `SortVsCheck/Distinct.lean:210` | DIST ≤ SORT + (n−1)(4k−3) + (n−2). Sort, then AND the adjacent strict comparisons. | Additive, exactly CHECK(n,k) ≈ 4N. (read) | Partly artefact. Adjacent "not equal" is enough on a sorted list. That costs (n−1)(2k−1) + (n−2) ≈ 2N. Some overhead of order N is intrinsic to this reduction. (inference) |
| 3 | `distinct_extra_le`, `sort_check_ratio_of_distinct` | `Distinct.lean:253, 266` | Rounds the overhead to 4N. Gives SORT ≥ c·N·w^η − 4N and CHECK ≤ 4N. | Rounding only. | Artefact, harmless. |
| 4 | `toBCirc`, `net_of_circuit`, `realizes_of_circuit` | `OAIExtMin/Discharge.lean:89`, `OAIExtMin/DistinctCircuit.lean:451, 469` | B2 circuit of size s → trivalent tensor network (`Net`) with m ≤ 4s + 3N. | Factor 4 and additive 3N. With c = 1/8 chosen at `DistinctCircuit.lean:491` and the side condition w^η ≥ 6. (read) | Artefact of the conversion (fan-out copies, tables of arity ≤ 3). But the target model is stronger than circuits: a `Net` can sum over internal wires (`Network.lean:60-72`). So the bound it needs is harder than the Boolean one. (inference) |
| 5 | `cancel`, `tag_of_distinct` | `Tagged/Reduction.lean:125, 177` | A signed sum over 2^(2^w) flag vectors turns a distinctness test on 2^(w+1) rows into a check that B is a permutation of a tagged list A. Cost + 3·t·N. | Additive 3N per list. | The sum is free only in a tensor network. There is no Boolean circuit version of this step. (inference) |
| 6 | `transfer`, `parameters`, `Tagged.manyList_full` | `Tagged/Reduction.lean:274, 28, 346` | Lifts record width and batch size. Uses sorting lifts. | Factor ≤ 10^6·4^k·4^j. η = σ/15. Needs w^η ≥ 8^6·10^8 ≈ 2.6·10^13. (OE items 2–4) | Artefact constants. But the step is "absorb a constant into a power of w", which is asymptotic by design. |
| 7 | `Tagged.Hard` | `Tagged/Hard.lean:11` | Statement: every `Net` verifying one tagged permutation of 2^w records has ≥ 2^w·w·w^σ vertices, for some σ > 0, eventually. | — | This is the real theorem. |
| 8 | **`hard_of_resists`** | `Diagonal/Broadcast.lean:551` | `by_contra bad`. From `Descent` get a shrink factor w^(−α) per round. Iterate J > (k+1)/(α/2) rounds on a tensor U of size N·w^k. End below C·N·d. Contradiction with `Resists`. | Needs J·(α/2) > k+1 with k = 1361 (OE item 7). Needs w^(α/4) ≥ 3 and more (`Broadcast.lean:540`). The scale w is picked by `(Frequently ∧ Eventually).exists` (l.561–562). | **Intrinsic to this proof method.** A finite number of rounds of a small gain must beat a polylog overhead w^1361. Nothing here is a statement at one size. |
| 9 | `Resists`, `resists`, `resists_of_programmable` | `Diagonal/Bounds.lean:12`, `Processor/Resistance.lean:60`, `Diagonal/Broadcast.lean:808` | Diagonal step. Some tensor U with a network of size ≤ N·w^k has no implementation of its d-th power with ≤ C·N·d vertices. Uses a universal processor. | Only a linear bound C·N·d. The polylog w^k (k = 1361) is the processor overhead. Threshold w ≥ 2^n·16n·h with n a cube dimension from a compactness gadget. (OE items 11–14, 22–23) | The linear size of the diagonal bound is intrinsic (it is a counting/hierarchy bound). k = 1361 is an artefact but any universal simulation has some polylog overhead. The gadget constants (`six_site`, `cube_site`, `Spectral/CubeGadget.lean:94, 360`) come from Tychonoff and are not extractable. |
| 10 | `Descent`, `descent` | `Diagonal/Bounds.lean:23`, `BatchDescent/Encoded.lean:78` | If `Hard` fails, every network of size M in [N, N^1.05] has a d-fold power of size ≤ C·d·(M·w^(−α) + exterior). Cheap permutation checking is used as a router to batch copies. | C = 4 + 10^12·K (read: `Encoded.lean:82`). α = a/2. Needs w^(a/16) ≥ C + 1 (read: `Encoded.lean:84-85`). | The 10^12 is an artefact. The need for w^(small) ≥ big constant is the same pattern as link 6. |
| 11 | `compilation_of_encoded`, `encoded` | `BatchDescent/Compilation.lean:775, 859` | Builds the compiler. K = 10^35·(C_enc + 1), a = 1/(2B), B = 100(1 + P.b + V + e). (OE items 6, 16–18) | Exponent a = 1/(2B). | Shape intrinsic to the method, size from link 12. |
| 12 | `sequence_recipe`, `choose_rotor`, `Reduction.subrounds`, `Reduction.iterate` | `BatchDescent/Restore/Elect.lean:542`, `Packing/Beat.lean:201, 311, 329` | Takes one cheap verifier at some scale y₀ (from `¬Hard`, `frequent_tag`, `Beat.lean:182`) and makes a "rotor". Runs t subrounds. Each subround multiplies the constant by `fee K … = K + K² + …` (read: `Beat.lean:320`). | t ≥ 177, so the constant is ≥ 2^(2^175). Hence B ≥ 2^(2^175), η ≤ 10^(−1.4·10^52). (OE §3) | The squaring per subround is an artefact of how costs are composed. OE says the "natural" bound without squaring is about 10^920, still useless. The need for t ≈ 177 comes from K₀ ≈ 9·10^9 and ρ = 1 − 1/(8b₆). Artefact in size, not in kind. |

Where the three bad features come from:

- **Tiny exponent.** Link 12 (constant squared 177 times) feeding a = 1/(2B) in link 11. (OE §3)
- **Tower threshold.** Link 6 and link 10 need w^η ≥ constant, so w ≥ exp(const/η) = exp(14500·B). With B ≥ 2^(2^175) that is 2^2^2^175. (OE §3)
- **No threshold at all (non-effective).** Link 8. `¬Hard` is used at two scales. The second scale must exceed thresholds that depend on the first, and the first (y₀) is unbounded. (OE §1; read: `Broadcast.lean:552, 561`)

## 2. The single blocking link

`OAI.LinearAlgebra.MatrixExponent.Diagonal.hard_of_resists`, file `OAIMin/LinearAlgebra/MatrixExponent/Diagonal/Broadcast.lean:551` (line 556 in `OAI/`, per OE).

- It proves `Tagged.Hard` by contradiction. (read)
- Its quantitative input is `Descent`. The exponent α in `Descent` is 1/(4B), with B from `sequence_recipe` (`BatchDescent/Restore/Elect.lean:542`) through `choose_rotor` (`Packing/Beat.lean:201`). (read + OE)
- If I must name one line for the tiny exponent: the recursion `fee K (P.ratio ^ t) t * K'` in `Reduction.subrounds`, `Packing/Beat.lean:320`. (read; size estimate from OE)

Why it cannot be shrunk by tuning (inference, from constants read above):

- Suppose the exponent were a/16 = 1, which is absurdly generous. `descent` still needs w ≥ C + 1 = 5 + 10^12·K with K = 10^35·(C_enc + 1). So w ≥ 10^47. In the OAI shape w = log₂ n. So n ≥ 2^(10^47).
- Suppose also K = 1. Then w ≥ 10^12, so n ≥ 2^(10^12).
- Suppose also the 10^12 were 1. `hard_of_resists` still needs J·α/2 > k + 1 = 1362 rounds-times-gain, and the diagonal step needs w^(k+1) ≤ 2^(w/40) (OE item 14), so w ≳ 1.4·10^5.
- So the method has three independent asymptotic steps. Removing one leaves the others.

## 3. Ways to shrink it, each with a first test

Status words: DEAD (a computed or read fact rules it out at small sizes), LONG (not ruled out, needs a new theorem), LIVE (a test can be run now).

### 3.1 Replace the hard link by a direct lower bound for distinctness. Status: DEAD for n ≤ 5, LONG for n ≥ 6.

- Keep links 1–2 only. They are explicit and hold for all n ≥ 2, k ≥ 1. (read)
- Then SORT ≥ DIST − E, with E = CHECK (Lean) or E' = (n−1)(2k−1) + (n−2) (adjacent ≠, not in Lean). (read; E' is inference)
- Ratio > 1 needs DIST > CHECK + E. That is 2·CHECK ≈ 8N with the Lean overhead, or ≈ 6N with E'. (computed)
- DIST has a trivial circuit: compare all pairs. Size PAIR = C(n,2)·(2k−1) + C(n,2) − 1. (inference)
- PAIR ≤ CHECK + E' for all n ≤ 5, and PAIR ≤ 2·CHECK for all n ≤ 6 (k = 4) or n ≤ 7 (k ≥ 8). So for those n the route is impossible, not just unproved. (computed)
- At n = 16, k = 8: N = 128, CHECK = 449. Need DIST > 898 (Lean) or > 688 (with E'). PAIR = 1919. So it is not excluded. It needs a proved bound of 5.4 to 7.0 gates per input bit for a one-output function. (computed)
- The best explicit B2 lower bound for any one-output function is about 3.1·N (Li–Yang 2022; before that 3.011·N, Find–Golovnev–Hirsch–Kulikov 2016). (memory) So this needs roughly double the world record, at a fixed small size.
- First test (cheap, decides whether to stop): none needed for n ≤ 5, the computation above settles it. For n ≥ 6: run the repo's gate-elimination tools on DIST(6,3) or DIST(8,3) and see whether any elimination step yields more than 3 gates per input bit. I expect not.

### 3.2 Replace an asymptotic lemma by a finite exhaustive or SAT fact and bootstrap. Status: this is the project's existing main line, not an OAI adaptation.

- The only OAI-side lemma that is finite and useful is `sorter_mono` (link 1). (read)
- The project already has base cell + width step + key step (`README.md`, "Induction structure"). (read)
- There is no finite fact inside links 8–12 to check. They talk about "for every ε, infinitely many w". A SAT instance cannot express them. (inference)
- A finite analogue of `Descent` would say: "if SORT(n,k) ≤ (1+ε)·CHECK(n,k), then some other function f has a circuit smaller than its exact minimum". For this one needs a function f with (a) a cheap reduction to sorting and (b) a known lower bound above CHECK. The known reductions are: checker with tags (`TagReduction.lean`, overhead 2, width +2), distinctness (overhead ≈ CHECK), restriction. None has (b). (read: `OAI_RECHECK.md` §3; inference)
- First test: list every function g with g ≤ SORT(n,k) + small that the repo has (tag checker, MAX, distinctness, 1-bit thresholds). For each, compare its best proved lower bound with CHECK(n,k). If none exceeds CHECK, this idea adds nothing. From what I read, none does.

### 3.3 Change the parameters so the bad link is not needed. Status: DEAD.

- Fixed n, wide keys: the OAI bound does not depend on k, so the certified ratio falls like 1/k. (read: `OAI_RECHECK.md` §1)
- The user's idea "more bits per key should make separation easier, already at 3 keys" does not match this proof. Here the hardness comes from the number of keys. Extra key bits are removed by `sorter_mono`. (read: `Monotone.lean:283`; inference)
- For fixed n no bound of the form N·f(k) with f → ∞ can be true, since SORT(3,k) ≤ 36k − 15. (read: `OAI_RECHECK.md` §2)
- Many short keys (n ≫ 2^k): sorters by counting are cheap there. The OAI shape needs k = 2·log₂ n. (read: `REGIMES.md` §4)

### 3.4 Target "ratio > 1" instead of "ratio unbounded". Status: DEAD below v = 6 even in the ideal case. See §4 for the arithmetic.

- "Ratio > 1" removes the need for growth. It does not remove the need for the bound to beat 2·CHECK ≈ 8N at the distinctness level.
- So it turns "w^η → ∞" into "w^η > 16·CHECK/N ≈ 64" (Lean constants). With η ≤ 10^(−10^52) that is no easier. (computed; OE)

### 3.5 Use the restricted-model ladder in place of the hard link. Status: DEAD as a route to general B2, LIVE as a restricted-model statement.

- `Restricted/Ladder.lean` proves n! ≤ 2^L when whole keys are moved (M3) and gives data cost ≥ k·⌈log₂ n!⌉. (read: `Ladder.lean:226, 271`)
- M3 against CHECK: k·⌈log₂ n!⌉ > CHECK first at n = 31 for k = 8, n = 34 for k = 16, n = 36 for k = 64. At (16, 8): 360 against 449, no separation. (computed)
- M0 (comparator networks, each block ≥ 4k − 1 gates): (4k−1)·⌈log₂ n!⌉ > CHECK for n = 3, 4 with k ≥ 2, n = 8 with k ≥ 3, n = 16 with k ≥ 4. At (16, 8): 1395 against 449. (computed; bound read at `Network.lean:269`)
- So in the comparator-network model, separation with ratio about 3 already holds at n ≤ 16, k ≤ 8. This is proved in Lean in general form. (read: `network_sort_vs_check`, `Network.lean:277`)
- The ladder cannot replace link 8. `slice_route` (`Ladder.lean:409`) shows that once single bits may be copied (M4), 3n − 2 selectors per bit position route anything. The count breaks there. `LADDER.md` concludes that any growth proof beyond M3 is a proof for general B2. (read)
- The OAI proof does not pass through any of these rungs. It never shows that a sorter moves keys. (read: `REGIMES.md` §4)
- First test for a hybrid: take the stored minimum or near-minimum B2 sorters in `data/` for (3,3), (3,4), (4,2). For each, check mechanically whether every output bit is a copy of an input bit selected by control (M4 form). If all stored optimal sorters are M4, state "M4-optimality" as a named open Prop and count selectors per slice exactly at n = 3. If some optimal sorter mixes bits, the hybrid is dead at once.

### 3.6 Use the distinctness reduction with the best known explicit B2 bound. Status: DEAD.

- Best known explicit bounds are about 3.1·N for one output (memory). The route needs more than (CHECK + E)/N, which is 5.4 at (16,8) with the cheaper overhead and tends to 6 (or 8 with the Lean overhead). (computed)
- No bound of that kind is known specifically for element distinctness. (memory, weak)
- The sorter's own direct bound is already 2N + n − 3 with n·k outputs. It is the stronger starting point. (read: `README.md`)

### 3.7 Work in the tensor-network model at small sizes. Status: DEAD.

- The `Net` model allows sums over internal wires. Any Boolean lower bound is at least 1/4 of the `Net` bound minus 3N/4, never more. (read: `DistinctCircuit.lean:469`)
- So a small-size bound proved for `Net` is harder to get and weaker after conversion. (inference)

### 3.8 Cheaper shell constants (pure bookkeeping). Status: LIVE but useless alone.

- Replace `adjLt` by adjacent ≠ in `distinct_of_sorter`: overhead ≈ 2N instead of ≈ 4N. About 50 Lean lines. (inference)
- Tighten `net_of_circuit` from 4s + 3N. Unknown gain, at most a factor 4.
- Effect: the needed w^η drops from 64 to about 27, or to about 6 if the conversion factor were 1. (computed) It changes nothing while η is 10^(−10^52).

## 4. Smallest v for "sorter > checker" at n = 2^v, k = 2v

Setup (read: `Distinct.lean:210`, `DistinctCircuit.lean:469, 489`). Write X for the superlinear factor, X = v^η.
- `Net` bound: m > N·X.
- Conversion: m ≤ 4s + 3N, so DIST ≥ (N·X − 3N)/4.
- Sorter: SORT ≥ DIST − E, E = CHECK.
- Want SORT > CHECK.

Condition on X, four versions (computed):

| version | condition | limit as v → ∞ | at v = 4 (n = 16, k = 8) |
|---|---|---|---|
| (a) Lean as written, c = 1/8 | X > 16·CHECK/N | 64 | 56.1 |
| (b) same reductions, no rounding | X > 3 + 8·CHECK/N | 35 | 31.1 |
| (c) cheaper overhead E' (adjacent ≠) | X > 3 + 4·(CHECK + E')/N | 27 | 24.5 |
| (d) ideal: conversion factor 1, no 3N, overhead E' | X > (CHECK + E')/N | 6 | 5.38 |

Smallest v with v^η > condition (computed):

| η | (a) | (b) | (c) | (d) |
|---|---|---|---|---|
| 1 (the most any proof could give, since AKS sorts in O(N·v)) | 64 | 35 | 27 | 6 |
| 1/15 (best the step η = σ/15 allows if σ = 1) | 1.2·10^27 | 1.4·10^23 | 2.9·10^21 | 4.5·10^11 |
| 10^(−1.4·10^52) (OE lower estimate of the real loss) | above 2^2^2^175 once the other thresholds are counted | same | same | same |

Reading:
- Best case of all, version (d) with η = 1: v = 6. That is n = 64 keys of 12 bits. (computed)
- With the reductions as they are in Lean and η = 1: v = 64. That is n = 2^64 keys of 128 bits. (computed)
- The constant that blocks it is **η**. η = σ/15 (OE item 2), σ = a/16, a = 1/(2B), B ≥ 2^(2^175) (OE §3). So v^η > 64 needs v > 64^(480·B).
- The second blocker is the multiplicative constant in `descent`, C = 4 + 10^12·K with K = 10^35·(…). It forces w ≥ 10^47 even if the exponent were 1. (read: `Encoded.lean:82-85`; K from OE item 6)
- The third blocker is the overhead E = CHECK in `distinct_of_sorter` together with the factor 4 in `net_of_circuit`. These alone move the ideal answer from v = 6 to v = 35.
- All of this is "could conceivably". It assumes a `Net` bound N·v with leading constant 1, which nobody has.

Comparison with the direct bounds on the same shape (computed from the formulas in `README.md`):

| v | n | k | N | CHECK | SLB = 2nk + n − 3 | SLB/CHECK |
|---|---|---|---|---|---|---|
| 2 | 4 | 4 | 16 | 41 | 33 (36 with 2nk + k) | 0.80 (0.88) |
| 3 | 8 | 6 | 48 | 153 | 101 (102) | 0.66 (0.67) |
| 4 | 16 | 8 | 128 | 449 | 269 | 0.60 |
| 6 | 64 | 12 | 768 | 2897 | 1597 | 0.55 |
| 8 | 256 | 16 | 4096 | 15809 | 8445 | 0.53 |
| 12 | 4096 | 24 | 98304 | 384929 | 200701 | 0.52 |

- The direct ratio tends to 1/2. It is above 1 only at (3, k ≤ 4), (4, k ≤ 2) and k = 1 inside n ≤ 16, k ≤ 8, using 2nk + n − 3 and 2nk + k. (computed) The three-key bound 7k − 1 gives (3,3) and ties at (3,4). (read: `README.md`)
- The direct route needs the coefficient of nk to go from 2 to above 4. The OAI route needs the same quantity to go to about 8 at the distinctness level, then loses 4. At small sizes the direct route is strictly closer. (inference)

## 5. Honest verdict for n ≤ 16, k ≤ 8

- The OAI core (links 5–12) cannot give anything at these sizes. It is three stacked asymptotic steps, one of them a proof by contradiction over an unbounded scale. Odds of a small-size result from it: under 1%. (inference)
- The OAI shell (links 1–2) is explicit and already in Lean. To use it one needs DIST(n,k) > CHECK + overhead. That is impossible for n ≤ 5 (computed) and needs 5.4–7 gates per input bit at (16,8), about twice the best known explicit bound (memory). Odds: 1–2%. (inference)
- What the OAI proof does teach for small sizes (inference):
  1. Its hardness source is the number of keys, not the key width. Wide keys are padding. A width-driven separation at 3 keys must come from elsewhere.
  2. Its method is "a cheap sorter would speed up everything". At a fixed size that only helps if some function reducible to sorting has a proved bound above CHECK. None is known.
  3. It never shows that a sorter must route keys. So it does not interact with the M3/M4 breaking point in `LADDER.md`.
- Most promising, in order:
  1. Not an OAI adaptation: the existing direct line (base cell + width step), where the gap is slope 7 against 8 at three keys (`MuxLowerOpen`, read in `README.md`). Rough odds for all k at n = 3: 10–20%. For a uniform result over 4 ≤ n ≤ 16: about 5%. (inference; I did not study that line here)
  2. The M4 hybrid test of §3.5: check whether stored optimal sorters are bit-sliced routers. Cheap to run, and it either kills or sharpens the ladder idea. Odds that it leads to a general-B2 separation: about 3%. Odds that it gives a clean restricted-model theorem (M4 sorter > checker at small n): 30–40%. (inference)
  3. Shell bookkeeping of §3.8, only if someone later supplies a superlinear or ≥ 6N distinctness bound.

## 6. If the same stopping point is reached again

The single hard thing, stated once (inference):

- Every route here ends at the same number: a proved coefficient of N above 4 for the sorter (or above 6–8 for distinctness).
- Counting arguments reach it only when whole keys are the unit (M0–M3).
- Gate elimination reaches 2 (general n) or 7/3 per key bit (n = 3).
- The OAI proof reaches it only "eventually", by a speed-up contradiction, with no finite content.
- The gap between these is exactly: shared gates that serve several bit positions or several keys at once. Nothing read here bounds how much such sharing can save at a fixed size.
