# Technique map of openai/math `manyList_full` (read-only; paths relative to `lean/OAI/LinearAlgebra/MatrixExponent/`)

**Blunt summary.** The proof is an asymptotic *self-reduction (descent)*. It does not use counting, rank or restriction lower bounds. Its only lower-bound engine is the hypothesis `¬Hard` turned into a contradiction through a chain of simulations. Nothing in it yields an exact or explicit constant, and nothing transfers to "≥ 4 gates per input bit at small n". The only small-size computation available is a plain flattening rank. I computed it, and it is far too weak (it gives a handful of wires, not 4 per bit).

## Steps

1. **Seed / reduction to tags**, `Tagged/Reduction.lean` l.160-197, 277-353 (`tag_of_distinct`, `transfer`, `manyList_full`).
   - *Proves:* a network for t-fold distinctness over `w+1` bits gives a network for "verify one permutation" (`Tagged/Tags.lean` l.108, `tag`), with `m + 3·t·listBits` overhead. Batch sizes are handled by choosing `k, j` from `parameters` (l.31-36).
   - *Type:* a reduction (gadget cost accounting), not a lower-bound argument.
   - *Small-size analogue:* the overhead 3·t·listBits per list is the same order as the quantity we want to beat, so the reduction is too lossy for our purposes.
2. **`Tagged.Hard`**, `Tagged/Hard.lean` l.11-14.
   - *Proves (hypothesis):* every network for the tag tensor has `m ≥ 2^w·w·w^σ`. This is the thing to be shown. It is the "verifying one permutation costs ω(n log n)" statement (n = 2^w). It is **not proved directly**: it is obtained by contradiction in step 6.
3. **`Descent`**, `Diagonal/Bounds.lean` l.23-33, proved in `BatchDescent/Encoded.lean` l.82-96, `BatchDescent/Compilation.lean` l.783-, `BatchDescent/Encoding.lean` l.855-.
   - *Proves:* if `Hard` fails, any network `U` of size `M ≤ N^1.05` can be rewritten, for `d ≤ N^κ` copies, with cost `m ≤ d(M·w^(-α) + (wd)·w^(α/4))`, i.e. a polylog-factor saving per round, inside a restricted class "Wide ... Allowed".
   - *Type:* **simulation / compilation (volume-style)** argument, using a circuit-like gadget family and a `¬Hard` family of small tag networks to compress. Not rank, not counting.
   - *Small-size analogue:* none. The saving is `w^(-α)` with tiny α and a threshold w ≥ 10^(10^6) (see the effectivity section of `openai_distinct.md`).
4. **`Resists`**, `Diagonal/Bounds.lean` l.12-18, proved by `Processor/Resistance.lean` l.67 (via `control`, l.28).
   - *Proves:* the explicit family of size `N·w^k` cannot be simulated cheaply by a "Wide" network with `C·N·d` budget. This is the lower-bound side.
   - *Type:* a **counting / information argument on the processor's size** ("one processor works for every replacement of the prescribed size", l.7-9): a network of bounded size has too few possible behaviours (literal codes) to implement every needed replacement. This is a counting argument over table assignments.
   - *Small-size analogue:* counting of tables is exact in principle, but the claim needs ≥ `2^(N)` assignments and large N to beat the processor overhead (`K = 50000`, `q = 2`, `Cheap`, `Processor/Labels.lean` l.135).
5. **`hard_of_resists`**, `Diagonal/Broadcast.lean` l.556-.
   - *Proves:* combining Descent (saving per round) with Resists (a floor per round) over `J` rounds contradicts the saving: `k+1 < J·b`. Pure bookkeeping of exponents (κ = min δ (1/40)/J).
   - *Type:* **iteration / potential argument** (volume shrinks by `w^(-α)` per round; lower bound can't shrink forever).
6. **Rotor / gadget**, `Packing/Beat.lean` l.183-218 (`frequent_tag`, `choose_rotor`), `Packing/FieldLift.lean` l.414 (`gadget_exists` from `Tensor.six_packets`), `BatchDescent/Restore/Elect.lean` l.548 (`sequence_recipe`).
   - *Proves:* from `¬Hard` (or a wide tag) one builds cheap "rotor" subnetworks of size `c·2^y·w` that routes/relabels a polynomial payload, which powers the compilation in step 3.
   - *Type:* a **construction / restriction-like** device (gadgets via six packets of a tensor). Existential.
7. **Processor / Broadcast scales**, `Processor/*.lean` (e.g. `Resistance.lean`, `Labels.lean`), `Diagonal/Broadcast.lean` l.12-60 (`Scales`: `r^k ≤ l`, `1024·l ≤ N`, ...).
   - *Proves:* a universal programmable processor fits inside a network of size `N·polylog`, with explicit but huge constants (1024, 64, 4, 52, 2048 ...).
   - *Type:* **volume / layout** accounting. The constants are explicit, but the regime is N ≥ r^(8k) with `r ≥ 6144`.
8. **Upper-bound side (explicit, and the only part usable at small size):** `Batcher.lean` (sorting network as `DNet`), `Distinctness.lean` (`seed_size`: `m ≤ 2000·N·w^2`), and `Install/Weight.lean` (`BNet`, `Depends.bnet` cost `card I + localCost R · card J`). These are upper bounds only.

## Reusable at small n, w?

- **No per-bit gate lower bound is available.** There is no step whose conclusion is an explicit constant like "≥ 4 per bit". Every lower-bound conclusion is `w^σ` with unknown σ (and σ/15 for η) after thresholds of at least 10^(10^6) in w. The `∃ᶠ`/`∀ᶠ` structure cannot be specialised to w = 2..4.
- **Counting (step 4) is the only exact-ish ingredient**, but the processor overhead K = 50000 swamps anything at tiny sizes.
- **Rank/volume computation, done by me.** The simplest tensor quantity is the flattening rank of the distinctness indicator `D_w` on `n` words of `k` bits. A network vertex is a ≤ 3-bit table, so a cut of the network with `r` wires gives flattening rank ≤ 2^r, hence (number of cut wires) ≥ log2(rank). Script: `/tmp/claude-0/s/601994350410/scratchpad/calc/rk.py` (my own script, run with `python3 -I`, over Q, GF(2), GF(3), all bipartitions of the input bits):
  - **2 words × 2 bits (4 inputs):** every bipartition has rank 4 over Q and GF(2), and 3 over GF(3) (the word-cut matrix is J−I on 4×4, rank 4 over Q and F2, rank 3 mod 3). So at least log2 4 = 2 wires cross any cut; for a 2|2 cut this is trivial (any 4-input function with 2 outputs from each side needs ≥ 2 wires). It implies no more than ≈ 2 wires and says nothing like SORT(2,2) = 9 or CHECK(2,2) = 5.
  - **3 words × 1 bit and 4 words × 1 bit:** `D` is identically 0 (pigeonhole), rank 0. Useless.
  - **3 words × 2 bits (6 inputs):** max flattening rank 8 over Q and GF(3), only 5 over GF(2). So the rank bound depends on the field and is at best 2^3, i.e. 3 wires across a 3|3 cut. For gate counts that yields about "≥ 3 + a few", vs our distinctness circuit sizes (≈ SORT + CHECK, tens of gates).
  - Cut-rank can only give `s ≥ c·(#cut wires)`, and the max cut-rank here is bounded by the smaller side's input bits, so at best about 1 gate per input bit, below our 4 per bit. This is the generic limitation of rank/cut arguments for B2 circuits (linear bounds with small constants, never 4 per bit of a sorter).
- **Conclusion.** Nothing in their proof gives a finite, effective per-key bound above 4 gates per added bit. The one thing that transfers is the *definition* (trivalent-network size, `Net`) and the lemma of section 2 of `openai_distinct.md` (circuit → network, `m ≤ 3s + 2N + 2`), which is useful only for citing their asymptotic theorem, not for exact small-size gate counts.

## Buckets hypothesis (a): where does word length 2w enter? (from their proof; read-only)

**Short answer.** The word length 2w is not a "buckets ≥ n²" threshold that their hardness argument needs. It is the exact width of the record `(flag, index, payload)` that the reduction from permutation verification to distinctness packs into one word. The hardness itself is proved for permutation verification (`Tagged.Hard`), never for distinctness directly. Nothing in the tree covers distinctness at w + c or (1+ε)w bits. Below is what the reduction forces, not a proved theorem.

**Where 2w appears (file:line).**
1. `Network.lean` l.85-87 (`lists`, `word (2*w)`) and `ListBounds.lean` l.13-14 (`listBits w = 2·w·2^w`). These are definitions only.
2. `Tagged/Reduction.lean` l.150-200 (`tag_of_distinct`; 14 `listBits`/`word (2*..)` hits in the file). At l.181-183, `Rewire.exists_of_width` identifies `pair .bit (row w (word (w+1)))` with `word (2*(w+1))`, with width `1 + w + (w+1) = 2(w+1)` checked by `omega`. So the word is 1 flag bit + w index bits + (w+1) payload bits.
3. The index bits come from `Tagged/Tags.lean` l.76-94 (`indices`, `label`, `label_nodup`): the proposed output rows are labelled with their own addresses, which makes that half of the list duplicate-free by construction (`nodup_zipRows`, l.67-80). The flag and signed sum (`sign`, l.19-22; `prepare_comp`, `Reduction.lean` l.169-178) are an inclusion-exclusion turning "B is a permutation of A" into distinctness values, at overhead `3·t·listBits`. The binding constraint is `Function.Injective (Function.uncurry E)` (l.171): the (flag, index, payload) encoding must be injective, which needs `1 + w + payload` bits.
4. `Tagged.Hard` (`Tagged/Hard.lean` l.11-14) is about `tag F w (word w)`: a w-bit payload at n = 2^w rows ("only square payloads at powers of two are required", l.9).

**Would w + c or (1+ε)w bits suffice?**
- *For their reduction:* no. The index (w bits) makes the B side duplicate-free and the payload (w bits) is what makes it the full permutation problem. A c-bit payload turns it into a multiset equality over 2^c values, which is a different, histogram-type problem. The word stays ≈ 2w, so buckets ≈ 4n², not 2^c·n.
- *For (1+ε)w:* nothing in the tree. A hashed or padded index would be a new argument, and I found none.
- The descent and resistance steps (steps 3-5 of the map) never mention word width. The buckets count enters only through the reduction in item 2 and the n = 2^w indexing.

**Exactly w bits (buckets = n)?** Their file never treats distinctness at w bits, and the injectivity condition in item 3 fails there, so the reduction breaks. That says nothing about the truth for that case. The claim that "permutation of all values is cheap by counting" is neither supported nor contradicted by their tree, and I would not rely on it for circuits. Also, their hard statement is a w^σ super-linear factor over input length (about 3nw input bits, bound `2^w·w·w^σ`), not a buckets phenomenon.

## Buckets hypothesis (b), (c): data

See `sort_vs_check/data/machine/buckets.md` (written by the lead). Summary as reported by the lead:
- Within n ≤ 16, the best construction switches from bucket/counting to networks exactly at 2^w ≥ n.
- Non-comparison (bucket/counting) tricks win in every cell with buckets/n ≤ 0.89 and in none with buckets/n ≥ 1.
- Exact data exist only for (2,1), (3,1), (2,2), with (3,2) partial. No proved-margin jump is visible at the boundary.

## Central idea (why superlinear at all)

Read-only reading of `Diagonal/Broadcast.lean` l.556-667 (`hard_of_resists`), `Diagonal/Bounds.lean` l.12-33 (`Resists`, `Descent`), and `BatchDescent/Encoded.lean` l.82-96. Paths are relative to `lean/OAI/LinearAlgebra/MatrixExponent/`.

**The mechanism is a bootstrapping contradiction: self-reduction (descent) against a counting floor. It is not any one of the four candidates alone.**
1. Assume `Hard` fails: permutation verification (tag tensor) has networks of size `N·w^(1+ε)` for every ε>0, infinitely often (`frequent_tags`, `BatchDescent/Dictionary.lean` l.378-384).
2. **Descent** (`Bounds.lean` l.23-33, proved `Encoded.lean` l.82-96): using such a cheap verifier as a routing/sorting gadget, any network `U` of size `M ≤ N^1.05` can be re-implemented, in a restricted "Wide" form on `d` simultaneous copies, with cost `≤ d·(M·w^(-α) + wd·w^(α/4))`. That is a polylog saving factor `w^(-α)` on the bulk term `M`.
3. **Batch amortisation is what makes the saving repeatable.** The exterior-bit term `wd·w^(α/4)` is paid per copy, but the copies are batched (`t` copies, `power U t`, `copies`), so after each round the new network is again of the form "t·N·(something)" and can be fed back (`Broadcast.lean` l.577-640, `iterate`: `u + t·N ≤ t·N·w^(k+1-j·b)`, with `hl : t·N ≤ M·w^(-α)` at l.620-632).
4. **Resists** (`Bounds.lean` l.12-18, `Processor/Resistance.lean` l.67): a fixed cheap family `U` (size `≤ N·w^k`) cannot be implemented in Wide form for any `d ≤ N^δ` at cost `≤ C·N·d`. This is a *linear floor per copy*, a counting/information bound on a bounded-size processor.
5. After `J` rounds (`J > (k+1)/b`, `b = α/2`, l.562-563) the descent has pushed the cost per copy below `N` (exponent `k+1 - J·b < 0`), contradicting the linear floor of step 4 (`hl`, `hstop` l.563, final contradiction after l.640).
6. So the superlinearity is "no polylog saving can repeat forever against a linear floor": cost `N·w^σ` is forced because each round's `w^(-α)` saving would otherwise accumulate to below `N`. The threshold `σ` and the exponent η = σ/15 come from this exponent bookkeeping (`Tagged/Reduction.lean` l.31-36).
7. In plain terms: counting gives only linear; the repeated compression (descent) turns "any polylog saving" into "arbitrarily large saving", which counting forbids. Batch amortisation keeps the exterior overhead from eating the saving.

**Smallest self-contained sub-closure carrying the mechanism** (my own import scan, no repo code run).
- The abstract theorem `hard_of_resists (hr : Resists F L) (hd : Descent F L) : Tagged.Hard F` (Broadcast l.556-667, plus helpers `large` l.527-540 and `join` l.517) needs only the definitions of `Resists`/`Descent`. Their import closure (`Diagonal/Bounds.lean`) is **8 files, 798 lines**: `Diagonal/Bounds` 36, `Diagram/Wide` 323, `FunctionNetwork` 119, `ListBounds` 34, `Network` 96, `Shaving/Defs` 61, `Tagged/Hard` 16, `Tagged/Tags` 113. Imports outside it: Mathlib only.
- Add roughly 150 lines of the proof from Broadcast.lean (l.517-667). This is my estimate: I did not verify that those lines use nothing from the rest of that file's imports (`Replay`, `Fixing`, `TemplateSize`, `Transcript/Seats`, ...), so a port may need a few extra lemmas. Importing the whole `Diagonal/Broadcast.lean` instead costs **68 files / 16,782 lines** (it pulls in 9 `TensorSpectrum`-type and other unrelated files through `Tagged/Reduction`).
- **This core is only the contradiction step.** It takes `Resists` and `Descent` as hypotheses. Discharging them costs far more: `Processor/Resistance.lean` (Resists) closure **98 files / 30,254 lines**, and `BatchDescent/Encoded.lean` (Descent) closure **163 files / 67,874 lines**. The full `manyList_full` closure is 309 files / 168,333 lines.
- **Verdict:** porting the ~950-line core to see the mechanism is cheap, but it contains no quantitative content by itself (it is exponent bookkeeping), and the two hypotheses it needs are exactly where all the real work, and all the non-explicit constants, live.
