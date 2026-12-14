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
