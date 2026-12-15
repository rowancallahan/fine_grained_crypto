# ADVERSARY report: trying to break ISOLATION (I), KEY (II), LAYER (III), PARTS (IV)

Verdict: no counterexample. Every verified sorter loses at least 1.7x the target under every fixing family. The
closest approaches are in section 4. The necessary condition for any counterexample (section 2.1) is that all 2n
restricted images be bloated sorters. I found no sorter within +50% of the best known size that does this.

Scratch (not in repo): `/tmp/claude-0/s/060627261387/scratchpad/adv/`
- `advlib.py`: exact fixings (iota, key, layer), syntactic loss, semantic loss as dce, greedy and exact.
- `sa.py`, `sa2.py`, `sa3.py`: annealers.
- `designs.py`, `deadsplit.py`, `deadtype.py`, `allfam.py`, `final_tab.py`, `consist.py`, `compress.py`, `indep.py`: design generators, analysis, consistency checks, independent verifier.

Definitions are those of `verify_sl.py`, `semantic.py` and `isolation.py`: classes up to complement; trivial means const0 or a free variable.
- syn = N(S) − N(S|ρ).
- sem = N(S) − M, where M is the **exact** minimum closed sub-family computing the residual. M comes from a weighted MaxSAT (pysat RC2) over gate selections. dce, greedy and exact coincided on every circuit below.
- Every circuit was checked to be a sorter on all 2^(nw) inputs. The reported circuits were also re-simulated by a separate gate-level script (`indep.py`).
- My `advlib` reproduces the repo numbers. Examples: plain_3_2 gives key 22 and iota 30 (the repo table has these); `adv_sem_3_2_best` gives iota 23–24 (the repo table has 23/24).

## 1. Consistency of each conjecture's range with known upper bounds

Sources: `data/machine/bounds.json` ([lb, ub] per cell) and `tricks_table.md` / `tricks.md` for slopes.

Reading the table:
- Needs come from iterating each step down a chain to the best lower bound (lb) at the base cell.
- ub/need is how much room the best known sorter leaves.
- "OK" means ub ≥ need. Nothing is impossible anywhere in the available data.

| conjecture | need (chain to base) | cells checked | min ub/need | verdict |
|---|---|---|---|---|
| (I) 4w+4n−10 per peel | SORT(n,w) ≥ lb(m,v) + Σ(4v'+4m'−10) down to the base | all cells of bounds.json with n ≥ 3, w ≥ 2 | 2.25 at (3,2) and (4,2); 2.35 at (3,3); 2.78 at (4,4); 4.73 at (8,8) | OK |
| (II) 4w−2 per key | SORT(n,w) ≥ lb(2,w) + (n−2)(4w−2) | n = 3..20, w = 1..8 | 1.50 at (3,1); 1.8 at (3,2) | OK. With 5w−8 per key: min 2.45 at (3,2), 3.0 at (3,3), ≥ 3.8 at (5,8) |
| (III) > 4(n−1) per layer | SORT(n,w) ≥ lb(n,w−1) + 4n−3 | n = 3,4,5,8, w = 2..8 | 1.80 at (3,2); 1.96 at (4,2); 2.57 at (3,3) | OK for w ≥ 2 |

Details that matter:

1. **(I) and (III) at w = 1.**
   - (I) at w = 1 has an empty residual, so loss = N(S). It reads SORT(n,1) ≥ 4n−6.
   - This is tight at the exact cells: SORT(3,1) = 6 and SORT(4,1) = 10.
   - For n ≥ 5 it is undecided: n = 5 has [12,16] against need 14, and n = 16 has [44,86] against need 58.
   - It needs a value above the proved 3n−3 and below ≈ 5n, so it is a new 1-bit sorting conjecture.
   - (III) at w = 1 is false: SORT(3,1) = 6, but loss > 8 would be needed.
   - So the range of (I) and (III) is w ≥ 2, and (I) is safe only for w ≥ 2 with a non-empty residual.
2. **Iterating (I) all the way to w = 0 (any n > w).** This gives SORT(n,w) ≥ 4nw − 6w.
   - It exceeds the constructed checker 4nw − 4w − 2n + 1 exactly when n > w, by 2n−2w−1.
   - Best known sorter versus this bound:

     | cell | ub | bound | ratio |
     |---|---|---|---|
     | (5,2) | 68 | 28 | 2.4 |
     | (8,2) | 134 | 52 | 2.6 |
     | (16,2) | 322 | 116 | 2.8 |
     | (16,3) | 858 | 174 | 4.9 |
     | (n,1) | 86 at n = 16 | 4n−6 | 1.5 at n = 16 |
3. **The ISOLATION chain along the diagonal.** The chain (n,n) → (2,2) with base SORT(2,2) = 9 gives checker(n,n) + 4 exactly: 23, 45, 75, 113 and 213 at n = 3, 4, 5, 6, 8.

   | cell | best known ub | ub / chain | ub / checker |
   |---|---|---|---|
   | (3,3) | 54 (51 found here, section 4) | 2.35 | 2.84 |
   | (4,4) | 125 | 2.78 | 3.05 |
   | (5,5) | 288 | 3.84 | |
   | (6,6) | 468 | 4.14 | |
   | (8,8) | 1007 | 4.73 | 4.82 |

   - (5,5) and (6,6) are not in bounds.json. They are Batcher-type network values: 9 and 12 comparators times (7w−3).
   - So along the diagonal the checker-rate accumulation is always below the best sorter, by a factor of at least 2.35, rising roughly like log n.
4. **Counting sorters, w fixed and n ≫ 2^w** (slopes s(w) = per-key cost, from tricks.md: c_w·2^w ≈ 25, 65, 149, 317, 659 for w = 2..6, and about 5 for w = 1).
   - Single-step (I) demands s(w) − s(w−1) ≥ 4 + O(1/n). The data give 20, 40, 84, … so there is slack of 5x or more. There is no inconsistency, even though the target grows like 4n per peel: the loss of a peel is the whole top layer of all n keys, about (s(w)−s(w−1))·n.
   - (II) demands s(w) ≥ 4w−2. The data give 5, 25, 65, 149 against 2, 6, 10, 14, so 2.5x to 10x slack.
   - The proved slopes are 2w+1 (so 5 at w = 2, below 6). Hence (II) at w = 2 is genuinely open and equivalent to SORT(n,2) ≥ 6n − O(1).
5. **The log form fails for n ≫ 2^w, as expected.**
   - The per-key slope is a constant s(w) independent of n.
   - So "a·w·log₂ n per key" is consistent with constructions only for n ≤ 2^(s(w)/(a·w)).
   - With a = 4 this gives n ≤ 2.4 (w = 1), 8.7 (w = 2), 42 (w = 3), 635 (w = 4), 6·10⁴ (w = 5).
   - With a = 5 and w = 4 it gives n ≤ 177.
   - For w ≥ 16 and n ≤ 512 (the project's allowance) it is consistent by a huge margin. It must NOT be claimed for w ≲ log n.
   - The linear form a·w − K is consistent everywhere as long as a·w ≲ s(w) (a up to 2.5 at w = 1, and up to 12 at w = 2 with the current s(2) ≈ 25).
6. **(IV) PARTS.** r := SORT − CHECK is bounded by r ≤ ub_sort − lb_check.
   - At n = 16 this gives r/(nw) ≤ 4.4, 9.1, 16.9, 22.5, 25.1 for w = 1, 2, 3, 4, 8.
   - So r = c·n·w is consistent for c ≲ 4.4 at w = 1 and larger for larger w. The "ratio ≥ 1 + c/4" form needs c ≤ 4(ub/checker − 1) = 7.9, 10.5, 19, 26.
   - The false "− O(1) sharing" form is already refuted at w = 1 (sharing ≈ 2n−3).
   - I found no range where (IV) in the form "r linear in n" is impossible. At w = 1 it is borderline for c·w > 4.4.

## 2. Designs tried and why

### 2.1 Necessary condition (analytic)

Loss ≤ N(S) − SORT(n−1,w−1) for every fixing, because M ≥ SORT(n−1,w−1). An adversary therefore needs, for **all 2n** restrictions at once, an inflated residual:

| cell | N (best known) | target | needed M ≥ N − target + 1 | SORT(n−1,w−1) | needed inflation |
|---|---|---|---|---|---|
| (3,2) | 27 | 10 | 18 | 2 (exact) | 9x |
| (3,2) at +50% | 40 | 10 | 31 | 2 | 15x |
| (3,3) | 54 | 14 | 41 | 9 (exact) | 4.6x |
| (3,3) at +50% | 81 | 14 | 68 | 9 | 7.6x |
| (4,2) | 45 | 14 | 32 | 6 (exact) | 5.3x |
| (4,2) at +50% | 67 | 14 | 54 | 6 | 9x |
| (4,3) | 90 | 18 | 73 | ≤ 27 | ≥ 2.7x |
| (3,4) | 75 | 18 | 58 | ≤ 18 | ≥ 3.2x |
| (4,4) | 125 | 22 | 104 | ≤ 51 | ≥ 2.0x |

- Natural circuits have M ≈ 3 (at (3,2)) or M ≈ 12 (at (3,3)), nowhere near this.
- The 2n restricted subcubes (top-bit patterns with a single 0 or a single 1) are pairwise disjoint. At (3,2) they cover 48 of the 64 points, so a circuit cannot "specialise" one mode and reuse it.

### 2.2 Anatomy of the dead set (`deadsplit.py`, `deadtype.py`)

Per-fixing split of the dead classes under iota:

| circuit | N | const | wire | dup | sem-dead (not syn-dead) | total loss |
|---|---|---|---|---|---|---|
| machine (3,2) | 27 | 14 | 8 | 0 | 2 | 24 |
| machine (3,3) | 54 | 17 | 8 | 5 | 12 | 42 |
| bzfam masked (3,3) | 639 | 9 | 5 | 31 | ≈150 | 45 (syn) / 194 (sem) |

- 12 of the 27 classes at (3,2) are functions of the n top bits alone ("pure top"), against SORT(3,1) = 6. These can only be saved by masking them with low-bit functions.
- In the masked 639-class family (3,3), the syntactic dead set is 3 top outputs, 3–4 rank-0 low outputs, 3 first readers of the top variables, and about 26 "other".
- Most of the "other" are **dup-merges**: masks restricted from different gates coincide on the 2^(n(w−1)) free points.

### 2.3 Designs

| design | what it tries | result |
|---|---|---|
| ripple compare-exchange networks (3 and 5 comparators), `designs.py` | baseline, key paths go through ≥ 2 comparators | loses a full comparator per decided path |
| rank-route: all C(n,2) comparisons, one-hot ranks, AND-OR routing | removing key k frees n−1 comparisons | N = 60 / 87 / 138; loss 57 / 70 / 125 at (3,2) / (3,3) / (4,2); the worst design |
| transitivity / XOR-difference sharing (d_ij = d_ik ⊕ d_jk) | reuse the compare chain of k for the pair (i,j) | not buildable symmetrically. A shared triangle d_01, d_02, d_12 = d_01 ⊕ d_02 keeps d_01, d_02 alive only for k = 0; for k = 1, 2 the cheap direct derivation exists, so exact M ignores the shared class. Every class needs a unique derivation, i.e. masking. |
| counting / bucket (machine circuits, n = 5, 6, 8, w = 2) | per-key cost constant in n, so test (I) and (II) at n ≫ 2^w | iota loss 56 / 74 / 107 against targets 18 / 22 / 30 (3.1x, 3.4x, 3.6x); key loss min 13, max 16–25 against 6; the ratio does not shrink with n |
| local search with iota objective (max over the 2n fixings of exact-dce loss) | from the best machine sorter, ls_3_2_s0 and plain; N capped at +50% | no improvement over N − 3; the minimum reached is just a smaller N |
| local search, syntactic objective | same | (3,2) 23, (3,3) 32 (no improvement) |
| local search, layer objective (min over j of max over c) | the correct (III) adversary objective | (3,3) 15 (new, N = 51); (3,2) 18, (4,2) 30 (no improvement) |

The annealer is a random move set (insert, delete-and-rewire, change op, rewire, 45k–80k iterations per run). It only ever lowers loss by lowering N. It never discovers function-preserving masks, because every class and every derivation must be unique.

Masking gadgets analysed by hand:
- **Uniform mask.** Replace every wire g by g ⊕ L for a single low-bit function L. Every gate that becomes constant under ρ becomes the class {L ⊕ c}, and all of them collapse into one class. This does not reduce loss.
- **Distinct masks per wire.** XOR-linear gates carry them for free. A masked AND costs about 4 gates (a∧b ⊕ m = uv ⊕ m(u⊕v)). Everything then stays alive, but N grows by about 4x. This is the 10–30x overhead of the stored adversaries.
- Per-wire masks that keep all 2n restrictions bloated need a mask pool larger than the free-variable space, which creates dup-merges at small cells. TWOSIDED reported that (2,3) fails with "mask pool exhausted".

## 3. Verified circuits

All sorters, all 2^(nw) inputs, M exact. Each cell lists max over fixings of syn / sem (target in the column), and "min" is the min over fixings of sem.

| circuit | cell | N | iota max syn / sem (min sem) | target | key max syn / sem (min sem) | target | layer min_j max_c syn / sem | target ≥ |
|---|---|---|---|---|---|---|---|---|
| best machine | (3,2) | 27 | 23 / 24 (24) | 10 | 18 / 18 (18) | 6 | 15 / 18 | 9 |
| SA-iota from ls_3_2_s0 | (3,2) | 28 | 22 / 24 (21) | 10 | 18 / 18 (18) | 6 | 16 / 17 | 9 |
| adv_sem_3_2_best | (3,2) | 27 | 23 / 24 (23) | 10 | 15 / 18 (18) | 6 | 17 / 17 | 9 |
| ls_3_2_s0 | (3,2) | 30 | 24 / 26 (22) | 10 | 19 / 20 (19) | 6 | 18 / 18 | 9 |
| ripple net (mine) | (3,2) | 33 | 27 / 30 (30) | 10 | 22 / 22 (22) | 6 | 21 / 24 | 9 |
| rank-route (mine) | (3,2) | 60 | 55 / 57 (57) | 10 | 43 / 43 (27) | 6 | 41 / 47 | 9 |
| two_3_2_42 (masked) | (3,2) | 437 | 406 / 435 (412) | 10 | 356 / 397 (40) | 6 | 371 / 414 | 9 |
| SA-layer | (3,2) | 27 | 23 / 24 (24) | 10 | 18 / 18 (18) | 6 | 15 / 18 | 9 |
| best machine | (4,2) | 45 | 34 / 36 (36) | 14 | 18 / 18 (18) | 6 | 25 / 30 | 13 |
| adv_sem_4_2_best | (4,2) | 50 | 36 / 38 (38) | 14 | 20 / 20 (20) | 6 | 28 / 30 | 13 |
| ripple net (mine) | (4,2) | 55 | 39 / 46 (46) | 14 | 22 / 22 (22) | 6 | 35 / 40 | 13 |
| best machine | (3,3) | 54 | 32 / 42 (42) | 14 | 36 / 36 (36) | 10 | 18 / 18 | 9 |
| SA-iota (3,3) | (3,3) | 51 | 32 / 40 (40) | 14 | 34 / 34 (34) | 10 | 15 / 15 | 9 |
| ripple net (mine) | (3,3) | 54 | 36 / 43 (43) | 14 | 36 / 36 (36) | 10 | 21 / 21 | 9 |
| rank-route (mine) | (3,3) | 87 | 60 / 70 (70) | 14 | 60 / 60 (38) | 10 | 24 / 27 | 9 |
| SA-layer (3,3) | (3,3) | 51 | 32 / 40 (40) | 14 | 34 / 34 (34) | 10 | **15 / 15** | 9 |
| bzfam masked 3_3_2 | (3,3) | 639 | 46 / 362 (194) | 14 | 326 / 508 (366) | 10 | 27 / 129 | 9 |
| best machine | (4,3) | 90 | 42 / 54 (54) | 18 | 36 / 36 (36) | 10 | 30 / 30 | 13 |
| best machine | (5,3) | 162 | 82 / 102 (90) | 22 | 67 / 72 (54) | 10 | 54 / 54 | 17 |
| best machine | (3,4) | 75 | 39 / 56 (56) | 18 | 50 / 50 (50) | 14 | 18 / 18 | 9 |
| best machine | (4,4) | 125 | 48 / 68 (68) | 22 | 50 / 50 (50) | 14 | 30 / 30 | 13 |
| bucket | (5,2) | 68 | 56 / 56 (55) | 18 | 16 / 16 (13) | 6 | 52 / 52 | 17 |
| bucket | (6,2) | 90 | 74 / 74 (71) | 22 | 22 / 22 (13) | 6 | 68 / 68 | 21 |
| bucket | (8,2) | 134 | 107 / 107 (103) | 30 | 25 / 25 (13) | 6 | 100 / 100 | 29 |

Other stored families (N = 27–55, iota max sem/target): (3,2) 24/10, (3,3) 40–45/14, (4,2) 35–46/14, (4,3) 57–59/18.
- Only masked families with N ≥ 318 get syntactic iota loss below 2.5x at all, and those lose 10–40x in size. The best is bzfam sorter_3_3_2, with syn 32–46 against target 14 at N = 639 (2.3–3.3x).
- The remaining stored masked families lose 300+.

By-product: a **51-gate (3,3) sorter** (the repo's best known is 54), from the iota annealer started at the 54-gate machine sorter. It was independently re-simulated on all 512 inputs. Wires x_{i,j} are inputs (key i, bit j, j = 0 MSB). Outputs by rank and bit are g26, g29, g32 (rank 0), g43, g46, ¬g49 (rank 1), ¬g44, g47, ¬g50 (rank 2).
```
g0=XOR(x1.0,x0.0); g1=XOR(x0.2,x1.2); g2=XOR(x0.1,x1.1); g3=XNOR(x1.1,x1.2); g4=OR(g2,g3); g5=XOR(x1.1,g4); g6=XOR(x1.0,g5); g7=OR(g0,g6); g8=XOR(x1.0,g7); g9=AND(x0.0,x1.0); g10=OR(x0.0,g0); g11=AND(g2,g8); g12=XOR(x0.1,g11); g13=XOR(x1.1,g11); g14=AND(g1,g8); g15=XOR(x0.2,g14); g16=XOR(x1.2,g14); g17=XOR(x2.2,g15); g18=XOR(x2.1,g12); g19=XNOR(x2.1,x2.2); g20=OR(g18,g19); g21=XOR(x2.1,g20); g22=XOR(x2.0,g9); g23=XOR(x2.0,g21); g24=OR(g22,g23); g25=XOR(x2.0,g24); g26=AND(x2.0,g9); g27=OR(g22,g9); g28=AND(g18,g25); g29=XOR(g12,g28); g30=XOR(x2.1,g28); g31=AND(g17,g25); g32=XOR(g15,g31); g33=XOR(x2.2,g31); g34=XOR(g16,g33); g35=XOR(g13,g30); g36=XOR(g13,g16); g37=OR(g35,g36); g38=XOR(g30,g37); g39=XOR(g10,g27); g40=XOR(g27,g38); g41=OR(g39,g40); g42=XOR(g27,g41); g43=AND(g10,g27); g44=NOR(g10,g27); g45=NAND(g35,g42); g46=XNOR(g13,g45); g47=XNOR(g30,g45); g48=NAND(g34,g42); g49=XOR(g16,g48); g50=XOR(g33,g48)
```
It is not a counterexample (iota loss 32 / 40 against 14). It is listed only because it is a verified smaller sorter than the 54 recorded in bounds.json.

## 4. Counterexamples and closest approach

**No counterexample to (I), (II), (III), syntactic or semantic.** Smallest ratio loss / target per conjecture:

| conjecture | cell | best circuit | max-fixing loss | target | ratio |
|---|---|---|---|---|---|
| (I) iota, semantic | (3,2) | machine 27 | 24 | 10 | 2.4 |
| (I) iota, semantic | (3,3) | SA 51 | 40 | 14 | 2.9 |
| (I) iota, semantic | (4,2) | machine 45 | 36 | 14 | 2.6 |
| (I) iota, syntactic | (3,2) | SA-iota 28 | 22 | 10 | 2.2 |
| (I) iota, syntactic | (3,3) | machine / SA | 32 | 14 | 2.3 |
| (I) iota, syntactic | (4,2) | keystep sa_4_2 | 34 | 14 | 2.4 |
| (II) key | (3,2) | machine / SA | 18 | 6 | 3.0 |
| (II) key | (5,2)…(8,2) bucket | machine | 16 / 22 / 25 (min 13) | 6 | 2.2–4 |
| (III) layer | (3,3) | **SA-layer 51** | **15** | ≥ 9 | **1.67 (closest overall)** |
| (III) layer | (3,2) | machine | 18 | ≥ 9 | 2.0 |

- Previous stored data had an (III) minimum of 18 at n = 3. The new 15 is lower, but still above 8.
- For iota, the best circuits are exactly the ones with the fewest classes. Loss ≈ N − 3 at (3,2), N − 12 at (3,3), N − 9 at (4,2).
- So "loss ≥ target" reduces, for non-masked circuits, to SORT(n,w) − SORT(n−1,w−1) ≥ target, which holds with ratio ≥ 2.2 in every available cell.

## 5. What structural feature kept the loss high (what a proof should exploit)

1. **Constants die.** Any class whose restriction is constant, and any class equal to a free wire, is dead in both syntactic and semantic accounting, whatever masking is used elsewhere.
   - Forced dead classes: the n top-output thresholds, the w−1 rank-0 low outputs, and the first reader of each fixed top variable. That is about 2n + (w−1), the "2 per fixed variable" bound.
   - Natural circuits kill 14 of 27 classes this way at (3,2).
   - The gap to 4 per fixed variable is the pure-top logic: 12 of 27 classes at (3,2) are functions of the tops alone. Every sorter must compute the 1-bit sorter of the top layer, which needs ≥ 3n−3 classes, and these classes are constant under iota unless masked.
2. **Masking costs a factor ≥ 4 in size.**
   - A mask that carries through a nonlinear gate is a 4-gate gadget. A uniform mask collapses to one class under iota.
   - At small free spaces (2^(n(w−1)) points) distinct masks are exhausted, creating dup-merges. This is why bzfam still loses 26 "other" classes.
   - A proof must show that masking pays in size at least what it saves in loss; in the data the stored masked families pay 10–30x in size and still lose ≥ 2.3x the target.
3. **The restricted subcubes are disjoint.** The 2n iota subcubes (pattern 011..1 and its dual, with n−1 and 1 positions) are disjoint, so a single masked mode cannot serve all keys. The loss maximum over (k, side) is attained by the same N − M everywhere in natural circuits.
4. **Natural minimal circuits have M = SORT(n−1,w−1)** (residual cone is just the residual sorter). Then (I) is exactly the size inequality SORT(n,w) ≥ SORT(n−1,w−1) + 4w+4n−10, which has ≥ 2.2x slack in all cells. The proof therefore needs only to handle bloated circuits, i.e. must prove "M inflated ⇒ N inflated by the same amount". That is the masking dichotomy in a quantitative form.
5. **Counting sorters** (n ≫ 2^w) lose a whole top layer of all n keys: about (s(w) − s(w−1))·n ≥ 12n at w = 2, against 4n. So the growth of the target with n is never an obstruction. The obstruction is only at w = 1 (SORT(n,1) ≥ 4n−6), which is a separate 1-bit conjecture and tight at n = 3, 4.
