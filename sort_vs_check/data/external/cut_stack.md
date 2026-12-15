# Can a cut bound ("transfer (b)") be stacked on the per-bit death count? (data test)

All numbers MEASURED on pools of exhaustively verified NAND sorters (86 circuits, dedup by gate list, 309 (circuit,key) pairs):
(3,2) 17, (3,3) 18, (4,2) 26, (4,3) 25 circuits (machine-motif, annealed, keykill, keystep_adv, width, NAND networks, bucket).
Scripts in `cut_stack/`: `pool.py` (pool, reuses `bitkill/bklib.py`), `cutlib.py` (gate-level cut/death/witness), `run1.py`+`agg1.py` (part 1, `agg1.txt`), `run1b.py`/`run1c.py` (information certificate), `run2.py` (part 2, `out_part2b.txt`), `run3.py` (part 3, `out_part3.txt`). Raw: `out_part*.json`. Python only, truth tables as ints.

## Definitions (gate level; semantic support = variables the truth table really depends on)
* Deaths(k): gates made constant or atom-valued (literal or its complement, as in bklib) by x_b:=c, union over the w bits of key k, c in {0,1}, both single-bit and prefix (bits 0..j all := c) restrictions. DeathsMerge(k) additionally includes every member of a merge group (equal non-atom restricted functions), the most pessimistic reading.
* witnessD(k) = all gates of D1 (out gate of rank-0 block bit j), D2/D3 (dying fan-ins of it), D4 (ALL direct readers of x_{k,j}), side c=0, prefix restriction. w3(k) = one canonical choice per bit (out gate, first dying fan-in, lowest-index reader): always 3 per bit, so 3w per key (matches the proved count). witnessD is what an adversarial choice of witnesses can hit. Side c=1 is not used for witnesses (D4 does not die to a constant there).
* cutA(k) (coordinator's definition): gate with one input whose semantic keys = {k} (incl. atoms) and the other input depending on something besides k. cutB(k) (the direction that the "fix the others to R_k settings" argument actually bounds): gate with one input depending only on other keys and the other input depending on k. R_k = number of distinct restricted full-output functions (measured, equals C(2^w+n-2,n-1): 10, 36, 20, 120), needed log2(R_k)/2 = 1.7, 2.6, 2.2, 3.5.

## Part 1: cut vs deaths, min over all circuits/keys (median in brackets)
| cell | cutA | deaths | cutA\deaths | cutA\witnessD | cutA\w3 | cutB | cutB\deaths | cutB\witnessD | log2(R)/2 |
|---|---|---|---|---|---|---|---|---|---|
| (3,2) | 4 [7] | 19 [42] | 0 [0] | 0 [1] | 1 [5] | 8 [14] | 0 [2] | 5 [11] | 1.7 |
| (3,3) | 8 [12] | 43 [63] | 0 [0] | 0 [2] | 5 [9] | 14 [24] | 0 [3] | 11 [19] | 2.6 |
| (4,2) | 4 [7] | 21 [49] | 0 [0] | 0 [1] | 2 [5] | 12 [19] | 2 [7] | 9 [16] | 2.2 |
| (4,3) | 7 [11] | 35 [80] | 0 [0] | 0 [1] | 4 [8] | 21 [31] | 2 [14] | 18 [28] | 3.5 |

* cutA \ deaths = 0 in 309/309 instances (also with merge groups): the coordinator's suspicion is confirmed for the cut as defined. cutA \ witnessD = 0 in many instances (cut gates are readers/out-cone gates).
* cutB is not contained in witnessD (min 5/11/9/18 left), and it is contained in the union of all deaths only occasionally (cutB\deaths = 0 in 15 of 309 pairs: 10 of 51 in (3,2), 5 of 54 in (3,3), none in (4,x)).
* Information certificate (`run1b.py`): B-only wires feeding only witness gates carry few bits (median 0 wires); requiring the rest of log2 R_k bits through wires that feed non-witness mixed gates gives g_cert = ceil(log2(R_k/#vectors)) = 2 / 4 / 3 / 4 (min over all 309 pairs, = ceil(log2 R_k)); never 0 when only key k's own witnesses are charged. Charging the witnesses of ALL keys (`run1c.py`, which is what a 3nw count restricting every key effectively does) gives g_cert = 0 in 26/51, 28/54, 8/104, 8/100 pairs (cutB\W_all = 0). The union over keys of cutB outside W_all is still >= 5/12/12/25 gates (measured, no guarantee).
* The needed amount is tiny: log2(R_k)/2 <= 3.5 per KEY, vs 3w per key already counted. Even a perfect stack adds O(w(n-1)) per key (log2 R_k ~ w(n-1)-log2((n-1)!)), not a per-bit constant.

**Verdict 1: cutA (atom-inclusive, one side only key k) = ZERO** (subset of deaths in every instance). cutB (other side) = measured gain g about ceil(log2 R_k) per key (2/4/3/4) if only key k's own witnesses are charged; **ZERO guaranteed** if every key's witnesses are charged (certificate 0 in 8-52% of pairs). Measured: all tables; argued: the certificate logic (gates >= distinct B-only wires since one B-only input per mixed gate, so bound is log2 R not log2 R /2) and the fact that the real proof charges all keys.

## Part 2
(a) Gates in the cone of the min outputs depending on >= 2 keys (a2), no information bound attached. Min over pairs: a2 = 17/33/23/54 (almost the whole cone); a2\deaths = 0/0/6/14; a2\witnessD = 9/18/18/36; a2\deathsMerge = 0 in every cell. **Verdict 2a: fails** (not a cut, no valid lower-bound statement exists for it; only measured counts, and with merges counted as deaths nothing is guaranteed outside).

(b) Prefix-only non-atom gates P_j (j<w), crossing set X_j = P_j gates with a consumer outside P_j or an output (`out_part2b.txt`). Residual lower-bit functions R_j (measured): 7 (n=3,j=1), 13 (n=3,j=2) = Fubini(3); 15 (n=4,j=1), 75 (n=4,j=2) = Fubini(4). Min [median] over circuits:
| cell,j | #distinct prefix-only fns | X_j | X_j \ any-key deaths (strict / merge-pessimistic) | X_j \ W_all | input atoms crossing | X<log2 R_j? |
|---|---|---|---|---|---|---|
| (3,2) j1 | 6 [15] | 6 [7] | 1 / 0 | 3 | 0 [3] | never |
| (3,3) j1 | 6 [14] | 6 [7] | 1 / 0 | 4 | 0 [3] | never |
| (3,3) j2 | 12 [30] | 12 [15] | 2 / 0 | 9 | 0 [6] | never |
| (4,2) j1 | 10 [20] | 8 [13] | 2 / 0 | 6 | 0 [2] | never |
| (4,3) j1 | 10 [20] | 10 [12] | 2 / 0 | 8 | 0 [4] | never |
| (4,3) j2 | 20 [36] | 20 [24] | 4 / 0 | 17 | 0 [8] | never |
Every circuit has X_j > 0 and in fact X_j >= 6 > log2 R_j, so the pool always routes the prefix information through non-atom wires; some circuits (min 0 input atoms crossing) route it through non-atom wires only. X_j minus deaths of any single key is never empty. Can it be argued? Counting does NOT force it: n*j atom wires have capacity >= ceil(log2 R_j) in every cell (3>=2.8, 6>=3.7, 4>=3.9, 8>=6.2), so an information bound alone permits atom-only routing; no pool circuit does it, and I have no refuting example circuit (nor a proof). **Verdict 2b: zero guaranteed** (measured gain >= 1/1/2/2/2/4 gates outside strict deaths, but 0 if merge groups count as deaths, and no structural theorem forces non-atom routing). Measured: X, R_j, overlaps. Argued: atom capacity.

## Part 3: open merge case (after x:=c, consumer NAND(d,y) with d dead at 1 becomes not y)
Over all 1,544 restrictions (every bit x_b:=0/1 of every circuit): inverter-consumers 19,997. Fractions per cell (not-y already an atom / merged with another gate = extra death / surviving inverter, no extra death): (3,2) 0.24/0.42/0.33; (3,3) 0.13/0.46/0.41; (4,2) 0.21/0.40/0.39; (4,3) 0.13/0.43/0.44. Restrictions leaving at least one surviving unmerged inverter: 97/91/97/93%, including in the smallest (annealed/width) circuits (e.g. (4,3) 122 gates: 58 of 108 inverter-consumers survive). Merge deaths per restriction (all causes) 10.5/15.6/12.8/17.8, of which 4.0/6.7/3.9/6.8 involve an inverter-consumer. Counting: required distinct (mod complement) non-atom restricted output functions r = 5.5/8.7/7.5/11.7 on average, distinct functions present D' = 33/78/64/138 (gates 52/114/89/181), min slack D'-r = 13/44/27/90, so pigeonhole never forces a merge; merges are frequent in the data but come from redundancy of the circuits, not from counting. Caveat: "family size" is read as D' (distinct functions the original circuit retains), not as the full set of possible residual sorters, which I did not enumerate.
**Verdict 3: zero** (no forced merge; frequent, about 40% of inverter-consumers, but 33-44% survive and the existing rm/ra categories of `bitkill` already count merges).

## Overall
Cut stacking on top of death counts: cutA gives zero (always inside deaths); the B-side information cut can add ~ceil(log2 R_k) per key (2-4 here) only if the death witnesses of other keys are not charged, and nothing in 2(a), 2(b), 3 gives a guaranteed additive gain. Data support, not proof; pools are finite and heuristically built, small cells only.
