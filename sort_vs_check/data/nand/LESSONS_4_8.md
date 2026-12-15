# Practice cell: NAND (n, w) = (4, 8)

Checker (proved, `exists_checker_nand`): ≤ (n−1)(5w−3) + 2(n−2) = 3·37 + 4 = **115** (`Nand/Cell48.lean: nand_checker_four_eight`).
Target for separation: every NAND sorter ≥ **116**.

## (a) Best rigorous chain: 71 (Lean: `Nand/Cell48.lean: nand_sorter_four_eight`)
1. B2 three-key, w = 3 base: `sortFamBound_three_three` = 20 (Cell33Theta, kernel-proved).
2. B2 width step `widthStep_three_seven` (+7 per bit) ⇒ `sortFamBound_three_seven`: 3 keys, w = 8: 7·8 − 1 = **55**.
3. B2 key zeroing `sortFamBound_succ` (+2w = 16) ⇒ 4 keys, w = 8: **71** classes.
4. Classes ≤ NAND functions (`nandFamBound_of_sortFamBound`, N ≤ M) ⇒ NandFamBound 4 8 71 ⇒ every NAND sorter ≥ **71** (`size_of_nandFamBound`).

Other chains tried (all proved, all worse):
| chain | total |
|---|---|
| B2 general 2nw + n − 3 | 65 |
| B2 width from (4,2) base 17 + 6 × WidthStep 4 (2n = 8) | 65 |
| B2 two-key 4w−1 = 31 + 2 × key zeroing (16) | 63 |
| B2 isolation diagonal from (3,7) = 48 + IsolationOne (n + w + 1 − ... = 11) | 59 |
| NAND width: B2 base (4,2) = 17 + 6 × nandWidthStep_succ (n + 1 = 5) | 47 |
| NAND two-key 5w − 1 = 39 + key steps | no proved NAND key step (B2 key steps are in classes N and don't compose with the M bound) |

## (b) Lessons, as candidate lemmas
1. **NandKeyKill 1** (open, `Nand/KeyKill.lean:38`): removing a key costs ≥ 5w − 1 NAND functions.
   Used: 39 (NAND two-key base, proved) + 2 × 39 = **117 ≥ 116** — covers the whole gap by itself. With K = 2: 39 + 2·38 = 115 (tie, fails). So K = 1 is exactly what (4,8) needs.
   Blocks: only ~2w deaths are forced (w outputs + usually w output-gate inputs); the bulk are reconvergent constants (KEYKILL.md, SELECTOR.md).
2. **Per-bit split NandBitKill (5,…,5,4)** (being formalised, `Nand/BitKill.lean`): equivalent route to (1).
   Forced per bit so far: D1 (output) + D2,D3 (output-gate inputs, if distinct non-atoms) + D4 (direct reader) = 4 ⇒ 4w = 32 per key ⇒ 39 + 64 = **103** (if proved). D5 (one more per bit) ⇒ 39 + 2·40 = **119**.
   Blocks: D2 = D3 cases; D4 distinctness; D5 unidentified (candidates: second reader, inverter merge, comparison signal).
3. **M-transfer of class kills** ("M(S) − M(S|ρ) ≥ N(S) − N(S|ρ)"): false in general (a dying class can collapse to a new ¬x literal, or merge into the complement of a survivor). Even if true it would only give 39 + 2·16 = 71 here.
4. **NAND three-key base** (k2 lead, target 10w − 2 = 78 at w = 8): with one NandKeyKill step 78 + 39 = **117**; with only the B2 step 78 + 16 = 94 (short by 22).
5. **NAND width step at n = 4** (`NandWidthStep 4 c`): from the B2 base (4,2) = 17 needs c ≥ 17 per layer (17 + 6·17 = 119); proved c = 5. Forced per layer known: n outputs + their gate inputs + ~1 reader ≈ 2n + 1 = 9 ⇒ 17 + 54 = 71. Blocks: cascade/merge deaths (CASCADE.md); column-only conjecture false.
6. **Pair accounting** (PairSplit: ≥ 3w both-key per two-key restriction): overlaps across pairs are unavoidable (shared outputs) ⇒ ≈ 4w per key ⇒ ≤ 39 + 2·32 = 103 even if fully provable; no direct gain at (4,8).
7. **MAX sub-target**: SORT ≥ MAX; MAX lower bounds are weak (proved (n−1)w = 24) and MAX constructions barely exceed the checker; no help.

## (c) Shortfall
116 − 71 = **45**. The single missing lemma covering all of it: **NandKeyKill 1** (equivalently NandBitKill with per-bit 5,…,5,4), which from the proved NAND two-key base gives 117. The next-best partial: proving D1–D4 per bit (4 per bit) gives 103 (short by 13); adding any fifth forced death per bit closes it.
