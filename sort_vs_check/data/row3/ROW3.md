# Row n = 3 (all gates): checker side

Gap: sorter ≥ 7w − 1 (proved) vs checker ≤ 8w − 5 (proved). Closing the whole row needs CHECK(3,w) ≤ 7w − 2.

## Chained comparator blocks cannot beat 4 per bit (unless COMPARE itself does)
- blk1 (1-bit comparator step with carry) = 4 gates exactly: SAT at 4, UNSAT at 3 (ttsat.py).
- A k-bit block with carry, blk_k, plus 1 gate for the lowest bit compares (k+1)-bit numbers. So blk_k ≥ COMPARE(k+1) − 1.
- COMPARE(3) = 9 (machine lead, data/machine/checker_lowering.md) gives blk2 ≥ 8. So 2-bit blocks give slope ≥ 4, not 3.5.
- In general a block chain has slope ≥ (COMPARE(k+1) − 1)/k. It goes below 4 only if COMPARE(w) < 4w − 3 for some w. COMPARE(4) ∈ [7, 13] is open (exact SAT timed out at 11 and 12).
- Therefore an improved row-3 checker has to share work between the two comparisons a ≤ b and b ≤ c (as CheckerTwo does at w = 2: 9 < 11), or rely on a sub-4w comparator.
