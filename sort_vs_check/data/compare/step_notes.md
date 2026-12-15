# Width step for the B2 comparator LE(w): what is provable

## 1. Where the sorter step charges outputs
`sortFamBound_two_4w` = `two_key_N_of_base` (TwoKeyLift) + base `sort22_N8`; the engine is
`step4` (TwoKey.lean:490): N(S|emb0) + 4 <= N S, for any straight-line family S containing all
2w sorter output wires (`hW`). The four killed classes when the top pair (x=a_0, y=b_0) is peeled:
1. `x AND y` = min_0, 2. `x OR y` = max_0 -- both are *output wires* forced into S by `hW`
   (`hm`, `hM`: `hW` + `sort2_top0/top1`; non-triviality from `and_not_triv'`);
3. the first non-symmetric gate g feeding the low output min_1 (`hoSym`, `hoT`, `low_lt/low_gt`;
   again uses an output, min_1, plus its asymmetry in (x,y));
4. one more class reading the surviving top variable (kill_all style argument).
So kills 1,2 come purely from outputs, 3 from an output's asymmetry, 4 is generic gate elimination.
For a comparator, the single output LE is symmetric-free in neither sense: LE_top-pair restricted
gives no AND/OR wire (the circuit need not compute x&y or x|y), so kills 1,2 do not transfer.
What transfers is only the generic part ("first gate reading t dies", `Mask.drop_one`): that is
the proved 2w-1 slope (`two_key_checker_size_ge`). ComparatorU2.lean gets slope 3 (3w-1) only
over XOR-free U2, because there an AND-type gate has an absorbing constant (`u2_two_kill`); in
B2 the masking gate t xor h has none (`xor_no_absorb`), and Paul's substitution t:=h xor c loses
only 1..2 gates since checker[t:=h] = y AND R costs cost(R)+1.

## 2. Strongest provable B2 step for LE
Provable with the repo's lemmas: step 2 (bound 2w-1). Step 3 only over U2. Step 4 = target itself
(`cmpLowerOpen_four_iff`); no restricted setting found where 3 or 4 is provable in B2.

Numerics (own SAT encoder, normal-form gates, exact size; script in the session scratchpad):
LE(1)=1, LE(2)=5 reproduced (size 4 UNSAT, 5 SAT). LE(3): sizes 7/8 -- see bottom for status.

## 3. Reduction comparator -> sorter
Given C computing LE(w) with s gates, build a 2-key sorter: per bit j, d_j=a_j^b_j, t_j=LE&d_j,
min_j=b_j^t_j, max_j=a_j^t_j: 4 gates per bit (3 if only min is wanted, but the sorter needs
both). Bit 0 is cheaper: min_0=a_0&b_0, max_0=a_0|b_0 (2 gates). Extras E: 4(w-1)+2 = 4w-2.
Family S = gates(C) + E is straight-line and contains all outputs, so
  4w <= N(S) <= s + 4w - 2   =>   COMPARE(w) >= 2   (and with base 8 at w=2: >= 0).
The mux layer costs exactly as much as the sorter slope (4 per bit), so the reduction yields slope 0:
useless. (Would need a sorter bound of slope > 4 or a mux layer < 4 per bit; neither is available:
N-count only upper-bounds |E|, no sharing credit.) Conclusion: nothing beats 2w-1 via this route;
nothing formalised, SortVsCheck/CompareStep.lean not created.

Status: LE(3) size 7 and 8 SAT runs (no symmetry breaking, 25 min cap) had not finished after ~4 min; w=3 remains unknown (<=9).
