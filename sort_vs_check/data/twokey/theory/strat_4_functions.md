# Strategy 4: count distinct cofactor functions (N0 + N1)

Scripts: `strat4_count.py` (per family: N, N0, N1, k0, k1, overlap of image sets, pair duplicates),
`strat4_groups.py` (which members share a pair), `strat4_asym.py` (random redundant gates / masks).
Notation: member f has quadrants (f00,f01,f10,f11) on (x,y) (functions of the lower variables u). Z(0,c) image of f is f_cc.
I_c = set of distinct non-trivial classes among images; N_c = |I_c|; kill(c) = N - N_c  (so kill0+kill1 = 2N - N0 - N1).

## Results
1. **Direction obstruction (proved, trivial).** The residual minimality ("both residuals contain the (w-1)-sorter outputs")
   gives N_c >= M(w-1) (lower bound on N_c), i.e. an UPPER bound kill(c) <= N - M(w-1).  The goal needs an upper bound on N_c,
   which cannot come from minimality of the residual; it must come from coincidences among images inside F.  The
   "same low outputs under c=0 and c=1" fact only says the output members lie in I_0 and I_1 simultaneously (they contribute to
   |I_0 & I_1|); it forces no member to die.
2. **Pair-map bound (PROVED, valid, weak).** Let P = number of distinct pairs (norm f00, norm f11) over the members and
   D = N - P (pair duplicates).  Since f -> f_cc factors through the pair, N_c <= P, so kill(c) >= D for BOTH c:
   kill0 + kill1 >= 2D.  This is the only inequality the cofactor map gives.  Data (top layer, w=3,4,5, ripple-xor/mux/prefix):
   D = 6 / 8 / 7, kill0+kill1 = 14 / 20 / 16, |R u {A,O}| = 5 / 4 / 4, so 2D >= 2|R u X| + {2, 8, 6}.  Random extras and masks
   (w=3,4, 60 families): kill0+kill1 - 2D >= 2 always.  But D contains the members with trivial images (x^y reader etc.),
   so D is mostly the already-known reader deaths; nothing in the proof forces D >= |R u X| + 1, and D is CONSTANT in w.
3. **Symmetry I_0 = I_1 is not structural.**  In all natural / annealed w>=3 families I_0 = I_1 as sets, N0 = N1, every member
   new on one side is new on the other (new_both = N0 = N1 = |I0 & I1| = |I0 u I1|, k0 = k1; 100+ families).  It fails in 39/60 random
   redundant-gate/masked families (w=3,4) (N0 != N1 or I0 != I1), and at w=2 (N0,N1) = (5,4) occurs.  So "members new on both sides" is
   not forced to be large or small by a symmetry; counting them gives no inequality.
4. **No growth in w from one top layer at n=2.**  kill0+kill1 is 14 (xor), 20 (mux), 16 (prefix) for w = 3,4,5 identically, and
   2|R u X| is 10 / 8 / 8: the top-layer slack is a constant (4 / 12 / 8) independent of w.  Hence a growing f(n) cannot come from a
   single top layer at n=2; any f growing with the size must come from summing over layers (peel) or from n >= 3 (the sorter's n keys).

## Verdict
Obstruction, precise failing step: from "pair map" one gets kill >= D = (#members) - (#distinct (f00,f11) pairs), but there is no
lower bound on D beyond what the readers already give, because the identification f ~ g needs f00~g00 and f11~g11 and the only
forced identifications are those of constant-image members (SL1/SL2) and merges of SL3 type, which are the existing tools.  The
sorter semantics of the low outputs (m_i = (lo_i,a_i,b_i,lo_i), M_i = (hi_i,b_i,a_i,hi_i)) show the outputs have EQUAL tie
quadrants f00 = f11, so an output is pair-equal to a different member only if that member has the same lo/hi tie function;
m_1, M_1 have tie functions a1&b1, a1|b1 which no member of S has (m1test.py), so outputs never collapse -- consistent with
"the new pair (a1&b1,a1|b1) is exactly the extra" and no extra death forced.  Not closed.
