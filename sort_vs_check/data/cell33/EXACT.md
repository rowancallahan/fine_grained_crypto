# EXACT: can the exact-size isolated configuration be refuted by counting?

Status: PAPER analysis. Nothing new in Lean, no axioms or sorries added. No contradiction was found.

## Answer
No contradiction follows from the listed facts. Exact size, noPeel, zeroLoss, NoKill4, the reader floor on all three
tops (both sides) and the thin/isolated hypotheses are consistent with a total all-tops-zero loss of exactly 7.
The floors force at most 7 deaths, not 8. A refutation needs sorter-output structure (the lower output bits), not
only class counting.

## Setup (what zeroLoss and the hypotheses say)
- `ExactMaskP w S` with `hk` (loss(top_i := 0) >= 3) and NoKill4 gives loss(top_i := 0) = 3 exactly.
- `ExactMaskP.zeroLoss` gives total loss 7 for all tops zero, so the step S2 -> (a := 0, b := 0) loses exactly 4,
  where S2 = S | top_i := 0.
- The open conclusion of `IsolatedMaskOpenP` is "that step loses >= 5". So the exact configuration is a counterexample
  to the conclusion with `Mask.Masked`, `KSet.card = 3` and not `Mask.TwoKill` all holding. The contradiction needed is
  "that step loses >= 5 whenever size is exact"; nothing else is open.
- `five_of_twoKill`/`lemma_K` give 3 from KSet and `Mask.drop_one` gives 1 from the mask gate, so 4 is the generic
  floor and isolated means no second death in the t' step.

## Count of the 7 deaths (floors vs. exact)
Step 1, S -> S | top_i := 0 (loss 3): the min output (AND of the three tops, trivial image) plus at most 2 reader classes
of x_i (floor: 1 + #readers <= 3).
Step 2, S2 -> S2 | t := 0 (loss 3 = KSet): AND(a,b) and OR(a,b) (images of M3 and O3; constant resp. atom under t := 0)
plus the first non-symmetric reader g of t. The floor 2 + #readers of t is met with one reader class (g may itself be
AND/OR(a,b) only in a degenerate sub-case, which lowers the floor, not raises it).
Step 3, S2|t := 0 -> S2|t := 0|t' := 0 (loss 1): the single mask gate g' = op(t', h), which merges with h
(isolated = ParkOnly exactly one reader class of t', no second death).
Total 3 + 3 + 1 = 7. Each step's floor is met with equality and the three steps count disjoint classes of S, S2 and
S2|t, so no floor adds a death. The same holds with a and b swapped (the symmetric floor for b in S2 is also 3 + 1).
In S2|t := 0 the top outputs are (t', 0, 0): all trivial, so the "+1 output class" of the floor does not occur in step 3;
this is why step 3 can be as small as 1. noPeel and NoKill4 are about other cuts (an eighth class from a different
restriction), not about this chain, and give no extra death here.

So "exactly 7" is consistent with every floor listed. Applying the reader floor to all three tops on both sides only adds
conditions of the type "each top has 1 or 2 direct reader classes and every other dependent class passes through them",
which the isolated mask already encodes.

## Reader floor in Lean
Already present, nothing to add:
- `reader_drop` (Cell33L7.lean:38): loss(t := c) >= |D| for any set D of classes each with a member that is trivial under
  t := c or reads +-t directly (other input trivial, outside D, or lower rank). This is the "at least the number of
  direct-reader classes" form.
- `reader_drop_indep` (l.87), `claimB_readers` (l.~340): the same giving a peel of cost 7 from 3 reader classes.
The "+1" (min/max output class a_c, trivial under t := c) is obtained by putting a_c into D, as in `claimB_readers`.
It was not stated as a separate lemma since it cannot produce a contradiction (see count above).
No `isolatedMaskExact_impossible` is claimed.

## What an exact family would have to look like (N = 27, W = 4, w = 2)
27 non-trivial classes sorting three 4-bit keys (proved lower bound for this width is only 24; best known sorter
family is 75, `data/small_cases.json`). Concretely, with tops x_i, x_a, x_b:
1. loss(x_i := 0) = 3 and no single top fix loses 4 (NoKill4), in both polarities (dual families are also exact).
2. In S2 = S|x_i := 0: x_a has exactly one reader class g (non-symmetric in a,b, collapsing under both constants),
   KSet = {AND_ab, OR_ab, g}; S2|x_a := 0 is Masked at x_b through one gate g' = op(x_b, h) whose removal is the only
   death when x_b := 0 (not TwoKill). Every other x_b-dependent class is a function of g' and other things, never a
   second direct reader.
3. Total all-tops-zero loss exactly 7, leaving a 3-key 3-bit sorter family of 20 classes (ExactMaskP uses the width 3 bound
   20 = 8*3 - 4, so the remainder must be exactly this extremal, itself a 3-bit exact sorter family).
4. By symmetry the same shape for b in S2 with (a, b) swapped and for each i.
Generic 3x3 data (data/cell33/thinmask) never meets the isolated hypotheses: 0 isolated instances.

## Search (item 3)
Not done. A local search seeded from 3x4 sorters starts from N >= 75 and the target N = 27 is below the best known by a
factor of almost three; the sorters stored for 3 bits are N >= 50 against the proved 20. The M = 3 annealing in
M3SEARCH.md already reached no kill <= 5 from small seeds at 3x2. A 2-minute search would not be informative, so none
was run. Evidence is therefore only that the isolated mask never occurs in data, not that the exact family is impossible.

## Where a refutation could come from (unproved)
Use output structure: the second output bits at ranks max, mid, min of the 4-bit sorter depend on x_b with different
supports; all dependence must pass through the single reader g' = op(x_b, h). With exactly one mask class, the three
output bits give three different functions of (g', other masked classes), and the number of classes needed to
distinguish them (Lemma O/U style) would have to be at least 2 below the reader. This is the "derivative algebra"
step of data/cell33/RANKID/THINMASK.md section 4 and remains open.
