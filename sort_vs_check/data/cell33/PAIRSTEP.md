# Amortised (two-column) width step for three keys (Cell33PairStep.lean)

## 1. What suffices (PROVED reduction, standard axioms only)
Checker for n = 3: 2(4w-3)+1 = 8w-5, so StrictSeparation 3 w needs SortFamBound 3 w B with B >= 8w-4.
Proved bases: w=1: 6, w=2: 12 (sortFamBound_general 2nw+n-3), w=3: 20 (sortFamBound_three_three). Margins over 8w-5: 3, 1, 1.
Proved one-bit step is 7 (widthStep_three_seven): from w=3, bound 20+7k vs 19+8k, margin 1-k, so only w = 3 survives
(w = 4: 27 vs 27 fails). Losing 1 per bit is fatal; the average must be 8.

Sufficient statements (Cell33PairStep.lean):
* `WidthStep2 3 16` (`SortFamBound 3 w B -> SortFamBound 3 (w+2) (B+16)`) gives `StrictSeparation 3 w` for ALL w >= 2
  (`strictSeparation_three_of_pairStep`): even w = 2+2k from base 12: 12+16k vs 11+16k; odd w = 3+2k from base 20:
  20+16k vs 19+16k. Margin exactly 1, so 15 is not enough. The hypothesis is only used at w >= 2. w0 = 2 (w = 1 is general).
* `WidthStep3 3 24` gives all w >= 1 (`strictSeparation_three_of_tripleStep`, bases 6/12/20).
* `AmortPeel` (family level; every 3-key sorter family at width w+3 has either a one-bit peel losing 8 or a two-bit
  peel losing 16) gives all w >= 2 (`strictSeparation_three_of_amortPeel`, strong induction, bases w=1,2). This is the exact
  "7 allowed if the pair gives 16" form; it needs no bound-level quantification over B.
* `WidthStep 3 8` implies WidthStep2 3 16 (`widthStep2_of_widthStep`), so these are weaker than the open one-bit step.
Nothing here mentions IsolatedMaskOpen; but nothing here proves the two-column step either.

## 2. Can the two-column step be proved from what is proved?  No (assessment)
Proved per-peel (one bit, Peel 3 w k): 8 outside the isolated case (Cell33Eight / ThinAdapt), 7 unconditionally
(peel_seven_of_theta; the isolated case is 3 + 3 + 1). Composing two proved peels gives 7 + 7 = 14 in the isolated case, or
7 + 8 = 15 if only the first is isolated. 16 needs two more classes in the pair than any proved lemma supplies, and the
statement 'isolated first peel => next peel >= 9' has no handle: the second peel acts on column-1 tops x1,y1,i1 of the
peeled family S' = S|tops:=0; the XOR reader g' = t' xor h of the first peel is dead in S' (its top t' is constant), and the
isolated structure of S' (a single class of pure readers of a column-1 top) is an independent condition on different
variables. Nothing relates it to the first-peel structure, and a second isolated peel (7 + 7) is not excluded. The family S'
is only a sorter family (any one is possible after a peel), so no information about g' survives except through N S'.
Direct 2-column kill (fix tops of columns 0 and 1 of all keys at once, 6 variables) would need a two-column analogue of
lemma_K/drop_one, i.e. new theory (the 6-variable KSet), not available.

## 3. Data (`pairstep.py`, `pairstep.out`, 1 s)
All stored n=3 sorter families, consecutive columns (j, j+1), constants (c0,c1) in {0,1}^2 (kill = N(S) - N(S|rho), exact):
* wp = 3: 28 sorter families, 224 instances. min two-column kill 38 (twokey/newupper/circ_3_3_N50_s4, j=0), min first-column kill 12
  (keyfix/isoadv_3_3_dce, j = 0; its second step kills 655), min second step 18, min over families of the best two-column kill 38.
  The pair (first col small, then second) never gets near 16: smallest first-column kill is 12 >= 8, then second >= 18.
* wp = 2: 24 families; two columns remove everything, so min 27 (first col 17, second 10): sanity only.
So the data hold 16 over two columns with a factor >= 2.3 of slack (38), and one column alone already kills >= 12 >= 8. Isolated
(7) instances do not occur in any stored family (THINMASK.md, 0 instances), so the data cannot distinguish the proved 7 from the
needed 8/9: it tests the statement but offers no extremal example to learn a mechanism from. The only family with an isolated
flavour (isoadv) has kill 12 in the first column.

## 4. Verdict
The reduction is proved (new file only; WidthStep2 3 16, or WidthStep3 3 24, or AmortPeel suffices; w0 = 2).
The two-column step itself is NOT provable from the current lemmas and the isolated mask case is not avoided: AmortPeel / WidthStep2 are
open, weaker than WidthStep 3 8 but, with the proved peel of 7, they require exactly the extra classes (1-2 per pair) that
the isolated case lacks.
