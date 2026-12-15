# ThinMaskedOpen3: statement, data, and the split (Cell33Eight.lean:181, Cell33ThinMask.lean)
## 1. What it says (plain language)

Take a 3-key sorter family S (keys of w+2 bits, all gates as Boolean functions, B2 basis). Fix the top bit of key i to 0
(S2 = S | top_i := 0) and assume this already kills at least 3 classes. Let x, y be the top bits of the other two keys a, b.
Take a gate g of S2 that is not symmetric in (x, y) and reads t (x or y; t' is the other one), and that "collapses" when t is
fixed to either constant (it becomes trivial or merges with a symmetric class). Assume the kill set
KSet = {class of g} + {all non-trivial classes that are functions of (x, y) alone} has exactly 3 members (AND, OR, g), and that
S2 | t := 0 is Mask.Masked at t' (one gate g' = op(t', h), h independent of t', through which every other
t'-dependence passes; either g' is the only t'-dependent class or g'|t':=0 is not constant). Conclusion: setting x := 0 and
y := 0 in S2 kills at least 5 classes. Of these, 3 come generically from `lemma_K` (the KSet) and the other 2 must come from the
step t' := 0. Mask.drop_one gives only 1, so the content is "one more class dies than the mask alone forces".
Why the hypothesis kill(top_i := 0) >= 3: without it the statement is false (blockzero sorters `layermenu/bzfam/sorter_3_3_{1,2}`:
kill(top_i:=0) = 2, conclusion kill only 4; reproduced by `thinmask.py --nohyp`, which validates the Lean-exact Masked check).

## 2. Data (`thinmask.py`, output `thinmask.out`)
Exhaustive over every stored 3-key family with 2 or 3 bits per key (182 json files; 107 are sorters; plus the dual c = 1 version of
each, which is the c = 1 case by symmetry), all i with kill(top_i := 0) >= 3, both choices of t, and every gate g of S2 meeting the
hypotheses of the Lean Prop verbatim (Masked, KSet and collapse condition implemented as in Lean).

| | families with instances | instances | min conclusion kill (need 5) | min step-1 kill | min step-2 kill | Mask.TwoKill holds |
|---|---|---|---|---|---|---|
| sorters, 2 bits/key | 14 | 2224 | 9 | 3 | 2 | all |
| sorters, 3 bits/key | 51 | 1388 | 11 | 3 | 4 | all |
| non-sorter families (extra) | 11 | 58 | 9 | 5 | 2 | all |
Counterexamples: 0. Reproduce: `python3 data/cell33/thinmask.py [--nohyp] [files]` (about 3 min on 4 cores, one file per job;
`thinmask.out` holds the INSTANCE/SUMMARY lines of the run).

Reading:
* The hypotheses are met, non-vacuously, thousands of times. The earlier "thin masked never occurs" referred to the proxy
  "kill after t := 0 is 1". Lean's Masked is satisfied here through its second disjunct (g'|t':=0 non-constant), and the
  conclusion kill is large.
* Conclusion kill: min 9 at 2 bits per key and 11 at 3 bits per key on sorters (needs 5). No counterexample.
* The mask is XOR-type (g' = t' xor h, flips with t' everywhere) in about 99.8% of instances, AND-type in the rest. The
  first disjunct (g' the only t'-dependent class) never occurs: at least 8 distinct t'-dependent classes.
* The second step (t' := 0 after t := 0) kills >= 2 in every instance (min 2 at width 2, 4 at width 3): this is exactly
  `Mask.TwoKill`. The exact `TwoKill` holds in every instance (field `twokill` in `thinmask.out`).

## 3. Lean split (`Cell33ThinMask.lean`, standard axioms only)
* `five_of_twoKill` (generic, no sorter input): thin KSet + `Mask.TwoKill t' false (S|t:=0)` => 5 classes.
* `thinMaskedOpen3_twoKill`: the `TwoKill` case of ThinMaskedOpen3 (PROVED).
* `masked_pureReader`, `twoKill_of_readers`, `readers_one_class`: two pure readers (gates op(t', h), h independent of t') of
  different classes give TwoKill. So the unproved case has exactly one class of pure readers of t'.
* `IsolatedMaskOpen` (OPEN) = ThinMaskedOpen3 for masked, non-TwoKill S2|t:=0.
  `IsolatedMaskImpossible` (OPEN, stronger) says these hypotheses are contradictory; `isolatedMaskOpen_of_impossible`.
* `thinMaskedOpen3_of_cases : IsolatedMaskOpen -> ThinMaskedOpen3`; `strictSeparation_three_all_of_isolated`.
Data: no isolated instance exists (Isolated hypotheses never hold), consistent with both OPEN statements.

## 4. What is hard
The isolated case is the single-reader scenario of `data/nand/RANKID.md` section 3.2: t' is read by one XOR gate g' = t' xor h
(THETA-style), and every other dependent class is op(g', u) with no second direct reader. An impossibility proof needs sorter output
structure (the second output bits at ranks max, mid, min all depend on t' on different supports) plus a Lemma-O/U style argument that
a class below the XOR reader is constant on one side. That machinery (Cell33Theta*) is stated for the index-level structure `Tc` over
three tops and is not directly available for a single top of a general SL family. Agreement arguments (`Theta.not_AO`) handle the
AND-type mask (g' insensitive to t' on a point set where an output still depends on t') but not the XOR-type one, where g' is
sensitive everywhere.

## 5. rank_bit_identity as a shortcut to WidthStep 3 8?
No. The identity (`Nand/RankIdentity.lean`) is basis-generic (it only uses IsSort), so it applies to B2 families, and for the top
column j = 0 it is just the threshold description already used (`IsSort.top_and`, `top_or`). For j >= 1 it needs the premise "top
j bits of the last key are 0", which holds only on a sub-cube of S: the kill of a width step is measured on S itself (N(S) - N(S|rho)
for a full constant column), and kills on sub-cubes do not transfer (further fixing only adds deaths, so a kill bound on the
sub-cube says nothing about the kill in S). Also a width step must fix the column in all three keys, while the identity differentiates
w.r.t. one bit with the others free (the partition-of-unity E_r = [m = r]); turning the three derivative supports into eight dead
classes is the "derivative algebra" statement left open in RANKID.md section 3 and is the same single-reader problem as here. So it
avoids neither Prop; it only gives the exact y-supports of the outputs, which would be the input to an impossibility proof of
the isolated case.
