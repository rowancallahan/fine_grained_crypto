# Crazy ideas, actually run on small cases (2026-12-20)

Nothing here is proved. Nothing here is in Lean. Every number is an UNCERTIFIED solver result
(CaDiCaL through pysat for SAT, HiGHS through scipy for LP/MILP, plain Python for the counts).
Scripts and pickles: `/tmp/claude-0/s/060627261387/scratchpad/crazy/` (session-local, may be cleared).
Main scripts: `lib.py` (SAT synthesis, family blocking), `walk.py` (sampler), `adv.py` (adversarial search),
`t1.py` (potential MILP), `rule.py`, `t1b.py`, `t2.py`, `t3.py`, `t4.py`, `t567.py`.

## Words used

- LE_w: the comparison [a <= b] of two w-bit keys. Level 0 is the top bit. Known sizes 1, 5, 9 (4w - 3).
- Family: the set of gate functions of a circuit, each taken up to complement. Constants and input literals do not count.
- Kill of a restriction: (number of classes before) minus (number of classes after). This is the class count used in the project.
- Tie at level l: a_l = b_l = c for a constant c. It leaves LE_{w-1}. So does (0,1) at the bottom level; (1,0) at the bottom leaves the strict version.
- Irredundant: all classes distinct and non-trivial, and every gate feeds a gate or is an output.

## Data that every test below uses

| Set | What | How many | Complete? |
|---|---|---|---|
| LE_2, 5 gates | optimal families | 25 | yes (SAT with blocking, exhausted) |
| LE_2, 6 gates | irredundant families | 1084 | yes (exhausted) |
| LE_3, 9 gates | optimal families | 861 | NO. Sample. Seeds: 25 x 21 compositions (LE_2 plus a 4-gate top gadget). Then repeated SAT re-synthesis of 4 or 5 gates at a time, 10 minutes. Not uniform. |
| LE_3, 10 gates | irredundant families | 24 from plain SAT (500 s), 5721 from the same walk started at those 24 | NO |
| LE_4, 13 gates | composed (LE_3 sample plus top gadget) | 500 | NO, one shape only |
| SORT(3,1), 6 gates | optimal families | 6 | yes |
| SORT(3,1), 7 gates | irredundant families | 324 | yes |
| SORT(2,2), 9 gates | optimal families | 50 | NO (enumeration was slow, stopped) |
| SORT(2,2), 10 gates | irredundant families | 661 | NO |
| SORT(3,2) | composed from three two-key sorters, 27 gates | 400 samples | NO. Nothing near the lower bound 14 is known. |

Plain SAT for one 9-gate LE_3 circuit did not finish in 10 minutes in my encoding (the repository log reports 284 s for one).
That is why LE_3 is a walk sample. Three keys at w = 2 could not be enumerated at all.
The cases w = 2 are degenerate for step tests: the residual lives on 2 variables, where only 5 non-trivial classes exist.
So the only real step tests here are LE_3 -> LE_2 and LE_4 -> LE_3.

## Idea 1. Potential function found by LP. Verdict: CONFIRMED-ON-SMALL-CASES (in two different senses)

What was computed. Weights in [0,1] per feature vector of a class. Constraint for each family F of LE_w, w >= 2:
some allowed restriction r has Phi(F) - Phi(F|r) >= 4. Constraint for LE_1 families: Phi >= 1.
The data set is closed under the allowed restrictions (residual families are added and get their own constraints).
The choice of r per family is a binary variable, so this is a MILP. Target 4 per level (the current proof gives 3).

(a) All tie restrictions allowed. The MILP is feasible with ALL weights equal to 1, for both a coarse feature set (12 vectors)
and a fine one (85 vectors). So no potential is needed on this data: the plain class count already loses 4.
Best plain kill: LE_2 5 gates: 4 (25 of 25). LE_2 6 gates: 4 (88) or 5 (996). Residual LE_2 families of 6, 7, 8 classes: always >= 4.
LE_3 9 gates: 4 (861 of 861). LE_3 10 gates: 5 (24 of 24, SAT); 4 (445) or 5 (5276) in the walk sample.
The top tie alone (a_0 = b_0 = 0) kills >= 4 in every family of every set (LE_2 6 gates: 4 in 155, 5 in 929; LE_3 10 gates walk: 4 in 3019, 5 in 2702).
Constant propagation plus structural hashing on the stored wiring also reaches 4 for the best restriction in every family.
For a single fixed restriction it can fall short (top tie at 0, 10-gate walk sample: structural 2 or 3 in 5 families where the class kill is 5). There the extra kills are merges of two different gates.

(b) Only bottom-level restrictions allowed. This is the weak end for the comparison, like the top end for the sorter.
The plain count fails here: no bottom restriction loses 4 in 1181 of 3328 families (for example 560 of the 861 optimal LE_3 families).
Feature sets built from: deepest level, shallowest level, degree, kind of dependence on top and bottom level, is-output: all INFEASIBLE.
One weight per function (the finest potential that ignores the rest of the family): FEASIBLE on all 3328 families, including the composed LE_4 set.
Only 14 functions get weight 0, all others weight 1 (MILP stopped at its 240 s limit with this feasible point).
The zero-weight list is mostly "functions of the bottom pair only": at w = 3 exactly a_2 xor b_2, b_2 and not a_2, a_2 or b_2; at w = 2 the same four kinds plus three odd ones.
Simple rule tried: Phi(F) = number of classes that are NOT a function of the bottom pair alone, except a_bot and not b_bot which counts.
This rule satisfies the step on 3326 of 3328 families. It fails on 2 ten-gate LE_3 families found by plain SAT.
Those two contain cross-level XOR gates (a_0 xor a_1, a_0 xor b_1, b_0 xor a_1); the bottom restriction kills 2 or 3 and leaves 7 or 8 classes with no bottom-pure class.

Statement to try next. (i) Top-tie lemma, see the end of this file. (ii) Bottom potential: find a rule for the waste classes that covers
the two exceptions, then try to prove "some bottom restriction lowers Phi by 4". Caveat: the weights were fitted to this data and the LP had no adversary
except in (a), where idea 8 supplies one.

## Idea 2. Tight for all three choices of last key. Verdict: INCONCLUSIVE

No three-key circuit near the lower bound exists at w = 2 (best known 27, bound 14), so tightness cannot be seen directly.
What was computed instead.
- SORT(3,1), 6 gates: fixing any one key bit to 0 or to 1 kills exactly 4, for all three keys, in all 6 families (forced: 6 - 2).
- SORT(3,1), 7 gates (all 324): fixing one key bit kills 2, 3, 4 or 5 depending on the key. In 60 families some key gives only 2 or 3 at constant 0.
  In all 324 families at least one key gives >= 4 at both constants. So the freedom to choose the key is needed and is enough here.
- SORT(3,2), 400 composed 27-gate circuits: total top kill (three top bits := 0) is 15 to 18 (17 circuits 15, 76 at 16, 168 at 17, 139 at 18).
  Last-step kill (two tops already 0, fix the third) ranges from 1 to 6 and depends on which key is last.
  It is 1 for at least one key in 153 circuits. It is 1 for all three keys in none (closest: minimum 1 and maximum 2 over the three keys, in 4 circuits).
  With constant 1 the last-step kill is >= 2 for every key in every circuit.
These circuits are far from minimal, so this says little about the tight case.
Statement to try next: for every family containing the three-key sorter outputs there is a key k such that, with k fixed last, the last top step gains at least 2.
A real test needs either a three-key w = 2 circuit near 14 gates or the abstract SAT instance named in WILD_IDEAS section 7.

## Idea 3. GF(2) rank and ANF degree profile. Verdict: KILLED

Computed on all LE_2 optimal and 6-gate families and on the 861 optimal LE_3 families:
number of AND-type gates, GF(2) rank of the gate functions modulo affine functions, per level the rank of the coefficient functions
(write f = f00 + a f10 + b f01 + ab f11 in the two bits of the level), the rank of the triples (f10, f01, f11) modulo the two input bits,
the number of distinct coefficient functions, the number of gates of level degree 1 and 2.
Numbers. Optimal LE_3 families with only 3 AND-type gates and 6 XOR gates exist (153 of 861); optimal LE_2 with 2 AND-type (9 of 25).
Global rank: 2 to 4 at w = 2, 3 to 7 at w = 3. Per-level minimum over the levels: coefficient-span rank 1 (797 of 861) or 2; triple rank 1 (361 of 861);
gates of degree 2 in a level: minimum 2. No invariant reaches 4 per level. Sums over levels are not stable either
(coefficient-span sum is >= 9 on LE_3 but only >= 4 on LE_2).
Reason. XOR gates add no rank, and optimal comparators need only w AND-type gates. Any linear-algebra invariant sees about 1 per level, not 4.

## Idea 4. Symmetry orbits. Verdict: KILLED as a counting argument

Group: key permutations and the duality (complement all inputs). Size 12 for three keys, 4 for two keys.
- SORT(3,1): the 6 optimal families are ONE orbit. Each has a stabiliser of size 2. The union of gate functions over the orbit has 15 functions (one circuit has 6).
  The only functions common to all optimal families are the 3 outputs. The only gates invariant under key permutations are the 3 outputs.
  The 3 non-output gates of a family lie in 2 function-orbits.
- SORT(3,1), 7 gates: orbit sizes 3 (12 families), 6 (168), 12 (144). Union over an orbit: 8 to 27 functions. 88 distinct functions in total. Common to all: the 3 outputs.
- SORT(2,2), 9 gates (50 families, partial): orbit sizes 2 or 4. Common to all: the 4 outputs. Union over an orbit: 11 to 18.
So the union over the orbit is much larger than one circuit, but nothing forces one circuit to contain more than the outputs.
No non-output gate is forced to be symmetric, and no non-output function is forced at all. No class is "forced by symmetry".
The only useful by-product is the per-key asymmetry of non-optimal circuits, which is idea 2.

## Idea 5. Two restrictions combined (top tie and bottom tie). Verdict: KILLED

Computed on LE_3: kill of the top tie (A), kill of the bottom tie (B), a union bound from the two kill sets, and the kill when both are applied (leaves LE_1).
Optimal 9-gate families (861): A is always 4; B is 2, 3 or 4. Kill under both: 6 in 189, 7 in 453, 8 in 219. The maximum possible is 8.
10-gate walk sample (5721): kill under both is 6 in 28, 7 in 1050, 8 or 9 in the rest; 8 is needed.
So "A or B kills 8 per two levels" is false for the comparison, because the bottom end is weak (2 to 3) in most optimal circuits.
Top tie plus middle tie gives 4 + 4 = 8 on every optimal family, but that is just two sequential steps; inclusion-exclusion adds nothing.
In 86 optimal families the kill under both exceeds the union bound by 1: one merge is visible only jointly.
The three-key case "each alone is 7" could not be tested (no circuits).

## Idea 6. Sensitivity mass per level. Verdict: KILLED

Computed per gate the set of levels it depends on.
Optimal LE_3: the sum over gates of the number of levels is 15 to 22 for 9 gates. In 169 of 861 families ALL 9 gates depend on the bottom level.
Partition by deepest level: profiles from (0,0,9) to (2,3,4). Partition by shallowest level: (4,4,1), (5,3,1), (4,5,0), (5,4,0).
Fractional mass (each gate split evenly over its levels): minimum per level 1.33, 2.5, 1.67.
Optimal LE_2: only 3 gates depend on the bottom level in 8 of 25 families.
So no count of this kind gives 4 per level, and the total is far above the size, so it cannot be turned into a size bound.
One fact survives: the number of classes depending on the top level is >= 4 in every family of every LE set (4 or 5 in optimal LE_3). It is weaker than the top-tie lemma.

## Idea 7. Averaging over all assignments to one level. Verdict: KILLED

Computed for each level the average kill over the 4 assignments, and the bound it implies, average of (kill + cost of the residual function).
Optimal LE_3: average kill at level 0, 1, 2 is at least 4.0, 4.0, 2.0. Implied bound at least 6.5, 7.0, 7.0. Needed: 9.
10-gate sample: implied bound at least 6.5, 6.25, 7.0.
The non-tie assignments leave a constant or a shorter comparison, so they earn too little.
Also computed the best FIXED distribution over all 12 restrictions (an LP, the value of the game against the worst family):
the value is exactly 9.0 with a point mass on one tie for the optimal set and for the 10-gate walk sample (9.17 with a mixed distribution on the 24 SAT families, where one fixed restriction per circuit already gives 10). So averaging never beats one fixed restriction.

## Idea 8 (my own). Adversarial SAT search for a circuit that defeats every restriction. Verdict: CONFIRMED-ON-SMALL-CASES

The samples above contain only near-optimal circuits, so they cannot contain a bad shape. So ask the solver for one:
an irredundant r-gate circuit for LE_w in which EVERY tie restriction (and both mixed bottom restrictions) kills at most 3.
"Kills at most 3" is encoded as: at least r - 3 gates stay non-trivial and pairwise different up to complement on the restricted cube.
Padding cannot help the adversary (adding gates to a circuit never lowers a kill), so irredundant circuits are enough.
- LE_2, r = 6: none (exhausted; check: with "at most 4" it returns exactly the 88 families found before).
- LE_2, r = 7: UNSAT (6 s). r = 8: UNSAT (7 s). r >= 9: impossible by counting (only 5 classes exist on 2 variables).
- LE_2, top ties only (both a_0 = b_0 = 0 and = 1 kill at most 3): r = 7 UNSAT (35 s), r = 8 UNSAT (263 s), r >= 9 by counting.
- LE_3, r = 10 and r = 11: no answer in 600 s each. UNDECIDED.
So at w = 2 the step "some top tie kills 4" holds for circuits of every size (uncertified). At w = 3 it holds on 6606 sampled families and the adversarial search is open.
Also tried: substituting a bit by a wire instead of a constant (a_l := b_l, or any gate). For the comparison it never beats constants in class count
(optimal LE_3: best wire kill 4 in 629 families, 3 in 232, best constant kill 4 in all).

## Most promising survivor

**Top-tie lemma for one comparison.** For every w >= 2 and every B2 straight-line family F that contains LE_w,
there is a constant c such that the restriction a_0 = b_0 = c leaves at most |F| - 4 classes.
With LE_1 = 1 this gives 4w - 3, which is piece A of CORE_LEMMA.md (`TwoKeyCheckerTarget`; it is `CmpB2StepOpen 4` with the restriction fixed to the top level).
Evidence: all circuits of every size at w = 2 (adversarial SAT); 861 + 24 + 5721 sampled families at w = 3; in every optimal family sampled the kill is exactly 4.
What the data says about the proof: in optimal circuits the 4 kills are seen by constant propagation and structural hashing.
In a few non-optimal circuits one or two of the kills are merges of two different gates, so a purely local reader count will not be enough.
Next steps: (1) run `adv.py 3 10 3` and `adv.py 3 11 3` for hours with a strong solver; a SAT answer is the counterexample that shows what hypothesis is missing.
(2) If UNSAT, classify how the four top-dependent classes die in the 5721 ten-gate families and write the case split.
This is the comparison only. It does not touch the three-key sorter, where no small test of the step exists.
Second survivor: the fitted potential for the weak end (idea 1b), "do not count classes that are functions of the end level alone". It is the first measure here that turns a failing step (1181 failures) into a nearly passing one (2 failures).
