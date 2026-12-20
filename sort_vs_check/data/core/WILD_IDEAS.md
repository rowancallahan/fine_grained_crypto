# Wild ideas for the three-key sorter bound (ideas agent, 2026-12-20)

Target: SORT(3,w) > 8w - 5 for every w. Proved today: 7w. Needed: 8 per bit level.
Nothing here is proved. Nothing here is in Lean. Scratch scripts and logs are in
`/tmp/claude-0/s/060627261387/scratchpad/wild/` (session-local, may be cleared; the scripts are short and can be rewritten from the descriptions below).

Files read before writing: CORE_LEMMA.md, OBSTACLES.md, README.md, STATUS_cmp.md, STATUS_core_lemma.md,
OVERLAP.md, LADDER.md (tail), SHARING_LIT.md, ATTEMPTS.md (headings and a few sections), PAIRCOUNTER.md,
STATUS_multibit.md, STATUS_chain.md, STATUS_checker_slope.md, STATUS_noshare.md, SPLIT.md, SYMMETRY.md,
EXCHANGE.md, MASKRANK.md, place3.md. "Not tried" below means "not found in those files". I did not read
everything under `data/`, so a lead should grep before starting.

Notation. Levels are numbered from the top (level 0 = most significant). The bottom level is the
least significant bit of each key; call its three input bits x, y, z. "Prefix" = all levels above
the bottom. U = gates whose function does not depend on x, y, z. D = gates whose function does.

## Summary table

| # | Idea | Status | Rough chance of giving slope 8 |
|---|---|---|---|
| 1 | Peel the BOTTOM level, with free substitution | live; small tests passed | 10% |
| 2 | Two-ended step: tight at the top forces loose at the bottom | live; no tight data exists yet | 5% |
| 3 | One live key against a free pair (G_key) | live; w = 1 matches exactly, w = 2 undecided | 4% |
| 4 | Top-down serial ("causal") sorters need 8w - 2: restricted theorem | live; near-certain as a restricted result | 60% restricted, 3% general |
| 5 | Routing direct sum by linearising gates in the data bits | live | 2% |
| 6 | Potential function found by linear programming | live | 3% |
| 7 | Tightness for all three choices of "last key" at once | live | 3% |
| 8 | Cheaper checker by a different serial gadget | one-level version KILLED by search; two-level version open | 2% |
| 9 | Reduce from the adder (Red'kin 5n - 3) | KILLED | 0 |
| 10 | Compose cheap 3-sorters to contradict an n-key bound | KILLED | 0 |
| 11 | Class counting on promise domains (sorted inputs etc.) | KILLED | 0 |
| 12 | Subsets of levels / limit slope (Fekete) | KILLED | 0 |
| 13 | Information, communication or Kolmogorov between levels | KILLED | 0 |
| 14 | Fold the outputs into one output and use a single-output bound | KILLED | 0 |

---

## 1. Peel the bottom level, with free substitution

**Idea.** All proved width steps fix the TOP bits to 0. The top bits steer everything below, so only
the constants 0,0,0 leave a clean sorter, and a masked gate t xor P survives (O2). The bottom level is
different. No upper output depends on x, y, z at all. So for ANY substitution of x, y, z (constants,
or plus/minus any existing wire that does not depend on the variable), the upper 3(w-1) outputs still
sort the prefixes. The three bottom outputs become garbage and are dropped. So
SORT(3,w) >= SORT(3,w-1) + (gates removed by the best substitution). A masked reader x xor P is now
killed outright by x := P, and its successors die with it. This is the freedom that the 3n proofs for
affine dispersers use; here the residual condition is free, because it never mentions x, y, z.
Need: 8 removed gates from three variables, every circuit. Base 6 at w = 1 gives 8w - 2 > 8w - 5.

**Why 8 is the right number.** D-gates compute the bottom outputs from x, y, z and prefix functions.
So |D| >= G, where G is the cost of the bottom level when EVERY prefix function is a free input.
The project already has "one routing slice with all selectors free >= 8" (place3.md, SAT). The bottom
level also has the tie cases, so G >= 8. My own run: two keys G = 5 exactly (4 UNSAT, 5 SAT, `gfree.py`);
three keys with ties, 6 UNSAT, 7 not finished. So if no D-gate were reused by the upper part, the step
would be 8 at once. The whole question is the D-gates that the upper part also uses.

**What a reused D-gate looks like.** Call r in D "reused" if some gate above reads it. The upper
outputs ignore x, y, z, so on every prefix where r is sensitive to x, y, z the upper part must not
care about r. So the upper part uses r only as a partial function, defined where r is insensitive.
The standard example is a whole-key comparison [a < b] feeding the muxes of the upper levels: it
differs from the prefix comparison only on prefix ties, where the mux data are equal. So sharing at the
bottom is exactly "a D-gate doubles as a completion of a partial prefix function". That is a much
narrower thing than a general XOR mask.

**First test (done in part, about 20 minutes).** Two keys, w = 2: 150 distinct 9-gate sorters from SAT
with blocking (`lsbtest.py`, `msbcmp.py`). For each, the best bottom substitution removes 6 or 7 classes
(need 5 for two keys). With constants only: 5, 6 or 7. Wire substitution beats constants in 90 of 150.
The top-end kill (tops := 00 or 11) is 6 on all 150. So on this sample the bottom end is never worse
than the top end and always has slack 1. Caveat: the 150 are neighbours in one SAT enumeration, not a
uniform sample, and all are minimum circuits.
**Next test (one hour).** (a) Run the same count on every stored three-key circuit and on the stored
masked families that defeat the top-end counts (`data/isomask*`, the mux-lift families): is the
bottom kill >= 8? (b) Extend `data/core/cmp_b2/game.py` with the move "substitute a bottom variable by
a constant or by a wire, residual = same function one level shorter" and compute the game value for
SORT(2,w), w <= 3. If it gives 5 per level for two keys, that settles the parked two-key slope 5
(`TwoKeyThinMaskedOpen`) as a first theorem.

**Why it might pass the sharing obstacle.** The obstacle at the top is a gate that survives because
the allowed restriction is too weak. At the bottom every direct reader of x dies, a reader can always
be made constant (AND-type: controlling constant; XOR-type: x := its partner), and then its successors
die too. The usual count is 3 per variable except in a short list of local shapes (a fan-out-1 XOR
chain, which can be re-associated; an output of the form (x xor p) and q). 3 + 3 + 2 is enough. The
dropped bottom outputs are extra.

**Most likely failure.** Survivors: D-gates that are not direct readers, are reused above, and stay
new classes under every substitution ("twisted carriers": useful prefix work done on wires that carry
x-dependence which cancels or is absorbed later). After the first substitution the bottom outputs are
garbage, so the usual guarantees for y and z (fan-out 2, influence on three outputs) are gone; the
order and choice of substitutions has to be planned for all three at once. If a family of circuits
exists where the bottom kill is 7 at every width, this is O6 again from the other end.

**Chance:** 10% for slope 8 at three keys; 20% for slope 5 at two keys.

## 2. Two-ended step: tight at the top forces loose at the bottom

**Idea.** The induction may choose, at each step, which end to peel. The top-tight case is known in
detail: the last top bit is masked, the AND partner is a whole-key comparison whose cone runs through
every level (CoreAnd.lean, STATUS_and.md). A cone that runs through every level and ends in a
whole-key comparison is exactly what loses many gates when the bottom bits are substituted: its last
stage dies. So the conjecture is: no circuit loses only 7 at the top AND only 7 at the bottom. Then
every step gains 8 at one end. The residual after a bottom peel is a plain sorter again, so the two
kinds of step compose with no change of statement.

**First test.** There are no tight sorters at small sizes (SORT(3,2) >= 14, (3,3) >= 20 are proved), so
the test must be on abstract families. Take the families that are tight for the top residual in
`data/cell33/` and `data/chain27/` (the 27 -> 20 -> 13 -> 6 tower, the 474 Four8 optima with the top
restored) and compute the bottom kill with free substitution. Pass: every top-tight family loses >= 9
(or >= 8 with the next top step >= 8) at the bottom. Kill: one family tight at both ends.
At two keys, w = 2, my sample has no top-tight circuit at all (top kill 6 > 5 everywhere), so it says nothing.

**Why it might pass the obstacle.** It does not need "these gates are different". It needs only that
the one known bad shape has a weak point at the other end.

**Most likely failure.** A top-down prefix chain (equality chain E_0, E_1, ...) instead of a whole-key
comparison: its gates sit on the high side and nothing special dies at the bottom
(`data/ideas/chain.md` already notes this design freedom). Then both ends can be tight.

**Chance:** 5%.

## 3. One live key against a free pair

**Idea.** Split the gates by whether they depend on key c. The gates that depend on c compute all 3w
outputs from the w bits of c and from functions of (a, b) only. So SORT(3,w) >= G_key(w), where G_key
is the cost of the sorter as a circuit in the w bits of c when EVERY function of (a, b) is a free
input. This is rigorous and it is a problem in w variables, not 3w. A mask c_j xor P with P a
function of a and b is free here, so it cannot hide anything; only masks by lower bits of c remain.
The honest design costs about 12 per level (two comparisons of c against the sorted pair plus three
output muxes), so there is room above 8.

**First test.** `gkey.py`: w = 1 gives G_key = 4 exactly (3 UNSAT, 4 SAT). That equals 8w - 4, the
exact target, with no slack. w = 2: 7 and 8 gates UNSAT; 9 and up were still running when I stopped.
Pass: G_key(2) >= 12 and G_key(3) - G_key(2) >= 8. Kill: G_key(3) - G_key(2) <= 7 with a circuit that
repeats. Only the slope matters, since w <= 4 is already proved. The search at w = 2 needs 12 gates on
2 real inputs plus free inputs; a tuned solver and symmetry breaking should decide it in an hour.

**Why it might pass the obstacle.** One real variable per level. Fixing c's top bit turns every gate
that depends on c only through that bit into a free function, mask or no mask. The residual is the
same problem one level shorter, because everything about a and b was already free.

**Most likely failure.** It needs 8 removed gates for ONE variable per level, far above what
elimination gives per variable; the count has to come from the three outputs per level plus five more.
In the honest circuit only 5 to 7 gates become c-free when the top bit of c is fixed (the ripple
stage still depends on lower bits of c), so the tight tower may reappear here.

**Chance:** 4%.

## 4. Top-down serial sorters need 8w - 2 (restricted theorem, and a sharper name for the gap)

**Idea.** Call a sorter causal if no gate in the cone of a level-j output depends on a level below j.
In a causal sorter the D-gates of the bottom level feed nothing above, so deleting them leaves a causal
sorter of width w - 1, and |D| >= G >= 8 (idea 1). Induction from SORT(3,1) = 6 gives 8w - 2. So every
causal three-key sorter is larger than the 8w - 5 checker. This is a theorem about a restricted class,
like the ladder rungs, but the class is natural (all top-down bit-serial designs) and the proof is two
lines plus one finite fact. It also names the gap exactly: a sorter that ties the checker must contain
a gate above the bottom level that reads a gate depending on the bottom level.

**First test.** Confirm G >= 8 for the bottom level with ties and all prefix functions free
(`gfree.py 3`; 6 is UNSAT in 94 s, 7 needs a longer run; place3.md already has 7 UNSAT without ties,
which implies it). Then state `CausalSorter` in Lean and prove the step. Also compute the causal
optimum at (2,2) and (2,3) and compare with 9 and [12,17]: if causal = optimal at small sizes, a
"causal normal form" conjecture is worth stating.

**Why it matters for the obstacle.** It turns "levels share gates" into one concrete syntactic event.
A general proof then only has to show that this event never pays for itself.

**Most likely failure (for the general case).** The standard sorter is not causal: it uses whole-key
comparisons, which depend on the bottom bits, to steer upper levels. The natural causal two-key
design costs 8 per level against 7 known. So "some minimum sorter is causal" is probably false, and
the restricted theorem does not extend by a normal-form argument.

**Chance:** 60% for the restricted theorem in Lean. 3% that it leads to the general bound.

## 5. Routing direct sum by linearising gates in the data bits

**Idea.** After the PLACE reduction (place3.md) the lower levels are pure routing with shared control:
for each control value the outputs are a fixed permutation of the data bits, hence linear in the data.
Replace every gate function by its part of degree <= 1 in the data bits (for each control value).
XOR gates stay XOR gates. An AND of two data-dependent wires u, v becomes u0 and Lv, xor, v0 and Lu,
where u0, v0 depend on control only. So the linearised family lives in a module over the ring of
control functions, with one block per level. In that module "a gate serving two levels" is a vector
with two non-zero blocks, and one can ask for a rank or projection argument that such vectors never
save anything. Cost: the linearisation may triple AND gates, so the count must be done on classes of
the linearised family, not on gates.

**First test.** n = 2 keys, m = 2 slices: ROUTE(2,2) = 8 exactly (place3.md). Enumerate all 8-gate
circuits. Check (a) whether any gate is non-linear in the data for some control value, (b) whether any
gate has two non-zero blocks. If neither ever occurs, state "optimal routers are data-linear and
block-pure" and try to prove it for m slices. If (b) occurs in an optimal circuit, study that circuit.

**Why it might pass the obstacle.** Disjoint data blocks plus linearity is the one setting where
direct-sum statements are sometimes provable.

**Most likely failure.** Boolean gates need not be linear in the data even when the outputs are; the
linearised family can be larger than the circuit, so a bound on it says nothing about size. And the
slice bound is 8 with free control, which only ties the checker slope, so even a full direct sum here
needs the constants to work out (8(w-2) + control cost).

**Chance:** 2%.

## 6. Potential function found by linear programming

**Idea.** Stop guessing the measure. Describe each gate class by a few features: deepest level it
depends on, shallowest level, whether it is affine in each level's bits, whether it is constant on
each strict order of the prefixes, whether it equals an output. Look for weights in [0,1] per feature
vector so that (i) the weighted count is at most the gate count, and (ii) on every stored family and
every restriction or substitution step the weighted count drops by at least 8 (5 for two keys).
That is a linear program. If it is feasible with few features, read off the conjecture and prove it.
If it is infeasible, the dual gives a finite set of circuits that no measure of that kind can handle,
which is a precise negative result.

**First test.** Two keys. Data: all 9-gate (2,2) sorters, the 65 optimal comparators, the annealed
7w - 4 sorters for w = 3..6, the masked two-key families. Features: (deepest level, affine in that
level or not). Target drop 5 at the top end. One afternoon with scipy.

**Why it might pass the obstacle.** OBSTACLES.md asks for "a measure that charges a gate once per
role". The reweighting already tried (weighted_mu.md) had one parameter. This searches a much larger
family and reports exactly what blocks it.

**Most likely failure.** Overfitting: a measure that fits stored circuits and fails on a mask family
built against it, as happened to Phi (PhiK2Small). The LP has no adversary unless the masked families
are generated in a loop.

**Chance:** 3%.

## 7. Tightness for all three choices of "last key" at once

**Idea.** The bad case of `MuxLowerOpen` is stated for one order of fixing the top bits: the LAST top
bit is masked at zero and the residual has exactly B + 1 classes. The prover may choose which key is
last. So a circuit that defeats the step must be tight for all three choices. That gives three
masked gates, with three partners h_a, h_b, h_c, each enabled wherever its key is strictly below
another key (STATUS_and.md), inside one family. Each partner alone is consistent. The question is
whether three can sit in a zero image of only B classes while each residual has only one extra class.

**First test.** At the smallest abstract size where the single-order case is not already excluded by
search, add the constraint "tight for all three orders" to the existing SAT encoding of the residual
and see if it becomes UNSAT quickly where the single-order instance timed out (the size-11 five-input
instances in `data/astra/muxsearch/`). A fast UNSAT says the symmetric statement is strictly easier.

**Why it might pass the obstacle.** It uses the symmetry of the FUNCTION through the prover's freedom,
not through any claimed symmetry of the wires (which SYMMETRY.md shows is not available).

**Most likely failure.** The three partners can be the same gate or share one cone (for example one
"all keys distinct" style control), so three tight structures cost no more than one.

**Chance:** 3%.

## 8. Cheaper checker by a different serial gadget

**Idea.** A checker of slope below 7 separates from the proved 7w for large w. The known checker runs
two comparisons from the low end, state (p, q), 8 gates per level. Other serial designs: any re-coding
of the 4 states on 2 or 3 wires; a top-down automaton with 5 states (all equal, only a<=b pending,
only b<=c pending, accept, reject) on 3 wires.

**Test done (`chk.py`).** State encodings on both sides are free SAT variables (injective, one
codeword per state). Low-end automaton with 2 wires: 6 gates UNSAT. Low-end with 3 wires: 6 UNSAT.
Top-down 5-state with 3 wires: 6 UNSAT. So every one-level serial gadget of these kinds costs >= 7.
**One-level version: KILLED** (slope <= 6 is impossible; slope 7 would not separate from 7w).

**What is left.** A gadget over two levels at once with at most 13 gates (slope 6.5), or encodings
that use several codewords per state. Even then 6.5w + c beats 7w - 1 only for large w, and widths
between 5 and that point would stay open.

**First test for the rest.** `chk.py` with two levels per row (6 key bits) and k = 13, 3 state wires.
Expect a long UNSAT; give it an hour with a strong solver.

**Chance:** 2%.

## 9. KILLED: reduce from the adder (Red'kin, 5n - 3 exact)

The carry of an addition is a comparison ([carry out of a + b] = [not a < b]), and the adder has an
exact chain-additive bound. Hope: a cheap sorter gives a cheap adder. Kill: in a sorter the control
state is sticky. Once two prefixes differ, the order is fixed for all lower levels, so along the levels
the state changes at most once per pair. An adder's carry can change at every level. Any projection of
a sorter therefore yields at most "sticky" chains and cannot produce the sum bits. The technique may
still transfer (LITERATURE.md 2.2 already lists it as a model; the paper is not accessible), but the
reduction does not exist.

## 10. KILLED: compose cheap 3-sorters to contradict an n-key bound

Hope: if SORT(3,w) <= 8w - 5, build n-key sorters from 3-sorters and contradict a proved bound for
larger n (for example the w = 2 column). Kill: a network of 3-sorters needs at least about
0.39 n log2 n of them, so the cost per key is at least (8w/3) times the depth, which is above every
proved n-key lower bound (2nw + n - 3) for all n >= 3. No contradiction is possible at any n.

## 11. KILLED: class counting on promise domains

Hope: restrict to a domain that is not a subcube (already-sorted inputs, or a <= b), where the sorter
is the identity or an insertion, and count classes that become trivial. Kill: (i) the loss between the
full cube and a given subcube is the same whatever chain of domains lies between, so intermediate
domains add nothing; (ii) on a final domain that is not a subcube the residual is a promise problem,
and on the sorted domain its minimum is 0 (wires), so the bound is only the number of classes forced
to be trivial there, which is the 3w outputs.

## 12. KILLED: subsets of levels, and the limit slope

Hope: restrict to any k of the w levels (other levels tied or zero); each k-subset leaves a k-level
sorter with >= f(k) live classes; combine over subsets. Kill: the live sets for different subsets may
coincide, so all one gets is f of the largest proved k. No inequality of Shearer type gives a LOWER
bound on a union from bounds on its projections. The related "the slope lim SORT(3,w)/w exists by
subadditivity" gives a limit but no value for it.

## 13. KILLED: information, communication or Kolmogorov arguments between levels

Hope: the lower levels need the order of the prefixes; count bits crossing the cut between levels.
Kill: holding and fanning out information is free in wires (O4). The state crossing a cut is one of 13
weak orders for the sorter and one of 5 for the checker, a difference of at most 2 wires in total, not
per level. With n = 3 there are 6 orders, so any description-length argument yields O(1)
(OAI_RECHECK.md says the same of the ported argument).

## 14. KILLED: fold the outputs into one output

Hope: F(a,b,c,r) = inner product of r with the 3w sorted bits (or the r-th sorted bit) is a
single-output function; a single-output bound L gives SORT >= L - (folding cost). Kill: folding costs
about 6w gates and adds 3w inputs, so one needs L >= 14w on 6w inputs, 2.33 per input, for a function
that is not a disperser. That is beyond the same elimination methods that are stuck at 7w on the
sorter itself.

---

## Ranked top 3

**1. Idea 1, bottom-level peel with free substitution.**
Brief for a lead. Work in the class-count setting (`SL`, `N`). State `BottomStep n c`: for every
straight-line family containing the n-key width-(w+1) sorter outputs there is a substitution of the n
bottom input bits, each by a constant or by plus/minus a member of the family that does not depend on
it, such that the classes needed for the upper outputs number at most N - c. Prove
`BottomStep n c -> SortFamBound` slope c (the residual is the plain sorter of width w; no state, no
promise). Start with two keys and c = 5 (this would settle the parked two-key slope 5): the proof is
a first-reader case analysis: make the first reader of x constant (controlling constant, or x := its
partner), count it, its successors and the other readers; re-associate fan-out-1 XOR chains first;
then the same for y on the new family; then drop every D-gate outside the cone of the upper outputs.
Before proving, run the kill count on all stored two-key and three-key circuits and on the stored
masked families (the scratch script `lsbtest.py` does two keys, w = 2: all 150 sampled minimum
circuits lose 6 or 7, need 5). If a stored family loses less than 5 (two keys) or 8 (three keys),
write it down: it is the counterexample that tells what extra hypothesis is needed. In parallel,
state and prove the restricted theorem of idea 4 (causal sorters >= 8w - 2); it uses the same finite
fact G >= 8 and gives a result even if the general step fails.

**2. Idea 3, one live key against a free pair.**
Brief for a lead. Define G_key(w): the minimum number of gates in a circuit whose inputs are the w bits
of c plus arbitrary free functions of (a, b), computing the 3w sorted bits. Prove in Lean the easy
inequality SORT(3,w) >= G_key(w) (the gates that depend on c form such a circuit). Then get data:
G_key(1) = 4 is done; decide G_key(2) (need 12; 8 is UNSAT) and bound G_key(3) with a real solver,
using the encoding in `gkey.py` (states = sorted pairs (m, M); each gate may read two private free
functions of the state). If the increments are >= 8, attempt the step "fix the top bit of c; every
gate that then depends on no bit of c dies; the residual is the same problem at width w - 1", and look
at which gates survive in the optimal circuits found. If an increment is <= 7 with a repeating
pattern, record the circuit and close the idea.

**3. Idea 2, two-ended step.**
Brief for a lead. This needs the bottom-kill counter from idea 1. Collect every family in the
repository that is tight (loss exactly 7, or residual exactly B + 1) for the top step: the 474 Four8
optima lifted back, the PIN27 tower members, the AND-tight shapes in STATUS_and.md, the XOR-tight
shapes in STATUS_xor.md. For each, compute the best bottom kill. If all are >= 8, state the lemma
"top loss 7 implies bottom loss >= 8" in the shape language of CoreAnd.lean (the forced partner h
has a cone through every level and is enabled wherever the key is strictly below another; show that
substituting the bottom bits of that key and one other kills the last stage of that cone plus the
three bottom outputs plus the readers). If one family is tight at both ends, it is the cleanest known
picture of O6 and should be added to OBSTACLES.md.

## Numbers produced in this session (all by SAT, CaDiCaL through pysat, not certified)

- Bottom level with every prefix function free, two keys: exactly 5 gates (2, 3, 4 UNSAT; 5 SAT).
- Same, three keys with ties: 6 UNSAT (94 s); 7 not finished.
- Gates depending on key c with every function of (a, b) free: w = 1: exactly 4. w = 2: 7, 8 UNSAT; 9+ not finished.
- Checker level gadget with free injective state encodings: low-end 2 wires, low-end 3 wires, top-down
  5 states on 3 wires: each UNSAT at 6 gates. 7 not finished.
- Two keys, w = 2, 150 nine-gate sorters: bottom kill with wire substitution 6 (75) or 7 (75); with
  constants only 5 (32), 6 (101), 7 (17); top kill 6 (150).
