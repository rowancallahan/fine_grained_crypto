# IsolatedMaskImpossible / IsolatedMaskOpen: paper analysis (approach g)

(`SortVsCheck/Cell33ThinMask.lean:157` `IsolatedMaskOpen`, `:162` `IsolatedMaskImpossible`.  Paper and small Python checks only, no Lean edits.)

## 0. Verdict

* **`IsolatedMaskImpossible` is FALSE.**  There is a 3-key, 2-bit-per-key (Lean `w = 0`) straight-line family `S` containing the outputs of a
  sorter, meeting every hypothesis of `IsolatedMaskImpossible`, for BOTH mask types: an XOR-type mask (57 gates,
  `isolated_example_xor.json`) and an AND-type mask (53 gates, `isolated_example_and.json`).  Both are verified with two independent
  implementations of the Lean definitions (`iso.py`, written for this note; and `thinmask.py` of the lead).  Section 5-6.
* **`IsolatedMaskOpen` is NOT refuted and NOT proved.**  In the examples the conclusion holds with a large margin (kill 29 and 29 versus the needed 5).  The isolated hypotheses force
  only `k1 >= 3` (lemma_K) and `k2 >= 1` (drop_one), i.e. 4 of the needed 5; the fifth class is exactly what is open (section 7).
* The statement "the isolated case never occurs" in `THINMASK.md` is a property of the stored near-minimal circuits, not of sorters.  What forces
  `Mask.TwoKill` in those circuits is *sharing* of subterms; a sorter that does not share them avoids it (section 4).

Everything in sections 1-4 is a precise restatement plus small lemmas I prove below; section 5 is a hand-checkable derivation of the S3-level family; the S2 and
S1 hypotheses of the examples (kill of `top_i`, `KSet`, collapse) are verified by exhaustive program only (section 8 lists the status of every step).

## 1. Precise statement in plain mathematics

Fix `m = 3(w+2)` variables.  Variable `pos i j` is bit `j` (0 = most significant) of key `i in {0,1,2}`.  A function is a map `{0,1}^m -> {0,1}`.

* `norm f` = `f` if `f(0) = 0`, else `not f`.  `Triv f` = `f` is a constant or `+-` a single variable.  `N(S)` = number of distinct `norm f`, `f in S`, `f` not Triv.
  A *class* is a `norm`-class.  `S|rho` (`S.image (precomp (upd t c))`) = the set of restrictions `f|rho`, `rho` a partial assignment (`t := c`).
* `Sym2 x y f`: `f` is invariant under swapping the values of `x` and `y`.  `IndepOf t f`: `f` does not depend on `t`.  An atom is a constant or a positive projection; a *wire* of `S` is an atom or a member of `S`.
* `SL S`: `S` is built from `empty` by inserting `op(u,v)`, `u,v` wires of the current family, `op` any of the 16 binary operations.
* `IsSort F`: for each input `z`, the output keys `F z` are the input keys sorted non-decreasingly (as binary numbers, most significant bit first).
* `KSet S x y g` = `{norm g}` together with the classes of members of `S` that are non-Triv functions of `(z x, z y)` alone.
* `Thru t g f` : `f z = K(g z)(z|t:=0)` for some `K`.  Equivalent form (used everywhere below): *for every point `z`, if `f` changes when `t` is flipped then `g` changes when `t` is flipped.*
* `Masked t c S`: there is `g in S`, `g = op(z t, h z)` with `h` a wire independent of `t`, `g` not Triv, `g` dependent on `t`, `Thru t g f` for every non-Triv member `f`, and
  (every non-Triv member that depends on `t` is in the class of `g`, **or** `g|t:=c` is not constant).
* `TwoKill t c S`: there are members `a1,a2`, non-Triv, with `norm a1 /= norm a2`, such that for `a in {a1,a2}`: `a|t:=c` is Triv, or some non-Triv member `w` with `norm w not in {norm a1, norm a2}` has `norm(w|t:=c) = norm(a|t:=c)`.

**The hypotheses of `IsolatedMaskImpossible`** (`i,a,b` distinct keys, `x = top_a`, `y = top_b`, tops = bit 0 of each key):

* (H0) `F` sorts, `S` is `SL`, every output `F z p` is a wire of `S`.
* (H1) `N(S|top_i:=0) + 3 <= N(S)`.   Put `S2 = S|top_i:=0`.
* (H2) `g in S2`, `g` not Triv, `not Sym2 x y g`; `{t,t'} = {x,y}`.
* (H3) for `c in {0,1}`: `g|t:=c` is Triv, or equals (up to `norm`) the `t:=c` restriction of a non-Triv symmetric member of `S2`.
* (H4) `|KSet S2 x y g| = 3`.
* (H5) `Mask: Masked t' 0 (S2|t:=0)`.   Put `S3 = S2|t:=0`.
* (H6) `not TwoKill t' 0 S3`.

`IsolatedMaskImpossible`: (H0)-(H6) is contradictory.  `IsolatedMaskOpen`: (H0)-(H6) imply `N(S2|x:=0|y:=0) + 5 <= N(S2)`.

## 2. The hypotheses unpacked for a sorter

### 2.1 What S2 contains (this is `two_data`, Lean, proved)
With `top_i := 0`, the top bits of the outputs of the three ranks are `0` (min), `x AND y` (middle), `x OR y` (max).  Hence `S2` contains the classes
`AND(x,y)` and `OR(x,y)` (as wires), a member non-symmetric in `(x,y)` (second output bit), a member depending on `x` after `y := 0`, a member depending on `y` after `x := 0`.
`KSet` thus always contains `AND`, `OR`, and `norm g`; (H4) says there is no further class that is a function of `(x,y)` alone, and either `g` is not a function of `(x,y)` alone or it
is the unique third one.  lemma_K (Lean, proved): under (H2),(H3), `t := 0` kills at least the `|KSet| = 3` classes: `k1 := N(S2) - N(S3) >= 3`.

### 2.2 What S3 looks like (sorter semantics, elementary)
In `S3` the tops of keys `i` and `a` are `0`; the only top left is `t' = y` (say `t = x`).  Write `u_i, u_a, u_b` for the remaining `w+1` low bits of the three keys.
The ordered outputs, as functions of `(y, u_i, u_a, u_b)`:

* rank-min, rank-mid tops: constant `0`; rank-max top: `y` (an atom; Triv).
* `y = 0`: the low parts of the three output keys are `sort(u_i, u_a, u_b)`  (the 3-key sorter of `(w+1)`-bit keys).
* `y = 1` (key `b` is the largest): low part of the max key is `u_b` (atoms), the low parts of min and mid are `sort(u_i, u_a)`.

For `w = 0` (one low bit `p,q,r` per key, `h = p v q`, `m = p q`, maj = majority):

| output | `y = 0` | `y = 1` |
|---|---|---|
| min low `O1` | `pqr` | `pq` |
| mid low `O2` | `maj(p,q,r)` | `p v q` |
| max low `O3` | `p v q v r` | `r` |

So `O1 = pq (y v r)`, `O2 = y ? (p v q) : maj`, `O3 = y ? r : (p v q v r)`.  None of these three is of the form `op(y, w)` with one Boolean wire `w`
(each needs three values of the pair of cofactors), so none is a *pure reader* of `y`.

### 2.3 Unpacking `Masked` (Lemmas 1 and 2, proved)
Let `g = op(y, h)`, `h` a wire independent of `y`, `g` dependent on `y` and non-Triv.  Then `op(0,.)` and `op(1,.)` are not both the same unary map.  Two shapes:

* **XOR-type**: `op(0,.)` and `op(1,.)` are both non-constant (bijections).  They differ, so `g|y:=1 = not (g|y:=0)`, i.e. `g = y xor h xor const`.
* **AND-type**: one of `op(0,.), op(1,.)` is constant (`g = y' and h'`-like; `g` flips only on the set `{h = beta}`).

**Lemma 1 (Thru).**  If `g` is XOR-type, `Thru y g f` holds for every `f`; the Thru conjunct of `Masked` is vacuous.
*Proof.* `g` flips with `y` at every point, so the condition "`f` flips => `g` flips" is true.  QED.
If `g` is AND-type, `Thru` says: `f` flips with `y` only at points where `g` flips, i.e. on `{h = beta}`.

**Lemma 2 (XOR-type Masked).**  `Masked y c S` holds with an XOR-type witness iff `S` has a member `g = y xor h xor const`, `h` a non-constant wire independent of `y`.
*Proof.* (=>) shape. (<=) Thru is vacuous by Lemma 1; `g` non-Triv because `h` is non-constant; the second disjunct holds because `g|y:=c = h xor const` is not constant.  QED.
(Checked on 20000 random straight-line families: `iso_stress.py`, 0 mismatches.)

Consequence: in the stored data 99.8 % of the masks are XOR-type exactly because Masked then only asks that the circuit contain *one* gate `y xor h`.  The mask is
cheap; the content of "isolated" lives entirely in `not TwoKill`.

### 2.4 Unpacking `not TwoKill` (Lemma 3, proved)
Let the *image map* send a class `a` of `S3` to the class of `a|y:=0`, or to `bottom` if `a|y:=0` is Triv.  Its fibers partition the classes.  Then

**Lemma 3.**  `TwoKill y 0 S3` iff there are two distinct classes `a1,a2` such that for each `a in {a1,a2}`: `image(a) = bottom`, or the fiber of `image(a)` contains a class outside `{a1,a2}`.
(This is the definition rewritten; `iso.twokill` brute-forces it.)

**Criterion C.**  If no class has image `bottom`, and exactly one fiber has size `>= 2`, and that fiber has size exactly `2`, then `not TwoKill`.
*Proof.* Any admissible `a1` lies in a non-singleton fiber (singleton fiber: no other class to witness), so does `a2`; the only such fiber is `{c1,c2}`, so `{a1,a2} = {c1,c2}`, and then no
witness lies outside `{a1,a2}`.  QED.

So *isolated mask* just means: after `t' := 0`, the classes of `S3` collapse in exactly one pair.  `drop_one` (Lean) guarantees at least one collapse (the reader `g` merges with `h`).
Lean's `readers_one_class` is the corollary: two pure readers of different classes give two collapses (each merges with its `h`, and `h`'s are outside).

## 3. Why one cannot expect an impossibility proof

For sorters, the *functions* that must be computed already contain, as images under `y := 0`, the 3-key sorter outputs (`pqr`, `maj`, `p v q v r`).  A proof of impossibility would need to show
that any family computing `O1,O2,O3` has a second collapsing pair.  Collapses arise from **sharing** (a gate `a` reading `y` whose restriction coincides with a gate that is also in the family
for another reason, e.g. `y&h&d` and `h&d` both used).  Nothing in `IsSort` forces such sharing, because the circuit may compute `y`-dependent quantities through the single XOR wire
`G = y xor h` (from `G` and `h` one recovers `y = G xor h`, so *no information is lost*) and the intermediate gates may be chosen so that all their `y := 0` images are pairwise distinct,
non-trivial, and different from every `y`-free member.  Section 4 does exactly this.

## 4. The S3-level designs (four variables `y,p,q,r`)

Notation: `h = p v q`, `m = pq`.  Gates (all `op(wire,wire)`).

**XOR-type design** (13 classes: 6 `y`-free, 7 `y`-dependent).

| gate | formula | role |
|---|---|---|
| `h` | `p v q` | free |
| `m` | `pq` | free |
| `u1` | `p v not q` | free |
| `z3` | `not r and u1` | free |
| `z` | `not (r v m)` | free |
| `z2` | `h xor r` | free |
| `G` | `y xor h` | **the single reader of `y`** |
| `X` | `G and z3` | dep |
| `O1` | `m and not X` | output min-low |
| `Y` | `G and z` | dep |
| `O2` | `h and not Y` | output mid-low |
| `W` | `G and z2` | dep |
| `O3` | `r v W` | output max-low |

*Hand verification of the outputs.*  `y = 0` (`G = h`): `X = h z3 = (p v q) not r (p v not q) = p not r`; `O1 = pq and not(p not r) = pqr`.  `Y = h z = (p v q) not r not(pq) = (p xor q) not r`; `O2 = h and not Y = maj` (on `h = 1` it is `0` exactly at `(1,0,0),(0,1,0)`).
`W = h(h xor r) = h not r`; `O3 = r v h not r = p v q v r`.  `y = 1` (`G = not h`, and `z3 = not r` on `h = 0`): `X = not h z3`, so `X = 0` on `m = 1` and `O1 = m = pq`;
`Y = not h z = 0` on `h = 1` so `O2 = h = p v q`; `W = not h (h xor r) = not h r`, `O3 = r v not h r = r`.  These equal the table of 2.2.

*Images under `y := 0`.*  `G -> h`, `X -> p not r`, `O1 -> pqr`, `Y -> (p xor q) not r`, `O2 -> maj`, `W -> h not r`, `O3 -> p v q v r`; the six free gates map to themselves.
All 13 image classes are nontrivial; they are pairwise distinct except `G` and `h` (both map to the class of `h`).  (Printed by `iso_s3_table.py`, from the full 6-variable family.)
By Criterion C the family is **not TwoKill**; by Lemma 2 it is **Masked** (XOR-type, witness `G`).

**AND-type design** (9 classes).  Replace the reader by `G = h and not y` and use

`X = G and not r` (image `h not r`), `O1 = m and not X`, `Y = G and z` (image `(p xor q) not r`), `O2 = h xor Y`, `O3 = r v G`.

Check: `y = 1`: `G = 0`, so `O1 = m`, `O2 = h`, `O3 = r`.  `y = 0`: `G = h`: `O1 = m and not(h not r) = pqr` (on `m = 1`: `not(not r) = r`), `O2 = h xor ((p xor q) not r) = maj`, `O3 = r v h`.
Here `Masked` holds with the AND-type witness `G`: every member `f` depends on `y` only through `G` (all `y`-reading gates are `G` and gates whose inputs are `G` and free wires), so `f` flips with `y` only where `G` flips;
and `G|y:=0 = h` is non-constant (second disjunct).  Images: `G -> h`, the rest as before; again exactly one non-singleton fiber `{G,h}` of size 2: `not TwoKill`.

(Both designs have exactly one pair, `{G, h}`, colliding.  The XOR trick `y = G xor h` is what lets all other gates avoid reading `y`.)

## 5. Lift to a sorter on 6 variables (the counterexample)

Variables: `T0, L0, T1, L1, T2, L2` = top and low bit of keys 0,1,2 (`w = 0`).  `i = 0`, `a = 1`, `b = 2`, `x = T1`, `y = T2`, `t = x`, `t' = y`, `p = L0, q = L1, r = L2`.
Let `sigma = T0 v T1` (so `sigma = 0` on the region `R = {T0 = 0, T1 = 0}`).

The family `S` (script `iso_build.py`) consists of:

1. **A-part**: the gates of the section-4 design on `(y, p, q, r)`; they depend on no top other than `T2`.  Outputs `A = (O1, O2, O3)`.
2. **B-part (guarded sorter)**: a 3-key comparator network `B` (from `kf.py`, 3 comparators) sorting the keys everywhere.  Each atom `v` is replaced by `v~ = sigma and v`; each gate
   `c = op(u, v)` of `B` by `c' = op(u~, v~)` followed by `c~ = sigma and c'`.  So `c~ = sigma and c` where `c` is the true value of the gate of `B` (induction), and `c~ = 0` when `sigma = 0`.
3. **Outputs**: the top bits are computed directly: min-top `= T0 T1 T2`, mid-top `= maj(T0,T1,T2)`, max-top `= T0 v T1 v T2`.  Each low output is
   `out_P = (A_P and not sigma) v B~_P`, i.e. `A_P` when `sigma = 0` and the true sorter value (from `B`) when `sigma = 1`.

*It sorts.*  When `sigma = 0` we are in `R` and the keys are `(0p, 0q, y r)`, whose sorted outputs are the section-2.2 table, which `A` realises; when `sigma = 1` the B-part is correct.
Exhaustively verified on all 64 inputs by `iso_verify.py` (`IsSort`, ascending, MSB first) with a second evaluator (`kf.sort_ok`).

*S3 is exactly the design family.*  Restrict `T0 := 0, T1 := 0`: `sigma -> 0`; every `v~ -> 0`, every `c' -> op(0,0)` (a constant), every `c~ -> 0` (all trivial); `out_P -> A_P v 0 = A_P`;
the A-part is unchanged; the top-outputs become `0, 0, y`.  So `S3` = (design family) + trivial members: `N(S3) = 13` (XOR) / `9` (AND), and (H5),(H6) are those of section 4.  (Program: `iso_s3_table.py`.)

*The S2-level hypotheses* (H1),(H2),(H3),(H4) **are verified by exhaustive program, not by hand**:

* `N(S) = 57`, `N(S|T0:=0) = 41`: kill `16 >= 3` (H1).  (AND-type: `53 -> 37`, kill 16.)
* `g = x and not y` (a gate produced by the B-part guards; as a function on `(x,y)`: values `(00,01,10,11) = (0,0,1,0)`), not symmetric.  (H2)
* (H3): `g|x:=0 = 0` and `g|x:=1 = not y` are Triv.
* (H4): the classes of `S2` that are functions of `(x,y)` alone are exactly `x y`, `x v y`, `x not y`: `|KSet| = 3`.  (The tops are computed directly so as not to produce `not x and y`.)

Result of `iso_verify.py` (saved in `iso_verify.out`): 2 instances per variant (`i = 0, t = T1` and `i = 1, t = T0`, same structure), mask type `xor` / `and`, `TwoKill = False`, `k1 = 28`, `k2 = 1`.

**Theorem (refutation).**  `IsolatedMaskImpossible` is false (at `w = 0`, for both mask types).
*Proof.* The family of this section satisfies (H0)-(H6) (by the above), so the statement `... -> False` fails.  QED (modulo the status table in section 8).

Reproduce: `python3 iso_build.py xor|and` (writes the JSON), `python3 iso_verify.py` (all checks), `python3 iso_s3_table.py` (class/image tables), `python3 iso_stress.py` (Lemma 2 stress),
`python3 iso_xval.py <files>` (cross-validation of `iso.py` against `thinmask.py` on stored families: 6 of 6 MATCH, including instance multisets).

## 6. Why the data never showed it

`THINMASK.md` states the hypotheses are met 3612 times, always with `Mask.TwoKill`.  Those families are optimal or near-optimal circuits from searches; they share the subterms
`y h d` / `h d` in the sense of section 3.  The counterexample has 57 / 53 gates (the optimal sorter has about 22), carrying a *disjoint* guarded copy of a standard sorter.
That is allowed by the statement (`S` is any straight-line family containing the outputs as wires).  No hypothesis of the Lean Props mentions minimality.

## 7. What this says about `IsolatedMaskOpen`

* In the examples: `k1 = N(S2) - N(S3) = 28`, `k2 = N(S3) - N(S3|y:=0) = 1`, total `29 >= 5`.  The surplus of `k1` comes from the 20+ guard gates `sigma and ...`, each a
  reader/dependent of `x` in `S2` (`sigma|T0:=0 = x`) which dies at `x := 0`.
* The two generic bounds are `k1 >= 3` and `k2 >= 1` (isolated gives exactly `k2 = 1` in the examples; in general `k2 >= 1` only).  So `Open` in the isolated case is the statement `k1 + k2 >= 5`,
  i.e. *one more death somewhere*.  It cannot be obtained from the mask (the examples have `k2 = 1`); it must come from the `x`-step or from the sorter.
* Heuristic route to a counterexample of `Open` (NOT built): take `g` itself to be the XOR reader of `x`, `g = x xor H` with `H` a `y`-dependent `x`-free member (e.g. `H = G_y`, the single
  reader of `y`), route all `x`-dependence through `g` (`x = g xor H`), and choose all intermediate gates with distinct non-trivial images.  Then `x := 0` kills only `AND, OR, g`
  (`k1 = 3`) and `y := 0` kills only `G` (`k2 = 1`): total 4 < 5.  Obstacles I did not resolve: the images of `g`-reading gates under `x := 0` are `G_y`-reading gates that are `x`-free members
  of `S2` as well (collision, hence extra deaths) unless the circuit avoids computing them as separate members, which requires a different decomposition of every output.  I could
  neither construct nor exclude it.  **So the truth of `Open` is undecided by this note.**
* If the lead keeps `ThinMaskedOpen3` as a target, the route "isolated case is impossible" must be abandoned; the replacement is the direct count `k1 + k2 >= 5` for single-reader
  `S3`.  A necessary extra hypothesis that might make `Open` provable is a restriction on `S` (e.g. closedness of `S` under the restrictions used, or minimality), but nothing in `ThinMaskedOpen3` as stated includes one.

## 8. Referee report (adversarial re-read)

Status key: **P** = proved on paper in this note; **L** = proved in Lean (cited); **C** = verified by exhaustive program on the specific instance, not by a hand argument; **S** = stress-tested only; **GAP**.

| # | step | status | comment |
|---|---|---|---|
| 1 | Plain statement (section 1) matches Lean | P/reading | I re-read `Defs.lean`, `CheckerExact.lean:101,146`, `TwoKeyFive.lean:62`, `Cell33ThinMask.lean:162`.  Residual risk: a misreading of a Lean definition.  Mitigation: two independent implementations (mine, and the lead's `thinmask.py`, whose `masked` is documented as verbatim) agree on both examples (identical `k1,k2,twokill,shape`) and on 6 stored families (`iso_xval.py`, instance multisets equal). |
| 2 | `IsSort` convention (ascending, MSB first, `pos i j = i*(w+2)+j`) | L (read) | `Defs.lean:44-59`, `ManyKey.lean:177`; `kf.sort_ok` uses the same.  The check `iso_verify.py` re-sorts integers directly. |
| 3 | Lemma 1 (XOR: Thru vacuous) | P | One line. |
| 4 | Lemma 2 (XOR-type Masked iff `y xor h` member) | P + S | Proof is 3 lines; `iso_stress.py` 20000 random families, 0 mismatches. |
| 5 | Lemma 3 / Criterion C | P | Rewriting of the definition and a 4-line counting argument. |
| 6 | Sorter outputs of S3 (2.2) | P (elementary) | Sorting semantics; for `w = 0` re-checked by the program (outputs equal the target tables). |
| 7 | S3-level design: outputs and images (section 4) | P (hand) + C | Hand verification above; the 13-class image table is printed from the full family by `iso_s3_table.py`. |
| 8 | Lift: S3 equals design + trivial (section 5) | P + C | Argument is the guard computation; also checked as a set equality of classes by the program (`N(S3) = 13 / 9`, same fibers). |
| 9 | `S` is `SL` | C | The JSON is a straight-line program in `kf` format; every gate input is an atom or an earlier gate by construction; members that coincide with atoms are not inserted (they are atoms).  I did not re-derive the Lean `SL` inductive derivation by hand. |
| 10 | (H1) `kill(top_i := 0) = 16 >= 3` | C | Program. |
| 11 | (H2)-(H4) at `S2`, `g = x not y`, `|KSet| = 3` | C | Program (both implementations); no hand derivation of the list of `(x,y)`-functions of `S2`.  Looked at once: `{xy, x v y, x not y}`. |
| 12 | (H5),(H6) in the Lean sense (including the `IsWire` side condition for `h`) | P + C | `h = p v q` is a member (wire). |
| 13 | Conclusion "IsolatedMaskImpossible is false" | complete modulo 1, 9, 10-11 | The only parts not argued by hand are the S2/S1 numerical hypotheses (steps 10-11); they are finite checks and independently reproduced. |
| 14 | `IsolatedMaskOpen` | **GAP** | Not proved, not refuted.  The examples satisfy its conclusion by a wide margin.  Section 7 lists the exact missing inequality (`k1 + k2 >= 5` when `k2 = 1`). |
| 15 | "Open is false via `g = x xor H`" | **GAP** (idea only, not built) | Explicitly marked as unresolved. |

Adversarial remarks I tried to answer:

* *"Is the counterexample cheating by allowing padded circuits?"*  The Lean statement quantifies over every `SL S` containing the outputs as wires; there is no minimality hypothesis.  If the lead intends minimal circuits, the Props must say so.
* *"Does `i = 0` with `a = 1, b = 2` lose generality?"*  No: the Prop is `forall i a b`; one instance suffices to refute `forall`.
* *"Is `Masked`'s `h` allowed to be an atom or constant?"*  Irrelevant here: `h = p v q` is a member.
* *"Could `thinmask.py` and `iso.py` share a bug?"*  They share the idea `restrict by index maps` but no code; `thinmask.py`'s TwoKill logic (the `Cc` grouping) is different from `iso.twokill` (explicit pair enumeration), and both say `False`.
* *"Is `k2 = 1` consistent with `drop_one`?"*  Yes (`drop_one` gives `>= 1`).

Honest conclusion: **a refutation of `IsolatedMaskImpossible` (complete as an existence proof, with the S2-level hypotheses established by exhaustive computation rather than by a hand argument);
`IsolatedMaskOpen` stays open.**

## 9. Files

`iso.py` (exact definitions), `iso_build.py` (construction), `iso_check.py` (instance finder), `iso_verify.py` / `iso_verify.out` (all checks), `iso_s3_table.py` (class tables, Criterion C),
`iso_stress.py` (Lemma 2), `iso_xval.py` (cross-validation vs `thinmask.py`), `isolated_example_xor.json`, `isolated_example_and.json` (straight-line programs in `kf` format: wires 0..5 inputs `T0 L0 T1 L1 T2 L2`, `-1` = constant 0, gate `k` is wire `6+k`).
