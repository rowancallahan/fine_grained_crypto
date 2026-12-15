# RANKID: the exact rank identity, and the HYPMIN/RANKS4 search redone against it

Lean: `SortVsCheck/Nand/RankIdentity.lean` (no sorry/axiom/native_decide; axioms propext, Classical.choice, Quot.sound).
Scripts/raw output: `rankid/rankid.py`, `rankid/r_n2_*.txt`.

## 1. The identity (proved)

Setting: `n+1` keys, `w` bits, `IsSort F`, `j < w`, last key `L = Fin.last n`, its bits at positions `l < j` are `false` in `z`.
`clearBit n w j z` = `z` with bit `j` of `L` set to `false` (the `z0` of the derivation), `prefZeroCount n w j z` = `m z` =
`#{t != L : Zp j (key z t)}` (other keys with top `j+1` bits all zero). The derivation was correct as stated; no correction.

    theorem rank_bit_identity (hF : IsSort F) (hj : j < w) (z) (hz : ∀ l : Fin w, l < j → z (pos (Fin.last n) l) = false) (r : Fin (n+1)) :
      F z (pos r ⟨j,hj⟩) = (F (clearBit n w ⟨j,hj⟩ z) (pos r ⟨j,hj⟩) ||
        (z (pos (Fin.last n) ⟨j,hj⟩) && decide (prefZeroCount n w j z = r)))

Corollaries `rank_bit_zero_of_le` (r <= m z  =>  F z0 (pos r j) = false) and `rank_bit_eq_of_ne` (r != m z  =>  F z = F z0 at pos r j).
Proof idea: `rank_lemma` with thresholds `c`: `val(out_r) < c <-> r < #{keys with val < c}`; clearing bit `j` of `L` changes the count
only for the threshold `c = 2^(w-1-j)` (by exactly one), so the rank-`r` output value changes only at `r = m`, from "below the threshold" to "in
[u, 2u)" (u = 2^(w-1-j)); for thresholds `>= 2u` the counts agree, so outputs of rank >= #(top-j-zero keys) are literally equal.
Consequence used below: with `E_r := [m = r]` the `E_r` partition unity (exactly one rank r in 0..n has E_r = 1), `o_r := out_r|x=0` and
`out_r = o_r v (x & E_r)`, `o_r & E_r = 0`; `o_0 = 0` (so `out_0 = x & E_0`, the "min" member `mo <= x` of PerBit is automatic).

## 2. Search against the exact model (n = 2)

Model (`rankid.py`): variables `x` (L's bit j), `y_i` (bit j of other key i), `e_i` (top j bits of key i zero); other key `i` is given the
prefix `(1-e_i, y_i)` (all non-e keys collapsed to one high class; for j = 1, w = 2 this is exactly the true sorter column), L has prefix `(0,x)`.
`out_r` = low bit of the r-th smallest prefix (checked exhaustively n = 2, 3 to equal `o_r | x & [#{i: e_i & ~y_i} = r]`). Families: K distinct
non-atom NAND members over atoms 0,1,x,y_i,e_i, required members = chosen outputs; drop = K - #distinct non-atom images under x := 0;
same WLOG pruning as HYPMIN. At n = 2 there are only 3 ranks, so min+2nd+max = all outputs.

| hypothesis (n=2) | no family at all (feasibility UNSAT) | drop<=4 | drop<=3 |
|---|---|---|---|
| all = min+2nd+max | K <= 10; K = 11..15 TIMEOUT (115 s) | UNSAT K <= 10 (vacuous: nothing feasible there); 11..15 TIMEOUT | UNSAT K<=10 (same), 11,12 TIMEOUT |
| min+2nd | K <= 11; 12 TIMEOUT | UNSAT K <= 11 (vacuous); 12,13 TIMEOUT | - |
| min+max | K <= 11; 12,13 TIMEOUT | UNSAT K <= 12 (K=12 not known vacuous: feasibility there undecided); 13,14 TIMEOUT | - |

n = 3 (7 variables, 128 points) was not attempted: n = 2 already cannot even decide feasibility at K = 11/12.
`deaths<=3 & drop<=4` (as in ranks4_dd) at K=12,13: TIMEOUT.

Answer: the exact model makes the SAT problem much harder than the column (threshold) model: the true outputs `o_r | x E_r` are far from
monotone, a family containing even min+max needs K >= 12, and the solver cannot decide anything at the sizes where families exist.
So the search is INCONCLUSIVE: it neither finds a drop <= 4 family nor refutes one (the only UNSAT claims are at K below the smallest
feasible K, hence vacuous, except min+max K=12 which is a genuine "no drop<=4 family with 12 members" if one exists there). It does not
reproduce or contradict the column-model results (column model: min+2nd+max drop<=4 UNSAT up to K=12, drop 5 at K=12). To get further, the
search must exploit structure (cone-of-x enumeration, see Section 3) rather than raw NAND SAT.

## 3. Unbounded argument for drop >= 4 from the identity: a PLAN, not a proof

Facts that follow from the identity (all x-free functions of (y,e)): `E_0..E_n` pairwise disjoint, cover everything, each nonzero for r <= n
(n >= 2 gives >= 3 regions); `out_r` is x-sensitive exactly on `{x=1} & E_r`; `o_r & E_r = 0`.
1. Death 1: `mo = out_0` has image 0 (`o_0 = 0`). Each distinct direct reader `g = NAND(x,v)` of x (including `NAND(x,x)`) has image 1, so
   deaths >= 1 + #readers. (Proved on paper, elementary.)
2. Single reader: if only one reader g exists, all x-dependence flows through g; at every x = 1 point some output is sensitive (the E_r cover),
   so g must flip at every x=1 point: `g = ~x` as a function. Then every member is `Theta(c; free wires)` with `c = ~x`, image `Theta(1; free)`, and
   `Theta_r(0;.) xor Theta_r(1;.) = E_r` exactly. The member `x & E_0` needs `~c` or an equivalent: second death (the inverter `NAND(c,c)` has image 0,
   equals or is distinct from mo) - this is the "mo = ~c" case of RANKS4; otherwise a third death.
3. Needed: a third death or merge-excess unit, and a fourth. The identity gives what RANKS4 lacked: exact derivative `partial_c out_r = E_r` with
   `E_r` a partition of unity of >= 3 pairwise disjoint nonzero regions. Using the product rule for the derivative of a NAND
   (`partial NAND(a,b) = a0 b0 xor a1 b1`), one must show that any NAND circuit over free wires and c realising three (or n+1) disjoint derivatives
   forces either (i) a second member with image in the atoms (a death), or (ii) two members of the cone with equal image `Theta(1;.)` (a merge).
   This is exactly the cut-wire/merge statement of RANKS4 section 2 (3 deaths force a merge); the identity makes its hypotheses concrete but I did
   not prove it, and no finite-K SAT confirmation exists (Section 2).
Status: the Lean identity is a proof; the drop >= 4 argument is only a reduction to the "derivative algebra" statement above - a plan.
