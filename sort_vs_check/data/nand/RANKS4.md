# RANKS4: does min + 2nd + max (or 3rd) force M-drop >= 4 per bit? Status: NOT proved (search evidence only)

Scripts: `hypmin/ranks4/` (`ranks4_dd.py`: SAT with a bound on deaths and on drop; `ranks4_uniq.py`/`ranks4_uniq_run.py`: SAT with
"image of a given output is unique"; `ranks4_d5.py`: min drop 5 families; `ranks4_cls.py`: prints (h0,h1)=(f|x=0, f|x=1) per member, deaths and
merge groups). Raw outputs `hypmin/ranks4/r*.txt`, `rdd*.txt`. Column model of HYPMIN.md (x, y_1..y_n, n=2 unless stated), K = number of members.
Notation: for a member f write f = (f0, f1), f0 = f|x:=0, f1 = f|x:=1, as functions of y. Drop = deaths + merge excess
(deaths: non-atom member whose f0 is an atom; merge excess: sum over non-atom images of (fibre size - 1)).
e := AND(y) (= E_0), O := OR(y).

## 1. What the search says (all n = 2 unless stated)

| hypothesis | deaths <= 3 | min drop |
|---|---|---|
| min + max | SAT K>=8, drop 4 (3 deaths + 1 merge, T merges with free O) | 4 (drop<=3 UNSAT K<=12; but drop 3 SAT at n=3, K=12) |
| min + 2nd | SAT K>=8; **drop 3 at K=10** (3 deaths, no merge) | 3 |
| min + 2nd + max | SAT only from K=12, and then drop >= 6 (>= 3 merges): "deaths<=3 and drop<=5" UNSAT K<=12 (`rdd5_m2M.txt`) | 5 at K=12 (`r5_m2M.txt`) |
| min + 2nd + 3rd | same: deaths<=3 and drop<=5 UNSAT K<=12 (`rdd5_m23.txt`); drop<=4 UNSAT K<=12 | 5 at K=11 |
Also: deaths<=3 with the image of T (resp. s) unique: UNSAT K<=12, SAT at K=13 (drop 6-7): so T need not be the merging member.

Families of drop exactly 5 (classified with `ranks4_cls.py`):
* K=12 (m2M): 4 deaths {mo, c, d, d'} + 1 merge {T ~ free O}; d = NAND(x, ~e) = (1, e), d' = NAND(x, O) = (1, ~O): a SECOND free-input reader of x.
* K=13 (m2M): 5 deaths, no merge.
* K=14 (m2M): 4 deaths + 1 merge {T ~ O} again.
So the "extra" unit is either a fourth x-reader (death) or a merge of T with the free residual OR.

## 2. Hand analysis (what is proved on paper, with the Lean tools already in PerBit.lean)

Setting: S NSL, rho = fix0 x, mo in S, mo <= x, mo = ~c with c in S (inverter case; otherwise four_or_inverter gives 4 deaths),
sensitive wire at z0. Deaths so far: mo (-> 0), c (-> 1), and by `extra_death` a third d.
Let D be the full set of deaths. By `agree` (induction over the NSL): for every z with x = 1, if all members of D agree at z and rho z,
all wires except x agree. Death d with limit kappa_d (0/1) flips exactly on Phi_d = {x=1, d = ~kappa_d}. Hence the Phi_d must cover every
point where some wire other than x is sensitive. For the sorter: out_i = o_i v (x & E_i) (exactly, from the prefix-sorting argument:
with the last key's top j bits 0, only the key position of the zeroed key moves; o_i = out_i|rho, E_i = [number of other keys with
prefix 0 equals i] is x-free, E_i pairwise disjoint, E_i & o_i = 0). mo = x & E_0, so Phi_mo = Phi_c = {x=1,E_0=1}; out_i, i>=1, is
sensitive exactly on {x=1, E_i=1}, where mo, c agree. So d must flip on {x=1, E_0=0} entirely (if s, T, and all out_i, i>=1 present;
on E_1 u E_n if only s, T). Consequences of "exactly three deaths {mo,c,d}" (all provable by the same induction):
1. d = NAND(x, v) for a wire v of the prefix before d (the input of d that flips at a sensitivity point can only be x: the prefix family
   before d has deaths inside {mo,c}, so `agree` applies to it). kappa_d = 1 (a death to 0 would need both inputs equal to the dead-to-1 member
   c, giving mo).
2. Only c, d (and mo = NAND(c,c)) read x directly; any further NAND(x,w) is a member with f0 = 1, hence a 4th death unless it is c or d
   (in particular ~x = NAND(x,x) is a 4th death unless d = ~x). All other members are NAND-combinations of free wires and c, d, mo.
3. Outputs out_i, i >= 1 carry x only through the single wire d (c, mo agree there): a "cut-wire" picture: delta := value of d,
   h = Theta_h(delta; free), P_h = h|delta=1 = h0, Q_h = h|delta=0 = h1 on {x=1,E_0=0}.
   Example gadget T = NAND(d, NAND(w, d)) = x2 v w (x2 = x & ~E_0, w free): T0 = w, so T merges with the free member w (observed in
   the SAT solutions; I did not prove it is the only depth-2 gadget). Deeper gadgets (3 levels, e.g. NAND(NAND(NAND(d,X),Y),Z) = x2 Y v ~X Y v ~Z) exist and
   can be merge-free for ONE output; K=13 deaths<=3 worlds with unique T image exist. So the merge is not located at a fixed member.

What is NOT proved: "3 deaths forces at least one merge (given min, 2nd, max)". The above reduces it to a statement about merge-free
cut-wire circuits (P_h pairwise distinct non-atoms over free members and the cone of d): the set of gadgets is infinite (depth unbounded),
and the SAT evidence is only K <= 12 (n=2). I did not find a short invariant. The data show that neither min+max nor min+2nd alone suffices
(min+2nd: drop 3 at K=10; min+max: drop 3 at n=3, K=12), so any proof must use s and T together (disjoint sensitivity regions E_1, E_n
routed through the single wire d), which is where merges are forced in the SAT solutions.

## 3. Why the column-model data do not directly transfer to Lean

* The real column functions are not thresholds: other keys have prefixes p_k in [0, 2^{j+1}) and the exact structure is out_i = o_i v (x & E_i)
  with E_0 = [all other prefixes nonzero] != residual min. The merge partners found in the column model (free O = T0, A) are then different
  functions; a proof must be stated for abstract x-free o_i, E_i with the properties above, not for thresholds.
* The Lean sorter API (`IsSort`: bit_zero_of_one, bit_one_true, bit_zero_of_two, all_true) gives only pointwise facts at hand-picked points.
  The exact identity out_i = o_i v (x & E_i) is not available and would have to be proved (sorting is determined by prefixes) before
  `nandBitKill_four` can be instantiated; a merge needs EXACT function equality f|rho = g|rho, not pointwise.

## 4. What a complete proof would need

(a) Abstract lemma LOCAL: NSL S, x, mo = ~c (c in S), s, T, o_i, E_i as above  =>  NF(S|rho) + 4 <= NF S.
   Case 1: >= 4 deaths (done in PerBit via NF_image_merge). Case 2: exactly 3 deaths {mo, c, d}: prove a merge exists in the cut-wire circuit.
   A certificate route: show WLOG (by removing members outside the cones of mo, s, T and by a depth-compression argument: replace a
   merge-free gadget of depth >= 4 by a shorter one without changing P-values) that K <= K0, then check all NSL families with K <= K0 by SAT
   (K0 >= 13 at n=2 is already out of reach; n general needs symmetric reduction in E_i). The compression step is the real mathematical content
   and has not been found.
(b) Local-to-global instantiation: exact sorter identities (above) in Lean, then `nandBitKill_four : NandBitKill (fun _ _ => 4) 0` and
   `nand_sorter_four_eight_103` (5w-1 + 4w(n-2) = 39 + 64 at w=8, n=4).
Nothing in (a) or (b) was added to Lean in this session; no Lean file was changed, so the earlier statements and axiom status are untouched.
