# B2 per-bit elimination for LE(w): what works, what does not (no proof of 3w - c0 found)

Status: **no Lean proof of `CmpLowerOpen (3w - c0)`**. Below: rigorous observations, SAT data
(`synth.py` here; `cmp_sat.py`/`cmp_3_*.log` are a sibling's), and the exact point where a proof stalls.
Notation: keys A (a-bits), B (b-bits), MSB first; LE_w = [A<=B]; LT_w = [A<B]; R = LE_{w-1} on the lower
bits z'; (t, y) = top pair (a_top, b_top). LSB pair = (a, b) = (a_{w-1}, b_{w-1}).
Ripple: c1 = [a<=b] (1 gate), then 4 gates per stage: 4w-3.

## 1. Facts (proved on paper; accounting is the class-family one of `u2_inv`/`mask_inv`)

F1 (top pair, masked case). Suppose every class depending on t factors through one gate g = t xor h
(h a wire independent of t), the only B2 case where `u2_two_kill` fails. Then f = F(g, z); put
P = F(0,.), Q = F(1,.). From f|_{t=0} = y OR R and f|_{t=1} = y AND R:
  P xor Q = y xor R;  P = Q = y on {y = R};  P|_{y=0} <= R <= P|_{y=1}   ("sandwich").
Paul's t := h xor c makes g constant for either c (XOR) and, for every non-degenerate B2 gate op,
for at least one c (op(h xor c, h) is constant for c = 0 or 1 unless op is a projection). The reader of
g collapses too, and f is not itself g (it depends on y), so **2 classes die for the chosen c**, exactly
as in `u2_inv` with "absorbing constant" replaced by "absorbing substitution". The restricted function is
P or Q. Ripple: h = y, P = R, Q = y, and the substitution kills the whole 4-gate stage.
So the masked case is NOT lost by 1: it loses 2 (t) and then y can lose 1 more (`Mask.drop_one`) *provided
the restricted function still depends on y through some surviving class*. The gap is not the count, it is
the **target of the induction**: P (or Q) can be trivial (P = y when h = not y) or any member of the
sandwich, not a comparator.

F2 (closure). Let S_w = {T : LT_w <= T <= LE_w} (ties A = B broken arbitrarily). Then
 * restricting the LSB pair (a,b) to any constants gives a member of S_{w-1}; (a,b) in {(0,0),(0,1),(1,1)}
   gives exactly LE_{w-1}, (1,0) gives LT_{w-1};
 * substituting a (or b) by ANY wire not depending on it (Paul, a := h xor c) stays in S_{w-1}, with
   b as an extra free variable (T|_{b:=beta} in S_{w-1} for each beta), so L(T') >= W(w-1) regardless.
 * LE_w itself is in S_w; Paul at the LSB end is what forces the larger family.
W(w) := min over S_w of L(T). Exact (own SAT, size counted with exactly-s gates, all gates used):
 W(1) = 0 (T = b), W(2) = 4 (T = MAJ with carry-in a single variable), W(3) >= 7 (s <= 6 UNSAT; s = 7 not
 finished). So slope 3 holds on the data, consistent with W(w) >= 3w - 2.

F3 (LSB pair, constants only). The four constant restrictions of (a,b) all stay in {LE, LT}, which are
equivalent by key swap, so no sandwich is needed in the "pure constant" cases:
 * if the reader gates of a and b span >= 3 distinct classes, a := alpha, b := beta kills them all (a reader
   becomes a literal of its other input): 3 kills, done.
 * a single gate g reads both (|A u B| = 1): g is AND-type (c1 = [a<=b]), a := 0 kills g and every reader
   of g. If g has out-degree >= 2: 3 kills (this is the ripple case). If g has one reader k = op(g, v):
   k AND-type: kills g, k, reader of k (k is not the output for w >= 2) = 3. k = g xor v (XOR): constants
   give only 2; Paul (a := 1, b := v xor c) gives g -> literal of v, k -> constant, reader of k -> 3 kills, but
   the restricted function is LT_{w-1} or LE_{w-1} with tie-break v: **it leaves LE/LT and lands in S_{w-1}**.
 * |A u B| = 2: not analysed in full (XOR/XOR masking of a and b by different gates with out-degree 1 is the
   suspect configuration; Paul on both gives >= 3 kills but again lands in S_{w-1}).
So the only open configurations are XOR-masked LSB readers of out-degree 1, and all of them need the
induction on S_w (or S_w-with-extras), not on LE_w.

## 2. Why the induction on S_w does not close as stated

 (i) Members of S_w with inessential LSB pair exist (T = LT' or LE' tie-broken by a single free variable
 e, i.e. G_{w-1}(e), the carry-in comparator; a, b not read). They lie in S_{w-1} (with extras), so
 the step "eliminate the LSB pair, lose 3" has nothing to eliminate; the bound 3w-2 for them needs a
 +3 that the potential must carry (data: L(G_1) = 4, L(G_2) = 8 [s = 7 UNSAT, 387 s], i.e. 4w, so slack
 exists, but a proof must charge it).
 (ii) Paul with an arbitrary wire h can make the restricted function trivial (P = y) or any element of
 the sandwich; the induction hypothesis is only useful for elements of S_{w-1} AND needs W(w-1) >= 3w-5
 which is the very statement being proved (fine) but restricted to T whose LSB pair is *used*.
 A potential of the form "3 * (number of pairs whose LSB pair is essential) - 2 + (carry-in slack)" is
 what would have to be defined; I did not find a clean one.

## 3. Answer to "is there a (w-1)->w extension costing only 2 more?"
No such extension in any exact data point: LE: 1, 5, (7 UNSAT) 8 or 9 at w=3 [sibling: G=9 SAT];
carry-in G_w: 4, 8; W(w): 0, 4, >=7; L(y OR R_2) = 6 = L(R_2) + 1 (own SAT; and L(y OR R) >= L(R)+1
holds in general: y := 0 kills y's reader and leaves R). Hence the slope-2 phenomenon of Paul's
substitution (checker[t:=h] = y AND R costs only cost(R)+1) is a feature of the *restricted function*,
not of an extension: it is repaired by counting the extra +1 from y (L(y OR R) >= L(R)+1) *if* the
substitution kills 2 (F1 gives that) and the induction is run on S_w (F2). That gives 2 + 1 + [L(R)] = 3
per bit in the masked case, but only when P or Q keeps depending on y and stays comparator-like; in
general (F1 sandwich, h arbitrary) neither is guaranteed. A rigorous amortised version (e.g. 5 gates
per 2 bits) was not found; the data do not require one.

## 4. What a proof still needs (precise)
 1. A Lean `sl_comp_lit` (straight-line families are closed under t := literal-of-wire; the current
    `sl_comp`/`drop_set` need atom coordinates) and a Paul version of `mask_inv` (2 kills for
    any non-degenerate masking op, c chosen per op).
 2. Closure: define S_w with extras; prove restriction lemmas of F2 (LSB, so needs a `snoc` analogue of
    `embc`/`val_key_embc`; top-bit versions exist: `Fn_embc`).
 3. The case |A u B| <= 2 of F3 and the potential for T with unused LSB pair (section 2(i)).
 4. Base: W(2) = 4 (SAT; or reuse `Chk22` for LE_2 = 5 on the sub-family).
Items 1-2 are infrastructure (a few hundred lines); item 3 is the real mathematics and is open.

## 5. Files
 `synth.py` (exact B2 synthesis; env `DC=1` tie-break don't-cares = W, `YOR=1` y OR R, arg `c` carry-in);
 logs: `dc_w3_s*.log` (W(3)), `g2_s7.log` (G_2 > 7).
