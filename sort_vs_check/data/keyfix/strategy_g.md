# Strategy g: reduction to the two-key case (status: FAILS at the transfer step; no a>2 obtained)

Script: `strategy_g.py` (uses verify_sl.py). Run: `python3 strategy_g.py plain_3_2.json plain_4_2.json plain_3_3.json adv_3_2_0.json opt_2_2.json`.

## Intended argument
Fix all keys except A, C to constants (j keys := 0^w, n-1-j keys := 1^w) so that the two middle outputs are min/max of (A,C).
rho' = that fixing. S|rho' is a two-key SL family containing a two-key sorter; the two-key kill bounds (TwoKeyFive: 5 per bit,
readers/contraction) say: fixing A := 0^w or 1^w (or C) inside S|rho' kills >= 5w-K classes of S|rho'. Charge these to A (resp. C),
then take the key with the most charge.

## Claim G0 (monotonicity direction) -- FALSE as needed, rigorous
Trivial-under-rho implies trivial under any rho'' extending rho. So dead(A:=a) is contained in dead(A:=a, rho'), NOT conversely.
Deaths found in S|rho' after further fixing A are deaths of S under the 2-or-more-key fixing; they are not deaths of S under the single
fixing A := a. The reduction therefore proves bounds on loss(rho' + A:=a), which is the wrong (upper) side: loss(rho'+A) >= loss(A) only.
Moreover the bounds for S|rho' count classes of S|rho' (many classes of S collapse to one after rho'; classes dead under rho' itself
are not counted), so nothing links them to classes of S.

## Claim G1 (tested): for pairs (A,C) with extreme values, charge = loss(A:=a, C:=c) - loss(C:=c) satisfies charge <= loss(A:=a)
(i.e. the two-key charge transfers to the single fixing). Output of strategy_g.py (min over all ordered pairs/values of loss(A)-charge):
| family | N | single-fix loss min..max | min(loss(A) - charge) | witness (A,a,C,c: lA, lC, lAC) |
|---|---|---|---|---|
| plain_3_2 | 33 | 18..22 | 7 | ok |
| plain_4_2 | 55 | 18..22 | -2 | A=0:=00, C=1:=00: 22, 20, 44  (charge 24 > 22) |
| plain_3_3 | 54 | 28..36 | 10 | ok |
| adv_3_2_0 | 327 | 4..256 | **-94** | A=0:=11, C=2 (designated) :=00: 224, 4, 322  (charge 318 vs lA 224) |
| opt_2_2 | 9 | 7 | 5 | ok |
G1 FAILS (stop here, per protocol). Counterexample adv_3_2_0: with the designated key C=2 fixed to 0 (loses only 4 = 2w), the masked
family S|C is almost entirely alive, and fixing A afterwards kills 318 of its classes -- but fixing A alone kills 224 only; 94
"charged" deaths exist only because of the second fixing. Charges from rho' are thus not disjoint from, nor bounded by, single-key
deaths; with n>=4 the discrepancy also appears in plain networks (plain_4_2: -2).

## Consequence for (a, K)
No (a, K) follows: the reduction yields kill counts for double fixings, which are not usable by KeyStepLin (single key, keeps n keys
with the zero key at an end). Even restricted to the two-key bound itself, the masked family adv_3_2_0 under the designated key loses
exactly 2w, so any argument that charges deaths to a key must use deaths that already occur with the other keys FREE. This is the
same obstruction as PROOF.md item 2/3 (needs the choice of key/value); strategy g adds no new source of kills.
Disjointness of charges across pairs was not examined further since the transfer step already fails.
Not Lean-formalised (nothing finished).
