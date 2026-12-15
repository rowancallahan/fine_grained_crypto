# Selector-witness and two-partner tests for key removal (data only)

Scripts (`keykill/`): `selector.py` (all measurements, 60 s total), `agg_selector.py` (tables below), `cover_sel.py` (containment test).
Circuits: 54 deduplicated sorter circuits in cells (3,2),(3,3),(4,2),(4,3) = machine-motif seeds (path `git show origin/lead/machine-motif:./data/machine/nand/circ_sort_*`, 12/14/14/12 per cell incl. annealed) + `keykill/out/*.json`.
Members = distinct non-constant non-literal functions among live gates (f, not f separate); kill(k,c) = M(S) - M(S|k:=c^w) = dead + merge loss, dead = members whose restriction is constant/literal.
Every number is "min over circuits" of the stated quantity; "max over (k,c)" = the prover's best choice; "all" = every (k,c).

## 0. Direction of implications (checked on all 54 x n x 2 cases)
Let sigma fix the other keys to constants, rho = (k := c). Restrictions commute: (g|rho)|sigma = (g|sigma)|rho, and literal/constant restrict to literal/constant.
- HOLDS (verified, chain_ok = True everywhere): g dead in S|rho  =>  g|sigma|rho is constant/literal ("dead in the two-key world"). So dead(S) is inside E_sigma := {g : g|sigma|rho dead}.
- FAILS: E_sigma => dead(S). A member can be a non-atom of the other keys in S|rho and only look dead after sigma. Equivalently: survivors of the two-key world are survivors of S|rho, which gives only a LOWER bound M(S|rho) >= #(distinct restrictions of survivors); an upper bound on M(S|rho) (what the lemma needs) requires deaths in S itself, which the 2-key world cannot certify.
- Empirical containment (not proved; all 54 circuits, every k, both sides): dead(k,c) subset of  U_k := union over partners i and extreme sigma of A_{i,sigma}, A = {g : g|sigma nonconst, non-literal, depends on key k}  (dead members not in U_k: 0 in every case). Reverse containment is far from true (U_k is 48-64% of M, dead is 15-35%).
- A natural wrong chain: "A_{i,sigma} members die when k := c" is false (table 2).

## 1. Selectors
k-selector: exists full constant assignment tau of the other keys with g|tau = x_{k,j} or its negation (Msel); "ext" version: tau restricted to extremes (z keys 0^w, rest 1^w, so output block z equals key k: this is the (block r, bit j) witness; Msel_ext). Condition (b) "independent of k and non-constant under another restriction" tested with the other keys each free/0^w/1^w (Msel_b; note with ALL other keys constant it would be impossible, so (b) needs partial restrictions).
| cell | 5w-1 | nw | Msel (min over circ of max over k) | Msel_ext | Msel_b | dying selectors at best (k,c) [any / ext / (b)] | matching (r,j)->dying member |
|---|---|---|---|---|---|---|---|
| (3,2) | 9 | 6 | 21 | 17 | 2 | 10 / 10 / 2 (0 at argmax kill) | 4 |
| (3,3) | 14 | 9 | 34 | 22 | 2 | 12 / 12 / 2 | 5 |
| (4,2) | 9 | 8 | 28 | 22 | 4 | 9 / 8 / 0 | 5 |
| (4,3) | 14 | 12 | 47 | 28 | 4 | 12 / 10 / 0 | 6 |
Over ALL (k,c) the minimum number of dying selectors is 4/6/7/10 (any) and the minimum matching is 2/3/5/6.
Findings:
- Number of selector members is large (Msel 17-47, roughly 25-40% of M) but dying selectors are only 10/12/9/12 at the best (k,c): below 5w-1 = 14 at w = 3 (12 < 14 at (3,3) and (4,3)), so "dying selectors >= 5w-1" is FALSE (counterexamples: (3,3) and (4,3), annealed circuits).
- Injective (r,j) -> distinct dying member: the maximum matching is 4/5/5/6, versus nw = 6/9/8/12 pairs. FALSE for every cell (and the extreme blocks r = 0, n-1 have only a = w forced deaths anyway). The reason: a selector g with g|tau = x_{k,j} need not die under k := c WITHOUT tau; (g|rho) is just some function of the other keys, usually a non-atom.
- Condition (b) is rare (Msel_b <= 4) and its dying members are 0-2: the "independent of k yet non-constant" filter kills the idea.
No usable f(n,w) for dying selectors: 10,12,9,12 at best, 4-10 worst.

## 2. Two partners
A_{i,sigma}: members g with g|sigma non-constant, non-literal and depending on key k; sigma = the 2^(n-2) extreme assignments of the other n-2 keys (all make (k,i) a two-key sorter). E = those A-members with g|sigma|rho dead; "A and dead" = A-members dead in S|rho. Union U = A_{i,sigma} u A_{i',sigma'} over i != i'. "min-of-max" = min over circuits of the best value over (k,c) and choices; "min-of-all" = worst over (k,c) and choices; Ud = |U and dead|.
| cell | 5w-1 | |A| worst choice (min-of-max / all) | |E| worst (min-of-max / all) | |A and dead| worst sigma (min-of-max / all) | |U and dead| worst pair (min-of-max / all) | |U and dead| best pair (min-of-max / all) |
|---|---|---|---|---|---|---|
| (3,2) | 9 | 14 / 11 | 14 / 5 | 6 / 0 | 13 / 1 | 20 / 7 |
| (3,3) | 14 | 27 / 24 | 27 / 7 | 19 / 0 | 28 / 1 | 41 / 12 |
| (4,2) | 9 | 17 / 12 | 17 / 6 | 1 / 0 | 1 / 0 | 19 / 7 |
| (4,3) | 14 | 36 / 21 | 36 / 9 | 4 / 0 | 4 / 0 | 41 / 15 |
Best pair/(k,c) value of |U and dead| is just |dead| (= 20/41/19/41 at argmax kill): the union over choices is the whole dead set, so the best pair carries no information beyond kill itself.
- |A| (members that are non-atom and k-dependent under one sigma) is >= 11/24/12/21, always >= 5w-1 ... (3,2): 11 >= 9, (3,3): 24 >= 14, (4,2): 12 >= 9, (4,3): 21 >= 14. This is the data behind nf_step (>= 5w-1 non-atom members), but |E| (those that actually die in the 2-key world) is already smaller (5/7/6/9 worst) and
- |A and dead| for a FIXED partner choice is 0 in the worst case in all four cells and, at the best (k,c) but worst sigma, 6/19/1/4: dies in S for few of them. At n = 4 the union of two partners (worst pair/sigma) has only 1 (w=2) or 4 (w=3) dying members, far below 5w-1 = 9/14 and below 5w-3+2. At n = 3 (single partner structure, 2 free partner choices) the worst pair gives 13/28 at the best (k,c), >= 5w-1, but that is a (k,c)-adaptive statement for n = 3 only and min-of-all is 1.
- Counterexample numbers for "every member of A_i u A_i' dies": at n = 4, w = 3, argmax-kill (k,c), min over circuits of dying fraction of the union = 4/36 (|U| = 36, 4 dead) in the annealed circuits.
- Chain: dead(S|rho) subset E_sigma (always) and dead subset U_k (empirical, 0 exceptions); but E_sigma not subset dead, A_{i,sigma} not subset dead, and dead not subset A_{i,sigma} for a single sigma (|A and dead| < |dead|). So the available partner-based inequality is  kill >= |dead| and dead <= |U_k|, an upper bound on what two partners can give, never a lower bound.

## 3. Verdict
Neither idea yields a lemma. (1) Dying selectors: 10/12/9/12 at the best (k,c) (< 14 at w = 3), no injective (block,bit) -> dying member (matching <= 6 < nw). (2) Partner sets: any fixed pair (i,sigma),(i',sigma') has |U| >= 21 members but as few as 0-4 of them die in S|rho at n = 4; the two-key death certificate (E) transfers to S only in the wrong direction (dead in S => dead after sigma). The surviving true facts are: a = w forced deaths (outputs), nf_step in the two-key world (>= 5w-1 non-atom k-dependent members: |A| >= 11/24/12/21 here), and the empirical containment dead subset of union of A over partners. A proof must exhibit deaths in S itself (e.g. the reconvergent constants), which neither selector witnesses nor partner two-key counts do: both only certify that a member is k-dependent, not that it becomes trivial when k is fixed to a constant while the other keys stay free.
