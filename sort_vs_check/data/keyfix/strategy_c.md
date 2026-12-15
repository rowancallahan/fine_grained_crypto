# Strategy (c): bit-by-bit peel of the fixed key, amortised over its w bits

Scripts (this dir): `strategy_c.py` (prefix-peel losses), `touch_c.py` (Lemma T counts), `zlem.py` (Lemma Z, below).
Families tested: kf network sorters (n,w up to (3,5),(4,4),(5,3)), plain_*.json, opt_2_2, adv_* (masked, one designated key),
gen_* (masked, all keys). All SL-valid / sorter-exact via verify_sl.py.

## Claim chain

**C1 (per-bit peel, all keys): fixing the MSB-first prefix c_0..c_{t-1} of key k to b kills >= 3t classes (>= 2t+t).**
Data: natural/plain networks: marginals 8..20 per bit, cumulative >= 8t -- HOLDS. adv_* non-designated keys: marginals 94..200 -- HOLDS.
**Designated key of an adv family: marginals exactly 2,2,2 (adv_3_3_0 key2:=0; adv_3_2_0 key2:=0: 2,2; adv_4_2_0 key3:=0: 2,2).**
=> C1 FALSE for a pre-chosen key (consistent with the 2w cap); per-bit >2 cannot be guaranteed for a fixed key. STOP: the
amortised count must come from the adaptive choice of the key, not from a per-bit argument on one key.
(Same key with value 1: marginals 11,8,14 / 8,33 / 6,7 -- the masked families only cap the value they were built for; whether ONE key
can be capped at ~2w for BOTH 0^w and 1^w is untested -- kadv.py builds only the 0^w mask. If it cannot, a pre-chosen key suffices and
the 0/1 choice is the whole adaptivity. Cheapest next experiment: extend kadv.unmask to also unmask the max outputs under x:=1^w.)

**C2 (Lemma Z, rigorous, generalises Lemma T + Lemma O).** Fix rho. Let C = nontrivial classes constant under rho; T' = classes not in C
all of whose gates have an input that is a rho-fixed variable or a wire of a class in C. Then loss(rho) >= |C| + |T'|.
Proof: g=op(u,c) with c constant (or a fixed variable) restricts to {const, +-u|rho}; by induction in SL order the image of Z=C u T'
lies in image(non-Z classes) u trivial, so |image| <= N-|Z|. (Same induction as Lemma T.) Not yet in Lean; elementary.
Data (`zlem.py`): checks loss >= Z for all 2n extreme fixings of all families (never violated). Z == loss for natural networks'
designated-style fixings is NOT exact but Z >= 3x(4w) for every key of every natural/plain network (plain_3_3: Z=36 vs 4w=12);
designated key of adv families: Z = 2+2 (w=2), 3+3 (w=3): the 2w cap, tight.
**C3 (adaptive): for every family with n>=3, max over the 2n extreme fixings of Z(rho) >= 4w.** Data: HOLDS on all families,
margin: min over families of max_rho Z / 4w = 3 (plain_3_3 36/12, net 3,3 38/12); masked 7-40x; gen_4_2_1000_0: 84 vs 8; opt_2_2 (n=2): 7 < 8 (n=2 excluded as expected).
Per-key light keys exist (Z<4w): gen_3_3_1000_0 keys 1,2 have Z in 10..31 (<4w=12 for some), gen_4_2 key3 Z=4; so the heavy key varies.
**C3 is unproved**: it is the whole problem restated through Z; no argument found for why SOME key has |C|+|T'| >= 4w-K.

**C4 (touch + outputs alone, Lemma T + O): max_k |T_k u O_k| >= 4w - K.** Data (`touch_c.py`): plain networks 16/16 (w=4), 20/20 (w=5):
exactly 4w, so it is borderline-true there; adv families huge because masks put fan-out on the other keys (|T_k'| ~ N/5).
**FAILS on gen_* (all keys masked chains)**: gen_3_2_1000_0 max |T u O| = 6 < 8; gen_3_3_1000_0 max = 6 < 12 (|T_k|=3=w each key). So touch +
min/max outputs cannot give more than 2w when every key is masked (T_k = w by the chain P_i=P_{i-1}^v; confirmed). Counterexample files above.

**C5 (constant-collapse Z closes the gap for gen_*):** gen_3_3_1000_0 Z(k0:0)=131 >= 12 fine, but k1,k2 have Z=14,10 (<4w=12 for key2) with real loss 39..87 -- the
loss there (53, 39 >> Z=14, 10) comes from COLLISIONS W|rho = m|rho (masked wire whose true value is rho-constant restricts to its own mask),
not from constants. Lemma Z does not see these. The failing step of the whole strategy:

## Where it fails
The per-bit amortisation reaches exactly 2 per bit (touch gate x_j^mask + the j-th min/max output) and no more for a pre-chosen key
(marginals 2,2,2 verified). Lemma Z adds the constant-collapse deaths (comparison bits g=[k>b], p_j, min bits), which are >= 3x4w on every
natural network and which masks DO NOT hide in Z-terms only for keys that serve as mask sources; a family masking all keys keeps Z_k near
2w..3w for several keys (gen_3_3, gen_4_2) and its actual loss comes from the unproved collision lemma (obstruction (b) in ALLFIX.md:
W=a^m with a rho-constant => W|rho=m|rho; two more dead classes per masked AND). Missing lemma, exactly:
  (Collision) if key K's fixing has Z_K <= (2+eps)w, then the masked wires of K's data force >= c*(#rho-constant true values) collisions,
  or else some mask-source key k' has |T_k'|+|C_k'| >= 4w.
No proof of either branch; the data (adv: mask-source keys have |T| ~ 70-180, N~300-700) support the second branch, gen_*
support the first, and gen_* do not even have a verified bound.

## Achievable (a, K, w0, n0)
Proven: a=2 (sl_key_zero), a=2 also via Lemma Z with K=0. Nothing proven beyond 2.
Numerically supported but unproved: C3 with a = 12 on natural networks, any a up to 40+ on the masked families tested; but the test set
(w<=5, n<=5) cannot discriminate asymptotic a>4 and all masked builders fail for n>=3 with small budgets (ALLFIX.md).
No (a>2, K, w0, n0) is claimed.
