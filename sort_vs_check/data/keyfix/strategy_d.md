# Strategy (d): averaging over all 2m extreme key fixings (m = number of keys = task's n+1)

Script: `strategy_d.py` (uses verify_sl.py; per fixing: loss, T_k, D, |T u D|). Notation: loss(k,c) = N(S) - N(S|key k := c).
Families: all stored (opt/plain/adv/gen). NB: JSON field n = number of keys m.

## Claim chain
**C0** (rigorous, KeyZero.lean `sl_key_zero` + relabel/dual): loss(k,c) >= 2w for every k, c.
Data: min over fixings of loss/w: opt_2_2 3.5, plain 4.5-9.3, adv 2.0 (designated key, = 2w exactly), gen 13-71. HOLDS (>= 2w everywhere).
=> trivial averaging bound  avg >= 2w, i.e. a = 2, K = 0. Not enough.
What the 2w are (read from KeyZero.lean header): per bit j of the zeroed key, (i) f0 = bit j of the min output (becomes const),
(ii) the FIRST member g reading t (a reader/collapse class, e.g. bit j of the 2nd smallest output). Counted sequentially on the restricted family.
So the "w readers" charge is ALREADY inside the 2w; it is not a fresh charge.

**C1** (touch lemma, rigorous): T_k = classes all of whose gates read a variable of key k; N(S|k:=c) <= N - |T_k u D_{k,c}| where D = classes trivial after fixing.
Data: loss >= |T u D| holds on all 17 families/all fixings (strategy_d.py prints `loss>=T|D ok: True`). Same bound under both c, so no gain from the 2 fixings of one key
(only |T_k| is shared; a per-key charge of w/2..w, not 2 per variable).
Tightness: min |T_k| = ceil(w/2) (same-key pair gates x_i^x_j), data: plain |T_k| = 5/8 (w=2/3), masked designated key |T|=2,3 (=w).

**C2** (disjointness count, the way around the circularity trap): Z = classes that can die for output reasons (ranks 0,1,m-2,m-1: 4w classes; each gate reads <=2 vars so Z
absorbs readers of <= 8w variables in total). Hence sum_k |T_k \ Z| >= ((m*w) - 8w)/2, avg per key >= (w/2)(1 - 8/m): needs NO size bound (charges are per variable read,
independent of N). Proof sketch is rigorous but only gives Sum_{k,c} loss >= 2m(2w + (w/2)(1-8/m)) IF T\Z were disjoint from the sl_key_zero classes. It is NOT in general
(the g-class of sl_key_zero is a reader), so the honest rigorous result is  a = 2, and a = 2.5 only after checking disjointness of the C0 `g` classes from T_k\Z (not done).
Hard ceiling of ANY per-variable-reader charge: <= w per key (T_k can be exactly w via masking chain P_i = P_{i-1} ^ v_{i+1}). So reader charging cannot exceed a = 3.

**C3** (per-class multiplicity charging: Sum_{k,c} loss >= sum_classes #fixings killing it). Output ranks: rank-0 bit dies under the m fixings (k,0), rank-(m-1) under (k,1);
middle ranks die under none. So outputs give only 2w*m = a=2 total. Non-output classes: cross-key gate op(x,y) dies under 4 fixings, single-key class under 2, but the adversary
chooses a family with NO such gates beyond the w/2-per-key readers (C1 ceiling). Charging cannot force more without a size bound => circular. Trap quantified:
avg_loss/N = 0.78 (opt 2,2), 0.36-0.6 (plain m=3,4), 0.034-0.06 (gen_4_2, gen_3_3 masked, N=1762/1580, avg loss still 29.8w/31.7w). So avg loss is NOT proportional to N
for masked families (0.03 N), and a proof must not route through N.

**C4 (exposure lemma, the only route to a > 4): if loss(k,c) <= 2w + s then loss(k',c') >= B for all k' != k.**  FAILS to be provable by charging; data:
pair claim loss(k,c)+loss(k',c') >= 6w (all k != k'): HOLDS on all 15 families (min pair/w = 7.0 opt_2_2, 9.0 plain_2_2, 18 plain m>=3, 112-154 adv/gen).
Averages: opt_2_2 3.5w (this is the exact optimum of max-loss for (m,w)=(2,2); m=2 is special: all 2w outputs die, so not representative), plain m=3,4: ~9-10w, adv: 80-120w, gen: 30-90w.
Min over stored families of avg/w with m>=3 is 9.9 (plain_3_2); of max/w: plain 11 (m=3,4, w=2), 12 (3,3). No family with m>=3 has avg < 9w.
So DATA supports avg >= 9w (m>=3, w<=3) but only because every stored family is either plain or single-key-masked. The all-key-masked family (ALLFIX.md) was never built (`mand failed`),
so C4 is untested exactly where it matters.

## Status / failing step
- Proven: avg >= 2w (a=2, K=0, w0=1, n0=2). Nothing stronger is proven; a=2.5 needs the (unchecked) disjointness of C0's g-classes from T_k \ Z; a >= 3 is impossible by reader charging.
- Failing step: showing that cheap fixing of one key (loss <= ~2w) forces large loss of other keys. Per-class charging gives each non-output class <= 2-4 fixings and no class is
  forced to exist, so the sum is not bounded below beyond 2w*m + O(m w/2) without an extra structural lemma (adaptive "exposure": the masked chain of key k makes all the rest of the circuit
  depend on masked values, which other keys' fixings cannot cancel). Averaging replaces "choose key adaptively" by "exposure lemma on all pairs", which is the same hard content.
- Achievable (a, K, w0, n0): (2, 0, 1, 2) proven; (2.5, ~0, 1, ~16) conjectural pending disjointness check; a>4: open, supported by data (>=9w for m>=3) but not by any charging argument.
