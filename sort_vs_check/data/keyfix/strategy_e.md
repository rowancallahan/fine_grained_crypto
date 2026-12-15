# Strategy (e): 2-D induction on (n, w) with a combined menu (status: gives nothing beyond a = 2; no proof of a >= 4)

Scripts: `strategy_e.py` (per family: L = max layer kill over Z(j,c), K = max extreme key kill, Dmax = max kill of the double fixing
"key k := c, layer j of the other keys := c'"), output `strategy_e_out.txt`; `strategy_e2.py` (synergy, `strategy_e2_out.txt`).
Notation: m = n+1 keys (JSON field n), kill = N(S) - N(S|rho). Families: stored opt/plain/adv/gen (keyfix), cell33 machine/hls, layermenu best/ls/adv. blockzero files
have extra variables (nx,ny) and a different format: not tested.

## Claim E1 (rigorous, bookkeeping): any potential Phi obtained from per-step facts is Phi = 2nw.
Menu = {layer fixing Z(j,c) -> (m, w-1); key fixing k:=0^w/1^w -> (m-1, w); double fixing -> (m-1, w-1)}. Every residual is an SL family containing the smaller sorter
(layermenu/WHY: Z(j,c) leaves the sorter of the kept layers; KeyZero: key := 0^w/1^w leaves the (m-1)-key sorter), so kills of sequential fixings ADD:
kill(double) = kill(key) + kill(layer on the residual) >= 2w + 2(m-1) (proved facts: `sl_key_zero` for every key/value, `widthStep_layer` 2n for a top layer, 7 for n = 3).
So for every family F: Dmax(F) >= max(K_F + 2(m-1), L_F + 2w) and the best provable recursion is
N(n+1,w+1) >= N(n,w) + 2n + 2w (+O(1)), i.e. Phi(n+1,w+1) - Phi(n,w) = 2n+2w+O(1), Phi = 2nw. A path through the (n,w) lattice using layer steps 2n and key steps 2w
telescopes to the same 2nw whatever the order. "max over the menu" can only beat the single-kind bounds if NO family has all items small; but the per-item
guaranteed bounds are the same 2n / 2w, so max-of-menu is >= max(2n,2w), WORSE than the sequential sum 2n+2w. Phi ~ 4nw needs a lemma not in the list:
  (SUPER) for some key item (k,c) and layer item (j,c'): kill(double) >= 4(m-1) + 4w - K  (i.e. the two kills overlap by at most ~half).
Conversely a lemma 'every family has some LAYER item killing >= 4n' (the layermenu target, 4(n-1)) alone gives a = 4 along w; it is that layer lemma, not combination, that is missing.

## Claim E2 (test): is there a family cheap under both kinds simultaneously (max(L,K) small)? NO in all stored data.
`strategy_e_out.txt` (target 4(m-1) = L-goal, 4w-2 = K-goal; proved floors 2(m-1), 2w):
| family (m,w) | N | L | K | Dmax | proved sum | target sum |
|---|---|---|---|---|---|---|
| plain (3,2) / (3,3) / (4,2) | 33/54/55 | 21/21/35 | 22/36/22 | 29/43/43 | 8/10/10 | 14/18/18 |
| cell33 machine (3,2), local search (3,2) (best known) | 27, 30 | 18, 18 | 18, 19 | 24, 26 | 8 | 14 |
| adv_3_2_0 (key-masked, K_designated = 4 = 2w) | 327 | 284 | 256 | 323 | 8 | 14 |
| adv_3_3_0 / adv_4_2_0 | 695/759 | 342/605 | 504/362 | 629/720 | 10/10 | 18/18 |
| layermenu adv_top / adv_chain (3,2) (layer-masked) | 564/369 | 483/295 | 350/198 | 559/364 | 8 | 14 |
| gen_3_2 / gen_4_2 (chain mask) | 904/1762 | 785/405 | 226/102 | 899/1639 | 8/10 | 14/18 |
min over the table of max(L,K) = 18 (m=3,w=2) = 2.3x the proved 8... and Dmax >= 24 vs target 14: every stored family satisfies (SUPER) with large slack (best local-search
family: 26 >= 14). The cheap-per-designated-item families (key-masked: Kmin = 2w; layer-masked: Z0 = 2n) have the OTHER kind huge (adv_*: L >= 277 while the masked key is 4;
adv_top: K up to 350). Kmin/Lmin are min over items and are irrelevant to the menu max; what matters is max, and no family tried keeps either max near the proved floor.
So the data SUPPORT the hoped lemma but give no new mechanism: max(L,K) is as far from 2n/2w as L alone, K alone.

## Claim E3 (test): kills of key item and layer item are (super)additive: kill(double) >= K + Z. FALSE (stop here).
`strategy_e2_out.txt`, synergy = D - K - Z over all (key,layer) pairs:
plain/machine/local-search/layer-masked: synergy < 0 on ALL pairs (e.g. plain_3_2 D=29, K=22, Z=21: -14; machine (3,2) -12; ls (3,2) -11; adv_top -274);
key-masked adv_*: negative on 17/24, 24/36, 24/32 pairs (min -253); only gen_4_2 (huge chain-masked, N=1762) is always positive.
So the single kills overlap heavily (the same classes die under key and layer fixings: output bits, readers); the double fixing kills only a fraction of K+Z
(about D ~ 1.3 max(K,Z)), nowhere near 2x. Even for the best-known small family the double kill (26) exceeds the proved sum 8 and target 14 only because the
families are far from the extremal adversary; synergy gives no provable additivity beyond the sequential floor of E1.

## Verdict
* E1: combining width and key steps is exactly the sum 2n + 2w: Phi = 2nw. No gain from a 2-D induction itself; a = 4 requires a NEW per-step lemma (kill >= 4n for a
  layer item, or SUPER for a double item). The combined menu helps only if no family is cheap under both kinds; data say none exists, but this is the same
  unproved 'every family has an expensive item' statement as strategy d's exposure lemma, now for the union of two menus (no proof; the layer half of the data is
  the layermenu README: best min over families of max layer kill = 18 vs 4(n-1) = 8 at (3,2)).
* E3 shows additivity of key/layer kills is false, so the double item cannot be charged K + Z; any SUPER lemma must be proved for the double restriction directly.
* No Lean. a >= 4 NOT obtained; the 2-D route reproduces (and is equivalent to) the proved a = 2 (key) / 2n per layer.
