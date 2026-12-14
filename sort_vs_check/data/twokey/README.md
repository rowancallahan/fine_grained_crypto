# Two-key (n=2) menu of restrictions: numeric results

Kills = N(F) - N(F|rho); classes up to complement, trivial = const and +-(remaining variable). All numbers below are reproduced by the scripts here
(`tk.py` core + menu, `run_menu.py`/`run_menu.out`, `run_more.py`/`run_more.out`, `adv_sat.py` exact SAT adversary, `adv.py` masked builder,
`func.py`/`func_n.py` functional substitutions, `kf.py` copied from origin/keyfix-notes). Every menu item was verified by brute force
(`residual_has_sorter`) to leave exact sorter outputs of the kept layers in F|rho (outputs equal exactly; 0 failures for w=2..5 after the D-fix below).

## Menu (n=2, layers j=0..w-1, MSB = layer 0)
* Z(j,c): a_j=b_j=c.  EQx(j): b_j:=a_j (equal fresh variable).  EQv(j,u): a_j=b_j:=u, u any other variable.  (all: equal bits at j do not change order)
* D(j<-k): a_j:=a_k, b_j:=b_k. **Valid only if k<j or k=j+1.** For j<k, k>j+1 brute force FAILS (a middle bit can decide first): w=4 D(0<-2) fails.
* Dn(j<-k), j>k: a_j:=NOT a_k, b_j:=NOT b_k (negated literals; valid by the same argument). Menu size 13 / 29 / 51 / 79 for w=2/3/4/5.
* 2-layer: any two layers each Z(c) or D to a kept layer (brute-force filtered): 27/82/184 valid items for w=3/4/5.

## Task 2: kills of the menu
Minimal (2,2), all 165 circuits (all N=9, all verified): max kill over menu = 6 (164 circuits) or 7 (1); min over menu 3 (163) / 4 (2).
Per type, max over type: Z/EQx/EQv = 6 (164) or 7 (1); D and Dn = 5 (116) or 4 (49). So D-type items kill only 4 on 49 minimal circuits, Z kills >= 6 on all.
Constructions (max over menu / type maxima Z,D):  
| circuit | w=2 | w=3 | w=4 | w=5 |
|---|---|---|---|---|
| ripple xor-swap (7w-2 gates, N=7w-2... =12,19,26,33) | 8 | 7 (Z 7, D 6) | 7 | 7 |
| ripple mux-swap (N=18,28,38,48) | 14 | 10 | 10 | 10 |
| prefix scan (N=11,19,27,35) | 7 | 8 | 8 | 8 |
Min over the menu is 3-6 (weak items Dn); random non-minimal sorters (ripple + 3 or 8 random redundant gates, 3 seeds each, w=2,3,4): max-kill 8..21, never below 8.
No natural construction has max-kill <= 4. Note the plain ripple comparator is 7w-2 gates, not 6w-3 (the 9-gate (2,2) circuit is not obtained from it).

## Task 4: single-variable fixings, 165 minimal (2,2) circuits (N0 = 9)
(kills, N of residual): count over circuits
* a0:=0: (5,4) x163, (4,5) x1, (3,6) x1; a0:=1: (5,4) x162, (4,5) x2, (3,6) x1; b0:=0: (5,4) x164, (3,6) x1; b0:=1: (5,4) x164, (4,5) x1.
* a1:=0: (3,6) x99, (2,7) x64, (1,8) x2; a1:=1: (3,6) x63, (2,7) x100, (1,8) x2; b1:=0: (3,6) x99,(2,7) x65,(1,8) x1; b1:=1: (3,6) x63,(2,7) x101,(1,8) x1.
Every circuit has a fixing with kills 5 (a top-bit fixing); the weakest fixings (low bit) kill 1-3 (min per circuit 1 on 3 circuits, 2 on 162).
Identifications x_u:=x_v (run_more.out): a0:=b0 kills 6 (162) / 4 / 3; a1:=b1 kills 3 (162), 6, 7; all cross-layer identifications kill 0-1.

## Task 3: adversary
* **Counting bound at w=2:** F|rho lives on 2 remaining variables; at most 5 non-trivial classes exist, so kills >= N - 5; any family with N >= 10 has kills >= 5 under every menu item. Only N <= 9 (minimal) matters.
* **Exact SAT (adv_sat.py, circuits of exactly s gates, distinct non-trivial classes, kills <= B under all menu items simultaneously):**
  s=9: B=5 UNSAT (55 s), B=6 SAT (the minimal circuits, true max kill 6); s=10: B=4, B=5 UNSAT (B=5 took 60 s); s=11: B=4,5 UNSAT.
  Z-items only: s=9 B=4,5 UNSAT (52 s); s=10 B=4 UNSAT (B=5 run killed by OOM, no result). So at w=2 the smallest max-kill is **6 (menu) and 6 even for Z alone at s=9**; no w=2 family achieves <=4.
* **w=3,4: no adversary with max-kill <= 4 was built.** The repo builders `blockzero/sorter.py` (n=2: 80 seeds, w=2,3,4) and `keyfix/kadv.py` (n=2, w=2,3,4, nmask 1,2, 60 seeds) never produce a sorter for n=2 (too few low variables: AssertionError/IndexError);
  they need n>=3. My own `adv.py` (MFam: the same masked arithmetic with per-item loss accounting): with a hard per-item budget (4..12) every build fails (mand failed); with no accounting
  (items=[], random or chain masks) it builds sorters of 47-250 gates whose max menu kill is 42-99 (w=2: 42; w=3: 53; w=4: 79), i.e. random masks are destroyed by layer zeroing.
  The chain-masked families of the other lead were not available here; `func_n.py <name>` accepts any kf-format JSON (put `name.json` next to it) to test them.
* Why a layer-agnostic mask fails (observed): masks drawn from other layers vanish when that layer is restricted; masking by a layer's own variables is undone by Z of that layer.
* Existing masked families, layerwise (n keys, layer j = bit j of all n keys): `adv_3_2_*` (n=3,w=2, N~320-340), `adv_4_2_0` (N=759), `adv_3_3_0` (N=695): best const per layer 273-605 kills of ~700 (they only resist key-zeroing).
  `bz_4_3_1` (blockzero n=4,w=3, N=1142): layer 0: const0 = 8 (=2n, as designed), const1 = 31; layers 1,2: const 607-708.

## Task 3b: 2-layer peels (residual sort(2,w-2)), kills >= 10 ?
| circuit | w=3 | w=4 | w=5 |
|---|---|---|---|
| ripple xor | 15/15 (all 27 items = N-4) | min 10, max 14 (82/82 >= 10) | min 8 (D2<-0 + D4<-1), max 14; 178/184 >= 10 |
| ripple mux | 24 | 16..20 | 14..20 (184/184) |
| prefix | 15 | 15..16 | 15..16 |
So on natural circuits 2-layer peels give >= 10 except a few D+D combinations on the xor-ripple at w=5 (8,9). Not tested on an adversarial family (none built for w>=3).

## Functional substitutions (coordinator extension): layer j := (h xor c, h xor c), h a wire (or variable) of F independent of layer j
Residual contains sort(2,w-1) exactly (brute-force verified in func.py/func_n.py: `verify` True everywhere). Conventions: A = h free extra source, B = h an ordinary class.
* Natural circuits (func_w3.out): ripple xor w=3,4: const max 7, functional A 8 (B 7); prefix: const 8, functional A 9 (B 8). Functional gains at most +1, and only in convention A (it equals the +1 from h itself becoming free).
* Masked families: functional best is **below** the best constant on all of them: adv_3_2_0 layer0 282 vs const 284; adv_4_2_0 510 vs 605, 492 vs 557; adv_3_3_0 251 vs 339, 234 vs 307/342; bz_4_3_1 layer 0: functional 26 (h = gate 26, conv A) vs const1 31 vs const0 8;
  layers 1,2: 458/448 vs 646/708.
* **Important:** on `bz_4_3_1` layer 0, constant 0 kills 8 = 2n (the design target) but the functional substitutions kill between 6 and 26 (distribution over the 482 (h,c) pairs: 6 x125, 7 x53, 8 x51, 9 x61, ... max 26); the best functional (26) is higher than the 8 of const0 but lower than const1 (31),
  so with c in the menu this family is not capped by functional ones. No family resisting both constants was available, so "functional beats constants on a chain-masked family" could NOT be tested; harness is ready (`python3 func_n.py <family>`).

## Honest summary of failures
* No family with max-kill <= 4 at w>=3 (n=2) built: neither repo builder works at n=2, random masks are far worse than unmasked circuits.
* Max-kill over the menu is 6 at w=2 (exact), 7 (ripple xor) at w=3..5, so on every natural/minimal circuit a single menu item kills >= 6.
