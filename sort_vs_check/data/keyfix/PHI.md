# The measure Phi: soundness check, adversary, easy lemma (2026-12-15)

Scripts (all exact GF(2) rank over truth tables, python ints): `phi.py` (library), `phi_check.py` (a, c, distinctness on all stored
sorter families, V <= 12), `phi_identity.py` (exact identity behind the drop lemma), `phi_mask.py` (b), `adv_phi.py` (annealing adversary,
outputs in `adv_phi_out/`), `phi_easy.py` (first-bad-wire scheme). Raw outputs: `phi_*_out.txt`. 156 sorter families (n=2..12, incl. the 16 adversary outputs), 1054 extreme fixings (994 with n >= 3).

## 1. Soundness  -- SOUND (conditional on lemma K and the base case; nothing in the reduction fails)

Definitions. Out(F) = the nw classes (up to complement) of the n-key sorter outputs F (distinct and non-trivial for n >= 2, checked on all
families). For a family S (SL, containing the classes of F): NO(S) = non-trivial classes of S not in Out(F);
Rno(S) = dim span(1, inputs, NO(S)) - 1 - nw;  Phi(S;F) = nw + Rno(S).  Phi depends on S only through its set of classes, and on F only through Out.
Residual: rho = (key k := c^w), c in {0,1}.  F' = (n-1)-key sorter of the other keys (= the non-constant restrictions of F);
S|rho = image of S; Phi(S|rho) := Phi(S|rho; F') (the w dropped outputs are constants; the images of the other outputs ARE Out(F'); every other
class of S|rho, in particular images of non-output wires that happen to equal a residual output, is non-output only if its class is not in Out(F')).
Statement: `PhiBound n w B := for every SL S containing F (n keys, any IsSort F): B <= Phi(S;F)`.

Chain (n >= 3):  N(S) >= Phi(S) >= Phi(S|rho) + w + rl_no(S,rho) >= B(n-1) + w + rl_no(S,rho), where S|rho is an SL family containing the (n-1)-sorter
(same device as `sl_key_zero`), rl_no = dim U_no - dim U_no|rho - w, U_no = span(1, inputs, NO(S)).  It closes iff Lemma K holds for every SL
family S (max_{k,c} rl_no >= 4w-K) and PhiBound(2,w) holds.  No other gap found.

Proofs (each step checked):
* (a) Phi <= N: rank of NO(S) <= |NO(S)|, |Out| classes counted once.  (Out classes are classes; a non-output wire equal up to complement to an output is the same class and is not double counted.)  PASSES on all 156 families, 0 failures (156 families).
* (c) Phi(S)-Phi(S|rho) >= w + rl_no: |Out|-|Out'| = w exactly (needs n-1 >= 2 so that the residual outputs are (n-1)w distinct non-trivial classes: true);
  NO(S|rho) is contained in the restrictions X of NO(S) (an output of S restricts to a constant or to a member of Out'); image of U_no is span(1,free,X); rank-nullity.
  Exact identity measured: drop = w + rl_no + slack, slack = (dim span(1,free,X)-1-(n-1)w) - Rno(S|rho) >= 0; slack > 0 exactly when a restricted
  non-output wire becomes (the class of) a residual OUTPUT.  994 fixings (n>=3): 0 violations, slack histogram {0:923, 1:70, 2:1}; NO(S|rho) subset of X: 0 violations;
  |Out'| = (n-1)w, residual outputs are wires of S|rho, none trivial: 0 violations.
* Places that could fail and do not: outputs coinciding with non-outputs up to complement (classes, fine; slack case); constants (outputs never constant for n>=2; dropped
  outputs are constants and are exactly the +w); outputs equal to inputs (never for n>=2); rank of wires vs classes (only used as <=); the residual's output set (Out' is
  computed from the other n-1 keys, NOT from the images of the original listed outputs, and the two agree: checked);  families given only up to complement
  (adv_sem_*: output lists empty, outputs found by class; Lean IsWire is exact membership, a stronger hypothesis, Phi only sees classes).
* (b) "invariant under XOR masking" is FALSE as stated, TRUE in the form "never decreases": masking non-output wires by input bits leaves Phi and the max drop
  unchanged (3,2: 17/10 -> 17/10; (3,3): 26/15 -> 26/15; min drop may move by 1), but masking an OUTPUT g adds the non-output class g xor m (+1 rank, +1 N): Phi 17 -> 18 at (3,2).
  Masking with fresh AND gates raises Phi a lot (17 -> 28, drops 10 -> 18).  Harmless for the lower bound (Phi can only grow, Phi <= N stays).
  The statement of the note should read "Phi does not decrease under masking, and is unchanged by input masks of non-output wires".
* (d) is partly FALSE: "on best circuits Phi = (5n-6)w-1 and best single drop = 5w" holds for the machine/layermenu best circuits (n=2..4) but NOT for all
  best-size circuits: `adv_sem_3_2_best` (N=27) Phi=16, max drop 8 = 4w (= 5w-2); `adv_sem_3_3_best` (N=53) Phi=23, max drop 13 = 5w-2; `adv_sem_4_2_best` (N=50)
  Phi=23, drop 8; `keystep/sa_4_2_b` (N=46) Phi=28, drop 8; `machine sort_5_1, 7_1, 11_1` have max drop 2 (w=1).  Capped families lose 38-448 (min over all fixings >= 38 at (3,2)): that part holds.
  Also base case: `keystep/sa_2_3_b` (N=17) has Phi = 10 = 4w-2 < 4w-1, so PhiBound(2,w) is at best 4w-2.

## 2. Adversary (anneal: exact-sorting preserving resynthesis, gate insertion, repair; objective max over 2n extreme fixings of Phi-drop)

Minimum reached of max drop (equivalently max rl_no = max drop - w; slack 0 in all minimisers):

| (n,w) | min max-drop | = | max rl_no | 4w-2 | 4.5w | seeds |
|---|---|---|---|---|---|---|
| (3,2) | 8 | 5w-2 | 6 = 4w-2 | 6 | 9 | stored families (all 40+ masked, 'natural', best) + 16 anneals x 120k steps: nothing below 8 |
| (3,3) | 13 | 5w-2 | 10 = 4w-2 | 10 | 13.5 | same: nothing below 13 |
| (4,2) | 8 | 5w-2 | 6 = 4w-2 | 6 | 9 | same |
| w=1, n=3..12 (machine best) | 2 | | 1 = 4w-3 | | | rl_no = 1 for n=5,7,10,11 |

So: below 4.5w in drop: YES (8<9, 13<13.5, drop = 5w-2 not 5w); below 4w-2 in rl_no: NO (equal at all three; at w=1 it is 4w-3).
Every masked family (adv_/two_/gen_/layermenu adv/thin_new hunts: V<=12) has all drops >= 38 and rl_no >= 36.  Min over stored masked families of the max drop: 39 at (3,2).
The annealer mostly permutes realisations of the same function set (Phi depends only on the set of classes), so it is a weak adversary; the floor 5w-2 was reached by the earlier
semantic search (`adv_sem_*`) and not improved.  Conjecture supported: max drop >= 5w-2 (w>=2), >= 5w-3 (w=1), i.e. K=3 in lemma K.

## 3. Easy version of lemma K (rl_no >= w-K by linear algebra)

NOT provable by pure linear algebra, and the first-bad-wire scheme does not give it.
* Outputs alone give only w of rank loss (min-key outputs, constants after fixing; all other outputs map injectively), and they are excluded from U_no.  So the linear algebra of
  span(inputs, outputs) gives drop >= w (trivial) and nothing for rl_no.  The rest is multiplicative-complexity content.
* Scheme (`phi_easy.py`): with the key_zero argument, for each bit j the first wire g_j depending on t_j that is not in the class of the dying output satisfies g_j|rho = (0 | 1 | +-v_j) for a
  single earlier wire v_j; e_j = g_j xor v_j lies in ker(U -> U|rho).  e_j in U_no iff g_j, v_j are non-outputs; e_j independent mod span(1, key-k inputs) iff not an XOR-with-input mask
  (triangular in j otherwise).  Provable lemma: rl_no >= #{j : g_j, v_j non-output and e_j not affine in the key bits}.  Measured rl_scheme: 0-1 on best circuits (best_3_2: 0 while rl_no = 8),
  4 = w on `nat_3_4` only, 0 on every masked family (g_j or v_j is an output, or an XOR mask).  The scheme never exceeded rl_no (0 violations) but is useless as a bound: it is <= w-ish at best and 0 on the circuits that matter.
* What is therefore provable: rl_no >= 0 (key inputs), Phi-drop >= w, the exact identity drop = w + rl_no + slack, and the conditional lemma above.  Lemma K (and even K0: rl_no >= w-K)
  needs an unmasking argument for outputs-as-first-bad-wires (g_j an output: then the kernel element lives in U_all, not U_no).
