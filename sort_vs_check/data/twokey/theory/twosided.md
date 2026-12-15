# Two-sided layer lemma (Z(j,0) + Z(j,1), n keys): statements, proofs, data   (scripts: twosided.py, output twosided.out)

Notation (top layer j = 0 suffices; other layers are not needed): T = the n top variables, Q_c = {all tops = c}, Z_c the substitution, kill_c = N(S) - N(S|Z_c),
X = the n top-output classes (thr_1..thr_n of the tops, each constant on both Q_0 and Q_1, with value 0 on Q_0 and 1 on Q_1), R = reader classes (first occurrence has an input equal to +-top literal),
D_c = classes that die under Z_c (trivial image, or image equal to that of an earlier class).  For a top output o in X whose canonical gate is o = op(U,V) and is NOT a reader let
 * AND/OR type (exactly one or three 1's in op; "active" output value v_a): c_o := the unique c with (gate output on Q_c) = v_a; then P_{c_o} gets both inputs U,V (Lemma O: both are members constant on Q_{c_o});
 * XOR type: P_0 and P_1 both get the LATER member input (Lemma O: it is non-new for both c; a low-literal input contributes nothing).
P_c := union over non-reader outputs.   (Exactly the conclusions LemOA / LemOB of `lemmaO`, Cell33ThetaF.lean.)

## Lemma TS-A (per-side kill bound; PROVED on paper, buildable from `reader_drop` + `lemmaO` + `Theta.kill_of_nonnew`)
 For every c in {0,1}:  kill_c  >=  | R u X u P_c |.
 Proof sketch: `reader_drop` gives |R u X| (readers become const / copy of an earlier class, outputs become constant); each member of P_c is constant on Q_c (AND/OR type) or non-new under Z_c (XOR type, LemOB:
 `NonNew g (Zc T c) u`), hence dies; feed R u X u P_c to `drop_set` (the merge targets are classes outside the set because each dying member's image is the image of an EARLIER member or trivial; `Theta.kill_of_nonnew`).
 Hence the SUM form:  kill_0 + kill_1  >=  2|R u X| + |P_0 \ (R u X)| + |P_1 \ (R u X)|.   (TS-sum)
 For c = 1 one may instead apply the c = 0 statement to the dual family (`dual`, `peel_dual`): P_1(S) = P_0(dual S) with the roles of AND/OR types exchanged.
 Data: P_c subset D_c in 60/60 families (n = 3,4, natural networks, rank sort, thin/masked k8 builds, keyfix chain masks, blockzero); table in twosided.out.

## Lemma TS-B (crude explicit lower bounds on |P|; PAPER)
 (B1) a non-reader AND/OR-type top output has at least ONE input outside X: if both inputs are in X, thr_i op thr_j is thr_max(i,j) or thr_min(i,j) (nested thresholds) or has equal values on Q_0, Q_1, so o would duplicate an earlier class.
 (B2) two outputs o,o' whose gates both read the same non-X input q do not both force a NEW death for q; distinct q's are forced when the outputs are the standard recursion thr_k = thr_{k-1} & ~E_{k-1} (q_k = ~E_{k-1} are n-1 distinct pure top functions).
 (B3) n = 2, thin XOR/XOR region (every reader is a mask +-t ^ h with h top-free, so readers are never in C(c)): if A and O are both non-readers then |P_0 \ K| + |P_1 \ K| >= 2
      (A = O & q_A, O = A | q_O give q_A != q_O, both outside {A,O,X,Y}), so  kill_0 + kill_1 >= 2*4 + 2 = 10  and  max >= 5.   If exactly one of A,O is a non-reader: sum >= 9, max >= 5.   If both are direct readers (A,O = op(+-x,+-y)): P = empty, the sum bound is only 8: THIS is the open core (no two-sided cap proved).
 (B4) general n, THETA (|R u X| = 2n, one XOR reader per top): some non-reader output exists (a reader output reads <= 2 tops, outputs depend on all n >= 3 tops),
      so by Lemma U the chain end of any constant reader gives one element outside R u X: sum >= 4n + 1 (k8's 2n+1 on one side).  That is the crude explicit sum bound.

## What leading coefficient does it give?
 per side  >= |R u X|,  and  max(kill_0,kill_1) >= (sum)/2 >= |R u X| + (|P_0 new| + |P_1 new|)/2.
 * Proved: |P new| >= 1, so max >= 2n + 1/2 -> 2n + 1 (integrality): leading coefficient 2 per key per bit, constant 1.   (n = 2: max >= 5 when some top output is a non-reader; open if both are direct readers.)
 * If each non-reader output contributes gamma distinct NEW inputs over the two sides (conjecture TS-C), max >= 2n + gamma n / 2:  gamma = 1: 2.5 n;  gamma = 2: 3 n.  Data: bz families have exactly gamma = 2 (6 = 2n distinct new inputs for n = 3, 8 for n = 4, all on side 1);
   natural XOR-type designs have gamma ~ 1/n ... 1 (XOR outputs share one later input: counted once per side); 50 of 60 families satisfy |P0 new| + |P1 new| >= n; the 10 exceptions are XOR-type/shared-mask or reader-output designs whose slack is 8..16 per side anyway.
 * The target 4(n-1) per bit needs sum >= 8n - 8, i.e. gamma n = 4n - 8 extra beyond 2|R u X| = 4n: the first-order deaths (readers, outputs, Lemma-O inputs) give at most 3n; the remainder must come from SECOND-order deaths
   (SL2/SL3: every member reading a constant-image member dies), which cascade: in blockzero kill_1 = 27 (n=3), 31 (n=4) = 2n + 2n (first order) + 15 / 15 cascade deaths.  No proof of a linear-in-n cascade lower bound.

## Check on blockzero and complements (table: twosided.out)
| family | n | \|R u X\| | kill_0 | kill_1 | slack_0, slack_1 | output sides | \|P new\| (c=0,c=1) |
|---|---|---|---|---|---|---|---|
| bz_3_3_1, bz_3_3_2 | 3 | 6 | 6 | 27 | 0, 21 | A1,A1,A1 | (0, 6) |
| bz_4_3_1 | 4 | 8 | 8 | 31 | 0, 23 | A1,A1,A1,A1 | (0, 8) |
| complements (dual families; kill_0 <-> kill_1, sides A1 -> A0) | | | | | | | mirrored (checked by definition: classes counted up to complement) |
| natural nets / rank (n=3,4) | 3,4 | 8-32 | 17-80 | 17-78 | 8-54 per side | X or A0 (mux, rank) | (1..8, 1..3) or (3..8, 0) |
| k8 masked thin builds | 3 | 6-23 | 22-94 | 35-102 | 16-71, 29-79 | A1,A1,A1 | (0, 6) |
| keyfix chain masks adv_* | 3,4 | 76-187 | 273-605 | 270-547 | 197-418 | A1,X,X | (2-3, 1-5) |
 min over the 60 families of slack_0 + slack_1 = 16 (all > 0); the only one-sided-tight families are the blockzero builds (slack_0 = 0), and their other side has slack 21-23 = 3.5n..2.9n... (>= 3n).
 So in every family tested, kill_0 + kill_1 >= 2|R u X| + 16 and >= 6n.

## Precise statement to formalise
 THEOREM TS (layer two-sided, n keys, top layer).  Let S be an SL family containing the n top outputs thr_1..thr_n (as classes of members), Z_c the substitution of all n top variables by c, and let P_c be defined as above.
 Then for c = 0,1:  N(S) >= N(S|Z_c) + |R u X u P_c|, hence
      max(kill(Z_0), kill(Z_1))  >=  |R u X| + ( |P_0 \ (R u X)| + |P_1 \ (R u X)| ) / 2.
 Built from: `reader_drop` (R u X), `lemmaO` (LemOA/LemOB give constancy / NonNew for the inputs), `Theta.kill_of_nonnew` (dying members), `dual`/`peel_dual` (c = 1 from c = 0).
 Open sub-statements: (TS-C) |P_0 new| + |P_1 new| >= n when no top output is a reader  [data 50/60, failures = shared-mask XOR designs];   (TS-D) n = 2, both A and O direct readers: kill_0 + kill_1 >= 10  [open: it is exactly the thin masked core].
