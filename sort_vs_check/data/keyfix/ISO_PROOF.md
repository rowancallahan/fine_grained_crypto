# ISO_PROOF: status of IsolationStep with a = 4  (paper attempt, NOT a proof)

Lean side (SortVsCheck/Isolation.lean): IsolationStep a b K w0, IsolationSem (semantic companion), isolationStep_of_sem,
sortFamBound_diag (sum form), strictSeparation_of_isolation_{sum,four,slope,five}. All axiom-clean.
Note: the PROVED two-key bound is 4v-1 (sortFamBound_two), which exceeds checker(2,v)=4v-3 by 2, so
(a,b,K)=(4,4,10) gives separation unconditionally in the base; a=4 with b<4 or K>10 needs the open 5v-3 base.

## Claims and status
1. Reader argument (each x_{k,j}, j>=1, has >=1 reader class that dies/collapses under iota): rigorous (reader_drop, per ISOLATION.md). Gives only ~w, not 4w.
2. Key-zero part of iota o (low bits := 0): >= 2w rigorous (sl_key_zero). Layer part (tops := 1 on the (n-1)-key image): only the width-step constant, so a = 2 rigorous overall.
3. Decomposition "kill ~ 3(w-1)*(#comparators touching k) + compare part" on natural families: NOT tested in this pass (no new numerics were run; I relied on the stored
   isolation_summary_out.txt / iso_paul_out.txt numbers). The stored data only shows total kill >= 2.3x (4w+4n-10); it does not separate mux from compare parts.
4. Forcing >= 2-3 deaths per low bit rigorously (two-sided TS-A / Paul substitution x_{k,j}:=h / Lemma O on pass-through outputs):
   FAILING STEP, exact: Lemma O needs both-sided constancy; under iota the cube is two points, only the n-2 middle thresholds separate them, and for an AND-type
   gate only ONE side forces both inputs constant. So the n-2 middle outputs give ~(n-2)/2 forced classes per fixing (O(n), not O(w)). Paul substitution gives
   >= 2 per variable (reader + successor), i.e. total 2w again (the same 2w cap as sl_key_zero). Reaching 4w needs a layer-kill >= 2w+4n-10 on S|key k=0 for
   families whose key kill is capped at 2w; the only evidence is masked families at w <= 3 (kill 400+), which cannot extrapolate.
5. Conclusion: IsolationStep with a=4 is unproved; rigorous is a=2 (which gives no separation by the arithmetic: slope deficit (4-a)(n-2)w).
