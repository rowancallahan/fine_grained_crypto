# Layer two-sided no-cap lemma: strategy batch (2026-12-15)

Goal: kill(Z(j,0)) + kill(Z(j,1)) >= 2|R ∪ X| + f(n), f growing (w >= 8, n <= 512, explicit slack allowed).
Proved baseline (Lean): kill(c) >= |R ∪ X| for each c (`readers_drop`, `contr_drop`; k8 `reader_drop`).
No family tight at both constants is known (data: min extra sum 14 at n=3, 23 at n=4; blockzero: 0 on side 0, 21-31 on side 1).

| # | strategy | file | verdict | failing step / survivor |
|---|---|---|---|---|
| TS | direct sum via Lemma O on outputs | twosided.md | partial | TS-A (per side kill >= |R∪X∪P_c|, buildable in Lean from k8 lemmas) gives 2n+1 per bit; n=2: max >= 5 unless AND, OR both direct readers (= open core); open TS-C, TS-D |
| 1 | disjoint death sets per side | strat_1_disjoint.md | fails | "output → private extra" false; gadget A = (x1|(~x2&h)) & (x2|(~x1&~h)) uses only readers (free); abstract model caps first-order forced count at n−1 |
| 2 | Lemma O on every top output | strat_2_lemmaO.md | fails (f=0) | minimal n=3 families: all forced inputs are readers; proved E >= 2·#(mid XOR-reader thresholds); alive masks force no death |
| 3 | averaging / induction over layers | strat_3_layers.md | fails | Gray-chain masks X_{j,i}=t_{j,i}⊕t_{j+1,i} satisfy all proved lemmas with every step tight; layers exchangeable ⇒ growth must come from the one-layer core |
| 4 | cofactor-image counting | strat_4_functions.md | fails | residuals containing a sorter bound N_c from below (wrong direction); pair-map bound 2D re-counts reader deaths; top-layer sum constant in w |
| 5 | reduction to pairwise two-key | strat_5_reduce2.md | fails | one-sided pair step false for n >= 3 (blockzero: pair steps 4, thin masked); pair extras coincide (hitting set 1) ⇒ constant f; refuted unhypothesised ThinMaskedOpen3 (fixed by k8) |

Common obstruction: every route reduces to forcing a death from ALIVE masks / free readers (inactive OR-type readers x_t | v are
constant on Q_1 and cost nothing beyond R), i.e. second-order triggers — the thin doubly-masked core (notes §13, TwoKeyAM0OpenAdaptive).
Survivors worth formalising: TS-A (per-side Lemma-O count, 2n+1 per bit for n keys; n=2: closes the case where AND or OR is not a direct reader).
Candidate next statement (strat 5): chain of single-top fixings — "all single-top kills at c=0 equal 2 ⇒ single-top kills at c=1 ≥ 2+g".
