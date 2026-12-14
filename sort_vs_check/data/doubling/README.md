# Doubling overlap: N(S) vs N(S|L0) + N(S|Hc)

Setting: S = gate functions of an SL circuit sorting n keys of W=2w bits (key i bit j = var i*W+j, j=0 MSB); N = distinct classes up to complement
excluding const / +-variable. L0 = all low halves (bits w..W-1) := 0; Hc = all high halves := c (c=0,1). D = N - N(S|L0) - N(S|Hc).
Identity: D = neither - both + merges(L0) + merges(Hc) (both/neither = #classes non-trivial under both / neither restriction, merges = #non-trivial classes
minus #distinct restricted classes). Every circuit below was checked: S contains all sorter outputs (up to complement; designated outputs exact for constructions),
and both residuals contain the exact w-bit sorter outputs (high outputs under L0, low outputs under Hc).

Files: `dl.py` (tables, restrictions, analysis, builders), `families.py` -> `families.out` (constructions; all 165 optimal (2,2)), `search.py` (simulated annealing over SL
circuits keeping all sorter outputs as wires; moves: change op, rewire, add gate, delete gate), `search.jsonl` (results incl. circuits), `summarize.py` -> `search.out`.
sort2_*.json / plain_*.json are copies of the constructions from the sibling branches. Run: `python3 families.py > families.out`; searches 60 s each, seed 1.

## Constructions (c in {0,1} agree unless noted; ov = both/L0-only/Hc-only/neither under c=0)
| (n,W) | family | N | N(L0) | N(Hc) | D | ov |
|---|---|---|---|---|---|---|
| 2,2 | all 165 optimal | 9 | 4 (162x), 3 (2x), 2 (1x) | 3 | 2 (162x); 3 (2x); 4 (1x) | both=0 always; 0/4/3/2 (99x), 0/6/3/0 (63x), rest 0/2-3/4-5/1-2 |
| 2,2 | msb-first 9 | 9 | 4 | 3 | 2 | 0/6/3/0 |
| 2,2 | lsb 7w-3 | 11 | 5 | 4 | 2 | 2/4/5/0 |
| 2,2 | ripple xor / mux | 12 / 18 | 4 / 4 | 4 / 4 | 4 / 10 | 1/5/6/0 / 1/6/7/4 (c=1 mux 3/4/9/2) |
| 2,4 | ripple xor / mux | 26 / 38 | 12 / 18 | 12 / 18 | 2 / 2 | 3/10/13/0 / 3/16/19/0 (c=1 mux 11/8/19/0) |
| 2,4 | lsb 7w-3 | 25 | 11 | 11 | 3 | 3/9/13/0 |
| 2,4 | msb | 25 | 12 | 9 | 4 | 6/13/6/0 |
| 3,2 | ripple xor / mux / plain(33) | 36 / 54 / 33 | 12 | 12 | 12 / 30 / 9 | 5/15/16/0 / 5/19/20/10 / 3/12/18/0 |
| 3,4 | ripple xor / mux | 78 / 114 | 36 / 54 | 36 / 54 | 6 / 6 | 11/30/37/0 / 11/48/55/0 (c=1 mux 35/24/55/0) |
| 4,2 | ripple xor / mux / plain(55) | 60 / 90 / 55 | 20 | 20 | 20 / 50 / 15 | 8/25/27/0 / 8/33/35/14 / 5/20/30/0 |
Random redundant variants (ripple xor + 3 or 10 random gates, 3 seeds each): D = 6-15 (2,2), 3-9 (2,4), 14-20 (3,2), 6-11 (3,4), 21-27 (4,2); never below the base circuit.
Full list incl. merges: `families.out`.
Reference: 3(n-1) = 3 (n=2), 6 (n=3), 9 (n=4).

## Local search (search.out)
Dslack0 = minimise max_c D_c with N <= N_start; Dslack8 = same with N <= N_start+8; Nmin = minimise N.
Best per case (D = max over c of the two Dc; (n,W) N N(L0) N(Hc) D ov):
| (n,W) | mode | N | N(L0) | N(Hc) | D | ov both/L0/Hc/none |
|---|---|---|---|---|---|---|
| 2,2 | Dslack0 | 11 (lsb) | 5 | 5 | **1** | 2/4/5/0 |
| 2,2 | Dslack0 at N=9 | 9 | 4 | 3 | 2 | 0/4/3/2 or 0/6/3/0 |
| 2,2 | Nmin | 9 | 4 | 3 | 2 | |
| 2,4 | Dslack0 | 25 (lsb) | 12 | 12 | **1** | 4/9/12/0 |
| 2,4 | Nmin | 24 | 11 | 11 | 2 | 3/9/12/0 |
| 3,2 | Dslack0 | 36 | 18 | 18 | **0** | 9/14/12/1 |
| 3,2 | Nmin | 30 | 13 / 12 | 12 | 5 / 6 | 3/13/13/1 |
| 3,4 | Dslack0 | 78 | 37 | 36 | **5** | 12/30/36/0 |
| 3,4 | Nmin | 73 | 34 | 33 | 6 | 11/28/34/0 |
| 4,2 | Dslack0 | 55 | 27 | 25 | **3** | 9/23/22/1 |
| 4,2 | Nmin | 50 | 21 | 20 | 9 | 4/23/22/1 |
Dslack8 gives negative D: (2,4) -7 (N=34, N(L0)=21, N(Hc)=20, ov 15/10/9/0), (3,2) -5, (4,2) -5, (3,4) -2: junk classes that are non-trivial under both restrictions
are counted once in N and twice in N(L0)+N(Hc).

## Reading
* No family reaches `overlap both >= 1 for free`: in all minimal/natural circuits D stays in 2..6 (n=2: 2-4, n=3: 5-6 at W=4, 12 at W=2), compared with 3(n-1) = 3 / 6.
  D <= 3(n-1) holds for (2,4) ripple (2), lsb (3), msb (4: exceeds 3), (3,4) ripple (6, equal), but NOT for xor-ripple at (2,2)/(3,2)/(4,2) (w=1 residuals are bloated: N(L0) = 4 > SORT(2,1) = 2).
* D is not a valid lower-bound quantity on its own: a bloated circuit can make D arbitrarily negative (Dslack8 rows; also Dslack0 reaches 0 at (3,2) because N(L0)=N(Hc)=18 > SORT(3,1)=6).
  The meaningful comparison is N against 2*SORT(n,w) + 3(n-1) with the best known SORT: SORT(2,1)=2, SORT(3,1)=6, SORT(4,1)=10, SORT(2,2)=9; SL-class upper bounds found by Nmin:
  (2,4) 24 (>= 2*9+3 = 21), (3,2) 30 (>= 2*6+6 = 18), (4,2) 50 (>= 2*10+9 = 29), (3,4) 73 (2*30+6 = 66 <= 73 using SORT(3,2) <= 30; the exact SORT(3,2) is unknown).
  So no instance with N < 2*SORT(n,w) + 3(n-1) was found (N counts classes, circuits found have more gates than N because of duplicate functions; Nmin (2,4)=24 < 7w-3 = 25 is a class count).
* Overlap: in all 165 minimal (2,2) circuits no class is non-trivial under both restrictions (both = 0), 'neither' is 0-2; merges/trivialisations
  account for D=2. The two restrictions use essentially disjoint classes (L0-only ~ high chain, Hc-only ~ low chain); sharing requires junk (search) which costs +1 in N for -1 in D.
* Limits: SA is small (60 s, 1 seed, few thousand to 160k iterations); (3,4)/(4,2) searches are far from converged. No structured shared-subcircuit family was built (the blockzero/kadv masked builders need n>=3 and target key-zeroing only).
