# Piece A: one comparison >= 4w-3


## A0 (U2, side model)
- Basis: U2 (no XOR/XNOR), SIDE MODEL; file SortVsCheck/CmpU2.lean. The unconditional bound stays 3w-1 (`U2.checker_size_ge_u2`); 4w-3 NOT proved.
- Proved: `U2.cmpU2LowerOpen_of_step : (forall w >= 2, CmpU2Step w) -> CmpU2LowerOpen` (4w-3 classes, base w=2 from Chk22.five_N) and `U2.checker_size_ge_u2_four_of_open` (CmpU2LowerOpen -> 4w-3 <= C.size for U2 circuits).
- Proved `U2.u2_step_split`: for some c, a_top:=c loses 2 classes, then b_top:=c loses 2 more (total 4), OR the restricted family is `Mono` in b_top, OR its b_top two-kill constant is !c.
- OPEN: `CmpU2Step w` (4 classes lost under a_top:=c, b_top:=c) hence `CmpU2LowerOpen`. Obstruction: optimal circuit loses 3+1 (a_top then b_top), an alternative loses 2+2; one-variable `u2_inv` only gives 2+1.
- Not open: base w=2 (5 gates) holds in U2 via `Chk22.five_N` (SLU.toSL); no B2->U2 conversion needed.


## A (B2): one comparison [a <= b] in B2, plain Schnorr and its repair

Plain summary (2026-12-15):
1. The coordinator's claim is right in conclusion, wrong in location. `LE w` itself is not in Schnorr's class: its least-significant pair (a_{w-1}, b_{w-1}) has exactly 2 subfunctions (LE_{w-1}, LT_{w-1}); every other pair has >= 3 (exhaustive w <= 5). Lean, all w: `le_lsb_agree`, `le_lsb_differ`, `not_three_subfunctions_le_lsb`. The a_0 = a_1 = 1 failure of (b_0, b_1) is true (exhaustive w <= 5, Lean at w = 3) but secondary.
2. Even the weakest hereditary Schnorr hypothesis (every variable has SOME constant restriction that stays in Q_{2,3}) holds for no function of 5 or more variables in the restriction family of LE (greatest fixed point has only 4-variable members, w = 3, 4, 5). So no class of subcube restrictions works; the induction needs the pair with 2 subfunctions to be handled, not avoided.
3. Repair that works partly: treat a pair with <= 2 subfunctions by MERGING it into one fresh variable e (the circuit loses the gate g), or by Paul substitution. Exhaustive value of this local-kill game (2 kills per move, adversary picks pair and fan-outs): L(LE w) = 3w - 2 for w = 1..5 (1, 4, 7, 10, 13). That is a B2 slope-3 bound by a proof scheme, above the textbook 2w - 1. Not in Lean (`CmpB2Slope3Open`).
4. The whole gap to 4w - 3 is one case: a variable of fan-out exactly 2 read by XOR gates kills only 2 gates. Giving that case 3 kills makes the same game return exactly 4w - 3 (w <= 4). Shape that realises it: the "pivot chain", an optimal 4w - 3 comparator (verified w = 2, 3, 4) in which every variable has fan-out 2, all its readers are XOR gates, and every single constant restriction kills <= 2 gates.
5. Lean (`SortVsCheck/CmpB2.lean`, builds, no sorry/axiom/native_decide): the facts above plus the conditional `lower_of_stepOpen` / `cmpLowerOpen_four_of_repair` (`CmpB2RepairOpen = CmpB2StepOpen 4`, open; `CmpB2Slope3Open`, open).

## Details

### 1. The claim, checked (`data/core/cmp_b2/pairs.py`, `RESULTS.txt`)
Variables a_0..a_{w-1}, b_0..b_{w-1}, MSB first. Number of distinct subfunctions of LE_w on each pair under the 4 constant assignments:
* all pairs have >= 3 except (a_{w-1}, b_{w-1}), which has 2: (0,0), (0,1), (1,1) give LE_{w-1}, (1,0) gives LT_{w-1}. (w = 2..5.)
* Schnorr's property for a restriction needs ALL pairs. Single restrictions of LE_w: a_{w-1} := 1 and b_{w-1} := 0 give functions with 0 bad pairs; every other single restriction keeps the bad LSB pair (1 bad pair for top bits), and a_{w-1} := 0, b_{w-1} := 1 give many.
* a_0 = a_1 = 1 (w >= 3): bad pairs are exactly (b_0, b_1) (2 subfunctions: constant 0 and LE_{w-2}) and the LSB pair. So the coordinator's statement is correct. It is not the first failure: LE has the LSB failure before any restriction.
* The Lean theorem `two_mul_sub_three_le_size_of_threeDistinctPair` (cslib-frontier) needs a restriction-closed family. Weaker version tested (`gfp2.py`): family S of functions with all pairs >= 3 such that every variable has at least one constant restriction in S (down to 4 variables). Greatest fixed point inside the restriction universe of LE_w (universe sizes 97, 502, 2371 for w = 3, 4, 5): 8 functions, all with 4 variables. LE|a_{w-1}=1 (the repaired start, 0 bad pairs) is not in it; obstruction (`diag3.py`): the three lowest variables of that function (a_{w-2}, b_{w-2}, b_{w-1}) each have both restrictions with a new 2-subfunction pair, so the failure is at the carry end as well as the top end.

### 2. The repair: local-kill game (`game.py`)
Proof scheme (sound by case analysis; the code is the only check; sanity: L <= exact complexity for all 254 three-variable functions of complexity <= 4, `sanity.py`; L(XOR5) = 4, L(AND5) = 4, L(TH2of5) = 7):
take the first gate g reading two variables x_i, x_j (adversary chooses the pair). Then
* x_i (or x_j) has fan-out >= 2: set it to any constant c: g and another reader become unary, 2 kills; bound 2 + L(f|x=c). Adversary picks which of the two variables.
* both have fan-out 1: f = F(g, z). Then the pair has <= 2 subfunctions. (a) MERGE: replace g by a fresh input e: C(f) >= 1 + C(F). (b) AND-type pair function: set x_i or x_j to its controlling constant (g constant, g and a reader die, partner variable becomes inessential): 2 + L(restriction). XOR-type: Paul substitution x_i := x_j xor c gives 2 + L(F|e=c). Prover takes the better.
* n = 2 essential variables: 1. L(f) >= n - 1 always.
Value computed by exact recursion over all restrictions and merges (memoised on truth tables). Result L(LE_w) = 1, 4, 7, 10, 13 for w = 1..5 (3w - 2). The textbook gives 2w - 1; exact is 1, 5, 9 for w = 1, 2, 3.
Where the 4th unit is lost (`gamep.py`, kills for the fan-out >= 2 move K2, for the config-C fix KC): (K2, KC) = (2, 2): 1,4,7,10; (3, 2): 1,5,9,13 = 4w - 3 exactly; (2, 3): 1,4,7,10 (no help); (3, 3): 1,5,9,13. The minimising line at LE_w: fix a_0 := 1 (2 kills) gives b_0 AND LE_{w-1}, which the scheme values at L(LE_{w-1}) + 1 only; that +1 is the credit for the second top variable. The exact value of b_0 AND LE_{w-1} is also C(LE_{w-1}) + 1, so 2 + (C + 1) = 4w - 4 < 4w - 3: even exact complexities of the restricted functions only give 4w - 4 from this move, so a proof must find 3 kills at the top move (or credit b_0 with 2 inside the induction).

### 3. Blocking shapes (`enum3.cpp`, `kills.py`, `chains.py`)
Kill count = gates removed by constant propagation, literal/duplicate bypass and unreachability.
* Ripple (4w - 3, verified w = 2..4; stage: u = c xor a, v = c xor b, f = u and not v, c' = c xor f; carry c fan-out 3): every top variable kills exactly 1 for both constants (XOR-masked, reconvergent c); only the LSB pair kills 4 (g_1 and its three readers), 4 kills for 2 variables, which is fine. So gate elimination on ripple must start at the LSB end; at the top end it is stuck at 1.
* Pivot chain (verified computing a > b, 4w - 3 gates, w = 2, 3, 4): g_1 = a_{w-1} and not b_{w-1}; stage k: d = a xor b, e = c xor b, f = (not d) and e, c' = f xor a. Every variable has fan-out 2 with XOR readers; every single constant restriction kills <= 2; the LSB gate g_1 has fan-out 1, so (a_{w-1} := 0) kills 2 and loses 2 variables (deficit 2). This is the circuit shape that makes `K2 = 2` and the config-C case sharp. It does not refute the induction by itself (the restricted circuits get more kills later, e.g. b_0 after a_0 := 1 kills 3), which is why the game, which lets the adversary change shape after each move, is the right model, and why the true obstruction is a circuit family closed under the game's adversary moves; none found.
* Exhaustive, w = 2 (65 optimal 5-gate circuits up to polarity, every one verified): every circuit has a move with kills >= 2 * (variables lost) (58 with surplus 1, 7 with 0). No w = 2 counterexample to a per-move 2-kills induction. (An earlier 88-circuit count in this session was wrong: operand order of asymmetric gates was lost; fixed, re-verified.)
* w = 3, SAT (`data/core/cmp_fanout.py`, `shapeA`: every gate reading two inputs has both inputs of fan-out 1 and itself fan-out 1): w = 2 UNSAT; w = 3, 9 gates did not finish in the 2-minute cap (inconclusive; the unconstrained 9-gate instance takes 284 s). With all inputs of fan-out <= 1 the 9-gate instance is SAT in 72 s (that is ripple).

### 4. Lean (`SortVsCheck/CmpB2.lean`)
Proved: `le_lsb_agree` (three of the four (a_{w-1}, b_{w-1}) assignments give the same subfunction, all w), `le_lsb_differ`, `not_three_subfunctions_le_lsb` (no three assignments with pairwise distinct subfunctions), `le_three_top_fixed`, `le_three_top_fixed_one` (plain `decide`), `lower_of_stepOpen` (`CmpB2StepOpen k` => size >= k (w - 1) + 1 for w >= 1), `cmpLowerOpen_four_of_repair`, `lower_three_of_slope3`.
Open, stated as Props: `CmpB2StepOpen k` (extract from a circuit for LE (w+1) a circuit for LE w with k fewer gates), `CmpB2RepairOpen := CmpB2StepOpen 4`, `CmpB2Slope3Open := CmpB2StepOpen 3`. These are sufficient, stronger than the target (extraction form); a proof by the game would give them only for slope 3, and needs an invariant class (restrictions + merges of LE_w) closed under the game, not found.

### 5. What would close A
(i) Prove the game value 3w - 2 for all w (closed class: subcube restrictions of LE and carry-in comparators G_k(h); they are finite per w, with the recursion L(l AND R) = L(R) + 1, L(G_k) from the merge) to get slope 3 in Lean; (ii) for 4: a fourth kill at the fan-out-2 XOR-read variable, i.e. a global argument for the pivot chain (the two readers g, h of x are both XOR and feed the same AND-type gate downstream; after x := c both become literals of wires that reconverge). Nothing here proves (ii).


## 5(i) slope 3 in Lean, 5(ii) lifting fact

Plain summary (2026-12-16):
1. PROVED in Lean (`SortVsCheck/CmpB2Slope3.lean`, builds; axioms propext, Classical.choice, Quot.sound only; no sorry/native_decide): `cmp_size_ge_three : 1 <= w -> ComputesLE w C -> 3*w - 2 <= C.size` for every B2 circuit, all w; also `cmpLowerOpen_three : CmpLowerOpen (fun w => 3*w - 2)`. This closes (i) of "What would close A" and makes `CmpB2Slope3Open` unnecessary as a bound (the extraction form `CmpB2StepOpen 3` itself is NOT derived: the induction passes through carry-in comparators and chains, not through `LE w`; only the class form is proved).
2. Method: gate elimination on straight-line families (`SL`, `N`, `drop_set`, `first_bad`, `sl_first` of TwoKey/Threshold52). Invariant class `Ch w f n s` (chains: single levels `if lit = d then R else lit`, pair levels `if a' = b' then R else b'`, weight 1 and 3, `s` = number of single levels). `LE (w+1)` is in the class with `n = 3w+1`, `s = 1` (`ch_LE`); lower bound `ch_lower : Ch 3 f n s -> IsWire S f -> n <= N S`.
3. No merges are needed (they are in the game, not in the Lean proof): a chain with a single level has a single-level variable whose constant restriction kills >= 1 and loses weight 1 (`Ch.remove_single`, `kill_one`); a pure pair chain (carry-in comparator) has NO pair of variables with <= 2 subfunctions (`Ch.threeSub`, `not_fac_of_threeSub`), so by the first-gate dichotomy (`dichotomy`, `two_kill_core`) one of the two variables of the first gate kills 2 and loses weight <= 2 (`Ch.restrict`), or the gate is junk for f (kill 1, f unchanged).
4. LE_w bottom pair is a single level over a literal, so LE_w = (w-1) pair levels + one single level = 3(w-1) + 1.
5. 5(ii): ONE named open Prop `PairKillOpen`: in any SL family containing a pure pair chain of weight n = 4k >= 4 there are a pair level (a,b) and tie constants (alpha,beta) such that fixing BOTH variables kills 4 classes and leaves a pure pair chain of weight n - 4. PROVED: `PairKillOpen -> CmpLowerOpen (4w-3)` (`cmpLowerOpen_four_of_pairKill`) and `PairKillOpen -> forall w, TwoKeyCheckerTarget w` (`twoKeyCheckerTarget_of_pairKill`). The one-variable form ("some variable kills 3") is NOT the right statement: in the pivot chain every single constant restriction kills <= 2 (chains.py), whereas fixing the two variables of one stage kills all 4 of its gates (d, e, f, c').

## Details (5(i), 5(ii))

### Definitions (all in `CmpB2Slope3.lean`)
* `fixv x c f = precomp (upd x c) f` (restriction keeping arity), `litv x b`, `Cst f`.
* `sgl x b d R z = if xor b (z x) = d then R z else xor b (z x)` (AND for d = true, OR for d = false, with literal `b xor x`), `prl a b pa pb R z = if xor pa (z a) = xor pb (z b) then R z else xor pb (z b)` (that is `[a' < b'] or ([a' = b'] and R)`).
* `Ch w f n s` (inductive): `triv` (f trivial: n = s = 0); `single` (R non-constant, independent of x: (n+1, s+1)); `pair` (a != b, R non-constant, independent of a, b: (n + w, s)). `LEG ka kb` = `[a <= b]` read at position maps; `LEG_succ : LEG = prl (ka 0) (kb 0) false false (LEG tails)`; `ch_LEG`, `ch_LE : Ch 3 (LE (w+1)) (3w+1) 1`, `ch_LE_four : Ch 4 (LE (w+1)) (4w+1) 1`.

### SL-level lemmas
* `kill_one`: fixing a variable (any constant) that a non-trivial member depends on kills >= 1 class (stepB with arbitrary constant).
* `two_kill_core`: if the first non-factoring gate reads the literal of `x`, then `x := c` kills 2 classes (the first gate `G (z x) (z y)` and that reader; classes merging into a class already killed are handled).
* `dichotomy`: for f in S non-trivial: the first non-trivial gate is `G (z x) (z y)`, x != y (`two_var`), and either some t in {x,y} kills 2 classes for every constant, or every non-trivial member of S factors through `G (z x) (z y)` (`Fac`).

### Chain lemmas
* `Ch.not_triv` (n >= 1 => not Triv), `Ch.restrict` (for every variable v there is c with Ch (fixv v c f) n' s', n <= n' + (w - 1), and if the restriction is constant then all restrictions are), `Ch.remove_single` (s >= 1: some variable, some c, weight n-1, s-1, f depends on the variable), `Ch.threeSub` (s = 0, n >= 1: any two distinct essential variables have three pairwise different subfunctions, hence no `Fac`).
* `ch_lower` (the induction on N S): weight 3.

### What the proof does NOT show
* `CmpB2StepOpen 3` (circuit extraction LE (w+1) -> LE w with 3 fewer gates): the proof restricts the family `S` to chains and carry-in comparators; the residual function after a top move is `b AND LE_{w-1}` (single level), not `LE_{w-1}`, so an extraction statement for plain LE would need a different argument; `CmpB2Slope3Open` stays unproved as stated, but its consequence `lower_three_of_slope3` is now a theorem (`cmp_size_ge_three`).
* The exact value of C(f_k) for the carry-in comparator f_k (weight 4k conjectured, ripple gives 4k) is unknown for k >= 2; `PairKillOpen` is stronger than `C(LE_w) >= 4w-3` (it is the induction step of the chain proof). It holds for the ripple LSB pair and for every stage of the pivot chain (all four stage gates die when both variables are tied), unverified in general (no counterexample circuit known).

## Where I stopped (2026-12-16, project paused)
- Proved in Lean (B2, all w >= 1): one comparison >= 3w-2 (`cmp_size_ge_three`, `SortVsCheck/CmpB2Slope3.lean`, imported in root, full build OK).
- Open: `PairKillOpen` (some bit pair, fixed to tie constants, kills 4 classes and leaves a narrower pure comparison chain); proved to imply 4w-3 and `TwoKeyCheckerTarget` for all w. U2 side model: 4w-3 reduced to `CmpU2Step` (open), proved 3w-1.
- Next step: test `PairKillOpen` on exhaustive optimal comparators at w = 2 (all 65) and on known w = 3, 4 circuits; then attempt the proof by first-gate case analysis on the chosen pair, using the pivot-chain stage (4 gates, both inputs fixed) as the model case.
- No solver runs or helpers are active.

## PairKillOpen check (2026-12-20)
Summary: (1) Astra's counterexample is confirmed independently (semantic bitset evaluation, `data/core/cmp_b2/pairkill_check.py`, no ANF): the padded family has N = 729, F = maj(x1,x2,maj(x3,x4,x5)) is a wire (`Ch 4 F 8 0`), and each of the 16 eligible fixings (two inputs, leaving a 3-essential `Ch 4 _ 4 0`) loses exactly 2 classes, never 4. `PairKillOpen` is false as stated (no Lean proof of the negation; smallest witness has 186 variables).
(2) Cause: the statement asks the GIVEN family to lose 4; padding hides classes. Repair: `PairKillMinOpen` (some family S' with wire fixv f has N S' + 4 <= N S; S' free) and `PairKillMinImageOpen` (image form, only for N-minimum S). Proved: `PairKillOpen -> PairKillMinImageOpen -> PairKillMinOpen`, `PairKillMinOpen -> CmpLowerOpen (4w-3)` and `-> forall w, TwoKeyCheckerTarget w` (`cmpLowerOpen_four_of_pairKillMin`, `twoKeyCheckerTarget_of_pairKillMin`); axioms: propext, Classical.choice, Quot.sound.
(3) Data: all 8 three-variable pure pair chains have min size 4 and all 1344 minimum families kill 4 under a tie (image form holds); all 65 optimal 5-gate LE_2 circuits drop N 5 -> 1 (LE_1, one gate) under the MSB tie a1=b1 in {0,0; 1,1}. Honest caveat: given the ripple upper bound 4(k-1) for the restricted chain, `PairKillMinOpen` is equivalent to `Nmin(f) >= n` for pure chains, i.e. it restates the target, it is not an easier lemma.

Details. Family: x_i hidden as shares (x_i+z_i+r_i, r_i, z_i); each of the L = 9 + 6*27 = 171 share-products M_j of F is masked B_j = M_j + p_j, prefix-summed, then pads removed one by one (last wire = F). Eligible fixings: only pairs of inputs a != b with opposite constants among (x1,x2) or among two of (x3,x4,x5) (restricted F has 3 essential variables and has the shape `prl a' b' R=literal`); fixing one input leaves >= 4 essential variables, fixing only auxiliaries leaves F unchanged, so neither is eligible. Class loss over all 80 input-pair fixings is in {2, 4}; the 4's occur only at ineligible (constant-F) fixings. The repaired Prop is not defeated by padding (S' need not be the restriction of S) and not trivially true (n = 4: it says a 3-variable pure pair chain needs N >= 4, true by exhaustion; at w = 2 it is the exact value 5).


## Astra pair series and the missing step (2026-12-20)

Plain summary:
1. Astra (branch astra/exchange, merged here, builds, no sorry/axiom/native_decide) proved one comparison >= 3w for w >= 3 (`cmp_size_ge_three_mul`), by our slope-3 chain induction plus a new base: nested majority maj(a,b,maj(c,d,e)) needs 8 classes (`canonicalTwoPair_lower`, ~1000 commits of first-gate / formula-extraction case analysis). With w <= 2 this gives `CmpLowerOpen (min (3w) (4w-3))`; 4w-3 is thus proved for w <= 3 (exact sizes 1, 5, 9).
2. Their route to 4w-3 is `PairResynthesisOpen` (`AstraPairResynthesis.lean`); our `PairKillOpen` is refuted as stated (`PAIRCOUNTER.md`: padded/masked families, paper proof) so the restricted family itself need not lose 4.
3. Unpacked, the resynthesis step is the same as the claim itself: the pure k-pair carry-in chain f_k (Ch 4 f 4k 0) needs 4k classes. Proved for k = 0, 1, 2; k = 3 is the single missing case (it is exactly LE_4 >= 13 = 12 + one single level).
4. New (`SortVsCheck/PairGap.lean`): `PureAt n`, `PureChainFromTwelve := forall n >= 12, PureAt n` (the one open Prop); proved `PureAt 0/4/8`, `PureChainFromTwelve -> CmpLowerOpen (4w-3)`, `-> TwoKeyCheckerTarget w` for all w, `PureAt 12 -> LE_4 >= 13`, `PairResynthesisOpen -> PureChainFour`.
5. Not proved: `PureAt 12` (three pairs, 12 classes). SAT cannot decide it in the 2-minute cap (cmp w=3, 8 gates already takes 1367 s).

### What Astra proved (names; all with propext, Classical.choice, Quot.sound)
* `AstraTwoPair.lean`: `ch_two_pair_lower_of_canonical` (8 classes for canonical `maj(a,b,maj(c,d,e))` => 8 for every pure 2-pair Ch 3 chain), `cmp_size_ge_three_of_canonical`, `canonicalTwoPair_fix_lower` (every single-bit restriction needs >= 5).
* `AstraPairFinish.lean`: `canonicalTwoPair_lower : SL S -> IsWire S canonicalTwoPair -> 8 <= N S` and `cmp_size_ge_three_mul : 3 <= w -> 3*w <= C.size`.
* Argument: normalise a hypothetical <= 7-class family (`sl_normalize_target`, `canonicalTwoPair_wiring`), count raw reads (`canonicalTwoPair_raw_edges`, `live_budget`, `first_gate_repeat`: some input repeats, `shared_excess_le_two`), exclude 0, 2 repeated inputs (`PairWiring.at_most_one_repeat`, `canonicalTwoPair_two_repeats_impossible`), then the one-repeat case by cutting at the shared gate and a two-cone region/bijection argument (`PairOneCut`, `AstraPairOutside*`, `AstraPairInside`). Paper maps: `data/astra/PAIR*.md`.
* `AstraPairResynthesis.lean`: `ch_one_pair_four` (4 classes for any signed one-pair chain, with auxiliary inputs), `minimum_family_indep`, conditional `ch_lower_four_of_pairResynthesis`, `cmpLowerOpen_four_of_pairResynthesis`, `twoKeyCheckerTarget_of_pairResynthesis`. `PairResynthesisOpen`: for a minimum family S of a pure chain of weight n >= 8 there are a, b, alpha, beta and a family T of the tied residual with N T + 4 <= N S.
* `AstraCmpConsequences.lean`: `cmpLowerOpen_min_three_four`, `two_key_checker_minimum_small`.
* Their later work (AstraWinner, AstraTight, O2, "6m-1") is the sorting side, not this step.

### What is missing, precisely
`PairResynthesisOpen` quantifies over every minimum family and asks for a tied residual with 4 fewer classes; since the residual has a family of n-4 classes (ripple), it holds iff min N S >= n, i.e. it is equivalent to `PureChainFour` (we prove the direction `PairResynthesisOpen -> PureChainFour`; the converse needs the ripple upper bound and is not formalised). So the induction hides nothing: the step is a direct lower bound C(f_k) >= 4k for the pure chain, open from k = 3. In gate-elimination terms (slope 3 vs 4): fixing one variable of a pair kills 2 and drops weight 3, the partner (now a single level) kills >= 1 and drops 1, total 3 vs 4. The pivot chain shows no single constant restriction kills 3; a proof needs both variables of a pair together (kills 4 in the pivot chain) and cannot use arbitrary padded families (PAIRCOUNTER).

### Tests (this session, scripts in the scratchpad, not committed)
* Exhaustive-ish SAT enumeration of B2 circuits for f_2 with 8 gates (5 inputs): 233 gate lists, 73 distinct class sets (enumeration stopped at the 2-minute cap, not exhausted). Every one has N = 8 and a tie fixing of one pair (or (x2,t)/(y2,t)-type eligible fixing) that kills exactly >= 4 classes in the SAME family (no resynthesis needed). 8 fixings leave a signed majority.
* Modular composition at k = 3 (each level one of the 69 four-gate majority circuits, 3000 random draws): N = 12 and a level tie kills 4 every time.
* So minimum families look as the pivot chain does (4 killed by a pair tie) while padded families do not; evidence only, no proof for k = 3. 12-gate non-modular circuits at k = 3 could not be found by SAT in the cap.

### Next
Prove `PureAt 12`: either extend Astra's wiring argument to a hypothetical <= 11-class family (the seven-gate proof used |A| + 1 - m <= 3 extra uses; at 11 gates and 7 inputs the budget is 5), or find a decomposition that reduces f_3 to f_2 with a two-variable kill valid for minimum families only. Exact data wanted: a cube-and-conquer SAT run for f_3 with 11 gates (7 inputs).
