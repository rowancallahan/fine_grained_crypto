# Russian-school exact results and lower-bound techniques (Red'kin, Kombarov, Shkrebela, Sergeev survey)

Compiled 2026-12-15. Literature note only; nothing here is a theorem of this project.

Tags:
- **VERIFIED-FROM-SOURCE**: I read the statement in the named source in this session (paper/section given).
- **SECONDARY**: stated in a source I read that is not the original (named).
- **UNVERIFIED**: from a search snippet, a bibliographic record, or memory only. Do not cite as fact.
- **OWN**: my reasoning in this session. Unpublished, unchecked.

## 0. What could and could not be read

Read in full: [S26] Sergeev, "Complexity of basic boolean operators for digital circuit design", arXiv 2603.24319 (translated from
*Intellektual'nye sistemy. Teoriya i prilozheniya* 30(1), 2026, 164-186; whole text incl. Table 1 and reference list).
Read in full: [GKL] Goncharov, Kulikov, Levtsov, "Smaller circuits for bit addition", arXiv 2509.13966v2 (STACS 2026), including the
proof of Thm 2 (INC_n >= 2n-2). Read: [CDJ] Carmosino-Dang-Jackman, arXiv 2602.17942, intro and the Schnorr 3(n-1) sketch/Appendix C.
Read: [GS10] Gashkov-Sergeev, "O slozhnosti lineinykh bulevykh operatorov s redkimi matritsami", Diskr. Anal. Issled. Oper. 17(3), 2010
(whole text; it concerns linear operators over {xor}, not our bases, only used for the reference list and for
Nechiporuk / Grinchuk attributions).

Only **abstract pages** (mathnet.ru English pages via the alphaXiv fetcher) for all Red'kin / Kombarov / Shkrebela papers below. The full-text PDFs
timed out through the fetcher, and `mathnet.ru`, `elibrary.ru`, `zbmath.org`, `link.springer.com` are blocked for this session's
shell/WebFetch (HTTP 403 / no DNS). If someone can allow `mathnet.ru` (the `getFT.phtml` PDF links), the proof-technique questions in section 3
become answerable in an hour. **I never read a proof by Red'kin, Kombarov or Shkrebela.**

## 1. Per-paper entries

### 1.1 Red'kin 1981, adder (the key reference)
- N. P. Red'kin, "O minimal'noi realizatsii dvoichnogo summatora" (On the minimal implementation of a binary adder),
  *Problemy Kibernetiki* 38 (1981), 181-216. Basis: all binary functions (B2).
- Statement: C(ADD_n) = 5n - 3, ADD_n : [[2^n]]^2 -> [[2^{n+1}]] (2n inputs, n+1 outputs). Upper bound is the ripple adder (1 half adder = 2 gates +
  (n-1) full adders = 5 gates each).
- Status: **SECONDARY** ([S26] "Adder" paragraph and Table 1: "Red'kin [19] showed that the former of the two bounds is tight: in fact C(ADD_n) = 5n - 3";
  also [GKL] Sec. 1: "Red'kin [10] proved that there is no smaller circuit"; [GKL] Sec. 4 repeats "size(ADD_n) = 5n - 3 provably optimal"). Original proof unread.
- Important caveat from [GKL] Thm 1 (VERIFIED): sum of *many* bits is cheaper than ripple (4.5n - 2m), so 5n-3 is special to the two-operand structure
  (each layer has exactly one carry in and one carry out, no sharing between layers).

### 1.2 Red'kin 1970 / 1973 (English), "Proof of minimality of circuits consisting of functional elements"
- *Problemy Kibernetiki* 23 (1970), 83-101; English: in Lyapunov (ed.), *Systems Theory Research* (Consultants Bureau/Springer), 1973.
- Bibliographic data: **SECONDARY** (reference lists in Kombarov DM 27(1) 2015, page of geodesic.mathdoc.fr, and [CDJ] ref. [34]).
- Content: **UNVERIFIED** (search snippet of the Springer chapter abstract: credits Cardot with minimality of relay-contact circuits for the sum mod 2 of n variables and
  Soprunenko with a minimal realization of conjunctions/disjunctions in the Sheffer-stroke basis; Red'kin proves minimality of "some" circuits). I could not
  establish which functions/bases/constants. Probably the origin of the exact values for parity in {&,v,not}-type bases, but this is a guess.

### 1.3 Red'kin 1971, linear function
- "O minimal'noi realizatsii lineinoi funktsii skhemoi iz funktsional'nykh elementov", *Kibernetika* 1971 no. 6, 31-38 (reference [3] in Kombarov DM 27(1)).
- Bibliographic only. Content **UNVERIFIED** (title says: minimal realization of a linear function by a circuit of functional elements; basis unknown to me).

### 1.4 Red'kin 2018, "The generalized complexity of linear Boolean functions"
- *Diskretnaya Matematika* 30(4) (2018), 88-96, DOI 10.4213/dm1513 (the English title is from the mathnet record).
- Statement: the Russian abstract (read in a mis-encoded copy; digits and symbols legible, words not) contains **L*(0) = L*(1) = 3 and L*(n) = 7(n-1) for all natural n >= 2**,
  where L*(n) is a worst-case-basis quantity for linear functions of n variables. A search snippet describes L*(n) as the minimal number of gates for an arbitrary
  linear function in any functionally complete basis; I could not confirm the exact definition. The same 7(n-1) appears in a snippet for the basis {x&y, not x}.
- Status: the formula itself **VERIFIED-FROM-SOURCE (abstract, garbled encoding)**; its basis and definition **UNVERIFIED**. Do not use 7(n-1) as "parity in {&,not} costs 7(n-1)" without reading it.

### 1.5 Red'kin 2010, "On bounds for complexity of circuits of multi-input functional elements"
- *Diskr. Mat.* 22(1) (2010), 50-57; Discrete Math. Appl. 20(1) (2010), 85-93.
- Abstract (**VERIFIED-FROM-SOURCE**, abstract only): method for lower bounds: replace a basis containing multi-input elements by a simpler basis (e.g. two-input), then apply
  known lower bounds; illustrated with asymptotics and "even precise values" for special functions, monotone functions, functions with few ones.
- Use for us: a basis-reduction device, which is exactly what we need to pass between NAND and B2/U2. No constants known to me.

### 1.6 Red'kin 2004 / 2020, functions with few ones
- *Diskr. Mat.* 16(4) (2004), 20-31: linear-in-n bounds for F_{n,k} (functions with k ones) over B2 minus {xor, xnor} (**VERIFIED**, abstract).
  *Diskr. Mat.* 32(2) (2020), 32-43: Shannon function asymptotics for F_{n,k} in {x&y, not x} (or {x v y, not x}) with arbitrary positive gate weights (**VERIFIED**, abstract).
- Not about comparison or sorting.

### 1.7 Shkrebela 2003, linear functions in {->, not}
- I. S. Shkrebela, *Diskr. Mat.* 15(4) (2003), 100-112; Discrete Math. Appl. 13(5) (2003), 483-496.
- **VERIFIED-FROM-SOURCE (abstract)**: the minimal circuit over {x -> y, not x} for a linear function of n variables has **4n - 4** gates.

### 1.8 Kombarov, linear/parity functions (several bases)
All abstracts **VERIFIED-FROM-SOURCE** (mathnet English pages); the proofs are unread.
- *Vestnik MGU, Ser. 1* 2011 no. 6, 41-44, "The minimal circuits for linear Boolean functions": basis {x&y, x v y, not x}; main result is a **structure description** of minimal
  circuits for linear functions (keywords "standard block", "standard reduction"); no number in the abstract.
- *Diskr. Mat.* 25(1) (2013), 33-44 (Discrete Math. Appl. 23(1), 39-51), "On minimal circuits for linear functions over some bases": Russian abstract not legible in my copy.
- *Vestnik MGU, Ser. 1* 2013 no. 2, 49-53 (Moscow Univ. Math. Bull. 68(2), 114-117), "Complexity of realization of a linear Boolean function in Sheffer's basis":
  basis {not(x&y)}; "the exact value of complexity of negation of linear function is obtained"; also all minimal circuits for a linear function are described. **The number is not in the abstract.**
- *Diskretn. Anal. Issled. Oper.* 20(4) (2013), 65-87, "On minimal circuits in Sheffer basis for linear Boolean functions": same basis; exact value for the negation of parity,
  structure description of minimal circuits for parity itself.
- *Diskr. Mat.* 27(1) (2015), 73-97: basis {x -> y, not x}; exact complexity of the even parity function and description of minimal circuits for odd parity.
- *Fundam. Prikl. Mat.* 20(6) (2015), 147-153 (J. Math. Sci. 233(1), 95-99), "Complexity and structure of circuits for parity functions": **a review of all known exact values** for parity in
  various bases, structure of optimal circuits, and an upper bound for one infinite basis. **This is the paper to obtain first**: it contains the table we want.
- *Vestnik MGU* 2015 no. 5, 47-50: basis U_inf (all (x1^s1 & ... & xk^sk)^b): parity of n variables with **floor((7n-4)/3)** gates, previous upper bound ceil((5n-1)/2); minimal for n < 7.
  **VERIFIED** (abstract).
- Kombarov, *Vestnik MGU* 2021 (snippet only): every U_inf circuit for parity has >= 2 1/9 n + Theta(1) gates. **UNVERIFIED**.
- Snippet-level (UNVERIFIED, from a garbled Gale record of the 2015 review): "{x|y}(l_n) = 4n - 4" attributed to Red'kin, and an unbounded-fan-in NAND value "3n - 2". Consistent with
  "XOR costs 4 NAND, chained", but I have not seen a proof statement. The project's own number (XOR of 2 bits = 4 NAND) is a small exhaustive fact, not a literature citation.

### 1.9 Kloss-Malyshev 1965, sorting of bits
- B. M. Kloss, V. A. Malyshev, "Otsenki slozhnosti nekotorykh klassov funktsii", *Vestnik Mosk. Univ. Ser. 1* 1965 (4), 44-51.
- Statement via [S26] ("Sorting", ref. [9]): every component of SORT_n (n bits, ascending) other than the lowest and highest has complexity >= 2n - 3 in B2; with
  C(f_1..f_k) >= min_i C(f_i) + k - 1 (Lamagna-Savage 1973 as quoted in [S26] eq. (8)) this gives **C(SORT_n) >= 3n - 6** (B2).
  Status: **SECONDARY** ([S26]). This is about sorting n *bits*, not n numbers.

### 1.10 Stockmeyer 1977 (threshold / symmetric), as quoted by Sergeev
- **SECONDARY** ([S26]): C(THR^k_n) >= 2n + min{k-2, n-k-1} - 3 in the text; Table 1 prints 2n + min{k, n-k} - 5 (these differ by 0 or 2 in the min term; the survey is not
  consistent with itself, check Stockmeyer's Theorem before quoting). SUM_n >= 2.5n - O(1) (all middle outputs). Upper bounds: SUM_n <= 4.5n - Theta(log n) (Demenkov et al.), THR <= 4.5n + O(log n); for constant k, THR^2_n = 2n + Theta(sqrt n) exactly in order, THR^3_n <= 3n + O(log n) (depth-log; [S26] citing Sergeev 2021 in the monotone setting).

### 1.11 Sergeev survey, what it says about our functions (VERIFIED-FROM-SOURCE: [S26], Table 1 and the paragraphs "Comparator", "Maximum of two numbers", "Sorting")
- CMP_w (A > B): upper 4w - 3; **lower bound: none ("--" in Table 1)**. Parallel version 5w - Theta(log w). Extended CMP* (> and =): <= 5w - 3 in log depth.
- MAX_w: upper 6w - 3; MIN and MAX together: 7w - 3 (one more layer of w gates); **lower bound: none ("--")**. Construction: max = ((A ~ B) & [c]^w) xor B bitwise; min = ((A ~ B)&[c]^w) xor A. Top bit of max is a_{w-1} v b_{w-1}.
- ADD_n: 5n - 3 exact (Red'kin). CAR_n: 2n - 2 exact (trivial upper bound; the survey states equality, proof of the lower bound not given).
- INC_n: 2n - 2 exact; proof sketch in [S26], full proof in [GKL] Thm 2 (below).
- FOI_n = 2n - 2 "tight, easy to check" (substituting x_{n-1}=0 removes >= 2 gates and leaves FOI_{n-1}).
- MUX_n >= 2n - 2 (Paul 1977) with upper 2n + O(sqrt n) (Klein-Paterson). Encoder 2(n - ceil(log n) - 1) exact (Chashkin 1994).
- SORT_n (bits): lower 3n - 6, upper 6.5n + O(sqrt n).
- **So as of March 2026 the survey of the Russian school lists no lower bound whatsoever for comparison, min/max of two numbers, or sorting numbers.** The project's two-key bound 4w - 1 / 4w is not
  matched by anything there. Basis: B2 throughout the survey.

## 2. Table of exact / best-known values relevant to us

C = number of gates, negation free unless stated. "ok" = checked in a source I read.

| Function | Basis | Value | Status |
|---|---|---|---|
| ADD_n | B2 | 5n - 3 (exact) | SECONDARY [S26],[GKL]; original unread |
| INC_n (n+1 outputs) | B2 | 2n - 2 (exact; proof for >= in [GKL] Thm 2) | VERIFIED (lower bound proof read) |
| CAR_n | B2 | 2n - 2 | SECONDARY [S26] |
| CMP_w | B2 | upper 4w - 3; lower bound: none published | VERIFIED-FROM-SOURCE [S26] Table 1 ("--") |
| MIN+MAX of two w-bit | B2 | upper 7w - 3, lower: none published | VERIFIED [S26] |
| SORT_n bits | B2 | 3n - 6 <= C <= 6.5n + O(sqrt n) | SECONDARY [S26] |
| XOR_n (parity) | De Morgan {&,v,not} = U2 | 3(n-1) (Schnorr 1974) | VERIFIED [CDJ] Thm 18 (sketch read) |
| XOR_n | B2 | n - 1 | trivial |
| parity/linear fn | {x -> y, not x} | 4n - 4 | VERIFIED (abstract) Shkrebela 2003; Kombarov 2015 gives even/odd parity separately (values unread) |
| parity/linear fn | {not(x&y)} NAND | XOR_n^neg exact value in Kombarov 2013; 4(n-1) plausible | value UNVERIFIED (snippet: {x|y} 4n - 4) |
| parity of n | U_inf | floor((7n-4)/3) upper, >= 2 1/9 n lower | VERIFIED abstract / UNVERIFIED lower |
| linear function of n | worst-case basis (Red'kin 2018) | 7(n-1), n >= 2 | formula VERIFIED in abstract, definition UNVERIFIED |
| SUM_n | B2 | 2.5n - O(1) <= C <= 4.5n | SECONDARY [S26], VERIFIED [GKL] (upper 4.5n - 2m, Thm 1) |
| THR^k_n | B2 | >= 2n + min{k-2, n-k-1} - 3 (or -5 form) | SECONDARY, internally inconsistent in [S26] |
| MUX_n | B2 | >= 2n - 2 | SECONDARY [S26] (Paul) |
| FOI_n | B2 | 2n - 2 | SECONDARY [S26] |

Not found anywhere: exact NAND value for comparison/sorting; any Lupanov, Nigmatullin, Lozhkin, Kochergin or Grinchuk result bearing on comparison or sorting (their
relevant work is Shannon-function asymptotics and depth/contact-circuit complexity; I did not locate any statement of an exact multi-output value in B2 or NAND for ordering functions).
Also not found: any published lower bound for XOR-masking costs in NAND beyond the linear/parity papers above.

## 3. Lower-bound technique: what Red'kin's 5n-3 probably is, and whether it adapts

**What I know (VERIFIED):**
- [GKL] Thm 2 proves INC_n >= 2n - 2 by the simplest gate-elimination: (1) take the first gate A(x_i, x_j) in topological order; (2) if both x_i, x_j had fan-out 1 the circuit depends on
  the pair only through A, so two of the four assignments to (x_i, x_j) would be indistinguishable, contradicting INC_n; (3) so some variable, say x_i, has fan-out >= 2; set x_i <- 1,
  which kills >= 2 gates, and the restriction computes INC_{n-1} (self-reducibility on the same function, one output dropped); induct. Invariant: **the function is self-reducible under a constant substitution, and each substitution kills >= c gates.**
- Schnorr's proof for XOR_n (VERIFIED sketch, [CDJ]): first costly gate h; if it is the only costly gate reading x_i, fixing x_j kills h and decouples x_i, contradicting sensitivity; else a second
  gate f reads x_i, fix x_i so that f becomes constant, which also kills a successor f'. >= 3 gates per variable.
- [CDJ] Sec. 4 (VERIFIED): in U2 and B2 gate elimination is **not confluent** because of free negations, so published B2 arguments first retreat to {and, xor, not}; De Morgan arguments are cleaner.
  This is the formal reason B2 constants lag (Li-Yang 3.1n for B2 vs about 5n for De Morgan/U2).
- [GKL] Sec. 1 and 4, [S26]: the number 5 in 5n - 3 equals the cost of a full adder, and the lower bound is "tight to the ripple structure", i.e. Red'kin's argument must show that
  every layer (a_i, b_i) forces >= 5 gates, i.e. it cannot be done by only per-variable (single input) substitution, which gives 2 per input at best. The route is presumably: **substitute a pair of inputs (a_i, b_i) together
  (or a_i <- f(b_i)), with at least 5 distinct gates becoming dead, plus an inductive hypothesis about ADD_{n-1} on the remaining carry-chain.** This is a reconstruction, **UNVERIFIED**. The earlier project note keystep_literature.md Sec. 1.5 reports (SECONDARY) that Savage's chapter notes say Red'kin "used the gate-elimination method to show that the size of the ripple-adder circuit cannot be improved"; nothing more about the invariant.

**Assessment for a two-key sorter, OWN, unchecked:**
1. Structural match: sort(2,w) contains the comparison chain (carries c_i = x_i xor y_i c_{i-1} with x_i = a_i&~b_i, y_i = a_i ~ b_i), exactly the object in CAR/CMP/ADD, plus the per-bit
   mux layer min_j = a_j xor (s & d_j), d_j = a_j xor b_j, max_j = b_j xor (s & d_j). Upper bounds: 7w - 3 (project: 2, 9, 17, 25, ... for w = 1..), against the adder's 5w.
2. Self-reduction exists: setting a_{w-1} = b_{w-1} = 0 (or the pair equal to constants) removes the top layer and leaves sort(2, w-1) on the lower bits, with top outputs forced.
   So the template "kill >= c gates per layer, induct" applies. The project's `widthStep_two_four` is already this with c = 4 (4w-1/4w); Red'kin-style would need c = 5, hence 5w - O(1).
3. Plausible outcome of an honest adaptation: **c = 5, i.e. 5w - K bound for B2** (matching the adder's 5 and the project's open `TwoKeyThinMaskedOpen`, "every sort(2,w+2) family loses >= 5 classes",
   which would give 5w - 3). c = 6 or 7 would need showing that no adversary-free circuit shares the XOR d_j between carry and mux; the best upper bound is 7 so 7 is the ceiling (unlikely to be met).
4. **Step that fails (the same obstruction the project already found):** the adder proof can count on the output z_i = y_i xor c_i being a *must-compute* node tied to the layer. In the sorter the
   per-layer outputs min_j, max_j satisfy min_j xor max_j = a_j xor b_j = d_j (identity P5 in ATTEMPTS), so d_j is simultaneously the XOR needed by the carry chain (y_j = ~d_j) and the mask in the mux,
   and a circuit may spend one gate on d_j for all three uses. Substituting a_j, b_j then kills d_j once, not three times, and the "5 dead gates" count loses 2. Also the masked-carry freedom
   (compute s xor stuff instead of s) is exactly where B2 non-confluence ([CDJ] Obs. 16) bites: a negation-only change makes two different simplifications of one substitution.
   In U2/De Morgan the mask costs three gates and the arguments of Iwama-Morizumi/Schnorr type should survive, so **c = 5 or more is more plausible to prove in U2 than in B2**.
5. Red'kin's adder proof would exploit that the adder outputs z_i = y_i xor c_i with y_i = a_i xor b_i also being a shared xor; so *if* it handles that sharing, the same mechanism may handle d_j.
   That is the specific thing to read in the original (Section handling the 'xor shared between z_i and the carry'), which I could not access.

## 4. Usable for us (ranked)

1. **Obtain Red'kin 1981 (Problemy Kibernetiki 38, 181-216) and Kombarov FPM 20(6) 2015 / J. Math. Sci. 233(1) 95-99 (the parity review).** Cost: access only (mathnet.ru allowed in the session network; PDFs are `getFT.phtml?jrnid=fpm&paperid=1690`
   and, for Red'kin 2018, `jrnid=dm&paperid=1513`). Gives (a) the proof of 5n - 3: how it treats the shared XOR y_i, (b) the exact NAND/{&,v,not} parity constants with attributions. High value, low cost.
2. **Adapt the INC/ADD template to sort(2,w) in U2 (no XOR) first.** Per-layer substitution (a_{w-1}, b_{w-1}) <- constants plus the fan-out dichotomy of [GKL] Thm 2; the target is a per-layer kill of 5 in U2, where d_j costs 3 gates and cannot be
   shared away. A U2 bound of 5w - O(1) would be new (nothing published for ordering functions; [S26] Table 1). Then port to B2 only with the base search (project has sort(2,2) = 9).
3. **Use the published exact parity constants to price XOR-masking in NAND.** Treat {not(x&y)} parity = 4(n-1) as UNVERIFIED until item 1; do not put it in a theorem statement. For our Lean work the 4-gate XOR (exhaustively checkable) is enough.
4. **Cite [S26] as evidence that no CMP / min-max / sort(numbers) lower bound exists in B2 in the Russian-school literature as of March 2026** (Table 1, "--" entries). This is the strongest defensible novelty statement for the two-key bound.
5. Quote Kloss-Malyshev (2n - 3 per middle output of SORT_n bits, 3n - 6 total, via the min_i C + k - 1 lemma) as the only published sorting-type bound in B2 and note it concerns bits, with slope 3 per input, below the project's 4 per bit of width.
6. Red'kin 2010 (basis reduction multi-input -> two-input) is the closest published device for transferring bounds between NAND and B2; read only if a NAND-specific lower bound is wanted.
7. Do not rely on Lupanov/Nigmatullin/Lozhkin/Kochergin/Grinchuk: their results (Shannon functions, contact schemes, depth) do not give exact bounds for ordering functions; no such exact result found.
