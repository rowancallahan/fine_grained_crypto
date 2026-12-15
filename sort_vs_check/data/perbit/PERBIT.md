# Per-bit key removal deaths, 3-key NAND sorters (D1–D5)

Setting: family S contains a 3-key NAND sorter with key k's top j bits fixed to 0. Fix x := x_{k,j} := 0.
A death = a non-atom of S whose image is an atom (what `NF_image_add` counts). Merges are not deaths.
Data: perbit.py / atomonly.py / cons.py over data/nand3/pool.jsonl (all 30635 circuits; v=0 is key := min).

## Paper results (case analysis, not yet in Lean)
- D1 (proved): m_j = output min bit j = x ∧ B ∧ C (B, C = "other key has zero prefix and bit j = 1"). Non-atom before, 0 after.
- No output gate reads x: NAND(x,g) ≥ ¬x but m_j ≤ x.
- D2/D3 (proved with case split). Take the earliest occurrence m_j = NAND(u,v), u, v wires ≠ m_j. Both go to 1.
  - Atom u: only the constant 1 goes to 1 (x goes to 0, other literals stay literals). Then m_j = ¬v: inverter case.
  - u ≠ v, both non-atoms: 3 deaths.
  - Inverter case (m_j = ¬u): 2 deaths. This shape occurs in optimal sorters.
- Reader lemma (proved): if exactly one member reads x directly, that member is ¬x as a function.
  Reason: x-flips always change the sorted output (the multiset changes), so the single reader NAND(x,q) must have q = 1 on the whole x=1 half.
- D4: in the inverter case with u = NAND(x,q), u is itself a reader (D4 = D2). By the reader lemma u ≠ ¬x (else m_j = x), so a second reader exists.
  In the inverter case with u not a reader, some reader exists and it differs from m_j and u.
- Net proved bound: ≥ 3 atom deaths per bit, for every j and general w (needs only ≥ 2 keys).

## Data (atom deaths only)
- The bound 3 is tight on real circuits: key:=0, unmasked, min atom deaths = 3 at w=1 (j=0), w=2 (j=0,1), w=3 (j=0,2).
  Example machine/_3_1_batcher+andmin (14 gates), key c, c0:=0: deaths g8=NAND(c0,g7) (input of the output inverter, and a reader), g9=¬c0 (second reader), g15 (output).
- So D5 as an atom death fails. Total NF drop (with merges) is ≥ 5 in every pool case (min 5/6/8 at w=1/2/3).
- D5 candidate "consumer NAND(r,h) of a dead reader r, turning into ¬h and merging": present whenever there are exactly 3 atom deaths.
  But atom deaths + consumer merges ≥ 4 only. There are 231 w=1 cases with 4 atom deaths and no consumer merge.
  Cases with 3 atom deaths + 1 consumer merge occur at w=1, 2 and 3. The 5th unit comes from other merges.
- key := max (v=1): 1 atom death per bit is common (all other drops are merges). At w=1 the total drop can be 2.
- Twisted (masked) sorters at key := min: 1–2 atom deaths. A literal going to 1 kills no reader.

## Consequence
Bit-by-bit with atom deaths alone gives 3 per bit (3w per key), which is tight. Reaching 5 per bit needs a merge-counting version of NF_image_add plus a forced-merge argument.

## Instance (A): two keys, single-bit steps (perbit2.py, w2vec.py; data/nand2 plain sorters, w = 1..5)
- Per-position quota 5,…,5,4 FAILS at w=2.
  - An optimal 13-gate sorter, zeroing key b MSB first, drops exactly 4 at bit 0: 4 atom deaths, 0 merges. It drops 6 at bit 1.
  - Deaths at b0 := 0: g7 = ¬g5 (min_0, inverter-shaped output), g5 = NAND(a0,b0) (its input, a reader), g6 = NAND(b0,g4) (second reader), g11 (max_0 → a0).
  - The reverse quota 4,5 also fails: other 13-gate sorters drop (5,4). Only the sum 9 holds, i.e. (4,≥5) or (5,4).
- Two keys differ structurally from ≥ 3 keys: max_j becomes the literal a_j, a free fourth death per bit. With ≥ 3 keys max_j stays a non-atom.
  So the 2-key template is not the n ≥ 2 template.
- Pool minima per position (NF drop): w=3: 5,8,7; w=4: 5,7,8,7; w=5: 5,7,7,8,7. The first bit is the weak one.
  Atom deaths alone: min 4 (w ≤ 2), 5 at j=0 for w ≥ 3.
- w=2 compensation: after the 4-drop at bit 0, bit 1 gives 5 atom deaths + 1 merge (g9 ~ g14).

## Adaptive key choice (adaptkey.py, 3-key plain pool, key := 0 bit by bit)
- If each family picks the key to zero, the minimum over bits of atom deaths for the best key is ≥ 5 in every pool circuit.
  - w=1: 18275 circuits, min 5.
  - w=2: 3642 circuits, min 5.
  - w=3: 2827 circuits, min 5.
- With a fixed key the minimum is 3. So the tight cases are key-specific, and a "best key" argument is a candidate route to 5 per bit (atom deaths only).
- Lean would need a key-permutation invariance lemma for NandFamBound / BitBound.
- Correction: the inverter shape does not depend on the key. min_j is the same physical gate for every key.
  Circuits with some key non-inverter at every bit: w=1 146/18275, w=2 74/3642, w=3 1087/2827 (invkey.py).
- Best key at inverter-shaped bits (bestcat.py; counts are gates).
  - The inverter input t is typically NOT a reader of x (category D23, not D23r).
  - There are ≥ 2 direct readers of x, plus 1–8 further deaths downstream.
  - The tight fixed-key cases are the opposite: t reads x, plus one other reader.
- Candidate lemma: if t does not read x directly, at least 5 die. Unproved.
  t_j reads ≤ 2 inputs, so at each bit at most 2 keys are bad. With n+1 > 2w keys, some key is good at every bit (pigeonhole). In general this is open.
- Candidate REFUTED (cand.py, cand.txt). Inverter-shaped output with t NOT reading x still gives only 3 atom deaths in 11 cases (w=1, e.g. sat1_13 key 0) and 149 cases (w=2, e.g. comp_w2_m1_010212/plain key 2 bit 1).
  So "t does not read x" is not the right criterion. The best key's ≥ 5 is not explained by this.
