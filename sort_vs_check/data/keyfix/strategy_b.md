# Strategy b: extreme-output handles (status: FAILS at the gate-closure step; no a>2 obtained)

Script: `strategy_b.py` (uses verify_sl.py). Run: `python3 strategy_b.py adv_3_2_0.json adv_3_3_0.json adv_4_2_0.json gen_*.json ../layermenu/*.json ../cell33/*.json`
(two cell33 files are in a different format and crash; all others are SL-valid sorters and were run).

## Claims, tested in order
* B1 (rigorous, trivial): under k:=0^w the w outputs of the smallest key are constant 0, under k:=1^w the w outputs of the largest key
  are constant 1, for EVERY k. So H = w deaths per fixing (this is the first half of `sl_key_zero`). TESTED: H = w in every row of every family.
* B2: backward closure from those w output gates (output gate has constant value val on the subcube; take the set P of input pairs with
  op = val; if all pairs share the a-value, a is constant, same for b; iterate; XOR-type gates merge their inputs) forces FC >= (1+eps)w constant
  classes, so loss >= (2+eps)w with other keys free. TESTED (FC = number of distinct nontrivial classes forced constant by this closure).
  **FAILS.** FC = w exactly (closure adds nothing) on:
  - side 0 (k:=0^w, min output): FC = w in ALL families, all k (adv_*, gen_*, plain_*, opt_2_2, layermenu/*, cell33/*).
  - side 1 (k:=1^w, max output): FC = w in all adv_3_2_{0,1,3}, adv_3_3_0, adv_4_2_0, plain_*, opt_2_2, all layermenu bestZ/best/ls/adv_chain(4 = 2w only),
    all cell33. Only gen_* (random generator, N~900-1700) have FC > w on side 1 (gen_3_3: 9 = 3w, gen_3_2: 4-6, gen_2_3: 5-9), and gen side 0 is still w.
  Counterexample (adv_3_2_0, N=327): every k and both sides give FC = 2 = w, i.e. 0 beyond the output classes, while loss(k2:=0)=4=2w.
* Reason (mechanism): min output bit = AND-like gate that becomes 0 because one input is the (absorbing) fixed constant: that is the EASY value of
  an AND-type gate, nothing is forced on the other input. Likewise OR-type with value 1 for the max. lemmaO only forces inputs when the
  output takes the HARD value (e.g. AND = 1), which an absorbing key constant never produces. XOR-type output gates (they occur on side 1:
  `xorgates` = w) give only the merge a = b xor c of two wires, which collapses at most one class per gate and in masked families the merged
  wire is the fan-out-1 mask already counted in loss 2w. So the first/last-output handle gives exactly w (not 2w): the second w of `sl_key_zero`
  comes from "first member depending on c_j", which is not a handle of the outputs.
* B2' (weaker, any cone argument): CONE = #nontrivial classes in the backward cone of the extreme output that are constant after fixing (an upper
  bound for every handle/cone argument). For the designated key of masked families CONE = w (adv_3_2_0 k2:=0: 2; adv_3_3_0 k2:=0: 3; adv_4_2_0 k3:=0: 2),
  so no cone argument can beat 2w for a pre-chosen key (consistent with VERIFY.md / PROOF.md item 2). For non-designated keys CONE is large
  (adv_3_2_0 k0:=0: 68 vs 2w=4; but the whole loss is 256), the deaths there are not inside the cone of the extreme output.
* B3 (combine 0 vs 1 so that one side gets (2+c)w from handles): FALSE, as B2 gives w per side. What does hold numerically (not from handles) is
  max over (k,v) of loss >> 4w-2 on every family (non-designated keys lose 100-500); the two sides kill different output keys (min vs max) but the
  extra kills are not located in those output gates' cones.

## Where it fails / what is missing
Failing step: B2 (closure of the extreme output gates forces nothing beyond the outputs), in masked and in non-masked families. The mixed
statement "a fixing that kills the w extreme outputs plus >= (a-1)w more" needs a different source for the extra deaths than the output gates
(comparison/borrow wires of k vs each other key; PROOF.md item 3, still open). Not Lean-formalised.
