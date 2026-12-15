# Key-axis key step: strategy batch (2026-12-15)

Target: some extreme key fixing (key k := 0^w or 1^w, other keys free) kills ≥ a·w − K with a ≥ 4 (KeyStepLin, KeyStep.lean).
Proved: a = 2 (`sl_key_zero`). Each helper tried one strategy, data-checked every claim, stopped at the first failing step.

| strategy | file | result | failing step |
|---|---|---|---|
| (a) disjoint 0/1 death sets | CENSUS.md (pending) | — | — |
| (b) min/max output handles | strategy_b.md | only w per side | AND/OR outputs take their absorbing value; XOR outputs merge into fan-out-1 masks |
| (c) bit-by-bit peel | strategy_c.md | 2 per bit | needs a "masked wire collapses onto its mask when its true value is constant" collision lemma (Lemma Z undercounts gen_* families) |
| (d) averaging over fixings | strategy_d.md | a = 2 | reduces to an unproved exposure lemma (cheap key ⇒ other keys expensive) |
| (e) joint (n,w) induction | strategy_e.md | Φ = 2nw | key and layer kills are not additive (double-fixing synergy negative) |
| (f) GF(2)-span counting | strategy_f.md | a = 2 proved; rank-loss ≥ 4w wanted | outputs give only w of span; capped at 4w on networks for n = 3, 4 |
| (g) reduce to two keys | strategy_g.md | none | multi-key charges do not transfer to single-key fixings |

## Decisive adversary result (TWOSIDED.md, verified independently with verify_sl.py)
ONE designated key can be capped at exactly 2w under BOTH k := 0^w and k := 1^w: two_3_2_42 (4/4), two_3_3_1 (6/6),
two_4_2_0 (4/4); every other key in those families loses 230–520. So no lemma about a FIXED key (even with the 0/1 choice)
can exceed 2w: the key step must choose the KEY adaptively (exposure: a cheap key forces the other keys to be expensive).
