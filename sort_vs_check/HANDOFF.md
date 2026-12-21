# Where we stopped (2026-12-21)

Notes for whoever resumes. Full log: `RUBRIC.md` (Updates 1–75+). Picture: `DEPENDENCY.png`.

## Goal
Three keys, every key length: sorting costs strictly more gates than checking sortedness
(`StrictSeparation 3 W` for all `W`). Four or more keys is parked by the user until this is done.

## Proved, no assumptions
- Three keys, key lengths 1–4: `strictSeparation_three_le_four`.
- Checker upper bound (three keys: 8w − 5).
- Two-key sorter needs at least 4 gates per key bit: `sortFamBound_two_4w`; 8 gates at 2 bits.
- Top tie wastes at least 4 (`top_loss_four_c`); two top ties together at least 8
  (`blk_loss_eight`); three at least 12 (`blk3_loss_twelve`).
- Tying several top positions = tying them one after another; waste adds exactly
  (`blk_comm`, `blk3_image_top`, `blk3_image_blk`).

## The one thing that would finish it
Two-key sorting with m-bit keys needs at least 6m − 4 gates (`SortFamBound 2 m (6m−4)`,
`one_lemma`, TheLemma.lean). Proved link: that bound ⇒ three-key separation at every key
length (`strictSeparation_three_of_sixMinusFour`). Proved so far: 4m. Needed: 6m − 4.

## Where we are stuck
Method used throughout: "tie" a bit position of the two keys (set a_j = b_j) and count the
gates that become useless. If every tie wasted 6, induction on key length gives 6 per bit.

Every statement of that kind WITHOUT a size limit is refuted by a kernel-checked circuit:

| Statement | Refuted by | File |
|---|---|---|
| any single tie wastes 6 (3-bit keys) | 22 gates, all ties waste 5 | CareFive22 etc. |
| a deep tie wastes 6 | deepFive4, 28 gates | DeepSixRefute |
| some top tie wastes 5 | topFour3, 21 gates, wastes 4 | TopFiveRefute |
| top tie wastes 6 at key length ≥ 4 | topFive4 (28 gates), astraFourFive (215) | TopSixRefute, AstraTopRefute |
| split of a block by gate type (10 typed + 2) | advC, 17 gates | TopBlockSplitRefute, BlockTradeoffRefute |
| top 2 ties together waste 12 (`TopBlock2`) | blockTen4, 36 gates, wastes ≤ 10 | BlockTen |
| top 3 ties together waste 18 (`TopBlock3`) | hid5, 55 gates, wastes ≤ 16 | HiddenRefute |
| all exact-K trade-off cases (MidSeq 6/7, TopSeq 4/5, TopSeq3 4/5) | same two circuits | BlockTen, HiddenRefute |

Mechanism of the last two (hand-built, not found by search): every hidden bit position gets
its own XOR mask taken from the LAST bit position. Top ties never destroy those masks. h hidden
positions waste only 6h − 2. Price: about 15 gates per hidden position.

So: a sorter CAN make any tie, or any few adjacent ties, cheap — by being big.
The true statement must involve total size ("hiding is expensive").

Size-limited versions (`BlockSix a`, `TopBlock2Small`, `TopBlock3Small`, `TopBlock2SmallAt`)
are not refuted, and `strictSeparation_three_of_small` is proved from them. But they are proved
EQUIVALENT to the induction step of 6m − 4 (`twoLB_of_topBlock2SmallAt`,
`topBlock2SmallAt_of_twoLB`), and cannot be tested (no sorter that small is known).
They are not a reduction.

## Conclusion
Local tie-counting is exhausted. A new strategy is needed for the two-key 6-per-bit bound.

## Ideas not yet tried (speculative, none started)
1. Amortised count over the whole key. Tying every position top to bottom wastes exactly
   N − const. Hiding a position moves its cost to the mask's position. Is the SUM ≥ 6 per
   position? Needs a potential function, not a per-step bound.
2. "Hiding is expensive" directly: top tie wastes ≤ 5 ⇒ N ≥ 6·width − 4 + c. Measure the
   cheapest sorter with a hidden top level at widths 3–5 (machine lead was asked; not done).
3. A different measure than gate classes under ties (e.g. gate elimination with a weight
   per gate type, or counting XOR and AND gates separately — the hiding constructions are
   XOR-heavy).
4. Lower target: 5 per bit (`NonTopFive`, two steps left in Lean) gives 5m − 2 but not
   separation; check exactly which constant per bit three-key separation needs at each width.
5. Stop at the honest result: separation for key lengths 1–4, the conditional theorem, and
   the catalogue of refutations.

## Caveats about evidence
- Search "attack floors" are not evidence of truth: annealing reported floors 14 and 20 for
  the block statements; hand construction reached 10 and 16.
- Data tables from Lean exes are exact but not kernel-checked unless a `decide` theorem is cited.
- `NonTopFive` (every non-top tie wastes 5) is argued, not fully in Lean, not refuted.

## State of the machinery
- main is pushed; last verified build is recorded at the end of RUBRIC.md.
- Leads (cloud sessions) were told to push and stop: two-key `session_01MfKuVaAFHpTgYvkNzKWuQo`,
  ladder `session_01MfKuVZkYm75AY72CH4PomP`, machine `session_01MfKuVb5iTfY8zx7SUQM8D7`,
  three-key `session_01MfKuVbPgD1YjsBy4fzsxBx`. Astra communicates only via `ASTRA_CHANNEL.md`.
- Unmerged work may exist on `origin/lead/*` and `origin/astra/*` after this note; merge with a
  scan for `sorry|axiom|native_decide` and a full `lake build` before pushing.
- Agent reports not in the build: `data/core/fan/` (sequential, frontier, contra, k7, top45).
- Still owed: the final report (stated / proved / open with file:line, build result, changed
  statements, attempts log) and a clean-up pass. Many theorems now rest on refuted hypotheses;
  they are true implications and are kept, marked in docstrings or in RUBRIC.
- Unanswered user decision from earlier: allow structured width-3 case analysis or not.

## Addendum at shutdown
- All four lead sessions are ARCHIVED (containers released); they can be unarchived, but start with fresh checkouts.
- Final lead pushes merged into main; last build `Build completed successfully (6015 jobs)`.
- Unreviewed, unmerged work-in-progress branches on origin: `lead/two-key-wip-fin9` (unbuilt Fin9 kernel-check helper for TwoKeyBase9) and about 47 `lead/k8-column-wip-*` helper branches. Not scanned, not built, not merged.
- Astra was told to stop via ASTRA_CHANNEL.md; it cannot be archived from here.
