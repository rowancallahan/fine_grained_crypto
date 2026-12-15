# NAND ladder (SIDE STATEMENT → now primary goal: full separation in the NAND-only basis)

Model: every gate is a 2-input NAND, all gates count. `StrictSeparationNand n w` — SortVsCheck/Nand/Basis.lean:27.
Order of goals: (1) full separation (all n ≥ n0, w ≥ w0, explicit); (2) constant ratio; (3) ratio growing with n.

## Proved (kernel; axioms propext, Classical.choice, Quot.sound)
| result | statement | file:line |
|---|---|---|
| B2 ≤ NAND | NAND circuit ⇒ B2 circuit, same eval, size ≤ | Nand/Transfer.lean:23 |
| NAND ≤ 5·B2 | B2 circuit (N ≥ 1 inputs) ⇒ NAND circuit, size ≤ 5·size | Nand/Transfer.lean:213 |
| B2 sorter bounds transfer | B2 sorter lower bound L ⇒ NAND sorter ≥ L | Nand/Transfer.lean:245 |
| NAND checker | ≤ (n−1)(5w−3) + 2(n−2), n ≥ 2, w ≥ 1 | Nand/Checker.lean:133 |
| NAND sorter, n ≥ 3 | ≥ 2nw + n − 3 | Nand/Lower.lean:23 |
| NAND sorter, n = 2, w ≥ 2 | ≥ 4w − 1 | Nand/Lower.lean:28 |
| NAND sorter, n = 3, w ≥ 3 | ≥ 7w − 1 | Nand/Lower.lean:40 |

## Margin matrix (proved sorter lower − proved checker upper; > 0 means separated)
| n \ w | 2 | 3 | 4 | general |
|---|---|---|---|---|
| 2 | 7 − 7 = 0 | 11 − 12 = −1 | 15 − 17 = −2 | (4w−1) − (5w−3) = 2 − w |
| 3 | 13 − 16 = −3 | 20 − 26 = −6 | 27 − 36 = −9 | (7w−1) − (10w−4) = 3 − 3w |
| n ≥ 3 | | | | (2nw+n−3) − ((n−1)(5w−3)+2(n−2)) < 0 |

No NAND separation is proved at any cell with w ≥ 2. Needed: NAND-specific per-key gain > 5w − 1 (checker per key)
or per-bit gain > 5(n−1) (checker per bit).

## NAND function-count framework (Nand/Fam.lean)
| result | statement | file:line |
|---|---|---|
| `N_add_negLit_le_M` | classes + negated literals ≤ function count M | Nand/Fam.lean:68 |
| `size_of_nandFamBound` | NandFamBound ⇒ NAND sorter size bound | Nand/Fam.lean:115 |
| `nandFamBound_of_sortFamBound` | every B2 SortFamBound is a NandFamBound | Nand/Fam.lean:127 |
| `NandKeyStep6` | OPEN: NandFamBound n w B → NandFamBound (n+1) w (B+6w), n ≥ 3, w ≥ 3 | Nand/Fam.lean:144 |
| `strictSeparationNand_of_keyStep6` | CONDITIONAL on NandKeyStep6: StrictSeparationNand n w, n ≥ 6, w ≥ 3 | Nand/Fam.lean:163 |
Blocker: a class killed by a key restriction can collapse to a NEW negated literal ¬x_i, which still costs a NAND gate,
so B2 class kills don't transfer to function kills. Data (KEYDATA.md, non-optimal circuits only): key kills 22–105 functions ≫ 5w−1.

## NAND width step (Nand/Width.lean)
| result | statement | file |
|---|---|---|
| `nandWidthStep_succ` | PROVED: `NandWidthStep n (n+1)`, n ≥ 2 (n top outputs + one input of lowest output gate die under top-column := 0) | Nand/Width.lean |
| `strictSeparationNand_of_widthStep` | CONDITIONAL on open `NandWidthStep n c`, `5(n-1) < c`: StrictSeparationNand n w, n ≥ 3, w ≥ 4n-5 | Nand/Width.lean |
B2 `widthStep_layer` (2n classes) does not lift to functions: class merges into a complement and collapse to ¬x_i lose a class but no function. Data: data/nand/width/measure_out.txt (column kills 21-68 functions on annealed circuits vs 5(n-1)+1).

## Reduction to one open Prop (Nand/KeyKill.lean)
| result | statement | file:line |
|---|---|---|
| `nandFamBound_two` | PROVED: NandFamBound 2 w (5w−1), w ≥ 1 (from TwoKey.twoKeyNF_all) | Nand/KeyKill.lean:27 |
| `NandKeyKill K w0` | OPEN: n ≥ 2, w ≥ w0: NandFamBound n w B → NandFamBound (n+1) w (B + 5w − K) | Nand/KeyKill.lean:38 |
| `nand_sorter_of_keyKill` | CONDITIONAL (NandKeyKill 1 w0): NAND sorter ≥ 5nw − n − 5w + 1, n ≥ 2, w ≥ max 1 w0 | Nand/KeyKill.lean:54 |
| `strictSeparationNand_of_keyKill` | CONDITIONAL (NandKeyKill 1 w0): StrictSeparationNand n w, n ≥ 2, w ≥ max 1 w0 | Nand/KeyKill.lean:65 |

## Unconditional per-bit key step (Nand/PerBitM.lean) — n·w coefficient 3
| result | statement | file:line |
|---|---|---|
| `M_kill_three` | fixing t := 0 kills ≥ 3 non-atom members (f0 → 0, plus two distinct members → 1, via `conduit`) | Nand/PerBitM.lean:86 |
| `nandFamBound_succ_of_bitKill` | general telescoping: NandFamBound n w B → NandFamBound (n+1) w (B + Σ_j c w j) | Nand/PerBitM.lean:309 |
Margin vs checker (5nw − n − 5w − 1): (3nw − w − 1) − checker = −2nw + n + 4w — still negative for n ≥ 3; need +2w per key (5w − 1 total).
| `nand_sorter_four_eight_perbit` | PROVED: NAND sorter (4,8) ≥ 87 via PerBitKill.nand_sorter_perbit | Nand/Cell48.lean |

PerBitM.lean reduced to new content (ns SortVsCheck.Nand.PerBitM): M_kill_three, nand_step_kill, nandFamBound_succ_of_bitKill. Key step 3w and 3nw bound: main's Nand/PerBitKill.lean (nandBitKill_three l.29, nand_sorter_perbit l.149).

## Adaptive key choice (Nand/AdaptKey.lean)
| result | statement | file:line |
|---|---|---|
| `rl`, `nsl_rl`, `M_rl`, `isSort_rl` | key relabelling preserves NSL, M, sorter | AdaptKey.lean:32/67/82/60 |
| `NandKeyKillAdapt g w0` | per family ∃ σ: zeroing key via rl σ ∘ embK kills ≥ g w | AdaptKey.lean:108 |
| `nandFamBound_succ_of_adapt` | NandKeyKillAdapt ⇒ NandFamBound n w B → NandFamBound (n+1) w (B + g w) | AdaptKey.lean:115 |
| `NandBitKillAdapt c w0` | OPEN: per family ∃ σ, ∀ j < w, per-bit drop along that key ≥ c w j | AdaptKey.lean:138 |
| `nandKeyKillAdapt_of_bitKillAdapt` | per-family telescoping | AdaptKey.lean:146 |
| `strictSeparationNand_of_bitKillAdapt` | CONDITIONAL (NandBitKillAdapt c5 w0): StrictSeparationNand n w, n ≥ 2, w ≥ max 1 w0 | AdaptKey.lean:218 |
| `exists_good_key` | generic pigeonhole (≤ 2 bad keys/bit, 2w < n+1 ⇒ key good at all bits); unused | AdaptKey.lean:226 |
Data (k2 lead, 3-key pool): best key per circuit ⇒ ≥ 5 atom deaths at every bit (fixed key: 3). No structural criterion yet.
