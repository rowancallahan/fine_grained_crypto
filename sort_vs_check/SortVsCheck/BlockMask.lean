module

public import SortVsCheck.TopBlock
public import SortVsCheck.DeepLeak

/-!
# Masks under the top block tie (mechanism statements)

**Status update.** Not refuted as stated, but no longer a route: in `blockTen4` and `hid5`
(main) the level-1 masks are bottom-level input LITERALS (`a3`, `b3`), which `MaskOf` (gate masks)
does not see, and level 1 loses 6, not 5, so the hypothesis never fires. The mechanism
"masks of level 1 come from level 0" is false at width `≥ 4`.

Width `w + 3`, derivation `D` of a sorter family. A *level-1 reader* is a gate `t` with one input
`± a_1` or `± b_1`; its *mask* is the other input `g l`. Level 1 is *hidden* at value `c` if the
single tie at level 1 loses exactly five classes.

* `HiddenTopMaskDep` (OPEN): if level 1 is hidden at `c`, every mask of a level-1 reader that is not
  lost under that single tie depends on level 0.
* `HiddenTopMaskColl` (OPEN): under the same hypothesis such a mask is lost under the block tie
  `blk w c0 c` for every `c0`.

These describe why masking cannot hide both top levels; no implication to `TopBlock2` is proved.
Data (`lake exe blockmask`, exact, 5436 circuits of widths 3–8): both hold on all 164 instances;
the corresponding statements for non-top blocks fail (58 masks of a hidden level `j+1` do not depend
on level `j`, 66 survive the block tie; `deepFive4`, block `(2,3)`, loses only 10).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- `f` depends on level `l` (flipping one bit of pair `l` changes it). -/
def DepLevel {m : ℕ} (f : BF (2 * m)) (l : Fin m) : Prop :=
  ∃ (z : Fin (2 * m) → Bool) (q : Fin 2), f z ≠ f (Function.update z (pos q l) (!z (pos q l)))

/-- `t` reads `± a_1` or `± b_1` and `g l` is its other input. -/
def MaskOf {w : ℕ} (g U V : ℕ → BF (2 * (w + 3))) (t l : ℕ) : Prop :=
  ∃ (q : Fin 2) (b : Bool),
    (U t = (fun z => xor b (z (pos q 1))) ∧ V t = g l) ∨
    (V t = (fun z => xor b (z (pos q 1))) ∧ U t = g l)

/-- **OPEN.** Masks of a hidden level 1 depend on level 0. -/
def HiddenTopMaskDep : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SortFam (w + 1) S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 3))),
      Der S k g op U V → ∀ c : Bool,
        N (S.image (precomp (embIns (w + 2) c 1))) + 5 = N S →
        ∀ t l, t < k → l < k → MaskOf g U V t l → l ∉ Lost (w := w + 1) (k := k) g 1 c →
          DepLevel (g l) 0

/-- **OPEN.** Masks of a hidden level 1 are lost under the top block tie. -/
def HiddenTopMaskColl : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SortFam (w + 1) S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 3))),
      Der S k g op U V → ∀ c : Bool,
        N (S.image (precomp (embIns (w + 2) c 1))) + 5 = N S →
        ∀ t l, t < k → l < k → MaskOf g U V t l → l ∉ Lost (w := w + 1) (k := k) g 1 c →
          ∀ c0 : Bool, lostGate (blk w c0 c) g l

end SortVsCheck
