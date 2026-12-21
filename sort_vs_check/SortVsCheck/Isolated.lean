module

public import SortVsCheck.DeepInterior
public import SortVsCheck.DeepChain

/-!
# Isolated levels: the path lemma and a smaller atom

Tie at level `j` with value `0` on a family `T` (value `1` is value `0` on `S.image dual`). A gate
is **dead** if its restriction to the tie cube is constant.

PROVED:
* **P1** `outJ_dead`, `swap_dead`: both level-`j` outputs and every swap class
  (output ⊕ literal of level `j`) restrict to constants.
* **P3** (frontier form) `frontier_lost_untyped`: a gate that is not dead but has a dead *gate*
  input is lost and is not of S4 type.
* **P5** `iDeepC_of_noIsolated`, `deepSix_of_IA_noIsolated`: `IDeepA` plus a frontier gate at a common interior deep level in
  every derivation of `S` and of its dual gives `DeepSix`; three-key corollary with
  `PairFiveAt3`, `TwoKeyBase9` (`strictSeparation_three_of_isolated`).

OPEN: `NoIsolatedDeep`.

**Check of the P3 argument (as asked).**
* "A reader whose other input is a dead gate is itself dead": TRUE. Its literal input restricts to a
  constant, the dead gate to a constant, so the gate restricts to `op(const, const)`.
* "g_{k+1} is lost": TRUE, including when the class of its other input is itself lost. The
  restriction is `±` the restriction of the other input `v` (it is not constant). If `v` is an input
  literal or `v|` is trivial, `g_{k+1}|` is trivial; otherwise `v` is an earlier gate with
  nontrivial restriction and the same normal form, which is `lostGate`'s second clause. Whether `v`
  is lost elsewhere is irrelevant (`lost_of_degen`).
* "untyped": TRUE. Outputs and swaps are dead (P1), so a gate with their normal form would be dead.
  A reader clause would make the non-gate input a level-`j` literal, so the gate would be dead
  (first bullet). A gate input is never a literal (`Der.nt`).
* Tie value 1: handled by applying everything to the derivation of `S.image dual`, as in all files.
  P1 is used only at value 0 on that family.
* Wording change: `Isolated` is defined by the **frontier** ("no non-dead gate has a dead gate
  input") instead of "no dead gate has a path to an output of another level". The path version
  implies the frontier version as soon as outputs of other levels are not dead (P4), because the
  first non-dead gate on such a path is a frontier gate. So `NoIsolatedDeep` stated with the frontier
  is implied by the path version (weaker, hence easier), and the path argument and P4 are not needed
  in the assembly.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Dead gate under the tie at `j` (value `0`). -/
def DeadJ {w : ℕ} (j : Fin (w + 2)) (g : ℕ → BF (2 * (w + 2))) (i : ℕ) : Prop :=
  ∃ b, precomp (embAt w j) (g i) = fun _ => b

/-- **P1.** Level-`j` outputs restrict to the constant `0`. -/
theorem outJ_dead (w : ℕ) (r : Fin 2) (j : Fin (w + 2)) :
    precomp (embAt w j) (outJ w r j) = fun _ => false := by
  funext z
  simp only [precomp, outJ, embAt]
  rcases le_or_gt (val (key (embIns (w + 1) false j z) 0)) (val (key (embIns (w + 1) false j z) 1))
    with h | h
  · rw [sort2_of_le h, embIns_same]
  · rw [sort2_of_gt h, embIns_same]

/-- **P1.** Swap classes restrict to the constant `0`. -/
theorem swap_dead (w : ℕ) (r s : Fin 2) (j : Fin (w + 2)) :
    precomp (embAt w j) (fun z => xor (outJ w r j z) (litJ w s j z)) = fun _ => false := by
  funext z
  have h := congrFun (outJ_dead w r j) z
  simp only [precomp] at h ⊢
  rw [h]
  simp [litJ, embAt]

theorem dead_iff_norm {m n : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (f : BF m) :
    (∃ b, precomp e f = fun _ => b) ↔ ∃ b, precomp e (norm f) = fun _ => b := by
  rcases norm_cases f with h | h <;> rw [h]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨!b, by funext y; have := congrFun hb y; simp only [precomp] at this ⊢; rw [this]⟩
  · rintro ⟨b, hb⟩
    exact ⟨!b, by funext y; have := congrFun hb y; simp only [precomp] at this ⊢; rw [← this]; simp⟩

theorem norm_dead {m n : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {f h : BF m}
    (hn : norm f = norm h) (hc : ∃ b, precomp e h = fun _ => b) : ∃ b, precomp e f = fun _ => b := by
  rw [dead_iff_norm, hn]; exact (dead_iff_norm e h).mp hc

/-- Frontier gate: not dead, with a dead gate input. -/
def FrontierJ {w : ℕ} (j : Fin (w + 2)) (k : ℕ) (g U V : ℕ → BF (2 * (w + 2))) : Prop :=
  ∃ i < k, ¬ DeadJ j g i ∧ ∃ l < i, (U i = g l ∨ V i = g l) ∧ DeadJ j g l

/-- **P3 (frontier form).** A frontier gate is lost and is not of S4 type. -/
theorem frontier_lost_untyped {w k : ℕ} {T : Finset (BF (2 * (w + 2)))} {g U V : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} (D : Der T k g op U V) (j : Fin (w + 2)) {i l : ℕ} (hi : i < k)
    (hnd : ¬ DeadJ j g i) (hli : l < i) (hin : U i = g l ∨ V i = g l) (hl : DeadJ j g l) :
    lostGate (embAt w j) g i ∧ ¬ S4Type j g U V i := by
  have hdead : ∀ {X Y : BF (2 * (w + 2))}, (∃ b, precomp (embAt w j) X = fun _ => b) →
      (∃ b, precomp (embAt w j) Y = fun _ => b) → (U i = X ∧ V i = Y ∨ U i = Y ∧ V i = X) →
      DeadJ j g i := by
    rintro X Y ⟨a, ha⟩ ⟨b, hb⟩ h
    have hg := D.gate i hi
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨op i a b, by
        funext y; have e1 := congrFun ha y; have e2 := congrFun hb y
        simp only [precomp] at e1 e2 ⊢; rw [hg]; simp only; rw [h1, h2, e1, e2]⟩
    · exact ⟨op i b a, by
        funext y; have e1 := congrFun ha y; have e2 := congrFun hb y
        simp only [precomp] at e1 e2 ⊢; rw [hg]; simp only; rw [h1, h2, e1, e2]⟩
  refine ⟨lost_of_const_input _ (embAt_atom w j) D hi ?_, ?_⟩
  · rcases hin with h | h
    · exact Or.inl (by rw [h]; exact hl)
    · exact Or.inr (by rw [h]; exact hl)
  · rintro (⟨r, hr⟩ | ⟨r, b, hr⟩ | ⟨r, s, hr⟩)
    · exact hnd (norm_dead _ hr ⟨false, outJ_dead w r j⟩)
    · -- the literal input and the dead gate input are both constant
      have hlit : ∃ c, precomp (embAt w j) (fun z => xor b (litJ w r j z)) = fun _ => c :=
        ⟨xor b false, by funext y; simp [precomp, litJ, embAt]⟩
      have glnt : ¬ Triv (g l) := D.nt l (hli.trans hi)
      have litT : Triv (fun z : Fin (2 * (w + 2)) → Bool => xor b (litJ w r j z)) := by
        cases b
        · exact Or.inr ⟨pos r j, false, by funext z; simp [litJ]⟩
        · exact Or.inr ⟨pos r j, true, by funext z; simp [litJ]⟩
      rcases hr with h | h <;> rcases hin with h' | h'
      · exact absurd (h' ▸ h ▸ litT) glnt
      · exact hnd (hdead hlit hl (Or.inl ⟨h, h'⟩))
      · exact hnd (hdead hl hlit (Or.inl ⟨h', h⟩))
      · exact absurd (h' ▸ h ▸ litT) glnt
    · exact hnd (norm_dead _ hr ⟨false, swap_dead w r s j⟩)

/-- **OPEN (NoIsolatedDeep).** Some interior deep level has a frontier gate, in every derivation of
`S` and of its dual. -/
def NoIsolatedDeep : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∃ j : Fin (w + 2), IDeep j ∧
      ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 2))), Der T k g op U V → FrontierJ j k g U V

/-- **P5 assembly.** -/
theorem iDeepC_of_noIsolated (H : NoIsolatedDeep) : IDeepC := by
  intro w hw S hS
  obtain ⟨j, hj, hp⟩ := H w hw S hS
  refine ⟨j, hj, fun T hT k g op U V D _ => Or.inr ?_⟩
  obtain ⟨i, hi, hnd, l, hli, hin, hl⟩ := hp T hT k g op U V D
  exact ⟨i, hi, frontier_lost_untyped D j hi hnd hli hin hl⟩

theorem deepSix_of_IA_noIsolated (hA : IDeepA) (H : NoIsolatedDeep) : DeepSix :=
  deepSix_of_IA_IC hA (iDeepC_of_noIsolated H)

/-- Three keys at every width from `IDeepA`, `NoIsolatedDeep`, `PairFiveAt3`, `TwoKeyBase9`. -/
theorem strictSeparation_three_of_isolated (hA : IDeepA) (H : NoIsolatedDeep) (h5 : PairFiveAt3)
    (h9 : TwoKeyBase9) {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_deep_pair_base9
    (deepSixSmall_of_deepSix (deepSix_of_IA_noIsolated hA H)) h5 h9 hW

end SortVsCheck

#print axioms SortVsCheck.frontier_lost_untyped
#print axioms SortVsCheck.strictSeparation_three_of_isolated
