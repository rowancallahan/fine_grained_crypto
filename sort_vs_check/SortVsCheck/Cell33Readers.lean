module

public import SortVsCheck.Cell33Exact
public import SortVsCheck.TwoKeyCore

@[expose] public section

namespace SortVsCheck
open scoped Classical
open Theta

/-- Three direct reader classes force both extreme output classes to be
readers. A constant extreme output counts as a fourth loss only when it
is outside the reader set. -/
theorem NoKill4.three_readers {w : ℕ} {L : List (BF (3 * (w + 2)))}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hn : NoKill4 L.toFinset) (hF : IsSort F)
    (hW : ∀ p, IsWire L.toFinset (fun z => F z p)) (i : Fin 3)
    (hr : 3 ≤ (RK (fun t => t = pos i 0) L).card) :
    norm (fun z => F z (pos 0 0)) ∈ RK (fun t => t = pos i 0) L ∧
    norm (fun z => F z (pos 2 0)) ∈ RK (fun t => t = pos i 0) L := by
  have aux (j : Fin 3) (c : Bool) (hx : IsXf (TtS w) (fun z => F z (pos j 0)))
      (hc : ∀ z, F (upd (pos i 0) c z) (pos j 0) = c) :
      norm (fun z => F z (pos j 0)) ∈ RK (fun t => t = pos i 0) L := by
    let f := fun z => F z (pos j 0)
    have ht : ¬Triv f := thr_not_triv TtS_card hx
    have hf : f ∈ L.toFinset := (hW _).resolve_left (fun h => ht (atom_triv h))
    have h := readers_drop (upd (pos i 0) c) (upd_atom _ _) (fun t => t = pos i 0)
      (by rintro t rfl; exact ⟨c, by simp⟩) L {norm f}
      (by intro k hk; exact ⟨f, hf, ht, (Finset.mem_singleton.mp hk).symm⟩)
      (by
        intro g _ hg
        exact (triv_congr (cmp_congr _ (Finset.mem_singleton.mp hg))).2 (.inl ⟨c, funext hc⟩))
    by_contra hmiss
    have he : (RK (fun t => t = pos i 0) L ∪ {norm f}).card =
        (RK (fun t => t = pos i 0) L).card + 1 := by
      rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hmiss]
    rw [he] at h
    exact hn i c (by omega)
  constructor
  · apply aux 0 false (.inl (funext (topA hF)))
    intro z
    have h := hF.top_and Finset.univ 0 (by simp) (upd (pos i 0) false z)
    rw [zero_univ] at h
    rw [h, decide_eq_false_iff_not]
    intro hall
    simpa using hall i (Finset.mem_univ _)
  · apply aux 2 true (.inr (.inr (funext (topO hF))))
    intro z
    have h := hF.top_or Finset.univ 2 (by decide) (upd (pos i 0) true z)
    rw [zero_univ] at h
    rw [h, decide_eq_true_iff]
    exact ⟨i, Finset.mem_univ _, by simp⟩

/-- At width three, a 20-class family has maximum single-top loss exactly
three. Every seven-class peel leaves a 13-class two-bit family. -/
theorem extremal_three_three {S : Finset (BF (3 * (1 + 2)))}
    {F : (Fin (3 * (1 + 2)) → Bool) → Fin (3 * (1 + 2)) → Bool}
    (hF : IsSort F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) (hs : N S = 20) :
    NoKill4 (w := 1) S ∧
    (∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) = 17) ∧
    ∀ (T : Finset (BF (3 * 2))) (G : (Fin (3 * 2) → Bool) → Fin (3 * 2) → Bool),
      IsSort G → SL T → (∀ p, IsWire T (fun z => G z p)) → N T + 7 ≤ N S → N T = 13 := by
  have hB : SortFamBound 3 2 13 :=
    widthStep_three_seven 1 6 (by decide) (sortFamBound_general (by decide) 1 (by decide))
  have hno : ¬Peel 3 1 8 S := by
    rintro ⟨T, G, hG, hT, hV, hN⟩
    have := hB T G hG hT hV
    omega
  have hn : NoKill4 (w := 1) S :=
    fun i c hk => hno (claimB8_kill (w := 1) hF hS hW i c hk)
  refine ⟨hn, ?_, ?_⟩
  · by_contra h
    apply hno
    apply peel_eight_of_L8 l8Theta hF hS hW
    intro i c hk
    have := hn i c
    exact h ⟨i, c, by omega⟩
  · intro T G hG hT hV hN
    have := hB T G hG hT hV
    omega

end SortVsCheck
