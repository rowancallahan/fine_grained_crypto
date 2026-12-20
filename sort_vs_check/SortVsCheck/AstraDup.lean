module

public import SortVsCheck.Cell33Exact

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Duplicate the leading bit of each shorter key. -/
def dupLead (n w : ℕ) (z : Fin (n * (w + 1)) → Bool) : Fin (n * (w + 2)) → Bool :=
  ofKeys fun i => Fin.cons (α := fun _ => Bool) (key z i 0) (key z i)

variable {n w : ℕ}

@[simp] theorem dupLead_zero (z : Fin (n * (w + 1)) → Bool) (i : Fin n) :
    dupLead n w z (pos i 0) = z (pos i 0) := by simp [dupLead,key]

@[simp] theorem dupLead_succ (z : Fin (n * (w + 1)) → Bool) (i : Fin n) (j : Fin (w+1)) :
    dupLead n w z (pos i j.succ) = z (pos i j) := by simp [dupLead,key]

theorem dupLead_atom (n w : ℕ) (p : Fin (n * (w + 2))) :
    Atom (fun z => dupLead n w z p) := by
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero => exact Or.inr ⟨pos i 0,by funext z; simp⟩
  | succ j => exact Or.inr ⟨pos i j,by funext z; simp⟩

theorem dupLead_reflects (z : Fin (n * (w + 1)) → Bool) (i j : Fin n)
    (h : val (key (dupLead n w z) i) ≤ val (key (dupLead n w z) j)) :
    val (key z i) ≤ val (key z j) := by
  have eq (a : Fin n) : val (key (dupLead n w z) a) =
      (key z a 0).toNat * 2 ^ (w+1) + val (key z a) := by
    rw [val_cons]; simp [key]; rfl
  rw [eq,eq] at h
  have hi := val_lt_top (key z i)
  have hj := val_lt_top (key z j)
  cases ei : key z i 0 <;> cases ej : key z j 0 <;>
    simp [ei,ej] at h hi hj <;> omega

variable {F : (Fin (n * (w+2)) → Bool) → Fin (n * (w+2)) → Bool}

def dupSort (F : (Fin (n * (w+2)) → Bool) → Fin (n * (w+2)) → Bool)
    (z : Fin (n * (w+1)) → Bool) : Fin (n * (w+1)) → Bool :=
  ofKeys fun i j => F (dupLead n w z) (pos i j.succ)

theorem IsSort.dupSort (hF : IsSort F) : IsSort (SortVsCheck.dupSort F) := by
  intro z
  obtain ⟨π,hπ⟩ := (hF (dupLead n w z)).1
  have hk (i) : key (SortVsCheck.dupSort F z) i = key z (π i) := by
    funext j
    have h := congrFun (hπ i) j.succ
    simpa [SortVsCheck.dupSort,key] using h
  refine ⟨⟨π,hk⟩,fun i j hij => ?_⟩
  have h := (hF (dupLead n w z)).2 i j hij
  rw [hπ,hπ] at h
  rw [hk,hk]
  exact dupLead_reflects z _ _ h

theorem peel_of_dupLead {k : ℕ} (hF : IsSort F)
    {S : Finset (BF (n * (w+2)))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (h : N (S.image (precomp (dupLead n w))) + k ≤ N S) : Peel n w k S := by
  refine ⟨_,dupSort F,hF.dupSort,sl_cmp _ (dupLead_atom n w) hS,?_,h⟩
  intro p
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  simp only [dupSort, ofKeys_pos]
  exact isWire_cmp _ (dupLead_atom n w) (hW (pos i j.succ))

theorem ExactMaskP.dupLead_loss {S : Finset (BF (3 * (w+2)))} (h : ExactMaskP w S)
    {G : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hG : IsSort G) (hS : SL S) (hW : ∀ p, IsWire S (fun z => G z p)) :
    N S ≤ N (S.image (precomp (dupLead 3 w))) + 7 := by
  by_contra hn
  exact h.noPeel (peel_of_dupLead hG hS hW (by omega))

theorem IsSort.dupLead_rank (hF : IsSort F) (i : Fin n) :
    precomp (dupLead n w) (fun z => F z (pos i 0)) =
    precomp (dupLead n w) (fun z => F z (pos i (0 : Fin (w+1)).succ)) := by
  funext z
  obtain ⟨π,hπ⟩ := (hF (dupLead n w z)).1
  have h₀ := congrFun (hπ i) 0
  have h₁ := congrFun (hπ i) (0 : Fin (w+1)).succ
  simp only [key,dupLead_zero,dupLead_succ] at h₀ h₁
  exact h₀.trans h₁.symm

end SortVsCheck
