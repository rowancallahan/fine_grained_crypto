module

public import SortVsCheck.Cell33ThetaA

/-! Exact class loss under atom substitutions, including non-local merges. -/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

variable {n m k : ℕ} {S : Finset (BF m)} {g U V : ℕ → BF m} {op : ℕ → Bool → Bool → Bool}

/-- A gate disappears if it becomes trivial or repeats an earlier surviving class. -/
def lostGate (e : (Fin n → Bool) → (Fin m → Bool)) (g : ℕ → BF m) (i : ℕ) : Prop :=
  Triv (precomp e (g i)) ∨
    ∃ l < i, ¬Triv (precomp e (g l)) ∧ norm (precomp e (g l)) = norm (precomp e (g i))

theorem der_exact_loss (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (D : Der S k g op U V) :
    N (S.image (precomp e)) + ((Finset.range k).filter (lostGate e g)).card = N S := by
  have size : k = N S := by
    have eq : (S.image norm).filter (fun f => ¬Triv f) = (Finset.range k).image g := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx,nt⟩ := Finset.mem_filter.mp hx
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i,hi,h⟩ := D.cover f hf (fun t => nt (triv_norm.mpr t))
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,h.symm⟩
      intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have lt := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr (D.mem i lt),D.nt i lt⟩
    unfold N
    rw [eq,Finset.card_image_of_injOn (fun i hi j hj h =>
      D.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h),Finset.card_range]
  let R := (Finset.range k).filter fun i => ¬lostGate e g i
  suffices count : R.card = N (S.image (precomp e)) by
    rw [← count,← size,Nat.add_comm,Finset.card_filter_add_card_filter_not,Finset.card_range]
  let F := fun i => norm (precomp e (g i))
  have first {i j} (hi : i ∈ R) (eq : F j = F i) : i ≤ j := by
    by_contra! lt
    have h := (Finset.mem_filter.mp hi).2
    exact h (.inr ⟨j,lt,fun t => h (.inl ((triv_congr eq).mp t)),eq⟩)
  unfold N
  apply Finset.card_bij (fun i _ => F i)
  · intro i hi
    obtain ⟨lt,ok⟩ := Finset.mem_filter.mp hi
    obtain ⟨f,hf,eq⟩ := D.mem i (Finset.mem_range.mp lt)
    have a : norm (precomp e f) = F i :=
      cmp_congr e (eq.trans (norm_eq_self (D.z0 i (Finset.mem_range.mp lt))).symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hf,a⟩,
      fun t => ok (.inl (triv_norm.mp t))⟩
  · intro i hi j hj eq
    exact le_antisymm (first hi eq.symm) (first hj eq)
  · intro y hy
    obtain ⟨mem,nt⟩ := Finset.mem_filter.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,hi,eq⟩ := D.cover f hf (fun t => nt (triv_norm.mpr (triv_cmp e he t)))
    have ex : ∃ j, j < k ∧ F j = norm (precomp e f) :=
      ⟨i,hi,cmp_congr e ((norm_eq_self (D.z0 i hi)).trans eq.symm)⟩
    obtain ⟨lt,a⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,?_⟩,a⟩
    rintro (t | ⟨j,hj,_,b⟩)
    · exact nt (a ▸ (show Triv (F (Nat.find ex)) from triv_norm.mpr t))
    exact Nat.find_min ex hj ⟨hj.trans lt,b.trans a⟩

end SortVsCheck
