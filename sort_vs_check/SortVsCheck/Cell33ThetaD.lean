module

public import SortVsCheck.Cell33ThetaC
public import SortVsCheck.Cell33ThetaOps

/-!
# Cell `(3,3)` THETA, part D: the structure of the readers of the tops (S1 - S4)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

theorem Tc.iA_ne_iM : T.iA ≠ T.iM := fun h => thr_ne32 T.hT (by rw [← T.hiA.2, ← T.hiM.2, h])
theorem Tc.iA_ne_iO : T.iA ≠ T.iO := fun h => thr_ne31 T.hT (by rw [← T.hiA.2, ← T.hiO.2, h])
theorem Tc.iM_ne_iO : T.iM ≠ T.iO := fun h => thr_ne21 T.hT (by rw [← T.hiM.2, ← T.hiO.2, h])

/-- The hypothesis of `Cell33Theta`, at index level: no single top fixed to a constant makes
three indices non-new. -/
def HSmall : Prop := ∀ s ∈ T.Tt, ∀ c : Bool, ∀ I : Finset ℕ,
  (∀ i ∈ I, i < T.n ∧ NonNew T.g (upd s c) i) → I.card ≤ 2

theorem dep_of_flip {f : BF m} {s : Fin m} (h : ∃ z, f (upd s false z) ≠ f (upd s true z)) :
    ¬IndepOf s f := by
  intro hi
  obtain ⟨z, hz⟩ := h
  apply hz
  rw [hi z false, hi z true]

theorem Tc.firstDep_exists {s : Fin m} (hs : s ∈ T.Tt) : ∃ f, FirstDep T.toCx s f := by
  have hP : ∃ i, i < T.n ∧ ¬IndepOf s (T.g i) := by
    refine ⟨T.iA, T.hiA.1, dep_of_flip ?_⟩
    exact flipX T.hT hs (f := T.g T.iA) (Or.inl T.hiA.2)
  refine ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2, fun j hj => ?_⟩
  by_contra hd
  exact Nat.find_min hP hj ⟨lt_trans hj (Nat.find_spec hP).1, hd⟩

theorem rd_of_firstDep (C : Cx m) {s : Fin m} {f : ℕ} (hf : FirstDep C s f) : Rd C s f := by
  obtain ⟨b, h | h⟩ := first_form C hf
  · exact ⟨hf.1, b, Or.inl h.1⟩
  · exact ⟨hf.1, b, Or.inr h.1⟩

theorem s1 (hH : HSmall T) {s : Fin m} (hs : s ∈ T.Tt) {f : ℕ} (hf : FirstDep T.toCx s f) :
    (∀ i, Rd T.toCx s i → i = f) ∨ (∀ i, Rd T.toCx s i ↔ (i = T.iA ∨ i = T.iO)) := by
  by_cases h : ∀ i, Rd T.toCx s i → i = f
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨e, he, hef⟩ := h
  have hfR : Rd T.toCx s f := rd_of_firstDep T.toCx hf
  set R : Finset ℕ := (Finset.range T.n).filter (fun i => Rd T.toCx s i) with hR
  have mem_R : ∀ i, i ∈ R ↔ Rd T.toCx s i := by
    intro i
    rw [hR, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hA : (insert T.iA R).card ≤ 2 := by
    refine hH s hs false _ ?_
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine ⟨T.hiA.1, Or.inl (Or.inl ⟨false, ?_⟩)⟩
      funext z
      simp [precomp, T.hiA.2, A_upd T.hT hs]
    · have := (mem_R i).1 hi
      exact ⟨this.1, nn_of_rd T.toCx (upd_atom s false) (fun z => upd_same s false z) this⟩
  have hO : (insert T.iO R).card ≤ 2 := by
    refine hH s hs true _ ?_
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine ⟨T.hiO.1, Or.inl (Or.inl ⟨true, ?_⟩)⟩
      funext z
      simp [precomp, T.hiO.2, O_upd T.hT hs]
    · have := (mem_R i).1 hi
      exact ⟨this.1, nn_of_rd T.toCx (upd_atom s true) (fun z => upd_same s true z) this⟩
  have hfe : ({f, e} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hef)
  have hsubA : ({f, e} : Finset ℕ) ⊆ insert T.iA R := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_insert_of_mem ((mem_R _).2 hfR)
    · exact Finset.mem_insert_of_mem ((mem_R _).2 he)
  have hsubO : ({f, e} : Finset ℕ) ⊆ insert T.iO R := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_insert_of_mem ((mem_R _).2 hfR)
    · exact Finset.mem_insert_of_mem ((mem_R _).2 he)
  have e1 : {f, e} = insert T.iA R := Finset.eq_of_subset_of_card_le hsubA (by omega)
  have e2 : {f, e} = insert T.iO R := Finset.eq_of_subset_of_card_le hsubO (by omega)
  have iAm : T.iA ∈ ({f, e} : Finset ℕ) := by rw [e1]; exact Finset.mem_insert_self _ _
  have iOm : T.iO ∈ ({f, e} : Finset ℕ) := by rw [e2]; exact Finset.mem_insert_self _ _
  have hAO := T.iA_ne_iO
  simp only [Finset.mem_insert, Finset.mem_singleton] at iAm iOm
  intro i
  constructor
  · intro hi
    have : i ∈ ({f, e} : Finset ℕ) := by
      rw [e1]; exact Finset.mem_insert_of_mem ((mem_R i).2 hi)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · intro hi
    have hi' : i = f ∨ i = e := by omega
    rcases hi' with rfl | rfl
    · exact hfR
    · exact he

/-- The first non-`Fc` function is a gate with a trivial non-`Fc` input. -/
theorem first_nonfac (C : Cx m) (Fc : BF m → Prop)
    (hop : ∀ (op : Bool → Bool → Bool) (u v : BF m), Fc u → Fc v →
      Fc (fun z => op (u z) (v z)))
    (hex : ∃ k, k < C.n ∧ ¬Fc (C.g k)) :
    ∃ k, k < C.n ∧ ¬Fc (C.g k) ∧ ∃ W, (W = C.U k ∨ W = C.V k) ∧ Triv W ∧ ¬Fc W := by
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, Fc (C.g j) := by
    intro j hj
    by_contra h
    exact Nat.find_min hex hj ⟨lt_trans hj hk1, h⟩
  generalize Nat.find hex = k at hk1 hk2 hmin
  have wire : ∀ W, (Triv W ∨ ∃ j < k, W = C.g j) → ¬Fc W → Triv W := by
    intro W hW hnW
    rcases hW with h | ⟨j, hj, rfl⟩
    · exact h
    · exact absurd (hmin j hj) hnW
  have : ¬Fc (C.U k) ∨ ¬Fc (C.V k) := by
    by_contra h
    push Not at h
    apply hk2
    rw [C.gate k hk1]
    exact hop _ _ _ h.1 h.2
  rcases this with h | h
  · exact ⟨k, hk1, hk2, C.U k, Or.inl rfl, wire _ (C.wU k hk1) h, h⟩
  · exact ⟨k, hk1, hk2, C.V k, Or.inr rfl, wire _ (C.wV k hk1) h, h⟩

theorem lit_ne {s s' : Fin m} (h : s ≠ s') (b b' : Bool) : lit s b ≠ lit s' b' := by
  intro e
  have h1 := congrFun e (fun _ => false)
  have h2 := congrFun e (fun p => decide (p = s))
  cases b <;> cases b' <;> simp [lit, h, h.symm] at h1 h2

theorem two_reader_form {s s' : Fin m} (hne : s ≠ s') {i : ℕ} (h1 : Rd T.toCx s i)
    (h2 : Rd T.toCx s' i) : ∃ G : Bool → Bool → Bool, T.g i = fun z => G (z s) (z s') := by
  obtain ⟨hi, b, hb⟩ := h1
  obtain ⟨-, b', hb'⟩ := h2
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  · exact absurd (hb.symm.trans hb') (lit_ne hne _ _)
  · refine ⟨fun x y => T.op i (xor b x) (xor b' y), ?_⟩
    rw [T.gate i hi, hb, hb']; rfl
  · refine ⟨fun x y => T.op i (xor b' y) (xor b x), ?_⟩
    rw [T.gate i hi, hb, hb']; rfl
  · exact absurd (hb.symm.trans hb') (lit_ne hne _ _)

theorem third_top {s s' : Fin m} (hs : s ∈ T.Tt) (hs' : s' ∈ T.Tt) :
    ∃ w ∈ T.Tt, w ≠ s ∧ w ≠ s' := by
  by_contra h
  push Not at h
  have hsub : T.Tt ⊆ {s, s'} := by
    intro w hw
    by_cases h1 : w = s
    · simp [h1]
    · simp [h w hw h1]
  have := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := s) (b := s')
  have h3 := T.hT
  omega

theorem two_lit_not_X {s s' : Fin m} (hs : s ∈ T.Tt) (hs' : s' ∈ T.Tt) (G : Bool → Bool → Bool)
    {f : BF m} (hf : f = fun z => G (z s) (z s')) : ¬IsXf T.Tt f := by
  intro hX
  obtain ⟨w, hw, hws, hws'⟩ := third_top T hs hs'
  obtain ⟨z, hz⟩ := flipX T.hT hw hX
  apply hz
  rw [hf]
  simp [upd_ne hws.symm, upd_ne hws'.symm]

theorem s3 (hH : HSmall T) {s s' : Fin m} (hs : s ∈ T.Tt) (hs' : s' ∈ T.Tt) (hne : s ≠ s')
    {i : ℕ} (h1 : Rd T.toCx s i) (h2 : Rd T.toCx s' i) : False := by
  obtain ⟨G, hG⟩ := two_reader_form T hne h1 h2
  have hnX : ¬IsXf T.Tt (T.g i) := two_lit_not_X T hs hs' G hG
  have uniq : ∀ {t : Fin m}, t ∈ T.Tt → Rd T.toCx t i → ∀ k, Rd T.toCx t k → k = i := by
    intro t ht hi k hk
    obtain ⟨f, hf⟩ := T.firstDep_exists ht
    rcases s1 T hH ht hf with h | h
    · rw [h k hk, ← h i hi]
    · exfalso
      rcases (h i).1 hi with rfl | rfl
      · exact hnX (Or.inl T.hiA.2)
      · exact hnX (Or.inr (Or.inr T.hiO.2))
  have hFac_i : Fac s s' G (T.g i) := by
    rw [hG]; intro z z' _ h; exact h
  have hex : ∃ k, k < T.n ∧ ¬Fac s s' G (T.g k) := by
    rcases exists_nonfac3 T.hT hs hs' hne G with h | h
    · exact ⟨T.iO, T.hiO.1, by rw [T.hiO.2]; exact h⟩
    · exact ⟨T.iM, T.hiM.1, by rw [T.hiM.2]; exact h⟩
  obtain ⟨k, hk, hkF, W, hW, hWT, hWF⟩ :=
    first_nonfac T.toCx (Fac s s' G) (fun op u v hu hv => fac_op op hu hv) hex
  obtain ⟨b, hb | hb⟩ := triv_nonfac hWT hWF
  · have : Rd T.toCx s k := ⟨hk, b, by rcases hW with rfl | rfl; exacts [Or.inl hb, Or.inr hb]⟩
    have := uniq hs h1 k this
    subst this
    exact hkF hFac_i
  · have : Rd T.toCx s' k := ⟨hk, b, by rcases hW with rfl | rfl; exacts [Or.inl hb, Or.inr hb]⟩
    have := uniq hs' h2 k this
    subst this
    exact hkF hFac_i

/-- `AO s`: the readers of `s` are exactly the `AND` and the `OR` of the tops. -/
def AO (s : Fin m) : Prop := ∀ i, Rd T.toCx s i ↔ (i = T.iA ∨ i = T.iO)

/-- `Sing s r`: `r` is the first dependent index of `s` and its only reader. -/
def Sing (s : Fin m) (r : ℕ) : Prop := FirstDep T.toCx s r ∧ ∀ k, Rd T.toCx s k → k = r

theorem s4 {s s' : Fin m} (hs : s ∈ T.Tt) (hs' : s' ∈ T.Tt) (hne : s ≠ s') (h : AO T s)
    (h' : AO T s') : False := by
  obtain ⟨G, hG⟩ := two_reader_form T hne ((h _).2 (Or.inl rfl)) ((h' _).2 (Or.inl rfl))
  exact two_lit_not_X T hs hs' G hG (Or.inl T.hiA.2)

theorem classify (hH : HSmall T) {s : Fin m} (hs : s ∈ T.Tt) :
    (∃ r, Sing T s r) ∨ AO T s := by
  obtain ⟨f, hf⟩ := T.firstDep_exists hs
  rcases s1 T hH hs hf with h | h
  · exact Or.inl ⟨f, hf, h⟩
  · exact Or.inr h

end

end Theta
end SortVsCheck
