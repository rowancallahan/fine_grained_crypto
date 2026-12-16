module

public import SortVsCheck.AstraAndChain

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- Overwrite a finite block with its prescribed input values. -/
noncomputable def assignOn {m : ℕ} (T : Finset (Fin m)) (d z : Fin m → Bool) :
    Fin m → Bool := fun p => if p ∈ T then d p else z p

theorem assignOn_atom {m : ℕ} (T : Finset (Fin m)) (d : Fin m → Bool) (p : Fin m) :
    Atom (fun z => assignOn T d z p) := by
  by_cases hp : p ∈ T
  · exact Or.inl ⟨d p, by funext z; simp [assignOn,hp]⟩
  · exact Or.inr ⟨p, by funext z; simp [assignOn,hp]⟩

/-- Per-coordinate output changes witness one class loss per restriction, in
any order, while a nontrivial fully restricted output rules out trivial stages. -/
theorem losses_of_assignment_changing_flips {m : ℕ} {S : Finset (BF m)} {f : BF m}
    (hS : SL S) (hW : IsWire S f) (T : Finset (Fin m)) (d : Fin m → Bool)
    (hfinal : ¬Triv (precomp (assignOn T d) f))
    (hflip : ∀ t ∈ T, ∃ z : Fin m → Bool, (∀ p ∈ T, z p = d p) ∧
      f (upd t (!(d t)) z) ≠ f z) :
    ∀ U ⊆ T, N (S.image (precomp (assignOn U d))) + U.card ≤ N S := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    have he : precomp (assignOn (∅ : Finset (Fin m)) d) = id := by
      funext f z
      change f (assignOn ∅ d z) = f z
      congr 1
    rw [he]
    simp
  | @insert t U ht ih =>
    intro hU
    have hprev := ih (fun p hp => hU (Finset.mem_insert_of_mem hp))
    have hU' : U ⊆ T := fun p hp => hU (Finset.mem_insert_of_mem hp)
    have htT : t ∈ T := hU (Finset.mem_insert_self _ _)
    let e := assignOn U d
    let g := precomp e f
    have hn : ¬Triv g := by
      intro hg
      apply hfinal
      have he : precomp (assignOn T d) g = precomp (assignOn T d) f := by
        funext z
        change f (assignOn U d (assignOn T d z)) = f (assignOn T d z)
        congr 1
        funext p
        by_cases hp : p ∈ U
        · simp [assignOn,hp,hU' hp]
        · simp [assignOn,hp]
      rw [← he]
      exact triv_cmp _ (assignOn_atom T d) hg
    obtain ⟨z,hagree,hchange⟩ := hflip t htT
    have hz : e z = z := by
      funext p
      by_cases hp : p ∈ U
      · simp [e,assignOn,hp,hagree p (hU' hp)]
      · simp [e,assignOn,hp]
    have hzf : e (upd t (!(d t)) z) = upd t (!(d t)) z := by
      funext p
      by_cases hp : p ∈ U
      · have hne : p ≠ t := fun h => ht (h ▸ hp)
        simp [e,assignOn,hp,upd_ne hne,hagree p (hU' hp)]
      · simp [e,assignOn,hp]
    have hd : ¬IndepOf t g := by
      intro h
      have hh := h z (!(d t))
      change f (e (upd t (!(d t)) z)) = f (e z) at hh
      rw [hzf,hz] at hh
      exact hchange hh
    have hV := isWire_cmp _ (assignOn_atom U d) hW
    have hm : g ∈ S.image (precomp e) :=
      hV.resolve_left (fun h => hn (atom_triv h))
    have hl := kill_one (sl_cmp _ (assignOn_atom U d) hS) t (d t) ⟨g,hm,hn,hd⟩
    have heq : (S.image (precomp e)).image (precomp (upd t (d t))) =
        S.image (precomp (assignOn (insert t U) d)) := by
      rw [Finset.image_image]
      congr 1
      funext f x
      change f (assignOn U d (upd t (d t) x)) = _
      congr 1
      funext p
      by_cases hp : p = t
      · subst p; simp [assignOn,ht]
      · simp [assignOn,hp,upd_ne hp]
    rw [heq] at hl
    have hprev := ih hU'
    rw [Finset.card_insert_of_notMem ht]
    rw [Nat.add_comm U.card 1, ← Nat.add_assoc]
    exact (Nat.add_le_add_right hl U.card).trans hprev

/-- Per-coordinate rejecting flips witness one class loss per restriction, in
any order, while a nontrivial fully restricted output rules out trivial stages. -/
theorem losses_of_assignment_rejecting_flips {m : ℕ} {S : Finset (BF m)} {f : BF m}
    (hS : SL S) (hW : IsWire S f) (T : Finset (Fin m)) (d : Fin m → Bool)
    (hfinal : ¬Triv (precomp (assignOn T d) f))
    (hflip : ∀ t ∈ T, ∃ z : Fin m → Bool, (∀ p ∈ T, z p = d p) ∧
      f z = true ∧ f (upd t (!(d t)) z) = false) :
    ∀ U ⊆ T, N (S.image (precomp (assignOn U d))) + U.card ≤ N S := by
  apply losses_of_assignment_changing_flips hS hW T d hfinal
  intro t ht
  obtain ⟨z,hz,ha,hr⟩ := hflip t ht
  exact ⟨z,hz,by rw [ha,hr]; decide⟩

/-- A checker reduction to a conjunction of independent comparisons adds
one class for every fixed coordinate certified by a rejecting flip. -/
theorem wire_size_ge_assigned_pairs {n w : ℕ} {ι : Type*}
    {S : Finset (BF (n*w))} {f : BF (n*w)} (hS : SL S) (hw : IsWire S f)
    (T : Finset (Fin (n*w))) (d : Fin (n*w) → Bool)
    (hflip : ∀ t ∈ T, ∃ z : Fin (n*w) → Bool, (∀ p ∈ T, z p = d p) ∧
      f z = true ∧ f (upd t (!(d t)) z) = false)
    {J : Finset ι} (hJ : J.Nonempty) (u : ι → ℕ)
    (coord : (i : ι) → Bool × Fin (u i + 1) → Fin (n*w))
    (hinj : ∀ i ∈ J, Function.Injective (coord i))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a b, coord i a ≠ coord j b)
    (hres : ∀ z, f (assignOn T d z) = true ↔
      ∀ i ∈ J, LEG (fun l => coord i (false,l)) (fun l => coord i (true,l)) z = true) :
    T.card + (∑ i ∈ J, (3 * (u i + 1) - 2)) + (J.card - 1) ≤ N S := by
  have he : precomp (assignOn T d) f = chainConj J (fun i =>
      LEG (fun l => coord i (false,l)) (fun l => coord i (true,l))) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    change f (assignOn T d z) = true ↔ _
    simpa [chainConj] using hres z
  have hnt : ¬Triv (chainConj J (fun i =>
      LEG (fun l => coord i (false,l)) (fun l => coord i (true,l)))) := by
    let g := chainConj J (fun i =>
      LEG (fun l => coord i (false,l)) (fun l => coord i (true,l)))
    intro htr
    change Triv g at htr
    have hs : SL ({g} : Finset (BF (n*w))) := by
      rcases htr with ⟨c,hc⟩ | ⟨p,c,hc⟩
      · rw [hc]
        have h := SL.step (fun (_ _ : Bool) => c) (fun _ : Fin (n*w) → Bool => false)
          (fun _ : Fin (n*w) → Bool => false) SL.empty
          (.inl (.inl ⟨false,rfl⟩)) (.inl (.inl ⟨false,rfl⟩))
        exact h
      · rw [hc]
        have h := SL.step (fun a _ : Bool => xor c a) (fun z : Fin (n*w) → Bool => z p)
          (fun _ : Fin (n*w) → Bool => false) SL.empty
          (.inl (.inr ⟨p,rfl⟩)) (.inl (.inl ⟨false,rfl⟩))
        exact h
    have hz : N ({g} : Finset (BF (n*w))) = 0 := by
      have hg : Triv (norm g) := triv_norm.mpr htr
      simp [N,hg]
    have hl := independent_LEG_conj_lower hJ u coord hinj hdisj hs
      (.inr (Finset.mem_singleton_self g))
    rw [hz] at hl
    obtain ⟨i,hi⟩ := hJ
    have hp : (3 * (u i + 1) - 2) ≤ ∑ j ∈ J, (3 * (u j + 1) - 2) :=
      Finset.single_le_sum (f := fun i => 3 * (u i + 1) - 2) (fun _ _ => Nat.zero_le _) hi
    omega
  have loss := losses_of_assignment_rejecting_flips hS hw T d (he ▸ hnt) hflip T Finset.Subset.rfl
  have hW := isWire_cmp _ (assignOn_atom T d) hw
  rw [he] at hW
  have hlow := independent_LEG_conj_lower hJ u coord hinj hdisj
    (sl_cmp _ (assignOn_atom T d) hS) hW
  omega

/-- A checker reduction to a conjunction of independent comparisons adds
one class for every fixed coordinate certified by a rejecting flip. -/
theorem checkFamily_size_ge_assigned_pairs {n w : ℕ} {ι : Type*}
    {S : Finset (BF (n*w))} {f : BF (n*w)} (hS : SL S) (hw : IsWire S f)
    (hC : ∀ z, f z = true ↔ SortedKeys z)
    (T : Finset (Fin (n*w))) (d : Fin (n*w) → Bool)
    (hflip : ∀ t ∈ T, ∃ z : Fin (n*w) → Bool, (∀ p ∈ T, z p = d p) ∧
      SortedKeys z ∧ ¬SortedKeys (upd t (!(d t)) z))
    {J : Finset ι} (hJ : J.Nonempty) (u : ι → ℕ)
    (coord : (i : ι) → Bool × Fin (u i + 1) → Fin (n*w))
    (hinj : ∀ i ∈ J, Function.Injective (coord i))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a b, coord i a ≠ coord j b)
    (hres : ∀ z, SortedKeys (assignOn T d z) ↔
      ∀ i ∈ J, LEG (fun l => coord i (false,l)) (fun l => coord i (true,l)) z = true) :
    T.card + (∑ i ∈ J, (3 * (u i + 1) - 2)) + (J.card - 1) ≤ N S := by
  refine wire_size_ge_assigned_pairs hS hw T d ?_ hJ u coord hinj hdisj ?_
  · intro t ht
    obtain ⟨z,hz,ha,hr⟩ := hflip t ht
    exact ⟨z,hz,(hC z).mpr ha,Bool.eq_false_iff.mpr (fun h => hr ((hC _).mp h))⟩
  · intro z
    exact (hC _).trans (hres z)

/-- Circuit form of the assigned-pair reduction. -/
theorem checksSorted_size_ge_assigned_pairs {n w : ℕ} {ι : Type*}
    {C : Circuit (fullSignature 2 Bool) (n*w) 1} (hC : ChecksSorted B2 C)
    (T : Finset (Fin (n*w))) (d : Fin (n*w) → Bool)
    (hflip : ∀ t ∈ T, ∃ z : Fin (n*w) → Bool, (∀ p ∈ T, z p = d p) ∧
      SortedKeys z ∧ ¬SortedKeys (upd t (!(d t)) z))
    {J : Finset ι} (hJ : J.Nonempty) (u : ι → ℕ)
    (coord : (i : ι) → Bool × Fin (u i + 1) → Fin (n*w))
    (hinj : ∀ i ∈ J, Function.Injective (coord i))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a b, coord i a ≠ coord j b)
    (hres : ∀ z, SortedKeys (assignOn T d z) ↔
      ∀ i ∈ J, LEG (fun l => coord i (false,l)) (fun l => coord i (true,l)) z = true) :
    T.card + (∑ i ∈ J, (3 * (u i + 1) - 2)) + (J.card - 1) ≤ C.size := by
  let S := gateSet C.program B2
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hw : IsWire S (fun z => C.eval B2 z 0) := isWire_wireFunction _ _ _
  have hsize : N S ≤ C.size := (N_le_card S).trans
    (by simpa [S,gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
  exact (checkFamily_size_ge_assigned_pairs hS hw hC T d hflip hJ u coord hinj hdisj hres).trans hsize

end SortVsCheck
