import SortVsCheck

/-!
# Mask death, part A: shape of the readers that are outputs (claim (a), dead-partner half)

Any non-top level `j` of a two-key sorter family of width `w + 2`, any derivation.

PROVED (no hypothesis on the loss):
* `out_reader_xor`  : an output gate of level `j` that reads a literal of level `j` is XOR-type.
* `out_reader_mask` : its other input is the swap function `± (output ⊕ literal)`.
* `swap_not_triv`   : that function is not trivial, hence
* `out_reader_partner` : the other input is an earlier *gate* `s`, and `s` is dead under the tie at
  `j` (both values), so `s` is lost: the reader is of "dead-partner type".
-/

namespace SortVsCheck
open scoped Classical
open Theta AstraSlice

theorem bool_parity (f : Bool → Bool → Bool) (h1 : ∀ a, f a false ≠ f a true)
    (h2 : ∃ b, f false b ≠ f true b) : ∃ e, ∀ a b, f a b = xor e (xor a b) := by
  have a0 := h1 false
  have a1 := h1 true
  obtain ⟨b, hb⟩ := h2
  refine ⟨f false false, fun a b' => ?_⟩
  cases h00 : f false false <;> cases h01 : f false true <;> cases h10 : f true false <;>
    cases h11 : f true true <;> cases a <;> cases b' <;> cases b <;> simp_all

/-- Swap the two inputs of every gate. -/
theorem der_swap {m : ℕ} {S : Finset (BF m)} {n : ℕ} {g U V : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} (D : Der S n g op U V) :
    Der S n g (fun i a b => op i b a) V U :=
  ⟨fun i hi => D.gate i hi, D.wV, D.wU, D.nt, D.z0, D.inj, D.cover, D.mem⟩

section
variable {w : ℕ} (j : Fin (w + 2)) {S : Finset (BF (2 * (w + 2)))} {n : ℕ}
  {g U V : ℕ → BF (2 * (w + 2))} {op : ℕ → Bool → Bool → Bool}

theorem sample_at0 (k : Fin 2) (i : Fin 3) (a b : Bool) : sample j k i a b (pos 0 j) = a := by
  simp [sample]

theorem sample_at1 (k : Fin 2) (i : Fin 3) (a b : Bool) : sample j k i a b (pos 1 j) = b := by
  simp [sample, pos_eq_iff]

/-- **(a), outputs.** An output gate of a non-top level reading a literal of its level is XOR-type. -/
theorem out_reader_xor (hj : j ≠ 0) (D : Der S n g op U V) (k r : Fin 2) (sign b : Bool) {o : ℕ}
    (lt : o < n) (target : ∀ z, g o z = xor sign (sort2 (w + 2) z (pos k j)))
    (hU : U o = fun z => xor b (z (pos r j))) :
    ∃ e, ∀ z, g o z = xor e (xor (z (pos r j)) (V o z)) := by
  have hg := D.gate o lt
  have ess := (der_essential D lt).1
  have rows : ∀ a, op o a false ≠ op o a true := by
    intro a h
    have cst : ∀ y y', op o a y = op o a y' := by
      intro y y'; cases y <;> cases y' <;> simp [h]
    -- two sample points with the literal equal to `xor b a` and different output bits
    have key : ∀ z z' : Fin (2 * (w + 2)) → Bool, z (pos r j) = xor b a → z' (pos r j) = xor b a →
        sort2 (w + 2) z (pos k j) ≠ sort2 (w + 2) z' (pos k j) → False := by
      intro z z' hz hz' hne
      have e1 : g o z = op o a (V o z) := by
        rw [hg]; simp only; rw [hU]; simp only; rw [hz]; cases a <;> cases b <;> rfl
      have e2 : g o z' = op o a (V o z') := by
        rw [hg]; simp only; rw [hU]; simp only; rw [hz']; cases a <;> cases b <;> rfl
      have : g o z = g o z' := by rw [e1, e2]; exact cst _ _
      rw [target, target] at this
      exact hne (by cases sign <;> simpa using this)
    fin_cases r
    · refine key (sample j k 1 (xor b a) false) (sample j k 1 (xor b a) true)
        (sample_at0 j k 1 _ _) (sample_at0 j k 1 _ _) ?_
      rw [sample_sort j hj, sample_sort j hj]; simp [three]
    · refine key (sample j k 0 false (xor b a)) (sample j k 0 true (xor b a))
        (sample_at1 j k 0 _ _) (sample_at1 j k 0 _ _) ?_
      rw [sample_sort j hj, sample_sort j hj]; simp [three]
  obtain ⟨e, he⟩ := bool_parity (op o) rows ess
  refine ⟨xor e b, fun z => ?_⟩
  rw [hg]; simp only; rw [he, hU]; simp only
  generalize z (pos r j) = l; generalize V o z = y
  cases e <;> cases b <;> cases l <;> cases y <;> rfl

/-- The other input of such an output is the swap function `± (output ⊕ literal)`. -/
theorem out_reader_mask (hj : j ≠ 0) (D : Der S n g op U V) (k r : Fin 2) (sign b : Bool) {o : ℕ}
    (lt : o < n) (target : ∀ z, g o z = xor sign (sort2 (w + 2) z (pos k j)))
    (hU : U o = fun z => xor b (z (pos r j))) :
    ∃ e, V o = fun z => xor e (xor (sort2 (w + 2) z (pos k j)) (z (pos r j))) := by
  obtain ⟨e, he⟩ := out_reader_xor j hj D k r sign b lt target hU
  refine ⟨xor e sign, funext fun z => ?_⟩
  have h := he z
  rw [target] at h
  revert h
  generalize z (pos r j) = l; generalize V o z = y; generalize sort2 (w + 2) z (pos k j) = q
  cases e <;> cases sign <;> cases l <;> cases y <;> cases q <;> simp

/-- The swap function of a non-top level is not trivial. -/
theorem swap_not_triv (hj : j ≠ 0) (k r : Fin 2) (e : Bool) :
    ¬Triv (fun z : Fin (2 * (w + 2)) → Bool =>
      xor e (xor (sort2 (w + 2) z (pos k j)) (z (pos r j)))) := by
  intro hT
  have h01 : (pos 0 j : Fin (2 * (w + 2))) ≠ pos 1 j := by simp [pos_eq_iff]
  -- on the slice where the output is the other bit the function is `e ⊕ a ⊕ b`
  fin_cases r
  · refine triv_dep_unique hT h01 (z := sample j k 1 false false) (z' := sample j k 1 false false)
      (c := true) (c' := true) ?_ ?_
    · have : upd (pos 0 j) true (sample j k 1 false false) = sample j k 1 true false := by
        funext p; by_cases hp : p = pos 0 j
        · subst hp; simp [upd, sample]
        · simp [upd, hp, sample]
      rw [this]; simp only
      rw [sample_sort j hj, sample_sort j hj]; simp [three, sample, pos_eq_iff]
    · have : upd (pos 1 j) true (sample j k 1 false false) = sample j k 1 false true := by
        funext p; by_cases hp : p = pos 1 j
        · subst hp; simp [upd, sample, pos_eq_iff]
        · simp [upd, hp, sample]
      rw [this]; simp only
      rw [sample_sort j hj, sample_sort j hj]; simp [three, sample, pos_eq_iff]
  · refine triv_dep_unique hT h01 (z := sample j k 0 false false) (z' := sample j k 0 false false)
      (c := true) (c' := true) ?_ ?_
    · have : upd (pos 0 j) true (sample j k 0 false false) = sample j k 0 true false := by
        funext p; by_cases hp : p = pos 0 j
        · subst hp; simp [upd, sample]
        · simp [upd, hp, sample]
      rw [this]; simp only
      rw [sample_sort j hj, sample_sort j hj]; simp [three, sample, pos_eq_iff]
    · have : upd (pos 1 j) true (sample j k 0 false false) = sample j k 0 false true := by
        funext p; by_cases hp : p = pos 1 j
        · subst hp; simp [upd, sample, pos_eq_iff]
        · simp [upd, hp, sample]
      rw [this]; simp only
      rw [sample_sort j hj, sample_sort j hj]; simp [three, sample, pos_eq_iff]

/-- **(a), outputs: dead-partner type.** An output gate of a non-top level `j` that reads a literal
of level `j` is XOR-type, and its other input is an earlier gate `s` (the swap class) which is
constant under the tie at `j`, at either value `c`; in particular `s` is lost there. -/
theorem out_reader_partner (hj : j ≠ 0) (D : Der S n g op U V) (k r : Fin 2) (sign b : Bool) {o : ℕ}
    (lt : o < n) (target : ∀ z, g o z = xor sign (sort2 (w + 2) z (pos k j)))
    (hU : U o = fun z => xor b (z (pos r j))) :
    (∃ e, ∀ z, g o z = xor e (xor (z (pos r j)) (V o z))) ∧
    ∃ s < o, V o = g s ∧ ∀ c : Bool,
      (∃ d, precomp (embIns (w + 1) c j) (g s) = fun _ => d) ∧ lostGate (embIns (w + 1) c j) g s := by
  refine ⟨out_reader_xor j hj D k r sign b lt target hU, ?_⟩
  obtain ⟨e, he⟩ := out_reader_mask j hj D k r sign b lt target hU
  have hnT : ¬Triv (V o) := by rw [he]; exact swap_not_triv j hj k r e
  rcases D.wV o lt with t | ⟨s, hs, hVs⟩
  · exact absurd t hnT
  · refine ⟨s, hs, hVs, fun c => ?_⟩
    have hd : precomp (embIns (w + 1) c j) (g s) = fun _ => e := by
      rw [← hVs, he]; funext y
      simp only [precomp]
      rw [sort2_embIns_same, embIns_same]; simp
    exact ⟨⟨e, hd⟩, Or.inl (Or.inl ⟨e, hd⟩)⟩

/-- Same with the literal on the `V` side. -/
theorem out_reader_partner' (hj : j ≠ 0) (D : Der S n g op U V) (k r : Fin 2) (sign b : Bool) {o : ℕ}
    (lt : o < n) (target : ∀ z, g o z = xor sign (sort2 (w + 2) z (pos k j)))
    (hV : V o = fun z => xor b (z (pos r j))) :
    (∃ e, ∀ z, g o z = xor e (xor (z (pos r j)) (U o z))) ∧
    ∃ s < o, U o = g s ∧ ∀ c : Bool,
      (∃ d, precomp (embIns (w + 1) c j) (g s) = fun _ => d) ∧ lostGate (embIns (w + 1) c j) g s :=
  out_reader_partner j hj (der_swap D) k r sign b lt target hV

end
end SortVsCheck

#print axioms SortVsCheck.out_reader_xor
#print axioms SortVsCheck.out_reader_partner
#print axioms SortVsCheck.out_reader_partner'
