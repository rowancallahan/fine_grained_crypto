module

public import SortVsCheck.Distinct
public import SortVsCheck.Relative
public import SortVsCheck.TwoKey

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ## Restricting inputs to constants / other inputs, gate by gate -/

theorem restrict_program {m m' : ℕ} (e : (Fin m' → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) m g),
      ∃ (g' : ℕ) (p' : Program (fullSignature 2 Bool) m' g'), g' ≤ g ∧
        ∀ j : Fin g, (fun y => p.gateFunction B2 j (e y)) ∈ available B2 p' := by
  intro g p
  induction p with
  | empty => exact ⟨0, .empty, le_rfl, fun j => j.elim0⟩
  | @gate g q line ih =>
    obtain ⟨g', p', hg, hav⟩ := ih
    have hw : ∀ w : Wire m g, Lit p' (fun y => q.wireFunction B2 w (e y)) := by
      intro w
      cases w with
      | input i => exact Lit.of_triv p' (atom_triv (he i))
      | gate j => exact Lit.of_mem (hav j)
    -- the new gate
    have key : ∃ (g₂ : ℕ) (p₂ : Program (fullSignature 2 Bool) m' g₂), g₂ ≤ g' + 1 ∧
        available B2 p' ⊆ available B2 p₂ ∧
        (fun y => line.eval B2 (e y) (q.eval B2 (e y))) ∈ available B2 p₂ := by
      obtain ⟨op, wires⟩ := line
      cases op with
      | con c =>
        obtain ⟨g₂, p₂, h1, h2, h3⟩ :=
          Synthesis.full_const (k := 2) (s := available B2 p') c g' p' subset_rfl
        exact ⟨g₂, p₂, h1, h2, h3 (Set.mem_singleton _)⟩
      | fn f =>
        obtain ⟨g₂, p₂, h1, h2, h3⟩ := Lit.gate (hw (wires ⟨0, show 0 < 2 by decide⟩)) (hw (wires ⟨1, show 1 < 2 by decide⟩))
          (fun a b => f ![a, b])
        refine ⟨g₂, p₂, h1, h2, ?_⟩
        convert h3 using 2
        simp only [Line.eval, B2, fullInterpretation]
        congr 1
        funext k
        fin_cases k <;> rfl
    obtain ⟨g₂, p₂, h1, h2, h3⟩ := key
    refine ⟨g₂, p₂, by omega, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using h3
    · rw [Program.gateFunction_gate_castSucc]
      exact h2 (hav j)

theorem restrict_circuit {m m' o o' : ℕ} (e : (Fin m' → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (C : Circuit (fullSignature 2 Bool) m o)
    (sel : Fin o' → Fin o) (hnc : ∀ j b, ∃ y, C.eval B2 (e y) (sel j) ≠ b) :
    ∃ C' : Circuit (fullSignature 2 Bool) m' o', C'.size ≤ C.size ∧
      ∀ y j, C'.eval B2 y j = C.eval B2 (e y) (sel j) := by
  obtain ⟨g', p', hg, hav⟩ := restrict_program e he C.program
  have hw : ∀ j, ∃ w : Wire m' g', ∀ y, p'.trace B2 y w = C.eval B2 (e y) (sel j) := by
    intro j
    have : ∃ w : Wire m' g', ∀ y, p'.trace B2 y w = C.eval B2 (e y) (sel j) := by
      have hc : C.eval B2 = fun y i => C.program.trace B2 y (C.outputs i) := rfl
      generalize hO : C.outputs (sel j) = O
      cases O with
      | input i =>
        rcases he i with ⟨b, hb⟩ | ⟨q, hq⟩
        · exfalso
          obtain ⟨y, hy⟩ := hnc j b
          apply hy
          have : C.eval B2 (e y) (sel j) = e y i := by
            show C.program.trace B2 (e y) (C.outputs (sel j)) = _
            rw [hO]; rfl
          rw [this]; exact congrFun hb y
        · refine ⟨.input q, fun y => ?_⟩
          have : C.eval B2 (e y) (sel j) = e y i := by
            show C.program.trace B2 (e y) (C.outputs (sel j)) = _
            rw [hO]; rfl
          rw [this]; exact (congrFun hq y).symm
      | gate k =>
        obtain ⟨w, hw⟩ := mem_available.mp (hav k)
        refine ⟨w, fun y => ?_⟩
        rw [hw y]
        show _ = C.program.trace B2 (e y) (C.outputs (sel j))
        rw [hO]; rfl
    exact this
  choose w hw using hw
  refine ⟨⟨p', w⟩, hg, fun y j => ?_⟩
  exact hw j y


/-! ## Rearrangement from counts -/

theorem exists_perm_of_counts {n : ℕ} {α : Type*} [DecidableEq α] (f g : Fin n → α)
    (h : ∀ v, (Finset.univ.filter fun i => g i = v).card =
      (Finset.univ.filter fun i => f i = v).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g i = f (σ i) := by
  have e : ∀ v, {a // g a = v} ≃ {b // f b = v} := fun v =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h v)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem card_filter_add {n' d : ℕ} {α : Type*} [DecidableEq α] (f : Fin (n' + d) → α) (v : α) :
    (Finset.univ.filter fun i => f i = v).card =
      (Finset.univ.filter fun i : Fin n' => f (Fin.castAdd d i) = v).card +
      (Finset.univ.filter fun i : Fin d => f (Fin.natAdd n' i) = v).card := by
  simp only [Finset.card_filter]
  exact Fin.sum_univ_add (fun i => if f i = v then 1 else 0)

theorem val_const_true : ∀ w : ℕ, val (fun _ : Fin w => true) + 1 = 2 ^ w
  | 0 => rfl
  | w + 1 => by
    have := val_const_true w
    simp only [val, pow_succ, Bool.toNat_true]
    omega

/-! ## Selecting output bits -/

def selKey {n' k' n k : ℕ} (σ : Fin n' → Fin n) (κ : Fin k' → Fin k) (p : Fin (n' * k')) :
    Fin (n * k) :=
  pos (σ (finProdFinEquiv.symm p).1) (κ (finProdFinEquiv.symm p).2)

theorem selKey_pos {n' k' n k : ℕ} (σ : Fin n' → Fin n) (κ : Fin k' → Fin k) (i : Fin n')
    (j : Fin k') : selKey σ κ (pos i j) = pos (σ i) (κ j) := by
  rw [pos_eq i j]; simp [selKey]

theorem key_sel {n' k' n k : ℕ} (σ : Fin n' → Fin n) (κ : Fin k' → Fin k)
    (y : Fin (n * k) → Bool) (i : Fin n') (j : Fin k') :
    key (fun p => y (selKey σ κ p)) i j = y (pos (σ i) (κ j)) := by
  simp [key, selKey_pos]

theorem nonconst_of_rearr {n k : ℕ} (F : (Fin (n * k) → Bool) → Fin (n * k) → Bool)
    (hF : ∀ x, Rearrangement x (F x)) (p : Fin (n * k)) (b : Bool) : ∃ x, F x p ≠ b := by
  refine ⟨fun _ => !b, ?_⟩
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  obtain ⟨π, hπ⟩ := hF (fun _ => !b)
  have : F (fun _ => !b) (pos i j) = key (F fun _ => !b) i j := rfl
  rw [this, hπ]
  cases b <;> simp [key]

/-! ## Step A: fewer key bits -/

def padHi {n k' : ℕ} (d : ℕ) (x : Fin (n * k') → Bool) : Fin (n * (d + k')) → Bool :=
  ofKeys fun i => Fin.append (fun _ : Fin d => false) (key x i)

theorem padHi_atom {n k' : ℕ} (d : ℕ) (p : Fin (n * (d + k'))) :
    Atom (fun x : Fin (n * k') → Bool => padHi d x p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  refine Fin.addCases (fun j => ?_) (fun c => ?_) j
  · exact Or.inl ⟨false, by funext x; simp [padHi]⟩
  · exact Or.inr ⟨pos i c, by funext x; simp [padHi, key]⟩

theorem sorter_mono_bits {n d k' : ℕ}
    (S : Circuit (fullSignature 2 Bool) (n * (d + k')) (n * (d + k'))) (hS : Sorts B2 S) :
    ∃ S' : Circuit (fullSignature 2 Bool) (n * k') (n * k'), Sorts B2 S' ∧ S'.size ≤ S.size := by
  let F : (Fin (n * k') → Bool) → Fin (n * k') → Bool :=
    fun x p => S.eval B2 (padHi d x) (selKey (id : Fin n → Fin n) (Fin.natAdd d) p)
  have hF : ∀ x, Rearrangement x (F x) ∧ SortedKeys (F x) := by
    intro x
    obtain ⟨π, hπ⟩ := (hS (padHi d x)).1
    have hk : ∀ i, key (F x) i = key x (π i) := by
      intro i; funext j
      have := key_sel (id : Fin n → Fin n) (Fin.natAdd d) (S.eval B2 (padHi d x)) i j
      change key (F x) i j = _ at this
      rw [this]
      have h2 : S.eval B2 (padHi d x) (pos i (Fin.natAdd d j)) =
          key (S.eval B2 (padHi d x)) i (Fin.natAdd d j) := rfl
      simp only [id_eq]
      rw [h2, hπ]
      simp [padHi]
    refine ⟨⟨π, hk⟩, ?_⟩
    intro i j hij
    have hv : ∀ i, val (key (S.eval B2 (padHi d x)) i) = val (key (F x) i) := by
      intro i
      have : key (S.eval B2 (padHi d x)) i =
          Fin.append (fun _ : Fin d => false) (key (F x) i) := by
        rw [hπ, hk]; simp [padHi]
      rw [this, val_append, val_const_false]; simp
    rw [← hv, ← hv]
    exact (hS (padHi d x)).2 i j hij
  obtain ⟨S', hsz, hev⟩ := restrict_circuit (padHi d) (padHi_atom d) S
    (selKey (id : Fin n → Fin n) (Fin.natAdd d))
    (fun p b => nonconst_of_rearr F (fun x => (hF x).1) p b)
  refine ⟨S', fun x => ?_, hsz⟩
  have : S'.eval B2 x = F x := funext fun p => hev x p
  rw [this]; exact hF x

/-! ## Step B: fewer keys -/

def padRows {n' k : ℕ} (d : ℕ) (x : Fin (n' * k) → Bool) : Fin ((n' + d) * k) → Bool :=
  ofKeys fun i => Fin.append (key x) (fun _ : Fin d => fun _ : Fin k => true) i

theorem padRows_atom {n' k : ℕ} (d : ℕ) (p : Fin ((n' + d) * k)) :
    Atom (fun x : Fin (n' * k) → Bool => padRows d x p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  refine Fin.addCases (fun i => ?_) (fun c => ?_) i
  · exact Or.inr ⟨pos i j, by funext x; simp [padRows, key]⟩
  · exact Or.inl ⟨true, by funext x; simp [padRows]⟩

theorem sorter_mono_keys {n' d k : ℕ}
    (S : Circuit (fullSignature 2 Bool) ((n' + d) * k) ((n' + d) * k)) (hS : Sorts B2 S) :
    ∃ S' : Circuit (fullSignature 2 Bool) (n' * k) (n' * k), Sorts B2 S' ∧ S'.size ≤ S.size := by
  let F : (Fin (n' * k) → Bool) → Fin (n' * k) → Bool :=
    fun x p => S.eval B2 (padRows d x) (selKey (Fin.castAdd d : Fin n' → Fin (n' + d))
      (id : Fin k → Fin k) p)
  have hkF : ∀ x i, key (F x) i = key (S.eval B2 (padRows d x)) (Fin.castAdd d i) := by
    intro x i; funext j
    have := key_sel (Fin.castAdd d : Fin n' → Fin (n' + d)) (id : Fin k → Fin k)
      (S.eval B2 (padRows d x)) i j
    change key (F x) i j = _ at this
    rw [this]; rfl
  have hF : ∀ x, Rearrangement x (F x) ∧ SortedKeys (F x) := by
    intro x
    set y := S.eval B2 (padRows d x) with hy
    have hxc : ∀ i : Fin n', key (padRows d x) (Fin.castAdd d i) = key x i := by
      intro i; simp [padRows]
    have hxM : ∀ i : Fin d, key (padRows d x) (Fin.natAdd n' i) = fun _ : Fin k => true := by
      intro i; simp [padRows]
    -- the top `d` output keys are all ones
    have hyM : ∀ i : Fin d, key y (Fin.natAdd n' i) = fun _ : Fin k => true := by
      intro i
      have hr := rank_lemma (hS (padRows d x)).1 (hS (padRows d x)).2 (2 ^ k - 1)
        (Fin.natAdd n' i)
      have hvM : val (fun _ : Fin k => true) = 2 ^ k - 1 := by
        have := val_const_true k; omega
      have hcard : (Finset.univ.filter fun t : Fin (n' + d) =>
          val (key (padRows d x) t) < 2 ^ k - 1).card ≤ n' := by
        refine (Finset.card_le_card (t := Finset.univ.image (Fin.castAdd d)) ?_).trans
          (Finset.card_image_le.trans (by simp))
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine Fin.addCases (fun s' => ?_) (fun s' => ?_) s hs
        · intro _; exact Finset.mem_image.2 ⟨s', Finset.mem_univ _, rfl⟩
        · intro hlt
          rw [hxM, hvM] at hlt; omega
      have hnlt : ¬ val (key y (Fin.natAdd n' i)) < 2 ^ k - 1 := by
        intro h
        have := hr.1 h
        simp only [Fin.natAdd] at this
        omega
      have hlt := val_lt (key y (Fin.natAdd n' i))
      have hpos := Nat.one_le_two_pow (n := k)
      apply val_injective
      have := val_const_true k
      omega
    have hcnt : ∀ v : Fin k → Bool,
        (Finset.univ.filter fun t => key y t = v).card =
        (Finset.univ.filter fun t => key (padRows d x) t = v).card := by
      intro v
      obtain ⟨π, hπ⟩ := (hS (padRows d x)).1
      refine Finset.card_equiv π fun t => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hπ t
      change key y t = _ at h
      rw [h]
    have hcnt2 : ∀ v : Fin k → Bool,
        (Finset.univ.filter fun i : Fin n' => key y (Fin.castAdd d i) = v).card =
        (Finset.univ.filter fun i : Fin n' => key x i = v).card := by
      intro v
      have h := hcnt v
      rw [card_filter_add, card_filter_add] at h
      simp only [hyM, hxM, hxc] at h
      omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_counts (key x) (key (F x)) (fun v => by
      simp only [hkF]; exact hcnt2 v)
    refine ⟨⟨σ, hσ⟩, ?_⟩
    intro i j hij
    rw [hkF, hkF]
    exact (hS (padRows d x)).2 _ _ (Fin.le_def.mpr (Fin.le_def.mp hij))
  obtain ⟨S', hsz, hev⟩ := restrict_circuit (padRows d) (padRows_atom d) S
    (selKey (Fin.castAdd d : Fin n' → Fin (n' + d)) (id : Fin k → Fin k))
    (fun p b => nonconst_of_rearr F (fun x => (hF x).1) p b)
  refine ⟨S', fun x => ?_, hsz⟩
  have : S'.eval B2 x = F x := funext fun p => hev x p
  rw [this]; exact hF x

/-- **Sorting is monotone in `(n, k)`.** A `B₂` sorter for `n` keys of `k` bits yields, with no
more gates, a sorter for `n' ≤ n` keys of `k' ≤ k` bits. Keys are padded with `k - k'` leading
zero bits and `n - n'` all-ones keys; the output is the low `k'` bits of the first `n'` output
keys. Fixing inputs to constants is free in `B₂`: a gate with a constant argument is a unary
gate (`restrict_program`). Unconditional. -/
theorem sorter_mono {n' k' n k : ℕ} (hn : n' ≤ n) (hk : k' ≤ k)
    (S : Circuit (fullSignature 2 Bool) (n * k) (n * k)) (hS : Sorts B2 S) :
    ∃ S' : Circuit (fullSignature 2 Bool) (n' * k') (n' * k'), Sorts B2 S' ∧ S'.size ≤ S.size := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨S1, h1, s1⟩ := sorter_mono_keys S hS
  obtain ⟨S2, h2, s2⟩ := sorter_mono_bits S1 h1
  exact ⟨S2, h2, s2.trans s1⟩

/-- **Conditional (on `DistinctLowerBound c η`, an external hypothesis not proved here).**
For all large `w`, every `B₂` sorter of `n` keys of `k` bits with `2^w ≤ n` and `2w ≤ k` has at
least `c * N_w * w^η - 4 * N_w` gates, `N_w = 2w * 2^w ≤ n * k`.

What this gives against the `(n, k)` checker (size `≤ (n-1)(4k-3) + (n-2) ≈ 4nk`): the sorter/
checker ratio is at least `(c * w^η - 4) * N_w / (4 n k)`. This grows only while `n * k = O(N_w)`,
i.e. `n = Θ(2^w)` and `k = Θ(w) = Θ(log n)`. For `k ≫ log n` or `n ≫ 2^w` the bound gives
nothing beyond a constant (the ratio bound tends to `0` relative to `nk`). -/
theorem sorter_lower_of_distinct {c η : ℝ} (h : DistinctLowerBound c η) :
    ∀ᶠ w in Filter.atTop, ∀ n k : ℕ, 2 ^ w ≤ n → 2 * w ≤ k →
      ∀ S : Circuit (fullSignature 2 Bool) (n * k) (n * k), Sorts B2 S →
        c * ((2 * w) * 2 ^ w : ℝ) * (w : ℝ) ^ η - 4 * ((2 * w) * 2 ^ w : ℝ) ≤ S.size := by
  filter_upwards [sort_check_ratio_of_distinct h] with w ⟨hS, _⟩ n k hn hk S hSort
  obtain ⟨S', hS', hsz⟩ := sorter_mono hn hk S hSort
  have h1 := hS S' hS'
  have h2 : (S'.size : ℝ) ≤ S.size := by exact_mod_cast hsz
  linarith

end SortVsCheck
