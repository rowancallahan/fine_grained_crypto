module

public import SortVsCheck.Place
public import SortVsCheck.Monotone

/-!
# PLACE for two keys: moving a key costs about `w` gates

`PLACE(2, w)` with `b = 1` advice bit per key (ranks `(r₀, r₁) ∈ {(0,1), (1,0)}`).

**Proved (unconditional).** Every PLACE circuit for two `(k+1)`-bit keys has at least `3 * k`
gates (`place2_lower`, `place2_lower_width`: `3 * (w - 1) ≤ size`).

**Method.** A restriction that respects the promise: the advice is `(s, ¬s)` and the top key bits
are `(s, ¬s)`, so `s` decides the order and the promise holds for *every* assignment of the
remaining variables; the remaining `k` bit pairs `(u_j, v_j)` are free.  Under it the circuit is a
conditional swap: output `j` of the minimum is `s ? v_j : u_j`, of the maximum `s ? u_j : v_j`.
The restriction substitutes an input by a *negated* input (`restrict_circuit_triv`, a version of
`restrict_circuit` for literals).  Gate elimination (`swap_family_bound`): per bit pair, fixing
`u_j := 0` kills one class (`stepB`), then fixing `v_j := 0` kills the two output classes
(`place2_kill_two`): `3` per pair.

**Not proved.** `Place2LowerOpen`: size `≥ 4w - 2` (the upper bound; exact values `2, 6` at
`w = 1, 2`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ## Two classes die when a variable is fixed -/

theorem place2_kill_two {m : ℕ} {S : Finset (BF m)} (e : (Fin m → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {F G : BF m} (hF : IsWire S F) (hG : IsWire S G)
    (hFT : ¬Triv F) (hGT : ¬Triv G) (hne : norm F ≠ norm G)
    (hFe : Triv (precomp e F)) (hGe : Triv (precomp e G)) :
    N (S.image (precomp e)) + 2 ≤ N S := by
  have hFS : F ∈ S := hF.resolve_left fun h => hFT (atom_triv h)
  have hGS : G ∈ S := hG.resolve_left fun h => hGT (atom_triv h)
  have key := drop_set e he (S := S) {norm F, norm G}
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨F, hFS, hFT, rfl⟩
      · exact ⟨G, hGS, hGT, rfl⟩)
    (by
      intro f _ hf
      left
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hf | hf
      · exact (triv_congr (cmp_congr e hf)).2 hFe
      · exact (triv_congr (cmp_congr e hf)).2 hGe)
  rw [Finset.card_pair hne] at key
  exact key

/-! ## The conditional swap family -/

/-- Output `j` of the minimum: `s ? v_j : u_j`. -/
def swapA {m k : ℕ} (s : Fin m) (U V : Fin k → Fin m) (j : Fin k) : BF m :=
  fun z => cond (z s) (z (V j)) (z (U j))

/-- Output `j` of the maximum: `s ? u_j : v_j`. -/
def swapB {m k : ℕ} (s : Fin m) (U V : Fin k → Fin m) (j : Fin k) : BF m :=
  fun z => cond (z s) (z (U j)) (z (V j))

/-- The variables `s`, `u_j`, `v_j` are pairwise distinct. -/
structure SwapVars {m k : ℕ} (s : Fin m) (U V : Fin k → Fin m) : Prop where
  sU : ∀ j, U j ≠ s
  sV : ∀ j, V j ≠ s
  UV : ∀ i j, U i ≠ V j
  UU : ∀ i j, U i = U j → i = j
  VV : ∀ i j, V i = V j → i = j

theorem not_triv_of_dep {m : ℕ} {f : BF m} {a b : Fin m} (hab : a ≠ b) {z z' : Fin m → Bool}
    {c c' : Bool} (h1 : f (upd a c z) ≠ f z) (h2 : f (upd b c' z') ≠ f z') : ¬Triv f :=
  fun hT => triv_dep_unique hT hab h1 h2

section swap
variable {m k : ℕ} {s : Fin m} {U V : Fin k → Fin m}

theorem swapA_not_triv (h : SwapVars s U V) (j : Fin k) : ¬Triv (swapA s U V j) := by
  have h1 := h.sU j
  have h2 := h.sV j
  have h3 := h.UV j j
  refine not_triv_of_dep (a := U j) (b := s) h1 (z := fun _ => false) (c := true)
    (z' := fun p => decide (p = V j)) (c' := true) ?_ ?_
  · simp [swapA, upd, Function.update_apply, h1, h1.symm, h2, h2.symm, h3, h3.symm]
  · simp [swapA, upd, Function.update_apply, h1, h1.symm, h2, h2.symm, h3, h3.symm]

theorem swapB_not_triv (h : SwapVars s U V) (j : Fin k) : ¬Triv (swapB s U V j) := by
  have h1 := h.sU j
  have h2 := h.sV j
  have h3 := h.UV j j
  refine not_triv_of_dep (a := V j) (b := s) h2 (z := fun _ => false) (c := true)
    (z' := fun p => decide (p = U j)) (c' := true) ?_ ?_
  · simp [swapB, upd, Function.update_apply, h1, h1.symm, h2, h2.symm, h3, h3.symm]
  · simp [swapB, upd, Function.update_apply, h1, h1.symm, h2, h2.symm, h3, h3.symm]


/-- After fixing `u_j := 0`, output `j` of the minimum is `s ∧ v_j`. -/
def swapA1 (s v : Fin m) : BF m := fun z => cond (z s) (z v) false

/-- After fixing `u_j := 0`, output `j` of the maximum is `¬s ∧ v_j`. -/
def swapB1 (s v : Fin m) : BF m := fun z => cond (z s) false (z v)

theorem precomp_swapA (h : SwapVars s U V) (j : Fin k) :
    precomp (upd (U j) false) (swapA s U V j) = swapA1 s (V j) := by
  funext z
  have h1 := h.sU j
  have h2 := h.sV j
  have h3 := h.UV j j
  simp [precomp, swapA, swapA1, upd, Function.update_apply, h1, h1.symm, h2, h2.symm, h3,
    h3.symm]

theorem precomp_swapB (h : SwapVars s U V) (j : Fin k) :
    precomp (upd (U j) false) (swapB s U V j) = swapB1 s (V j) := by
  funext z
  have h1 := h.sU j
  have h2 := h.sV j
  have h3 := h.UV j j
  simp [precomp, swapB, swapB1, upd, Function.update_apply, h1, h1.symm, h2, h2.symm, h3,
    h3.symm]

theorem swapA1_not_triv {s v : Fin m} (hsv : v ≠ s) : ¬Triv (swapA1 s v) := by
  refine not_triv_of_dep (a := s) (b := v) hsv.symm (z := fun p => decide (p = v)) (c := true)
    (z' := fun p => decide (p = s)) (c' := true) ?_ ?_
  · simp [swapA1, upd, Function.update_apply, hsv, hsv.symm]
  · simp [swapA1, upd, Function.update_apply, hsv, hsv.symm]

theorem swapB1_not_triv {s v : Fin m} (hsv : v ≠ s) : ¬Triv (swapB1 s v) := by
  refine not_triv_of_dep (a := s) (b := v) hsv.symm (z := fun p => decide (p = v)) (c := true)
    (z' := fun _ => false) (c' := true) ?_ ?_
  · simp [swapB1, upd, Function.update_apply, hsv, hsv.symm]
  · simp [swapB1, upd, Function.update_apply, hsv, hsv.symm]

theorem swapAB1_ne {s v : Fin m} (hsv : v ≠ s) : norm (swapA1 s v) ≠ norm (swapB1 s v) := by
  intro h
  rcases norm_eq_cases h with h | h
  · have := congrFun h (fun p => decide (p = s ∨ p = v))
    simp [swapA1, swapB1, hsv] at this
  · have := congrFun h (fun _ => false)
    simp [swapA1, swapB1] at this

theorem swapA1_e2 (s v : Fin m) : Triv (precomp (upd v false) (swapA1 s v)) := by
  refine Or.inl ⟨false, ?_⟩
  funext z
  simp [precomp, swapA1, upd]

theorem swapB1_e2 (s v : Fin m) : Triv (precomp (upd v false) (swapB1 s v)) := by
  refine Or.inl ⟨false, ?_⟩
  funext z
  simp [precomp, swapB1, upd]

theorem precomp_other_A (h : SwapVars s U V) {i j : Fin k} (hij : i ≠ j) :
    precomp (upd (V j) false) (precomp (upd (U j) false) (swapA s U V i)) = swapA s U V i := by
  funext z
  have a1 := h.sU i
  have a2 := h.sV i
  have a3 := h.sU j
  have a4 := h.sV j
  have a5 : U i ≠ U j := fun e => hij (h.UU _ _ e)
  have a6 : V i ≠ V j := fun e => hij (h.VV _ _ e)
  have a7 := h.UV i j
  have a8 := h.UV j i
  simp [precomp, swapA, upd, Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a1.symm,
    a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm]

theorem precomp_other_B (h : SwapVars s U V) {i j : Fin k} (hij : i ≠ j) :
    precomp (upd (V j) false) (precomp (upd (U j) false) (swapB s U V i)) = swapB s U V i := by
  funext z
  have a1 := h.sU i
  have a2 := h.sV i
  have a3 := h.sU j
  have a4 := h.sV j
  have a5 : U i ≠ U j := fun e => hij (h.UU _ _ e)
  have a6 : V i ≠ V j := fun e => hij (h.VV _ _ e)
  have a7 := h.UV i j
  have a8 := h.UV j i
  simp [precomp, swapB, upd, Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a1.symm,
    a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm]

theorem swapA_dep (h : SwapVars s U V) (j : Fin k) : ¬IndepOf (U j) (swapA s U V j) := by
  intro hI
  have h1 := h.sU j
  have := hI (fun _ => false) true
  have h3 := h.UV j j
  simp [swapA, upd, Function.update_apply, h1, h1.symm, h3] at this

/-- **Three classes per swapped pair.** -/
theorem swap_family_bound (h : SwapVars s U V) (J : Finset (Fin k)) :
    ∀ S : Finset (BF m), SL S →
      (∀ j ∈ J, IsWire S (swapA s U V j) ∧ IsWire S (swapB s U V j)) → 3 * J.card ≤ N S := by
  induction J using Finset.induction_on with
  | empty => intros; simp
  | insert j J hj ih =>
    intro S hS hW
    have hjW := hW j (Finset.mem_insert_self _ _)
    have hAS : swapA s U V j ∈ S :=
      hjW.1.resolve_left fun a => swapA_not_triv h j (atom_triv a)
    -- step 1: fix `u_j := 0`
    have step1 := stepB hS (U j) ⟨_, hAS, swapA_not_triv h j, swapA_dep h j⟩
    set S1 := S.image (precomp (upd (U j) false)) with hS1
    have hS1sl : SL S1 := sl_cmp _ (upd_atom (U j) false) hS
    have hsv : V j ≠ s := h.sV j
    have hA1 : IsWire S1 (swapA1 s (V j)) := by
      rw [← precomp_swapA h j]; exact isWire_cmp _ (upd_atom _ _) hjW.1
    have hB1 : IsWire S1 (swapB1 s (V j)) := by
      rw [← precomp_swapB h j]; exact isWire_cmp _ (upd_atom _ _) hjW.2
    have step2 := place2_kill_two (upd (V j) false) (upd_atom (V j) false) hA1 hB1
      (swapA1_not_triv hsv) (swapB1_not_triv hsv) (swapAB1_ne hsv) (swapA1_e2 _ _)
      (swapB1_e2 _ _)
    set S2 := S1.image (precomp (upd (V j) false)) with hS2
    have hS2sl : SL S2 := sl_cmp _ (upd_atom (V j) false) hS1sl
    have ih2 := ih S2 hS2sl (by
      intro i hi
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      have hiW := hW i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · have := isWire_cmp _ (upd_atom (V j) false)
          (isWire_cmp _ (upd_atom (U j) false) hiW.1)
        rwa [precomp_other_A h hij] at this
      · have := isWire_cmp _ (upd_atom (V j) false)
          (isWire_cmp _ (upd_atom (U j) false) hiW.2)
        rwa [precomp_other_B h hij] at this)
    rw [Finset.card_insert_of_notMem hj]
    omega

end swap

/-! ## Restriction by literals (inputs may be replaced by negated inputs) -/

theorem place2_restrict_program {m m' : ℕ} (e : (Fin m' → Bool) → (Fin m → Bool))
    (he : ∀ p, Triv (fun y => e y p)) :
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
      | input i => exact Lit.of_triv p' (he i)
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

theorem place2_restrict_circuit {m m' o o' : ℕ} (e : (Fin m' → Bool) → (Fin m → Bool))
    (he : ∀ p, Triv (fun y => e y p)) (C : Circuit (fullSignature 2 Bool) m o)
    (sel : Fin o' → Fin o) (hnt : ∀ j, ¬Triv (fun y => C.eval B2 (e y) (sel j))) :
    ∃ C' : Circuit (fullSignature 2 Bool) m' o', C'.size ≤ C.size ∧
      ∀ y j, C'.eval B2 y j = C.eval B2 (e y) (sel j) := by
  obtain ⟨g', p', hg, hav⟩ := place2_restrict_program e he C.program
  have hw : ∀ j, ∃ w : Wire m' g', ∀ y, p'.trace B2 y w = C.eval B2 (e y) (sel j) := by
    intro j
    have : ∃ w : Wire m' g', ∀ y, p'.trace B2 y w = C.eval B2 (e y) (sel j) := by
      have hc : C.eval B2 = fun y i => C.program.trace B2 y (C.outputs i) := rfl
      generalize hO : C.outputs (sel j) = O
      cases O with
      | input i =>
        exfalso
        apply hnt j
        have : (fun y => C.eval B2 (e y) (sel j)) = fun y => e y i := by
          funext y
          show C.program.trace B2 (e y) (C.outputs (sel j)) = _
          rw [hO]; rfl
        rw [this]; exact he i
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



/-! ## The promise-respecting restriction -/

/-- The variable `s` (it decides the order). -/
def p2S (k : ℕ) : Fin (1 + 2 * k) := ⟨0, by omega⟩

/-- The variable `u_j` (low bit `j + 1` of key `0`). -/
def p2U {k : ℕ} (j : Fin k) : Fin (1 + 2 * k) := ⟨1 + j, by omega⟩

/-- The variable `v_j` (low bit `j + 1` of key `1`). -/
def p2V {k : ℕ} (j : Fin k) : Fin (1 + 2 * k) := ⟨1 + k + j, by omega⟩

theorem p2_swapVars (k : ℕ) : SwapVars (p2S k) (p2U (k := k)) (p2V (k := k)) where
  sU j := by simp [p2U, p2S, Fin.ext_iff]
  sV j := by simp [p2V, p2S, Fin.ext_iff]
  UV i j := by simp [p2U, p2V, Fin.ext_iff]; omega
  UU i j h := by simpa [p2U, Fin.ext_iff] using h
  VV i j h := by simpa [p2V, Fin.ext_iff] using h

/-- Bit `l` of key `i` after the restriction: top bits are `(s, ¬s)`, low bits are `u`, `v`. -/
def p2Low {k : ℕ} (y : Fin (1 + 2 * k) → Bool) (i : Fin 2) (l : Fin (k + 1)) : Bool :=
  Fin.cases (if i = 0 then y (p2S k) else !y (p2S k))
    (fun l' => if i = 0 then y (p2U l') else y (p2V l')) l

/-- The restriction: keys as above, advice `(s, ¬s)`. -/
def p2E (k : ℕ) (y : Fin (1 + 2 * k) → Bool) : Fin (2 * (k + 1) + 2 * 1) → Bool :=
  Fin.addCases
    (fun q : Fin (2 * (k + 1)) => p2Low y (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    (fun q : Fin (2 * 1) => if q.val = 0 then y (p2S k) else !y (p2S k))

theorem p2E_key (k : ℕ) (y : Fin (1 + 2 * k) → Bool) (i : Fin 2) (l : Fin (k + 1)) :
    p2E k y (Fin.castAdd (2 * 1) (pos i l)) = p2Low y i l := by
  rw [pos_eq]
  simp only [p2E, Fin.addCases_left, Equiv.symm_apply_apply]

theorem p2E_adv (k : ℕ) (y : Fin (1 + 2 * k) → Bool) (i : Fin 2) :
    p2E k y (Fin.natAdd (2 * (k + 1)) (pos i (0 : Fin 1))) =
      if i = 0 then y (p2S k) else !y (p2S k) := by
  fin_cases i <;> simp [p2E, pos]

theorem p2_key_val (k : ℕ) (y : Fin (1 + 2 * k) → Bool) (i : Fin 2) (l : Fin (k + 1)) :
    key (placeKeys (p2E k y)) i l = p2Low y i l := by
  exact p2E_key k y i l

theorem p2_rank (k : ℕ) (y : Fin (1 + 2 * k) → Bool) (i : Fin 2) :
    placeRank (p2E k y) i = (if i = 0 then y (p2S k) else !y (p2S k)).toNat := by
  unfold placeRank
  have : key (placeAdvice (p2E k y)) i = fun _ => if i = 0 then y (p2S k) else !y (p2S k) := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact p2E_adv k y i
  rw [this]
  simp [val]

theorem p2_promise (k : ℕ) (y : Fin (1 + 2 * k) → Bool) : PlacePromise (p2E k y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [p2_rank]
    fin_cases i <;> cases y (p2S k) <;> simp
  · intro i j h
    rw [p2_rank, p2_rank] at h
    fin_cases i <;> fin_cases j <;> cases hy : y (p2S k) <;> simp_all
  · intro i j h
    rw [p2_rank, p2_rank] at h
    have hA : placeKeys (p2E k y) (pos 0 0) = y (p2S k) := by
      exact (p2_key_val k y 0 0).trans (by simp [p2Low])
    have hB : placeKeys (p2E k y) (pos 1 0) = !y (p2S k) := by
      exact (p2_key_val k y 1 0).trans (by simp [p2Low])
    cases hy : y (p2S k) <;> rw [hy] at hA hB h
    · fin_cases i <;> fin_cases j <;> simp at h
      exact le_of_lt (val_key_lt (z := placeKeys (p2E k y)) (i := 0) (i' := 1) hA (by simpa using hB))
    · fin_cases i <;> fin_cases j <;> simp at h
      exact le_of_lt (val_key_lt (z := placeKeys (p2E k y)) (i := 1) (i' := 0)
        (by simpa using hB) hA)

theorem p2_top (k : ℕ) (y : Fin (1 + 2 * k) → Bool) :
    placeKeys (p2E k y) (pos 0 0) = y (p2S k) ∧ placeKeys (p2E k y) (pos 1 0) = !y (p2S k) :=
  ⟨(p2_key_val k y 0 0).trans (by simp [p2Low]), (p2_key_val k y 1 0).trans (by simp [p2Low])⟩

theorem p2_order_false (k : ℕ) {y : Fin (1 + 2 * k) → Bool} (h : y (p2S k) = false) :
    val (key (placeKeys (p2E k y)) 0) < val (key (placeKeys (p2E k y)) 1) := by
  obtain ⟨hA, hB⟩ := p2_top k y
  rw [h] at hA hB
  exact val_key_lt (z := placeKeys (p2E k y)) (i := 0) (i' := 1) hA (by simpa using hB)

theorem p2_order_true (k : ℕ) {y : Fin (1 + 2 * k) → Bool} (h : y (p2S k) = true) :
    val (key (placeKeys (p2E k y)) 1) < val (key (placeKeys (p2E k y)) 0) := by
  obtain ⟨hA, hB⟩ := p2_top k y
  rw [h] at hA hB
  exact val_key_lt (z := placeKeys (p2E k y)) (i := 1) (i' := 0) (by simpa using hB) hA

theorem p2_eval {k : ℕ} {C : Circuit (fullSignature 2 Bool) (2 * (k + 1) + 2 * 1) (2 * (k + 1))}
    (hC : IsPlace 1 C) (y : Fin (1 + 2 * k) → Bool) :
    C.eval B2 (p2E k y) = sort2 (k + 1) (placeKeys (p2E k y)) := by
  obtain ⟨hr, hs⟩ := hC _ (p2_promise k y)
  exact sorted_rearrangement_unique hs (sort2_sorted _ _) hr (sort2_rearrangement _ _)

theorem p2_outA {k : ℕ} {C : Circuit (fullSignature 2 Bool) (2 * (k + 1) + 2 * 1) (2 * (k + 1))}
    (hC : IsPlace 1 C) (y : Fin (1 + 2 * k) → Bool) (j : Fin k) :
    C.eval B2 (p2E k y) (pos 0 j.succ) = swapA (p2S k) p2U p2V j y := by
  rw [p2_eval hC]
  cases hy : y (p2S k)
  · rw [sort2_of_le (le_of_lt (p2_order_false k hy))]
    have := p2_key_val k y 0 j.succ
    simp only [key] at this
    rw [this]; simp [p2Low, swapA, hy]
  · rw [sort2_of_gt (p2_order_true k hy)]
    have := p2_key_val k y 1 j.succ
    simp only [key] at this
    simp only [Equiv.swap_apply_left]
    rw [this]; simp [p2Low, swapA, hy]

theorem p2_outB {k : ℕ} {C : Circuit (fullSignature 2 Bool) (2 * (k + 1) + 2 * 1) (2 * (k + 1))}
    (hC : IsPlace 1 C) (y : Fin (1 + 2 * k) → Bool) (j : Fin k) :
    C.eval B2 (p2E k y) (pos 1 j.succ) = swapB (p2S k) p2U p2V j y := by
  rw [p2_eval hC]
  cases hy : y (p2S k)
  · rw [sort2_of_le (le_of_lt (p2_order_false k hy))]
    have := p2_key_val k y 1 j.succ
    simp only [key] at this
    rw [this]; simp [p2Low, swapB, hy]
  · rw [sort2_of_gt (p2_order_true k hy)]
    have := p2_key_val k y 0 j.succ
    simp only [key] at this
    simp only [Equiv.swap_apply_right]
    rw [this]; simp [p2Low, swapB, hy]

/-- Output positions of the swapped bits. -/
def p2Sel (k : ℕ) : Fin (k + k) → Fin (2 * (k + 1)) :=
  Fin.addCases (fun j => pos 0 j.succ) (fun j => pos 1 j.succ)

/-- **PLACE for two keys needs `3k` gates at width `k + 1`.** -/
theorem place2_lower {k : ℕ}
    (C : Circuit (fullSignature 2 Bool) (2 * (k + 1) + 2 * 1) (2 * (k + 1)))
    (hC : IsPlace 1 C) : 3 * k ≤ C.size := by
  have he : ∀ p, Triv (fun y : Fin (1 + 2 * k) → Bool => p2E k y p) := by
    intro p
    refine Fin.addCases (fun q => ?_) (fun q => ?_) p
    · simp only [p2E, Fin.addCases_left]
      generalize (finProdFinEquiv.symm q).1 = i
      generalize (finProdFinEquiv.symm q).2 = l
      refine Fin.cases ?_ (fun l' => ?_) l
      · simp only [p2Low, Fin.cases_zero]
        split_ifs
        · exact atom_triv (Or.inr ⟨_, rfl⟩)
        · exact Or.inr ⟨p2S k, true, by funext y; simp⟩
      · simp only [p2Low, Fin.cases_succ]
        split_ifs
        · exact atom_triv (Or.inr ⟨_, rfl⟩)
        · exact atom_triv (Or.inr ⟨_, rfl⟩)
    · simp only [p2E, Fin.addCases_right]
      split_ifs
      · exact atom_triv (Or.inr ⟨_, rfl⟩)
      · exact Or.inr ⟨p2S k, true, by funext y; simp⟩
  have hA : ∀ j : Fin k, (fun y => C.eval B2 (p2E k y) (p2Sel k (Fin.castAdd k j))) =
      swapA (p2S k) p2U p2V j := by
    intro j; funext y; simp only [p2Sel, Fin.addCases_left]; exact p2_outA hC y j
  have hB : ∀ j : Fin k, (fun y => C.eval B2 (p2E k y) (p2Sel k (Fin.natAdd k j))) =
      swapB (p2S k) p2U p2V j := by
    intro j; funext y; simp only [p2Sel, Fin.addCases_right]; exact p2_outB hC y j
  have hnt : ∀ q, ¬Triv (fun y => C.eval B2 (p2E k y) (p2Sel k q)) := by
    intro q
    refine Fin.addCases (fun j => ?_) (fun j => ?_) q
    · rw [hA]; exact swapA_not_triv (p2_swapVars k) j
    · rw [hB]; exact swapB_not_triv (p2_swapVars k) j
  obtain ⟨C', hsz, hev⟩ := place2_restrict_circuit (p2E k) he C (p2Sel k) hnt
  have hb := swap_family_bound (p2_swapVars k) Finset.univ (gateSet C'.program B2)
    (sl_gateSet C'.program B2 (fanInAtMost_two_full C'.program))
    (fun j _ => ⟨by
        have h := isWire_wireFunction C'.program B2 (C'.outputs (Fin.castAdd k j))
        have e : (fun y => C'.eval B2 y (Fin.castAdd k j)) = swapA (p2S k) p2U p2V j := by
          funext y; rw [hev, ← hA j]
        rw [← e]; exact h, by
        have h := isWire_wireFunction C'.program B2 (C'.outputs (Fin.natAdd k j))
        have e : (fun y => C'.eval B2 y (Fin.natAdd k j)) = swapB (p2S k) p2U p2V j := by
          funext y; rw [hev, ← hB j]
        rw [← e]; exact h⟩)
  have hc : (gateSet C'.program B2).card ≤ C'.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C'.size)))
      (f := fun j => C'.program.gateFunction B2 j))
  rw [Finset.card_univ, Fintype.card_fin] at hb
  have := (N_le_card (gateSet C'.program B2))
  omega

/-- Width form: any PLACE circuit for two `w`-bit keys has at least `3 * (w - 1)` gates. -/
theorem place2_lower_width {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w + 2 * 1) (2 * w)) (hC : IsPlace 1 C) :
    3 * (w - 1) ≤ C.size := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simpa using place2_lower C hC

/-- **OPEN.** The upper bound is tight: every PLACE circuit for two `w`-bit keys with one advice
bit per key has at least `4 * w - 2` gates. -/
def Place2LowerOpen : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ C : Circuit (fullSignature 2 Bool) (2 * w + 2 * 1) (2 * w),
    IsPlace 1 C → 4 * w - 2 ≤ C.size

end SortVsCheck
