module

public import SortVsCheck.TwoKey

/-!
# Sorting two 2-bit keys needs at least 7 gates (class count)
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Boolean helpers -/

def sel4 (a b c d : Bool) : Fin 4 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d

def sel5 (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

def sel6 (a b c d e f : Bool) : Fin 6 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

def mk2 (g00 g01 g10 g11 : Bool) (x y : Bool) : Bool :=
  bif x then (bif y then g11 else g10) else (bif y then g01 else g00)

theorem mk2_eta (G : Bool → Bool → Bool) (x y : Bool) :
    mk2 (G false false) (G false true) (G true false) (G true true) x y = G x y := by
  cases x <;> cases y <;> rfl

/-- A Boolean function of four bits, as a function on `Fin 4 → Bool`. -/
def ofB (W : Bool → Bool → Bool → Bool → Bool) : BF 4 := fun z => W (z 0) (z 1) (z 2) (z 3)

theorem ofB_sel4 (W : Bool → Bool → Bool → Bool → Bool) (a b c d : Bool) :
    ofB W (sel4 a b c d) = W a b c d := rfl

/-- `W` depends on at most two of its four arguments. -/
def TwoVar (W : Bool → Bool → Bool → Bool → Bool) : Prop :=
  ∃ (p r : Fin 4) (g00 g01 g10 g11 : Bool), ∀ a b c d,
    W a b c d = mk2 g00 g01 g10 g11 (sel4 a b c d p) (sel4 a b c d r)

theorem sel4_eq (a b c d : Bool) (i : Fin 4) : sel4 a b c d i = (sel4 a b c d) i := rfl

theorem triv_twoVar {W : Bool → Bool → Bool → Bool → Bool} (h : Triv (ofB W)) : TwoVar W := by
  rcases h with ⟨b, hb⟩ | ⟨i, b, hb⟩
  · refine ⟨0, 0, b, b, b, b, fun x y z w => ?_⟩
    have := congrFun hb (sel4 x y z w)
    rw [ofB_sel4] at this
    rw [this]; cases (sel4 x y z w 0) <;> rfl
  · refine ⟨i, i, xor b false, xor b false, xor b true, xor b true, fun x y z w => ?_⟩
    have := congrFun hb (sel4 x y z w)
    rw [ofB_sel4] at this
    rw [this]; cases (sel4 x y z w i) <;> rfl


/-- The finite check: `W` and `Q` cannot both be built (in this order) from a two-variable gate. -/
def Check (w q : Bool → Bool → Bool → Bool → Bool) : Prop :=
  ∀ (p r : Fin 4), p < r → ∀ (c00 c01 c10 c11 g00 g01 g10 g11 : Bool) (i1 i2 : Fin 5),
    (∃ a b c d : Bool, w a b c d ≠ mk2 g00 g01 g10 g11
        (sel5 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) i1)
        (sel5 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) i2)) ∨
    ∀ (h00 h01 h10 h11 : Bool) (j1 j2 : Fin 6),
      ∃ a b c d : Bool, q a b c d ≠ mk2 h00 h01 h10 h11
        (sel6 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) (w a b c d) j1)
        (sel6 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) (w a b c d) j2)

/-! ### Counting four classes -/

theorem four_le_N_of {T : Finset (BF 4)} {a b c d : BF 4} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hd : d ∈ T) (haT : ¬Triv a) (hbT : ¬Triv b) (hcT : ¬Triv c) (hdT : ¬Triv d)
    (hab : norm a ≠ norm b) (hac : norm a ≠ norm c) (had : norm a ≠ norm d)
    (hbc : norm b ≠ norm c) (hbd : norm b ≠ norm d) (hcd : norm c ≠ norm d) : 4 ≤ N T := by
  have sub : ({norm a, norm b, norm c, norm d} : Finset (BF 4)) ⊆
      (T.image norm).filter (fun f => ¬Triv f) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_image]
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨⟨a, ha, rfl⟩, by rwa [triv_norm]⟩
    · exact ⟨⟨b, hb, rfl⟩, by rwa [triv_norm]⟩
    · exact ⟨⟨c, hc, rfl⟩, by rwa [triv_norm]⟩
    · exact ⟨⟨d, hd, rfl⟩, by rwa [triv_norm]⟩
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd] at this
  exact this

/-- A wire over `S` whose non-trivial members are `±c` or `±w` is a function of the four input
bits, `c` and `w`, through a unary function. -/
theorem wire_shape {S : Finset (BF 4)} {c w : BF 4}
    (hS : ∀ h ∈ S, ¬Triv h → h = c ∨ h = (fun z => !c z) ∨ h = w ∨ h = (fun z => !w z))
    {u : BF 4} (hu : IsWire S u) :
    ∃ (φ : Bool → Bool) (k : Fin 6), ∀ z, u z = φ (sel6 (z 0) (z 1) (z 2) (z 3) (c z) (w z) k) := by
  by_cases hT : Triv u
  · rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
    · exact ⟨fun _ => b, 0, fun z => rfl⟩
    · refine ⟨xor b, ⟨i.val, by omega⟩, fun z => ?_⟩
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
  · have hu' : u ∈ S := hu.resolve_left fun ha => hT (atom_triv ha)
    rcases hS u hu' hT with rfl | rfl | rfl | rfl
    · exact ⟨id, 4, fun z => rfl⟩
    · exact ⟨fun x => !x, 4, fun z => rfl⟩
    · exact ⟨id, 5, fun z => rfl⟩
    · exact ⟨fun x => !x, 5, fun z => rfl⟩


theorem sel5_of_sel6 (k : Fin 6) :
    ∃ k' : Fin 5, ∀ a b c d e : Bool, sel6 a b c d e e k = sel5 a b c d e k' := by
  match k with
  | 0 => exact ⟨0, fun _ _ _ _ _ => rfl⟩
  | 1 => exact ⟨1, fun _ _ _ _ _ => rfl⟩
  | 2 => exact ⟨2, fun _ _ _ _ _ => rfl⟩
  | 3 => exact ⟨3, fun _ _ _ _ _ => rfl⟩
  | 4 => exact ⟨4, fun _ _ _ _ _ => rfl⟩
  | 5 => exact ⟨4, fun _ _ _ _ _ => rfl⟩

theorem xor_neg_of_norm {f g : BF 4} (h : norm f = norm g) :
    ∃ neg : Bool, ∀ z, g z = xor neg (f z) := by
  rcases norm_eq_cases h with h | h
  · exact ⟨false, fun z => by rw [h]; simp⟩
  · exact ⟨true, fun z => by rw [h]; simp⟩

/-- One side of the finite analysis. -/
theorem stage {T : Finset (BF 4)} (hT : SL T) (W Q : Bool → Bool → Bool → Bool → Bool)
    (c : BF 4) (p r : Fin 4) (hpr : p < r) (c00 c01 c10 c11 : Bool)
    (hc : ∀ z, c z = mk2 c00 c01 c10 c11 (z p) (z r))
    (hQmem : ofB Q ∈ T)
    (hcl : ∀ h ∈ T, ¬Triv h → norm h = norm (ofB W) ∨ norm h = norm (ofB Q) ∨ norm h = norm c)
    (hcheck : Check W Q)
    {S0 : Finset (BF 4)} (hS0 : S0 ⊆ T) {op : Bool → Bool → Bool} {u v : BF 4}
    (hu : IsWire S0 u) (hv : IsWire S0 v)
    (hS0cl : ∀ h ∈ S0, ¬(norm h = norm (ofB W) ∨ norm h = norm (ofB Q)))
    (hwc : norm (fun z => op (u z) (v z)) = norm (ofB W)) : False := by
  -- the first gate in the class of `W`
  have h1 : ∀ h ∈ S0, ¬Triv h → h = c ∨ h = (fun z => !c z) ∨ h = c ∨ h = (fun z => !c z) := by
    intro h hh hT'
    have h2 := hS0cl h hh
    have h3 : norm h = norm c := by
      rcases hcl h (hS0 hh) hT' with h | h | h
      · exact absurd (Or.inl h) h2
      · exact absurd (Or.inr h) h2
      · exact h
    rcases norm_eq_cases h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨φ1, k1, e1⟩ := wire_shape (w := c) h1 hu
  obtain ⟨φ2, k2, e2⟩ := wire_shape (w := c) h1 hv
  obtain ⟨k1', hk1⟩ := sel5_of_sel6 k1
  obtain ⟨k2', hk2⟩ := sel5_of_sel6 k2
  obtain ⟨neg, hneg⟩ := xor_neg_of_norm hwc
  set G1 : Bool → Bool → Bool := fun x y => xor neg (op (φ1 x) (φ2 y)) with hG1
  have eqW : ∀ z, ofB W z = G1 (sel5 (z 0) (z 1) (z 2) (z 3) (c z) k1')
      (sel5 (z 0) (z 1) (z 2) (z 3) (c z) k2') := by
    intro z
    rw [hneg z, ← hk1, ← hk2]
    simp only [hG1]
    rw [← e1 z, ← e2 z]
  -- the first gate in the class of `Q`
  obtain ⟨S0', op', u', v', hsub', hu', hv', hall', hq, hqc⟩ :=
    sl_first hT (fun h => norm h = norm (ofB Q)) ⟨ofB Q, hQmem, rfl⟩
  have h2 : ∀ h ∈ S0', ¬Triv h → h = c ∨ h = (fun z => !c z) ∨ h = ofB W ∨
      h = (fun z => !ofB W z) := by
    intro h hh hT'
    have hn := hall' h hh
    rcases hcl h (hsub' hh) hT' with h3 | h3 | h3
    · rcases norm_eq_cases h3 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h3 hn
    · rcases norm_eq_cases h3 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  obtain ⟨φ3, k3, e3⟩ := wire_shape h2 hu'
  obtain ⟨φ4, k4, e4⟩ := wire_shape h2 hv'
  obtain ⟨neg', hneg'⟩ := xor_neg_of_norm hqc
  set G2 : Bool → Bool → Bool := fun x y => xor neg' (op' (φ3 x) (φ4 y)) with hG2
  have eqQ : ∀ z, ofB Q z = G2 (sel6 (z 0) (z 1) (z 2) (z 3) (c z) (ofB W z) k3)
      (sel6 (z 0) (z 1) (z 2) (z 3) (c z) (ofB W z) k4) := by
    intro z
    rw [hneg' z]
    simp only [hG2]
    rw [← e3 z, ← e4 z]
  rcases hcheck p r hpr c00 c01 c10 c11 (G1 false false) (G1 false true) (G1 true false)
    (G1 true true) k1' k2' with ⟨a, b, c', d, hne⟩ | hall
  · apply hne
    have := eqW (sel4 a b c' d)
    rw [hc] at this
    rw [ofB_sel4] at this
    rw [this, mk2_eta]
    rfl
  · obtain ⟨a, b, c', d, hne⟩ := hall (G2 false false) (G2 false true) (G2 true false)
      (G2 true true) k3 k4
    apply hne
    have := eqQ (sel4 a b c' d)
    rw [hc, ofB_sel4, ofB_sel4] at this
    rw [this, mk2_eta]
    rfl


theorem twoVar_of_eq {W : Bool → Bool → Bool → Bool → Bool} {p r : Fin 4}
    {c00 c01 c10 c11 neg : Bool}
    (h : ∀ z, ofB W z = xor neg (mk2 c00 c01 c10 c11 (z p) (z r))) : TwoVar W := by
  refine ⟨p, r, xor neg c00, xor neg c01, xor neg c10, xor neg c11, fun a b c d => ?_⟩
  have := h (sel4 a b c d)
  rw [ofB_sel4] at this
  rw [this]
  generalize sel4 a b c d p = x
  generalize sel4 a b c d r = y
  cases x <;> cases y <;> simp [mk2]

theorem four_le_N {T : Finset (BF 4)} (hT : SL T) (W Q : Bool → Bool → Bool → Bool → Bool)
    (hW : ofB W ∈ T) (hQ : ofB Q ∈ T) (hne : norm (ofB W) ≠ norm (ofB Q))
    (hW2 : ¬TwoVar W) (hQ2 : ¬TwoVar Q) (hc1 : Check W Q) (hc2 : Check Q W) : 4 ≤ N T := by
  by_contra hlt
  have hWT : ¬Triv (ofB W) := fun h => hW2 (triv_twoVar h)
  have hQT : ¬Triv (ofB Q) := fun h => hQ2 (triv_twoVar h)
  -- the first non-trivial gate is a two-variable function `c`
  obtain ⟨S00, op, u, v, hsub, hu, hv, hall, hcT, hcN⟩ :=
    sl_first hT (fun h => ¬Triv h) ⟨ofB W, hW, hWT⟩
  have hut : Triv u := hu.elim atom_triv fun m => by_contra fun h => hall u m h
  have hvt : Triv v := hv.elim atom_triv fun m => by_contra fun h => hall v m h
  obtain ⟨x, y, G, hxy, hcG⟩ := two_var op hut hvt hcN
  set c : BF 4 := fun z => op (u z) (v z) with hcdef
  obtain ⟨p, r, hpr, c00, c01, c10, c11, hc⟩ : ∃ p r : Fin 4, p < r ∧ ∃ c00 c01 c10 c11 : Bool,
      ∀ z, c z = mk2 c00 c01 c10 c11 (z p) (z r) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨x, y, h, G false false, G false true, G true false, G true true, fun z => ?_⟩
      rw [mk2_eta]; exact congrFun hcG z
    · refine ⟨y, x, h, G false false, G true false, G false true, G true true, fun z => ?_⟩
      rw [show mk2 (G false false) (G true false) (G false true) (G true true) (z y) (z x) =
        (fun a b => G b a) (z y) (z x) from mk2_eta (fun a b => G b a) (z y) (z x)]
      exact congrFun hcG z
  have hcTriv : ¬Triv c := hcN
  -- `c` is different from both targets
  have hcW : norm c ≠ norm (ofB W) := by
    intro h
    obtain ⟨neg, hn⟩ := xor_neg_of_norm h
    exact hW2 (twoVar_of_eq (neg := neg) (fun z => by rw [hn z, hc z]))
  have hcQ : norm c ≠ norm (ofB Q) := by
    intro h
    obtain ⟨neg, hn⟩ := xor_neg_of_norm h
    exact hQ2 (twoVar_of_eq (neg := neg) (fun z => by rw [hn z, hc z]))
  have hcl : ∀ h ∈ T, ¬Triv h → norm h = norm (ofB W) ∨ norm h = norm (ofB Q) ∨ norm h = norm c := by
    intro h hh hhT
    by_contra hn
    push Not at hn
    have := four_le_N_of hW hQ hcT hh hWT hQT hcTriv hhT hne hcW.symm hn.1.symm hcQ.symm
      hn.2.1.symm hn.2.2.symm
    omega
  have hcT' : c ∈ T := hcT
  obtain ⟨S0, op0, u0, v0, hS0, hu0, hv0, hall0, hm0, hP0⟩ :=
    sl_first hT (fun h => norm h = norm (ofB W) ∨ norm h = norm (ofB Q)) ⟨ofB W, hW, Or.inl rfl⟩
  rcases hP0 with h | h
  · exact stage hT W Q c p r hpr c00 c01 c10 c11 hc hQ hcl hc1 hS0 hu0 hv0 hall0 h
  · refine stage hT Q W c p r hpr c00 c01 c10 c11 hc hW ?_ hc2 hS0 hu0 hv0 ?_ h
    · intro h hh hT'
      rcases hcl h hh hT' with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · intro h hh hh'
      exact hall0 h hh hh'.symm


theorem norm_ne_of {W Q : Bool → Bool → Bool → Bool → Bool}
    (h1 : ∃ a b c d, W a b c d ≠ Q a b c d) (h2 : ∃ a b c d, W a b c d ≠ !Q a b c d) :
    norm (ofB W) ≠ norm (ofB Q) := by
  intro h
  obtain ⟨a, b, c, d, hh⟩ := h1
  obtain ⟨a', b', c', d', hh'⟩ := h2
  rcases norm_eq_cases h with h | h
  · exact hh (congrFun h (sel4 a b c d))
  · exact hh' (congrFun h (sel4 a' b' c' d'))

/-- Minimum, second bit, with `a0 := 0`. -/
def F1 : Bool → Bool → Bool → Bool → Bool := fun _ b c d => b && (d || c)
def G1 : Bool → Bool → Bool → Bool → Bool := fun _ b c d => d || (b && !c)
/-- With `b0 := 0`. -/
def F2 : Bool → Bool → Bool → Bool → Bool := fun a b _ d => d && (b || a)
def G2 : Bool → Bool → Bool → Bool → Bool := fun a b _ d => b || (d && !a)

theorem F1_not : ¬TwoVar F1 := by unfold TwoVar F1 sel4 mk2; decide +kernel
theorem G1_not : ¬TwoVar G1 := by unfold TwoVar G1 sel4 mk2; decide +kernel
theorem F2_not : ¬TwoVar F2 := by unfold TwoVar F2 sel4 mk2; decide +kernel
theorem G2_not : ¬TwoVar G2 := by unfold TwoVar G2 sel4 mk2; decide +kernel

theorem FG1_ne : norm (ofB F1) ≠ norm (ofB G1) :=
  norm_ne_of (by unfold F1 G1; decide +kernel) (by unfold F1 G1; decide +kernel)
theorem FG2_ne : norm (ofB F2) ≠ norm (ofB G2) :=
  norm_ne_of (by unfold F2 G2; decide +kernel) (by unfold F2 G2; decide +kernel)

theorem check_F1G1 : Check F1 G1 := by
  unfold Check F1 G1 sel4 sel5 sel6 mk2; decide +kernel

theorem check_G1F1 : Check G1 F1 := by
  unfold Check F1 G1 sel4 sel5 sel6 mk2; decide +kernel

theorem check_F2G2 : Check F2 G2 := by
  unfold Check F2 G2 sel4 sel5 sel6 mk2; decide +kernel

theorem check_G2F2 : Check G2 F2 := by
  unfold Check F2 G2 sel4 sel5 sel6 mk2; decide +kernel

theorem mem_of_wire {S : Finset (BF 4)} {W : Bool → Bool → Bool → Bool → Bool}
    (h : IsWire S (ofB W)) (hW : ¬TwoVar W) : ofB W ∈ S :=
  h.resolve_left fun a => hW (triv_twoVar (atom_triv a))

theorem r_min_a0 : ∀ z : Fin (2 * 2) → Bool,
    sort2 2 (upd (pos 0 0) false z) (pos 0 1) = F1 (z 0) (z 1) (z 2) (z 3) := by
  decide +kernel
theorem r_max_a0 : ∀ z : Fin (2 * 2) → Bool,
    sort2 2 (upd (pos 0 0) false z) (pos 1 1) = G1 (z 0) (z 1) (z 2) (z 3) := by
  decide +kernel
theorem r_min_b0 : ∀ z : Fin (2 * 2) → Bool,
    sort2 2 (upd (pos 1 0) false z) (pos 0 1) = F2 (z 0) (z 1) (z 2) (z 3) := by
  decide +kernel
theorem r_max_b0 : ∀ z : Fin (2 * 2) → Bool,
    sort2 2 (upd (pos 1 0) false z) (pos 1 1) = G2 (z 0) (z 1) (z 2) (z 3) := by
  decide +kernel

theorem top_min : ∀ z : Fin (2 * 2) → Bool,
    sort2 2 z (pos 0 0) = (z (pos 0 0) && z (pos 1 0)) := by decide +kernel
theorem top_max : ∀ z : Fin (2 * 2) → Bool,
    sort2 2 z (pos 1 0) = (z (pos 0 0) || z (pos 1 0)) := by decide +kernel

theorem min1_not_sym :
    ¬Sym2 (pos 0 0 : Fin (2 * 2)) (pos 1 0) (fun z => sort2 2 z (pos 0 1)) := by
  unfold Sym2; decide +kernel


/-- **Two 2-bit keys: at least seven classes.** -/
theorem sort22_N (S : Finset (BF (2 * 2))) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 2 z p)) : 7 ≤ N S := by
  have hxy : (pos 0 0 : Fin (2 * 2)) ≠ pos 1 0 := by decide +kernel
  have hm : (fun z : Fin (2 * 2) → Bool => z (pos 0 0) && z (pos 1 0)) ∈ S := by
    have := hW (pos 0 0)
    rw [funext top_min] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  have hM : (fun z : Fin (2 * 2) → Bool => z (pos 0 0) || z (pos 1 0)) ∈ S := by
    have := hW (pos 1 0)
    rw [funext top_max] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  set o : BF (2 * 2) := fun z => sort2 2 z (pos 0 1) with ho
  have hoT : ¬Triv o := by
    intro hT
    have := triv_cmp (upd (pos 0 0) false) (upd_atom (pos 0 0) false) hT
    have e : precomp (upd (pos 0 0) false) o = ofB F1 := funext r_min_a0
    rw [e] at this
    exact F1_not (triv_twoVar this)
  have hoS : o ∈ S := (hW (pos 0 1)).resolve_left fun h => hoT (atom_triv h)
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (Sym2 (pos 0 0) (pos 1 0)) (fun _ _ => rfl) sym2_op ⟨o, hoS, hoT, min1_not_sym⟩
  have ht' : t = pos 0 0 ∨ t = pos 1 0 := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap (pos 0 0) (pos 1 0) t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  have hA := stepA hxy ht' hm hM hg hgT hgP (hgc false)
  have hS' := sl_cmp _ (upd_atom t false) hS
  have hW' : ∀ p, IsWire (S.image (precomp (upd t false))) (precomp (upd t false)
      (fun z => sort2 2 z p)) := fun p => isWire_cmp _ (upd_atom t false) (hW p)
  rcases ht' with rfl | rfl
  · have e1 : precomp (upd (pos 0 0) false) (fun z => sort2 2 z (pos 0 1)) = ofB F1 :=
      funext r_min_a0
    have e2 : precomp (upd (pos 0 0) false) (fun z => sort2 2 z (pos 1 1)) = ofB G1 :=
      funext r_max_a0
    have h1 := hW' (pos 0 1)
    have h2 := hW' (pos 1 1)
    rw [e1] at h1
    rw [e2] at h2
    have := four_le_N hS' F1 G1 (mem_of_wire h1 F1_not) (mem_of_wire h2 G1_not) FG1_ne F1_not
      G1_not check_F1G1 check_G1F1
    omega
  · have e1 : precomp (upd (pos 1 0) false) (fun z => sort2 2 z (pos 0 1)) = ofB F2 :=
      funext r_min_b0
    have e2 : precomp (upd (pos 1 0) false) (fun z => sort2 2 z (pos 1 1)) = ofB G2 :=
      funext r_max_b0
    have h1 := hW' (pos 0 1)
    have h2 := hW' (pos 1 1)
    rw [e1] at h1
    rw [e2] at h2
    have := four_le_N hS' F2 G2 (mem_of_wire h1 F2_not) (mem_of_wire h2 G2_not) FG2_ne F2_not
      G2_not check_F2G2 check_G2F2
    omega


/-- **Sorting two 2-bit keys needs at least 7 gates** in `B₂`. -/
theorem sort22_ge_seven (C : Circuit (fullSignature 2 Bool) (2 * 2) (2 * 2)) (h : Sorts B2 C) :
    7 ≤ C.size := by
  have hb := sort22_N (gateSet C.program B2) (sl_gateSet C.program B2 (fanInAtMost_two_full C.program))
    (by
      intro p
      have e : (fun z => sort2 2 z p) = C.program.wireFunction B2 (C.outputs p) := by
        funext z
        rw [← h.eval_eq_sort2 z]
        rfl
      rw [e]
      exact isWire_wireFunction _ _ _)
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  exact hb.trans ((N_le_card _).trans hc)

end SortVsCheck
