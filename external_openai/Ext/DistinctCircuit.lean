import OAI.LinearAlgebra.MatrixExponent.Diagram.Permute

namespace Ext
open OAI.LinearAlgebra.MatrixExponent
open scoped Classical

theorem bits_pair_inl (a b : Wire) (x : Val (.pair a b)) (i : slots a) :
    bits (.pair a b) x (Sum.inl i) = bits a x.1 i := rfl
theorem bits_pair_inr (a b : Wire) (x : Val (.pair a b)) (i : slots b) :
    bits (.pair a b) x (Sum.inr i) = bits b x.2 i := rfl

def bitsW : ℕ → Wire
  | 0 => .unit
  | n + 1 => .pair .bit (bitsW n)

theorem wd_bitsW (n : ℕ) : wd (bitsW n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsW, wd, ih, add_comm]

theorem exists_wire (α : Type) [Finite α] : ∃ B : Wire, Nonempty (α ≃ slots B) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨bitsW n, ⟨e.trans (Fintype.equivOfCardEq ?_)⟩⟩
  simp [card_slots, wd_bitsW]

/-- `Net` with a rewritten tensor. -/
theorem netCongr {F : Type} [Field F] {a b : Wire} {k k' : Val a → Val b → F} {m : ℕ}
    (h : Net F a b k m) (e : ∀ x y, k x y = k' x y) : Net F a b k' m := by
  have : k = k' := funext fun x => funext fun y => e x y
  exact this ▸ h

/-- State: a network from `X` whose output slots are labelled by `L`, with graph tensor of the
valuation `val`. -/
def St (F : Type) [Field F] (X : Wire) (L : Type) (val : Val X → L → Bool) (m : ℕ) : Prop :=
  ∃ (B : Wire) (pos : L ≃ slots B) (v : ℕ), v ≤ m ∧
    Net F X B (fun x y => if ∀ l, bits B y (pos l) = val x l then 1 else 0) v

theorem St.relabel {F : Type} [Field F] {X : Wire} {L L' : Type} {val : Val X → L → Bool} {m : ℕ}
    (h : St F X L val m) (φ : L ≃ L') : St F X L' (fun x l' => val x (φ.symm l')) m := by
  obtain ⟨B, pos, v, hv, hn⟩ := h
  refine ⟨B, φ.symm.trans pos, v, hv, netCongr hn fun x y => ?_⟩
  have : (∀ l, bits B y (pos l) = val x l) ↔
      ∀ l', bits B y ((φ.symm.trans pos) l') = val x (φ.symm l') :=
    Equiv.forall_congr_left (p := fun l => bits B y (pos l) = val x l) φ
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)


theorem St.local {F : Type} [Field F] {X : Wire} {D Cl E : Type} {val : Val X → D ⊕ Cl → Bool}
    {m : ℕ} (hS : St F X (D ⊕ Cl) val m) (c e : Wire) (ec : Cl ≃ slots c) (ee : E ≃ slots e)
    (hw : wd c + wd e ≤ 3) (h : (Cl → Bool) → (E → Bool)) :
    St F X (D ⊕ E) (fun x => Sum.elim (fun d => val x (Sum.inl d))
        (fun j => h (fun k => val x (Sum.inr k)) j)) (m + 1) := by
  obtain ⟨B, pos, v0, hv0, hn⟩ := hS
  let kV : Val c → Val e → F := fun u w =>
    if ∀ j, bits e w (ee j) = h (fun k => bits c u (ec k)) j then 1 else 0
  have hv : Net F c e kV 1 := Net.table c e kV hw
  have hp := hn.par hv
  haveI : Finite D := Finite.of_injective (fun d => pos (Sum.inl d))
    (fun a b hab => by simpa using pos.injective hab)
  haveI : Finite E := Finite.of_equiv (slots e) ee.symm
  obtain ⟨B', ⟨ν⟩⟩ := exists_wire (D ⊕ E)
  let ε : slots (.pair B e) ≃ slots (.pair B' c) :=
    ((pos.symm.sumCongr ee.symm).trans
      (((Equiv.sumAssoc D Cl E).trans ((Equiv.refl D).sumCongr (Equiv.sumComm Cl E))).trans
        (Equiv.sumAssoc D E Cl).symm)).trans (ν.sumCongr ec)
  have e1 : ∀ d, ε (Sum.inl (pos (Sum.inl d))) = Sum.inl (ν (Sum.inl d)) := fun d => by
    simp [ε]
  have e2 : ∀ k, ε (Sum.inl (pos (Sum.inr k))) = Sum.inr (ec k) := fun k => by
    simp [ε]
  have e3 : ∀ j, ε (Sum.inr (ee j)) = Sum.inl (ν (Sum.inr j)) := fun j => by
    simp [ε]
  have ht := (hp.post (rewire_reindex ε)).trace
  refine ⟨B', ν, v0 + 1, by omega, netCongr ht fun x y => ?_⟩
  have hA1 : ∀ d z, bits B (reindex ε (y, z)).1 (pos (Sum.inl d)) = bits B' y (ν (Sum.inl d)) :=
    fun d z => by
      have := bits_reindex ε (y, z) (Sum.inl (pos (Sum.inl d)))
      rw [e1] at this
      exact this
  have hA2 : ∀ k z, bits B (reindex ε (y, z)).1 (pos (Sum.inr k)) = bits c z (ec k) :=
    fun k z => by
      have := bits_reindex ε (y, z) (Sum.inl (pos (Sum.inr k)))
      rw [e2] at this
      exact this
  have hB : ∀ j z, bits e (reindex ε (y, z)).2 (ee j) = bits B' y (ν (Sum.inr j)) :=
    fun j z => by
      have := bits_reindex ε (y, z) (Sum.inr (ee j))
      rw [e3] at this
      exact this
  let z0 : Val c := (bits c).symm (fun s => val x (Sum.inr (ec.symm s)))
  have hz0b : ∀ k, bits c z0 (ec k) = val x (Sum.inr k) := fun k => by simp [z0]
  have hA : ∀ z, (∀ l, bits B (reindex ε (y, z)).1 (pos l) = val x l) ↔
      ((∀ d, bits B' y (ν (Sum.inl d)) = val x (Sum.inl d)) ∧ z = z0) := by
    intro z
    rw [Sum.forall]
    simp only [hA1, hA2]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      apply (bits c).injective
      funext s
      obtain ⟨k, rfl⟩ := ec.surjective s
      rw [h2, hz0b]
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, fun k => hz0b k⟩
  have hQ : (∀ l, bits B' y (ν l) = Sum.elim (fun d => val x (Sum.inl d))
        (fun j => h (fun k => val x (Sum.inr k)) j) l) ↔
      ((∀ d, bits B' y (ν (Sum.inl d)) = val x (Sum.inl d)) ∧
        ∀ j, bits B' y (ν (Sum.inr j)) = h (fun k => val x (Sum.inr k)) j) := by
    rw [Sum.forall]
    simp
  simp only [kV, hA, hB, hQ]
  by_cases hAd : ∀ d, bits B' y (ν (Sum.inl d)) = val x (Sum.inl d)
  · simp only [hAd, implies_true, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hz0b]
  · simp [hAd]

theorem St.congr {F : Type} [Field F] {X : Wire} {L : Type} {val val' : Val X → L → Bool}
    {m : ℕ} (h : St F X L val m) (e : ∀ x l, val x l = val' x l) : St F X L val' m := by
  have : val = val' := funext fun x => funext fun l => e x l
  exact this ▸ h

theorem St.dup {F : Type} [Field F] {X : Wire} {L : Type} {val : Val X → L → Bool} {m : ℕ}
    (h : St F X L val m) (l0 : L) :
    St F X (L ⊕ Unit) (fun x => Sum.elim (val x) (fun _ => val x l0)) (m + 1) := by
  let u : {a : L // a = l0} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨l0, rfl⟩, fun a => Subtype.ext a.2.symm, fun _ => rfl⟩
  let φ : L ≃ {a : L // ¬ a = l0} ⊕ Unit :=
    ((Equiv.sumCompl (fun a : L => a = l0)).symm.trans (Equiv.sumComm _ _)).trans
      ((Equiv.refl _).sumCongr u)
  have h1 := (h.relabel φ).local (Cl := Unit) (E := Unit ⊕ Unit) .bit (.pair .bit .bit)
    (Equiv.refl _) (Equiv.refl _) (by decide) (fun t _ => t ())
  have h2 := h1.relabel (Equiv.sumAssoc {a : L // ¬ a = l0} Unit Unit).symm
  have h3 := h2.relabel (φ.symm.sumCongr (Equiv.refl Unit))
  refine h3.congr fun x l' => ?_
  have hφ : φ l0 = Sum.inr () := by simp [φ, u]
  rcases l' with l | _
  · rcases hr : φ l with d | t
    · simp [hr]
      rw [← hr, φ.symm_apply_apply]
    · simp [hr]
      rw [← hr, φ.symm_apply_apply]
  · simp
    rw [← hφ, φ.symm_apply_apply]

theorem St.gate2 {F : Type} [Field F] {X : Wire} {L : Type} {val : Val X → L → Bool} {m : ℕ}
    (h : St F X L val m) (a b : L) (f : Bool → Bool → Bool) :
    St F X (L ⊕ Unit) (fun x => Sum.elim (val x) (fun _ => f (val x a) (val x b))) (m + 3) := by
  have h1 := (h.dup a).dup (Sum.inl b)
  have h2 := h1.relabel (Equiv.sumAssoc L Unit Unit)
  have h3 := h2.local (D := L) (Cl := Unit ⊕ Unit) (E := Unit) (.pair .bit .bit) .bit
    (Equiv.refl _) (Equiv.refl _) (by decide)
    (fun t _ => f (t (Sum.inl ())) (t (Sum.inr ())))
  refine h3.congr fun x l' => ?_
  rcases l' with l | _
  · simp
  · simp

theorem St.const {F : Type} [Field F] {X : Wire} {L : Type} {val : Val X → L → Bool} {m : ℕ}
    (h : St F X L val m) (c : Bool) :
    St F X (L ⊕ Unit) (fun x => Sum.elim (val x) (fun _ => c)) (m + 1) := by
  have h1 := h.relabel (Equiv.sumEmpty L Empty).symm
  have h2 := h1.local (D := L) (Cl := Empty) (E := Unit) .unit .bit
    (Equiv.refl _) (Equiv.refl _) (by decide) (fun _ _ => c)
  refine h2.congr fun x l' => ?_
  rcases l' with l | _
  · simp
  · simp

theorem St.init (F : Type) [Field F] (X : Wire) :
    St F X (slots X) (fun x s => bits X x s) (wd X) := by
  obtain ⟨v, hv, hn⟩ := DNet.id F X
  refine ⟨X, Equiv.refl _, v, hv, netCongr hn fun x y => ?_⟩
  have : (x = y) ↔ ∀ s, bits X y ((Equiv.refl _) s) = bits X x s := by
    constructor
    · rintro rfl s; rfl
    · intro h
      apply (bits X).injective
      funext s
      exact (h s).symm
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

theorem St.mono {F : Type} [Field F] {X : Wire} {L : Type} {val : Val X → L → Bool} {m n : ℕ}
    (h : St F X L val m) (hmn : m ≤ n) : St F X L val n := by
  obtain ⟨B, pos, v, hv, hn⟩ := h
  exact ⟨B, pos, v, hv.trans hmn, hn⟩

/-! ## Boolean circuits (mirroring CSLib's `Circuit (fullSignature 2 Bool) N 1`) -/

/-- One gate reading wires `< n`: an arbitrary binary Boolean operation on two earlier wires
(CSLib `FullOp.fn` with arity 2), or a constant (CSLib `FullOp.con`, arity 0). -/
inductive BLine (n : ℕ) where
  | fn (f : Bool → Bool → Bool) (a b : Fin n)
  | con (c : Bool)

def BLine.eval {n : ℕ} : BLine n → (Fin n → Bool) → Bool
  | .fn f a b, v => f (v a) (v b)
  | .con c, _ => c

/-- Topologically ordered straight-line program with `s` gates over `N` inputs (CSLib `Program`).
Wires `0..N-1` are the inputs, wire `N+j` is the output of gate `j`. -/
inductive BProg (N : ℕ) : ℕ → Type where
  | empty : BProg N 0
  | gate {s : ℕ} : BProg N s → BLine (N + s) → BProg N (s + 1)

/-- Values of all wires (inputs, then gates), cf. CSLib `Program.trace`. -/
def BProg.eval {N : ℕ} : {s : ℕ} → BProg N s → (Fin N → Bool) → Fin (N + s) → Bool
  | _, .empty, x => x
  | _, .gate p l, x => Fin.snoc (α := fun _ => Bool) (p.eval x) (l.eval (p.eval x))

/-- A one-output `B₂` circuit (CSLib `Circuit (fullSignature 2 Bool) N 1`); `size` = #gates. -/
structure BCirc (N : ℕ) where
  size : ℕ
  prog : BProg N size
  out : Fin (N + size)

def BCirc.eval {N : ℕ} (C : BCirc N) (x : Fin N → Bool) : Bool := C.prog.eval x C.out

def sumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
  invFun i := if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  left_inv := by
    rintro (i | _)
    · simp
    · simp
  right_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
      simp [h, this]

theorem St.snoc {F : Type} [Field F] {X : Wire} {n : ℕ} {val : Val X → Fin n → Bool} {m : ℕ}
    {v : Val X → Bool}
    (h : St F X (Fin n ⊕ Unit) (fun x => Sum.elim (val x) (fun _ => v x)) m) :
    St F X (Fin (n + 1)) (fun x => Fin.snoc (α := fun _ => Bool) (val x) (v x)) m := by
  refine (h.relabel (sumUnitEquiv n)).congr fun x i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have : (sumUnitEquiv n).symm (Fin.last n) = Sum.inr () := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [this]
  · have : (sumUnitEquiv n).symm (Fin.castSucc j) = Sum.inl j := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [this]

theorem St.prog {F : Type} [Field F] {X : Wire} {N : ℕ} {valx : Val X → Fin N → Bool} {m0 : ℕ}
    (hX : St F X (Fin N) valx m0) : ∀ {s : ℕ} (p : BProg N s),
    St F X (Fin (N + s)) (fun x => p.eval (valx x)) (m0 + 3 * s)
  | _, .empty => hX
  | _, .gate p (.fn f a b) => by
    have h := ((St.prog hX p).gate2 a b f).snoc (v := fun x => f (p.eval (valx x) a) (p.eval (valx x) b))
    exact (h.mono (by omega))
  | _, .gate p (.con c) => by
    have h := ((St.prog hX p).const c).snoc (v := fun _ => c)
    exact (h.mono (by omega))

theorem prodNet (F : Type) [Field F] : ∀ (B : Wire) (t : slots B → Bool → F),
    Net F B .unit (fun y _ => ∏ i, t i (bits B y i)) (wd B)
  | .bit, t => by
    refine netCongr (Net.table .bit .unit (fun y _ => t () y) (by decide)) fun y _ => ?_
    simp
    rfl
  | .unit, t => by
    refine netCongr Net.empty fun y _ => ?_
    simp
  | .pair a b, t => by
    have h := ((prodNet F a (fun i => t (Sum.inl i))).par
      (prodNet F b (fun i => t (Sum.inr i)))).post (Rewire.unit' Wire.unit)
    refine netCongr h fun y _ => ?_
    rw [Fintype.prod_sum_type]
    rfl

theorem St.out {F : Type} [Field F] {X : Wire} {L : Type} [Fintype L] {val : Val X → L → Bool}
    {m : ℕ} (h : St F X L val m) (o : L) :
    ∃ v ≤ m + Fintype.card L,
      Net F X .unit (fun x _ => if val x o = true then 1 else 0) v := by
  obtain ⟨B, pos, v0, hv0, hn⟩ := h
  let t : slots B → Bool → F := fun s b => if s = pos o then (if b = true then 1 else 0) else 1
  have hp := prodNet F B t
  have hc := hn.comp hp
  have hcard : wd B = Fintype.card L := by
    rw [← card_slots]; exact (Fintype.card_congr pos).symm
  refine ⟨v0 + wd B, by omega, netCongr hc fun x z => ?_⟩
  let y0 : Val B := (bits B).symm (fun s => val x (pos.symm s))
  have hy0 : ∀ l, bits B y0 (pos l) = val x l := fun l => by simp [y0]
  have hiff : ∀ y, (∀ l, bits B y (pos l) = val x l) ↔ y = y0 := by
    intro y
    constructor
    · intro hy
      apply (bits B).injective
      funext s
      obtain ⟨l, rfl⟩ := pos.surjective s
      rw [hy, hy0]
    · rintro rfl l
      exact hy0 l
  simp only [hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hprod : ∏ i, t i (bits B y0 i) = ∏ l, t (pos l) (val x l) := by
    rw [← Equiv.prod_comp pos]
    simp only [hy0]
  rw [hprod, Finset.prod_eq_single o]
  · simp [t]
  · intro l _ hl
    simp [t, hl]
  · simp

end Ext
