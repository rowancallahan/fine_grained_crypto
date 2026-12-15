import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Hard

/-!
# Boolean circuits for element distinctness versus `OAI` trivalent networks

Circuit model `BCirc`/`BProg`/`BLine` mirrors CSLib `Circuit (fullSignature 2 Bool) N 1`:
a straight-line program (`Program`), a gate is `FullOp.fn` of arity 2 (any `Bool → Bool → Bool`,
curried instead of `Fin 2 → Bool`) on two earlier wires or `FullOp.con`; wires `< N` are inputs,
wire `N + j` is gate `j`; `size` = number of gates; the one output is any wire.
Main results: `realizes_of_circuit` (circuit of size s computing distinctness gives
`Realizes F w 1 m` with `m ≤ 4 s + 3 listBits w`) and `distinct_lower_bound`.
-/

namespace OAIExtMin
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


/-! ## Encoding of `D_w` -/

theorem length_flatten {a : Wire} : ∀ (w : ℕ) (x : Val (tree w a)), (flatten w x).length = 2 ^ w
  | 0, x => rfl
  | w + 1, x => by
    simp only [flatten, List.length_append, length_flatten w, pow_succ]
    ring

def leaf {a : Wire} (w : ℕ) (x : Val (tree w a)) (i : Fin (2 ^ w)) : Val a :=
  (flatten w x)[i.val]'(by rw [length_flatten]; exact i.2)

theorem nodup_iff_leaf {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    (flatten w x).Nodup ↔ Function.Injective (leaf w x) := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    have := h (a₁ := ⟨i.val, by rw [length_flatten]; exact i.2⟩)
      (a₂ := ⟨j.val, by rw [length_flatten]; exact j.2⟩) hij
    exact Fin.ext (by simpa using this)
  · intro h u v huv
    have hu : u.val < 2 ^ w := lt_of_lt_of_eq u.2 (length_flatten w x)
    have hv : v.val < 2 ^ w := lt_of_lt_of_eq v.2 (length_flatten w x)
    have := @h ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
    exact Fin.ext (by simpa using this)

theorem leaf_succ_inl {a : Wire} (w : ℕ) (x : Val (tree (w + 1) a)) (j : Fin (2 ^ w))
    (h : j.val < 2 ^ (w + 1)) : leaf (w + 1) x ⟨j.val, h⟩ = leaf w x.1 j := by
  simp only [leaf, flatten]
  rw [List.getElem_append_left]

theorem leaf_succ_inr {a : Wire} (w : ℕ) (x : Val (tree (w + 1) a)) (j : Fin (2 ^ w))
    (h : 2 ^ w + j.val < 2 ^ (w + 1)) : leaf (w + 1) x ⟨2 ^ w + j.val, h⟩ = leaf w x.2 j := by
  simp only [leaf, flatten]
  rw [List.getElem_append_right]
  · simp [length_flatten]
  · rw [length_flatten]; omega

theorem tree_equiv (a : Wire) : ∀ w : ℕ, ∃ e : slots (tree w a) ≃ Fin (2 ^ w) × slots a,
    ∀ (x : Val (tree w a)) i s, bits (tree w a) x (e.symm (i, s)) = bits a (leaf w x i) s
  | 0 => by
    refine ⟨⟨fun s => (⟨0, by simp⟩, s), fun p => p.2, fun _ => rfl, ?_⟩, ?_⟩
    · rintro ⟨i, s⟩
      have : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
      simp [this]
    · intro x i s
      have : leaf 0 x i = x := by simp [leaf, flatten]
      rw [this]
      rfl
  | w + 1 => by
    obtain ⟨e, he⟩ := tree_equiv a w
    have hc : 2 ^ w + 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ]; ring
    let g : Fin (2 ^ w) ⊕ Fin (2 ^ w) ≃ Fin (2 ^ (w + 1)) := finSumFinEquiv.trans (finCongr hc)
    let e' : slots (tree (w + 1) a) ≃ Fin (2 ^ (w + 1)) × slots a :=
      (e.sumCongr e).trans ((Equiv.sumProdDistrib _ _ _).symm.trans (g.prodCongr (Equiv.refl _)))
    refine ⟨e', ?_⟩
    intro x i s
    obtain ⟨q, rfl⟩ := g.surjective i
    rcases q with j | j
    · have h1 : e'.symm (g (Sum.inl j), s) = Sum.inl (e.symm (j, s)) := by
        rw [Equiv.symm_apply_eq]; simp [e']
      have h2 : g (Sum.inl j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [g])
      rw [h1, bits_pair_inl, he, h2, leaf_succ_inl]
    · have h1 : e'.symm (g (Sum.inr j), s) = Sum.inr (e.symm (j, s)) := by
        rw [Equiv.symm_apply_eq]; simp [e']
      have h2 : g (Sum.inr j) = ⟨2 ^ w + j.val, by omega⟩ := Fin.ext (by simp [g]; omega)
      rw [h1, bits_pair_inr, he, h2, leaf_succ_inr]

/-- Position of bit `j` of key `i`: `i * w + j` (as in `SortVsCheck.pos`). -/
def posE {n w : ℕ} (i : Fin n) (j : Fin w) : Fin (n * w) :=
  ⟨i * w + j, by
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hj : (j : ℕ) < w := j.isLt
    calc (i : ℕ) * w + j < i * w + w := by omega
      _ = (i + 1) * w := (Nat.succ_mul _ _).symm
      _ ≤ n * w := Nat.mul_le_mul_right w hi⟩

def keyE {n w : ℕ} (x : Fin (n * w) → Bool) (i : Fin n) : Fin w → Bool := fun j => x (posE i j)

/-- The `n` keys of `x` are pairwise different (as in `SortVsCheck.AllDistinct`). -/
def AllDistinctE {n w : ℕ} (x : Fin (n * w) → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → keyE x i ≠ keyE x j

theorem wd_word (n : ℕ) : wd (word n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wd, ih, add_comm]

theorem enc (w : ℕ) : ∃ τ : Fin (2 ^ w * (2 * w)) ≃ slots (lists w 1),
    ∀ x : Val (lists w 1), (flatten w x.1).Nodup ↔
      AllDistinctE (fun p => bits (lists w 1) x (τ p)) := by
  obtain ⟨e, he⟩ := tree_equiv (word (2 * w)) w
  let ω : slots (word (2 * w)) ≃ Fin (2 * w) :=
    Fintype.equivOfCardEq (by simp [card_slots, wd_word])
  let τ : Fin (2 ^ w * (2 * w)) ≃ slots (lists w 1) :=
    (finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr ω.symm).trans e.symm)).trans
      (Equiv.sumEmpty _ Empty).symm
  refine ⟨τ, fun x => ?_⟩
  have hk : ∀ (i : Fin (2 ^ w)) (j : Fin (2 * w)),
      bits (lists w 1) x (τ (posE i j)) = bits (word (2 * w)) (leaf w x.1 i) (ω.symm j) := by
    intro i j
    have : finProdFinEquiv.symm (posE i j) = (i, j) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [posE, finProdFinEquiv]
      ring
    have h2 : τ (posE i j) = Sum.inl (e.symm (i, ω.symm j)) := by
      simp [τ, this]
    rw [h2, bits_pair_inl, he]
  have hkE : ∀ i : Fin (2 ^ w), keyE (fun p => bits (lists w 1) x (τ p)) i =
      fun j => bits (word (2 * w)) (leaf w x.1 i) (ω.symm j) := fun i => funext fun j => hk i j
  have hkey : ∀ i i' : Fin (2 ^ w),
      keyE (fun p => bits (lists w 1) x (τ p)) i = keyE (fun p => bits (lists w 1) x (τ p)) i' ↔
        leaf w x.1 i = leaf w x.1 i' := by
    intro i i'
    rw [hkE, hkE]
    constructor
    · intro h
      apply (bits (word (2 * w))).injective
      funext s
      have := congrFun h (ω s)
      simpa using this
    · intro h
      rw [h]
  rw [nodup_iff_leaf]
  unfold AllDistinctE
  constructor
  · intro hinj i i' hne hkeq
    exact hne (hinj ((hkey i i').1 hkeq))
  · intro h i i' hl
    by_contra hne
    exact h i i' hne ((hkey i i').2 hl)


/-! ## Circuit to network -/

theorem net_of_circuit (F : Type) [Field F] (X : Wire) {N : ℕ} (τ : Fin N ≃ slots X)
    (C : BCirc N) :
    ∃ v ≤ 2 * N + 4 * C.size,
      Net F X .unit (fun x _ => if C.eval (fun i => bits X x (τ i)) = true then 1 else 0) v := by
  have hwd : wd X = N := by
    rw [← card_slots, ← Fintype.card_congr τ]; simp
  have h0 := (St.init F X).relabel τ.symm
  have h1 := h0.prog (valx := fun x i => bits X x (τ i)) (m0 := wd X) C.prog
  obtain ⟨v, hv, hn⟩ := h1.out C.out
  refine ⟨v, by simp at hv; omega, hn⟩


/-- `C` computes the distinctness function on `2^w` keys of `2w` bits (input encoding: bit `j` of
key `i` at position `i * (2w) + j`; the single output is `true` iff the keys are pairwise
different).  Cf. `SortVsCheck.ComputesDistinct` (`C.eval B2 x 0 = true ↔ AllDistinct x`). -/
def ComputesDistinct {w : ℕ} (C : BCirc (2 ^ w * (2 * w))) : Prop :=
  ∀ x, C.eval x = true ↔ AllDistinctE x

theorem realizes_of_circuit (F : Type) [Field F] (w : ℕ) (C : BCirc (2 ^ w * (2 * w)))
    (hC : ComputesDistinct C) :
    ∃ m, Realizes F w 1 m ∧ m ≤ 4 * C.size + 3 * listBits w := by
  obtain ⟨τ, hτ⟩ := enc w
  obtain ⟨v, hv, hn⟩ := net_of_circuit F (lists w 1) τ C
  have hN : 2 ^ w * (2 * w) = listBits w := by unfold listBits; ring
  refine ⟨v + 1 * listBits w, ⟨v, ?_, rfl⟩, by omega⟩
  refine netCongr hn fun x _ => ?_
  simp only [distinctPower, mul_one]
  have key : C.eval (fun i => bits (lists w 1) x (τ i)) = true ↔ (flatten w x.1).Nodup :=
    (hC _).trans (hτ x).symm
  split_ifs <;> first | rfl | (exfalso; tauto)


/-- The Boolean lower bound, with the same shape as `SortVsCheck.DistinctLowerBound c η` (there:
`∀ D : Circuit (fullSignature 2 Bool) (2 ^ w * (2 * w)) 1, ComputesDistinct D → … ≤ D.size`). -/
def DistinctLowerBound (c η : ℝ) : Prop :=
  ∀ᶠ w in Filter.atTop, ∀ D : BCirc (2 ^ w * (2 * w)), ComputesDistinct D →
    c * ((2 * w) * 2 ^ w : ℝ) * (w : ℝ) ^ η ≤ D.size

theorem distinct_lower_bound : ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ DistinctLowerBound c η := by
  obtain ⟨η, hη, hev⟩ := OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full (ZMod 2)
  refine ⟨1 / 8, η, by norm_num, hη, ?_⟩
  have hpow : ∀ᶠ w : ℕ in Filter.atTop, (6 : ℝ) ≤ (w : ℝ) ^ η :=
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 6
  filter_upwards [hev, hpow] with w hw hP D hD
  obtain ⟨m, hR, hm⟩ := realizes_of_circuit (ZMod 2) w D hD
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h2 := hw 1 m le_rfl (by simpa using h1) hR
  have hN : (listBits w : ℝ) = (2 * w) * 2 ^ w := by unfold listBits; push_cast; ring
  have hm' : (m : ℝ) ≤ 4 * D.size + 3 * (listBits w : ℝ) := by exact_mod_cast hm
  rw [hN] at h2 hm'
  have hN0 : (0 : ℝ) ≤ (2 * w) * 2 ^ w := by positivity
  simp only [Nat.cast_one, one_mul] at h2
  nlinarith [mul_nonneg hN0 (sub_nonneg.2 hP)]

end OAIExtMin
