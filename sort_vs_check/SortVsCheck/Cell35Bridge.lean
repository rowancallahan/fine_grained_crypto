module

public import SortVsCheck.Cell35

/-! # Cell (3,5): the five-input bound `Five13` implies `SortFamBound 3 3 22`

Input order for the five-input problem (matching `data/chain27/five_sat.py`, `F(y,B,a,b,c)`):
`z 0 = y`, `z 1 = B`, `z 2 = a`, `z 3 = b`, `z 4 = c`.  Seven-input problem: additionally
`z 5 = A`, `z 6 = C`.  The three keys are `(0,A,a)`, `(0,B,b)`, `(y,C,c)`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- `q = y & B`. -/
def fiveQ (z : Fin 5 → Bool) : Bool := z 0 && z 1
/-- `r = !y & B`. -/
def fiveR (z : Fin 5 → Bool) : Bool := !z 0 && z 1
/-- First low output: AND / `a&c` / `a&b` / `a` according to `(y,B)`. -/
def fiveLow0 (z : Fin 5 → Bool) : Bool :=
  if z 0 then (if z 1 then z 2 else z 2 && z 3)
  else (if z 1 then z 2 && z 4 else z 2 && z 3 && z 4)
/-- Second low output: majority / `a|c` / `a|b` / `b`. -/
def fiveLow1 (z : Fin 5 → Bool) : Bool :=
  if z 0 then (if z 1 then z 3 else z 2 || z 3)
  else (if z 1 then z 2 || z 4 else (z 2 && z 3) || (z 2 && z 4) || (z 3 && z 4))
/-- Third low output: OR / `b` / `c` / `c`. -/
def fiveLow2 (z : Fin 5 → Bool) : Bool :=
  if z 0 then z 4
  else (if z 1 then z 3 else z 2 || z 3 || z 4)

/-- The five-input family bound: thirteen classes for `q, r` and the three low outputs. -/
def Five13 : Prop :=
  ∀ S : Finset (BF 5), SL S → IsWire S fiveQ → IsWire S fiveR → IsWire S fiveLow0 →
    IsWire S fiveLow1 → IsWire S fiveLow2 → 13 ≤ N S

/-- Value of the three keys `(0,A,a)`, `(0,B,b)`, `(y,C,c)`. -/
def v7 (z : Fin 7 → Bool) : Fin 3 → ℕ :=
  ![2 * (z 5).toNat + (z 2).toNat, 2 * (z 1).toNat + (z 3).toNat,
    4 * (z 0).toNat + 2 * (z 6).toNat + (z 4).toNat]

/-- Sorted values. -/
def s7 (z : Fin 7 → Bool) : Fin 3 → ℕ :=
  ![min (min (v7 z 0) (v7 z 1)) (v7 z 2),
    v7 z 0 + v7 z 1 + v7 z 2 - min (min (v7 z 0) (v7 z 1)) (v7 z 2)
      - max (max (v7 z 0) (v7 z 1)) (v7 z 2),
    max (max (v7 z 0) (v7 z 1)) (v7 z 2)]

/-- The sorted keys of the seven-input problem. -/
def sorted7 (z : Fin 7 → Bool) : Fin (3 * 3) → Bool :=
  ofKeys fun r j => (s7 z r).testBit (2 - (j : ℕ))

/-- The input keys as bits. -/
def key7 (z : Fin 7 → Bool) : Fin 3 → Fin 3 → Bool :=
  ![![false, z 5, z 2], ![false, z 1, z 3], ![z 0, z 6, z 4]]

def embed7 (π : Equiv.Perm (Fin 3)) (z : Fin 7 → Bool) : Fin (3 * 3) → Bool :=
  ofKeys fun i => key7 z (π.symm i)

theorem sorted7_check :
    ∀ z : Fin 7 → Bool, Rearrangement (embed7 1 z) (sorted7 z) ∧ SortedKeys (sorted7 z) := by
  decide +kernel

/-- Fix the last two variables to zero. -/
def iota57 (z : Fin 5 → Bool) : Fin 7 → Bool := fun p => if h : p.val < 5 then z ⟨p, h⟩ else false

theorem sorted7_iota :
    ∀ z : Fin 5 → Bool,
      sorted7 (iota57 z) (pos 1 1) = fiveQ z ∧ sorted7 (iota57 z) (pos 2 1) = fiveR z ∧
      sorted7 (iota57 z) (pos 0 2) = fiveLow0 z ∧ sorted7 (iota57 z) (pos 1 2) = fiveLow1 z ∧
      sorted7 (iota57 z) (pos 2 2) = fiveLow2 z := by
  decide +kernel

/-! ### A two-kill lemma -/

theorem indep_norm {m : ℕ} {t : Fin m} {f : BF m} (h : IndepOf t (norm f)) : IndepOf t f := by
  rcases norm_cases f with h' | h'
  · rwa [h'] at h
  · rw [h'] at h
    intro z c
    have := h z c
    simpa using this

theorem indep_gate {m : ℕ} {t : Fin m} {op : Bool → Bool → Bool} {U V : BF m}
    (hU : IndepOf t U) (hV : IndepOf t V) : IndepOf t (fun z => op (U z) (V z)) := by
  intro z c
  simp only [hU z c, hV z c]

theorem triv_dep_const {m : ℕ} {t : Fin m} (c : Bool) {W : BF m} (hT : Triv W)
    (hd : ¬IndepOf t W) : ∃ b, precomp (upd t c) W = fun _ => b := by
  rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact absurd (fun _ _ => rfl) hd
  · by_cases h : i = t
    · subst h
      exact ⟨xor b c, by funext z; simp [precomp]⟩
    · exact absurd (fun z c' => by simp [upd_ne h]) hd

theorem phi_cases {m : ℕ} (φ : Bool → Bool) (x : BF m) :
    (∃ b, (fun z => φ (x z)) = fun _ => b) ∨ (fun z => φ (x z)) = x ∨
      (fun z => φ (x z)) = fun z => !x z := by
  cases h1 : φ true <;> cases h0 : φ false
  · exact Or.inl ⟨false, by funext z; cases x z <;> simp [h1, h0]⟩
  · exact Or.inr (Or.inr (by funext z; cases x z <;> simp [h1, h0]))
  · exact Or.inr (Or.inl (by funext z; cases x z <;> simp [h1, h0]))
  · exact Or.inl ⟨true, by funext z; cases x z <;> simp [h1, h0]⟩

theorem nonnew_of_phi {m : ℕ} {g : ℕ → BF m} {e : (Fin m → Bool) → (Fin m → Bool)}
    (he : ∀ p, Atom (fun y => e y p)) {j : ℕ} (φ : Bool → Bool) {W : BF m}
    (hW : Triv W ∨ ∃ l < j, W = g l) (hg : precomp e (g j) = fun z => φ (precomp e W z)) :
    Theta.NonNew g e j := by
  have hcase : Triv (precomp e W) → Theta.NonNew g e j := by
    intro hT
    left
    rw [hg]
    rcases phi_cases φ (precomp e W) with ⟨b, hb⟩ | h | h
    · exact Or.inl ⟨b, hb⟩
    · rw [h]; exact hT
    · rw [h]; exact triv_not hT
  rcases hW with hT | ⟨l, hl, rfl⟩
  · exact hcase (triv_cmp e he hT)
  · by_cases hlT : Triv (precomp e (g l))
    · exact hcase hlT
    · rcases phi_cases φ (precomp e (g l)) with ⟨b, hb⟩ | h | h
      · left; rw [hg]; exact Or.inl ⟨b, hb⟩
      · right; refine ⟨l, hl, hlT, ?_⟩; rw [hg, h]
      · right; refine ⟨l, hl, hlT, ?_⟩; rw [hg, h, norm_not]

/-- If `a ∈ S` becomes constant under `t := c` and a class of `S` different from `a` depends on
`t`, then `t := c` kills two classes. -/
theorem two_kill {m : ℕ} {S : Finset (BF m)} (hS : SL S) (t : Fin m) (c : Bool)
    {a f : BF m} (ha : a ∈ S) (haT : ¬Triv a) (hac : ∃ b, precomp (upd t c) a = fun _ => b)
    (hf : f ∈ S) (hfT : ¬Triv f) (hfI : ¬IndepOf t f) (hne : norm f ≠ norm a) :
    N (S.image (precomp (upd t c))) + 2 ≤ N S := by
  obtain ⟨n, g, op, U, V, D⟩ := Theta.exists_der hS
  have hat := upd_atom t c
  obtain ⟨k, hk, hka⟩ := D.cover a ha haT
  obtain ⟨k', hk', hkf⟩ := D.cover f hf hfT
  have hkk : k' ≠ k := by
    intro h; subst h; exact hne (hkf.trans hka.symm)
  have hgk : ∃ b, precomp (upd t c) (g k) = fun _ => b := by
    obtain ⟨b, hb⟩ := hac
    rw [← hka]
    rcases norm_cases a with h | h
    · rw [h]; exact ⟨b, hb⟩
    · rw [h]
      exact ⟨!b, by funext z; have := congrFun hb z; simp only [precomp] at this ⊢; simp [this]⟩
  have hDk' : ¬IndepOf t (g k') := by
    rw [← hkf]; intro h; exact hfI (indep_norm h)
  have hex : ∃ j, j < n ∧ ¬IndepOf t (g j) ∧ j ≠ k := ⟨k', hk', hDk', hkk⟩
  obtain ⟨j, ⟨hj, hjD, hjk⟩, hjmin⟩ : ∃ j, (j < n ∧ ¬IndepOf t (g j) ∧ j ≠ k) ∧
      ∀ l < j, ¬(l < n ∧ ¬IndepOf t (g l) ∧ l ≠ k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
  have par : ∀ W : BF m, (Triv W ∨ ∃ l < j, W = g l) → ¬IndepOf t W →
      ∃ b, precomp (upd t c) W = fun _ => b := by
    intro W hW hd
    rcases hW with hT | ⟨l, hl, rfl⟩
    · exact triv_dep_const c hT hd
    · have hlk : l = k := by
        by_contra hne'
        exact hjmin l hl ⟨lt_trans hl hj, hd, hne'⟩
      subst hlk
      exact hgk
  have hgj := D.gate j hj
  have hnn : Theta.NonNew g (upd t c) j := by
    by_cases hUi : IndepOf t (U j)
    · by_cases hVi : IndepOf t (V j)
      · exact absurd (hgj ▸ indep_gate hUi hVi) hjD
      · obtain ⟨b, hb⟩ := par (V j) (D.wV j hj) hVi
        refine nonnew_of_phi hat (fun x => op j x b) (D.wU j hj) ?_
        funext z
        have := congrFun hb z
        simp only [precomp] at this ⊢
        rw [hgj]
        simp [this]
    · obtain ⟨b, hb⟩ := par (U j) (D.wU j hj) hUi
      refine nonnew_of_phi hat (fun x => op j b x) (D.wV j hj) ?_
      funext z
      have := congrFun hb z
      simp only [precomp] at this ⊢
      rw [hgj]
      simp [this]
  have key := Theta.kill_of_nonnew D (upd t c) hat {k, j} (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨hk, Or.inl (Or.inl hgk)⟩
    · exact ⟨hj, hnn⟩)
  rwa [Finset.card_pair (Ne.symm hjk)] at key

/-! ### The finite facts about the seven-input outputs -/

theorem upd_vec5 (c : Bool) (z : Fin 7 → Bool) :
    upd 5 c z = ![z 0, z 1, z 2, z 3, z 4, c, z 6] := by
  funext p
  fin_cases p <;> simp [upd, Function.update]

theorem upd_vec6 (c : Bool) (z : Fin 7 → Bool) :
    upd 6 c z = ![z 0, z 1, z 2, z 3, z 4, z 5, c] := by
  funext p
  fin_cases p <;> simp [upd, Function.update]

theorem triv7_iff (f : BF 7) : Triv f ↔
    (∃ b, ∀ x, f x = b) ∨ ∃ (i : Fin 7) (b : Bool), ∀ x, f x = xor b (x i) := by
  unfold Triv
  constructor
  · rintro (⟨b, h⟩ | ⟨i, b, h⟩)
    · exact Or.inl ⟨b, fun x => by rw [h]⟩
    · exact Or.inr ⟨i, b, fun x => by rw [h]⟩
  · rintro (⟨b, h⟩ | ⟨i, b, h⟩)
    · exact Or.inl ⟨b, funext h⟩
    · exact Or.inr ⟨i, b, funext h⟩

/-- Middle bit of the smallest sorted key (`A & B & (y | C)`). -/
def mw7 : BF 7 := fun z => sorted7 z (pos 0 1)
/-- Middle bit of the median sorted key. -/
def fw7 : BF 7 := fun z => sorted7 z (pos 1 1)
/-- Middle bit of the largest sorted key. -/
def hw7 : BF 7 := fun z => sorted7 z (pos 2 1)

theorem mw7_nt : ¬Triv mw7 := by
  rw [triv7_iff]; decide +kernel

theorem mw7_zero : ∀ z : Fin 7 → Bool, mw7 (upd 5 false z) = false := by
  intro z; rw [upd_vec5]; revert z; decide +kernel

theorem fw7_nt : ¬Triv fw7 := by
  rw [triv7_iff]; decide +kernel

theorem fw7_dep : ¬IndepOf 5 fw7 := by
  intro h
  have key : ∃ (z : Fin 7 → Bool) (c : Bool),
      fw7 ![z 0, z 1, z 2, z 3, z 4, c, z 6] ≠ fw7 z := by decide +kernel
  obtain ⟨z, c, hne⟩ := key
  apply hne
  have := h z c
  rwa [upd_vec5] at this

theorem fw7_ne_mw7 : norm fw7 ≠ norm mw7 := by
  have key : ∃ z : Fin 7 → Bool, norm fw7 z ≠ norm mw7 z := by decide +kernel
  obtain ⟨z, hz⟩ := key
  intro h
  exact hz (congrFun h z)

/-- `hw7` after `A := 0`. -/
def hw7A : BF 7 := fun z => hw7 (upd 5 false z)

theorem hw7A_nt : ¬Triv hw7A := by
  have : hw7A = fun z => hw7 ![z 0, z 1, z 2, z 3, z 4, false, z 6] := by
    funext z; simp only [hw7A, upd_vec5]
  rw [this, triv7_iff]; decide +kernel

theorem hw7A_dep : ¬IndepOf 6 hw7A := by
  intro h
  have key : ∃ (z : Fin 7 → Bool) (c : Bool),
      hw7 ![z 0, z 1, z 2, z 3, z 4, false, c] ≠ hw7 ![z 0, z 1, z 2, z 3, z 4, false, z 6] := by
    decide +kernel
  obtain ⟨z, c, hne⟩ := key
  apply hne
  have := h z c
  simp only [hw7A, upd_vec6, upd_vec5] at this
  simpa using this

/-! ### Seven inputs: three kills and the five-input bound -/

theorem iota57_atom (p : Fin 7) : Atom (fun z => iota57 z p) := by
  fin_cases p
  · exact Or.inr ⟨0, by funext z; simp [iota57]⟩
  · exact Or.inr ⟨1, by funext z; simp [iota57]⟩
  · exact Or.inr ⟨2, by funext z; simp [iota57]⟩
  · exact Or.inr ⟨3, by funext z; simp [iota57]⟩
  · exact Or.inr ⟨4, by funext z; simp [iota57]⟩
  · exact Or.inl ⟨false, by funext z; simp [iota57]⟩
  · exact Or.inl ⟨false, by funext z; simp [iota57]⟩

theorem memOfWire35 {m : ℕ} {T : Finset (BF m)} {w : BF m} (hw : IsWire T w) (hnt : ¬Triv w) :
    w ∈ T :=
  hw.resolve_left fun ha => hnt (atom_triv ha)

/-- Three classes are lost when `A` and `C` are set to zero, and the rest is a five-input family. -/
theorem seven_bound (H : Five13) {T : Finset (BF 7)} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => sorted7 z p)) : 16 ≤ N T := by
  have hm : mw7 ∈ T := memOfWire35 (hW (pos 0 1)) mw7_nt
  have hf : fw7 ∈ T := memOfWire35 (hW (pos 1 1)) fw7_nt
  have k12 : N (T.image (precomp (upd 5 false))) + 2 ≤ N T :=
    two_kill hT 5 false hm mw7_nt ⟨false, by funext z; exact mw7_zero z⟩ hf fw7_nt fw7_dep
      fw7_ne_mw7
  have hT1 := sl_cmp _ (upd_atom (5 : Fin 7) false) hT
  have hh : hw7 ∈ T := by
    refine memOfWire35 (hW (pos 2 1)) fun h => hw7A_nt ?_
    exact triv_cmp _ (upd_atom (5 : Fin 7) false) h
  have hhA : hw7A ∈ T.image (precomp (upd 5 false)) :=
    Finset.mem_image.2 ⟨hw7, hh, rfl⟩
  have k3 : N ((T.image (precomp (upd 5 false))).image (precomp (upd 6 false))) + 1 ≤
      N (T.image (precomp (upd 5 false))) :=
    Mask.drop_one hT1 6 false ⟨hw7A, hhA, hw7A_nt, hw7A_dep⟩
  have hS5 : SL (T.image (precomp iota57)) := sl_cmp _ iota57_atom hT
  have wire5 : ∀ (p : Fin 9) (f : BF 5), (∀ z, sorted7 (iota57 z) p = f z) →
      IsWire (T.image (precomp iota57)) f := by
    intro p f hf'
    have := isWire_cmp iota57 iota57_atom (hW p)
    have e : precomp iota57 (fun z => sorted7 z p) = f := funext hf'
    rwa [e] at this
  have h13 := H _ hS5 (wire5 _ _ fun z => (sorted7_iota z).1)
    (wire5 _ _ fun z => (sorted7_iota z).2.1) (wire5 _ _ fun z => (sorted7_iota z).2.2.1)
    (wire5 _ _ fun z => (sorted7_iota z).2.2.2.1) (wire5 _ _ fun z => (sorted7_iota z).2.2.2.2)
  have himg : ((T.image (precomp (upd 5 false))).image (precomp (upd 6 false))).image
      (precomp iota57) = T.image (precomp iota57) := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    have h6 : iota57 z 6 = false := by simp [iota57]
    have h5 : iota57 z 5 = false := by simp [iota57]
    change f (upd 5 false (upd 6 false (iota57 z))) = f (iota57 z)
    rw [upd_eq_self h6, upd_eq_self h5]
  have hle := N_cmp_le iota57 iota57_atom
    ((T.image (precomp (upd 5 false))).image (precomp (upd 6 false)))
  rw [himg] at hle
  omega

/-! ### The seven-input restriction of a width-three sorter -/

theorem embed7_atom (π : Equiv.Perm (Fin 3)) (p : Fin (3 * 3)) :
    Atom (fun z => embed7 π z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective (n := 3) (w := 3) p
  simp only [embed7, ofKeys_pos]
  generalize π.symm i = k
  fin_cases k <;> fin_cases j
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨4, rfl⟩

theorem embed7_sorted (π : Equiv.Perm (Fin 3)) (z : Fin 7 → Bool) :
    Rearrangement (embed7 π z) (sorted7 z) ∧ SortedKeys (sorted7 z) := by
  obtain ⟨⟨σ, hσ⟩, hs⟩ := sorted7_check z
  refine ⟨⟨σ.trans π, fun i => ?_⟩, hs⟩
  rw [hσ i]
  funext j
  simp only [key, embed7, ofKeys_pos, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem two_keys_perm35 (i j : Fin 3) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have hne : (1 : Fin 3) ≠ 0 := by decide
  have hpre : σ.symm j ≠ 0 := by
    intro h
    have he := congrArg σ h
    rw [σ.apply_symm_apply, hσ] at he
    exact hij he.symm
  refine ⟨(Equiv.swap 1 (σ.symm j)).trans σ, ?_, ?_⟩
  · change σ (Equiv.swap 1 (σ.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne hne.symm hpre.symm, hσ]
  · change σ (Equiv.swap 1 (σ.symm j) 1) = j
    rw [Equiv.swap_apply_left, σ.apply_symm_apply]

/-- **The two-top-zero residual of a width-three sorter family has at least sixteen classes**,
given the five-input bound `Five13`. -/
theorem residual16_of_five13 (H : Five13) {S : Finset (BF (3 * (1 + 2)))}
    {F : (Fin (3 * (1 + 2)) → Bool) → Fin (3 * (1 + 2)) → Bool}
    (hF : IsSort (n := 3) (w := 1 + 2) F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (i j : Fin 3) (hij : i ≠ j) : 16 ≤ N (twoTopZeroW S i j) := by
  obtain ⟨π, hi, hj⟩ := two_keys_perm35 i j hij
  let e := embed7 π
  have he := embed7_atom π
  have hf (z : Fin 7 → Bool) : F (e z) = sorted7 z := by
    obtain ⟨hr, hs⟩ := embed7_sorted π z
    exact sorted_rearrangement_unique (hF (e z)).2 hs (hF (e z)).1 hr
  have hzero (z : Fin 7 → Bool) :
      upd (pos i 0) false (upd (pos j 0) false (e z)) = e z := by
    have hi' : π.symm i = 0 := by rw [← hi, π.symm_apply_apply]
    have hj' : π.symm j = 1 := by rw [← hj, π.symm_apply_apply]
    have hi0 : e z (pos i 0) = false := by simp [e, embed7, key7, hi']
    have hj0 : e z (pos j 0) = false := by simp [e, embed7, key7, hj']
    rw [upd_eq_self hj0, upd_eq_self hi0]
  have himage : (twoTopZeroW S i j).image (precomp e) = S.image (precomp e) := by
    unfold twoTopZeroW
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    change f (upd (pos i 0) false (upd (pos j 0) false (e z))) = f (e z)
    rw [hzero]
  have hT : SL (S.image (precomp e)) := sl_cmp e he hS
  have hV : ∀ p, IsWire (S.image (precomp e)) (fun z => sorted7 z p) := by
    intro p
    have hw := isWire_cmp e he (hW p)
    have hfun : precomp e (fun z => F z p) = (fun z => sorted7 z p) := by
      funext z
      change F (e z) p = _
      rw [hf]
    rwa [hfun] at hw
  have h16 := seven_bound H hT hV
  rw [← himage] at h16
  exact h16.trans (N_cmp_le e he _)

/-! ### The width step with an absolute residual bound -/

/-- `widthStep_of_muxResidual` with the residual bound stated for the fixed `B` only. -/
theorem widthStep_of_residual_abs {w extra B : ℕ} (hB : SortFamBound 3 (w + 1) B)
    (hRes : ∀ (S : Finset (BF (3 * (w + 2))))
        (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j : Fin 3, i ≠ j → B + extra ≤ N (twoTopZeroW S i j))
    (hSmall : ∀ (S : Finset (BF (3 * (w + 2))))
        (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      (∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) →
      Peel 3 w (6 + extra) S) :
    SortFamBound 3 (w + 2) (B + (6 + extra)) := by
  intro S F hF hS hW
  have hZero (T : Finset (BF (3 * (w + 2))))
      (G : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
      (hG : IsSort (n := 3) (w := w + 2) G) (hT : SL T)
      (hV : ∀ p, IsWire T (fun z => G z p)) (i : Fin 3)
      (hk : N (T.image (precomp (upd (pos i 0) false))) + 3 ≤ N T) :
      B + (6 + extra) ≤ N T := by
    obtain ⟨j, hij, hl⟩ := twoTopZeroW_loss hG hT hV i hk
    have := hRes T G hG hT hV i j hij
    omega
  by_cases hk : ∃ (i : Fin 3) (c : Bool),
      N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
  · obtain ⟨i, c, hk⟩ := hk
    cases c
    · exact hZero S F hF hS hW i hk
    · have hd := N_dual S
      have hu := N_image_upd_dual S (pos i 0) true
      simp only [Bool.not_true] at hu
      have hWD : ∀ p, IsWire (S.image dual) (fun z => dualSort F z p) := by
        intro p
        obtain ⟨i', j, rfl⟩ := pos_surjective p
        rw [dualSort_wire]
        exact isWire_dual (hW _)
      have := hZero _ _ hF.dualSort (sl_dual hS) hWD i (by omega)
      omega
  · obtain ⟨T, G, hG, hT, hV, hl⟩ :=
      hSmall S F hF hS hW (fun i c hk' => hk ⟨i, c, hk'⟩)
    have := hB T G hG hT hV
    omega

/-- **Conditional on `Five13`:** three 3-bit keys need `22` classes. -/
theorem sortFamBound_three_three_22_of_five13 (H : Five13) : SortFamBound 3 3 22 :=
  widthStep_of_residual_abs (w := 1) (extra := 2) (B := 14) sortFamBound_three_two_fourteen
    (fun _ _ hF hS hW i j hij => residual16_of_five13 H hF hS hW i j hij)
    (fun _ _ hF hS hW hsmall => peel_eight_of_L8 l8Theta hF hS hW hsmall)

/-- **Conditional on `Five13`:** `36` classes for three 5-bit keys. -/
theorem sortFamBound_three_five_36_of_five13 (H : Five13) : SortFamBound 3 5 36 :=
  sortFamBound_add widthStep_three_seven (w := 3) (by omega)
    (sortFamBound_three_three_22_of_five13 H) 2

/-- **Conditional on `Five13`:** `StrictSeparation 3 5`. -/
theorem strictSeparation_three_five_of_five13 (H : Five13) : StrictSeparation 3 5 :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_three_five_36_of_five13 H) (by omega)

/-- `MuxResidualLower 1 2` follows from `Five13` together with an upper bound `14` on every
width-two family bound `B` (the absolute residual bound `16` only beats `B + 2` when
`B ≤ 14`); the latter is not available, so the unconditional corollaries above bypass it. -/
theorem muxResidualLower_one_two_of_five13_le (H : Five13)
    (hB : ∀ B, SortFamBound 3 2 B → B ≤ 14) : MuxResidualLower 1 2 := by
  intro B hBd S F hF hS hW i j hij
  have := residual16_of_five13 H hF hS hW i j hij
  have := hB B hBd
  omega

end SortVsCheck

#print axioms SortVsCheck.sortFamBound_three_three_22_of_five13
#print axioms SortVsCheck.strictSeparation_three_five_of_five13
#print axioms SortVsCheck.muxResidualLower_one_two_of_five13_le
#print axioms SortVsCheck.two_kill
#print axioms SortVsCheck.seven_bound
