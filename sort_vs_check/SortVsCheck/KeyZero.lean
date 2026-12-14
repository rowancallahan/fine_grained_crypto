module

public import SortVsCheck.BlockZero

/-!
# Fixing the last key to zero costs `2 * w` classes

Let `S` be a straight-line family containing the outputs of a sorter `F` of `n + 1` keys of `w`
bits, `n ≥ 2`. Fix the bits of the last key to `0`, most significant bit first. When the bits
`c₀ … c_{j-1}` are already `0` and `t = c_j` is fixed next, two classes die:

* `f₀`, bit `j` of the smallest output key: it depends on `t` and on bit `j` of key `0`, so it is
  not trivial, and after `t := 0` it is the constant `0` (the smallest key is `≤` the last key,
  which then starts with `j + 1` zeros);
* the first member `g` that depends on `t` and is not in the class of `f₀`: one of its wires
  becomes constant, so it collapses onto its other wire, which is trivial or independent of `t`.
  Such a `g` exists: bit `j` of the second smallest output key.

The remaining family computes (a sorter of) the `n` other keys; the zero key is the smallest.

Main results: `kill_two` (abstract two-class loss), `kill_zeros` (the `2 * j` loss after zeroing
`j` bits), `sl_key_zero` (the family statement), `sortFamBound_succ` (`B → B + 2 * w` from `n` to
`n + 1` keys), `sortFamBound_iter` (from `2` to `n` keys).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open BlockZero

open scoped Classical

/-! ### An abstract two-class loss -/

theorem indepOf_of_norm {m : ℕ} {t : Fin m} {f g : BF m} (h : norm f = norm g)
    (hf : IndepOf t f) : IndepOf t g :=
  closed_norm indepOf_op h hf

theorem precomp_upd_of_indep {m : ℕ} {t : Fin m} {f : BF m} (h : IndepOf t f) (c : Bool) :
    precomp (upd t c) f = f := funext fun z => h z c

/-- A trivial function, after fixing `t`, is constant or independent of `t`. -/
theorem triv_const_or_indep {m : ℕ} (t : Fin m) {w : BF m} (h : Triv w) :
    (∃ b, precomp (upd t false) w = fun _ => b) ∨ IndepOf t w := by
  rcases h with ⟨b, rfl⟩ | ⟨k, b, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · by_cases hk : k = t
    · subst hk
      exact Or.inl ⟨xor b false, by funext z; simp [precomp]⟩
    · exact Or.inr fun z c => by simp only [upd_ne hk]

/-- **Two classes die.** Let `f₀ ∈ S` be non-trivial, depend on `t` and become constant when `t` is
fixed to `0`. If some non-trivial member outside the class of `f₀` depends on `t`, fixing `t := 0`
loses two classes. -/
theorem kill_two {m : ℕ} {S : Finset (BF m)} (hS : SL S) (t : Fin m) {f0 : BF m}
    (hf0 : f0 ∈ S) (hf0T : ¬Triv f0) (hf0I : ¬IndepOf t f0)
    (hf0c : ∃ b, precomp (upd t false) f0 = fun _ => b)
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬IndepOf t f ∧ norm f ≠ norm f0) :
    N (S.image (precomp (upd t false))) + 2 ≤ N S := by
  obtain ⟨S0, op, u, v, hsub, hu, hv, hall, hg, hQ⟩ :=
    sl_first hS (fun f => ¬Triv f ∧ ¬IndepOf t f ∧ norm f ≠ norm f0) hex
  obtain ⟨hgT, hgI, hgn⟩ := hQ
  have hW : ∀ w, IsWire S0 w → (∃ b, precomp (upd t false) w = fun _ => b) ∨ IndepOf t w := by
    intro w hw
    rcases hw with hw | hw
    · exact triv_const_or_indep t (atom_triv hw)
    · by_cases hT : Triv w
      · exact triv_const_or_indep t hT
      · by_cases hI : IndepOf t w
        · exact Or.inr hI
        · left
          have hn : norm w = norm f0 := by
            by_contra h; exact hall w hw ⟨hT, hI, h⟩
          obtain ⟨b, hb⟩ := hf0c
          rcases norm_eq_cases hn with h | h
          · exact ⟨b, by rw [h]; exact hb⟩
          · refine ⟨!b, ?_⟩
            funext z
            have := congrFun hb z
            simp only [precomp] at this ⊢
            rw [h]; simp [this]
  -- the collapse of `g` when one wire becomes constant
  have side : ∀ (op' : Bool → Bool → Bool) (a b : BF m),
      (fun x => op (u x) (v x)) = (fun x => op' (a x) (b x)) → IsWire S0 b →
      (∃ c, precomp (upd t false) a = fun _ => c) →
      Triv (precomp (upd t false) (fun x => op (u x) (v x))) ∨
        ∃ h ∈ S, ¬Triv h ∧ norm h ∉ ({norm f0, norm (fun x => op (u x) (v x))} : Finset (BF m)) ∧
          norm (precomp (upd t false) h) =
            norm (precomp (upd t false) (fun x => op (u x) (v x))) := by
    intro op' a b hab hb ⟨c, hc⟩
    have e : precomp (upd t false) (fun x => op (u x) (v x)) =
        fun y => op' c (precomp (upd t false) b y) := by
      rw [hab]
      funext y
      have := congrFun hc y
      simp only [precomp] at this ⊢
      rw [this]
    rcases comp_bool (op' c) (precomp (upd t false) b) with h | h
    · left; rw [e]; exact Or.inl h
    · by_cases hbT : Triv (precomp (upd t false) b)
      · left; rw [e]; exact (triv_congr h).2 hbT
      · right
        have hbT' : ¬Triv b := fun hT => hbT (triv_cmp _ (upd_atom t false) hT)
        have hbS : b ∈ S0 := hb.resolve_left fun ha => hbT' (atom_triv ha)
        have hbI : IndepOf t b := by
          rcases hW b hb with ⟨c', hc'⟩ | hI
          · exact absurd (Or.inl ⟨c', hc'⟩) hbT
          · exact hI
        refine ⟨b, hsub hbS, hbT', ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' => hf0I (indepOf_of_norm h' hbI), fun h' => hgI (indepOf_of_norm h' hbI)⟩
        · rw [e]; exact h.symm
  have hgc : Triv (precomp (upd t false) (fun x => op (u x) (v x))) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ∉ ({norm f0, norm (fun x => op (u x) (v x))} : Finset (BF m)) ∧
        norm (precomp (upd t false) h) =
          norm (precomp (upd t false) (fun x => op (u x) (v x))) := by
    rcases hW u hu with hc | hui
    · exact side op u v rfl hv hc
    · rcases hW v hv with hc | hvi
      · exact side (fun a b => op b a) v u rfl hu hc
      · exact absurd (indepOf_op op u v hui hvi) hgI
  have hne : norm f0 ≠ norm (fun x => op (u x) (v x)) := fun e => hgn e.symm
  have key := drop_set (upd t false) (upd_atom t false) (S := S)
    {norm f0, norm (fun x => op (u x) (v x))} ?_ ?_
  · rw [Finset.card_pair hne] at key; exact key
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨f0, hf0, hf0T, rfl⟩
    · exact ⟨_, hg, hgT, rfl⟩
  · intro f hf hfK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
    rcases hfK with e | e
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 (Or.inl hf0c))
    · rcases hgc with hT | ⟨h, hh, hhT, hhK, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT)
      · exact Or.inr ⟨h, hh, hhT, hhK, heq.trans (cmp_congr _ e).symm⟩

/-! ### Prefixes of zeros and ranks -/

/-- The first `j + 1` bits of `b` are `0`. -/
def Zp {w : ℕ} (j : ℕ) (b : Fin w → Bool) : Prop := ∀ k : Fin w, (k : ℕ) ≤ j → b k = false

theorem zp_iff : ∀ {w : ℕ} (j : ℕ) (b : Fin w → Bool), j < w →
    (Zp j b ↔ val b < 2 ^ (w - 1 - j))
  | 0, j, b, hj => absurd hj (Nat.not_lt_zero _)
  | w' + 1, 0, b, _ => by
    have e : w' + 1 - 1 - 0 = w' := by omega
    rw [e, val_lt_top]
    constructor
    · intro h; exact h 0 le_rfl
    · intro h k hk
      have : k = 0 := Fin.ext (by simp at hk ⊢; omega)
      subst this; exact h
  | w' + 1, j' + 1, b, hj => by
    have ih := zp_iff j' (fun k : Fin w' => b k.succ) (by omega)
    have hexp : w' + 1 - 1 - (j' + 1) = w' - 1 - j' := by omega
    rw [hexp, val_cons]
    have hlt := val_lt (fun k : Fin w' => b k.succ)
    have hle : 2 ^ (w' - 1 - j') ≤ 2 ^ w' := Nat.pow_le_pow_right (by omega) (by omega)
    have hz : Zp (j' + 1) b ↔ b 0 = false ∧ Zp j' (fun k : Fin w' => b k.succ) := by
      constructor
      · intro h
        exact ⟨h 0 (by simp), fun k hk => h k.succ (by simp; omega)⟩
      · rintro ⟨h0, h⟩ k hk
        cases k using Fin.cases with
        | zero => exact h0
        | succ k => exact h k (by simp at hk; omega)
    rw [hz, ih]
    cases h0 : b 0
    · simp
    · simp only [Bool.toNat_true]
      constructor
      · intro h; exact absurd h.1 (by simp)
      · intro h; omega

theorem IsSort.zp_iff_rank {k w : ℕ} {F : (Fin (k * w) → Bool) → Fin (k * w) → Bool}
    (hF : IsSort F) (x : Fin (k * w) → Bool) {j : ℕ} (hj : j < w) (i : Fin k) :
    Zp j (key (F x) i) ↔
      (i : ℕ) < (Finset.univ.filter fun t : Fin k => Zp j (key x t)).card := by
  have e : ∀ b : Fin w → Bool, val b < 2 ^ (w - 1 - j) ↔ Zp j b := fun b => (zp_iff j b hj).symm
  have h := rank_lemma (hF x).1 (hF x).2 (2 ^ (w - 1 - j)) i
  simpa only [e] using h

/-- If some key starts with `j + 1` zeros, so does the smallest output key. -/
theorem IsSort.bit_zero_of_one {k w : ℕ} {F : (Fin (k * w) → Bool) → Fin (k * w) → Bool}
    (hF : IsSort F) (x : Fin (k * w) → Bool) {j : ℕ} (hj : j < w) (i i0 : Fin k)
    (hi : Zp j (key x i)) (h0 : (i0 : ℕ) = 0) : F x (pos i0 ⟨j, hj⟩) = false := by
  have := (hF.zp_iff_rank x hj i0).2 (by
    rw [h0]; exact Finset.card_pos.2 ⟨i, by simpa using hi⟩)
  exact this ⟨j, hj⟩ le_rfl

/-- If two keys start with `j + 1` zeros, so does the second smallest output key. -/
theorem IsSort.bit_zero_of_two {k w : ℕ} {F : (Fin (k * w) → Bool) → Fin (k * w) → Bool}
    (hF : IsSort F) (x : Fin (k * w) → Bool) {j : ℕ} (hj : j < w) (i i' i1 : Fin k)
    (hne : i ≠ i') (hi : Zp j (key x i)) (hi' : Zp j (key x i')) (h1 : (i1 : ℕ) = 1) :
    F x (pos i1 ⟨j, hj⟩) = false := by
  have hc : 1 < (Finset.univ.filter fun t : Fin k => Zp j (key x t)).card :=
    Finset.one_lt_card.2 ⟨i, by simpa using hi, i', by simpa using hi', hne⟩
  have := (hF.zp_iff_rank x hj i1).2 (by rw [h1]; exact hc)
  exact this ⟨j, hj⟩ le_rfl

/-- If every key has bit `j` set, so does every output key. -/
theorem IsSort.all_true {k w : ℕ} {F : (Fin (k * w) → Bool) → Fin (k * w) → Bool}
    (hF : IsSort F) (x : Fin (k * w) → Bool) (j : Fin w) (h : ∀ i, x (pos i j) = true)
    (i : Fin k) : F x (pos i j) = true := by
  obtain ⟨π, hπ⟩ := (hF x).1
  exact (congrFun (hπ i) j).trans (h _)

/-- One key all zero, every other key with bit `j` set: the second smallest output key has bit `j`
set. -/
theorem IsSort.bit_one_true {k w : ℕ} {F : (Fin (k * w) → Bool) → Fin (k * w) → Bool}
    (hF : IsSort F) (x : Fin (k * w) → Bool) (j : Fin w) (i0 i1 : Fin k) (h1 : (i1 : ℕ) = 1)
    (hz : ∀ l, x (pos i0 l) = false) (ht : ∀ i, i ≠ i0 → x (pos i j) = true) :
    F x (pos i1 j) = true := by
  have hr := rank_lemma (hF x).1 (hF x).2 1 i1
  have hcard : (Finset.univ.filter fun t : Fin k => val (key x t) < 1).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun t : Fin k => val (key x t) < 1) ⊆ {i0} := by
      intro t ht'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
      rw [Finset.mem_singleton]
      by_contra hne
      have := val_pos (b := key x t) (j := j) (ht t hne)
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨π, hπ⟩ := (hF x).1
  have hge : ¬ val (key (F x) i1) < 1 := by
    rw [hr]; omega
  have hne : π i1 ≠ i0 := by
    intro e
    apply hge
    rw [hπ, e, val_eq_zero (b := key x i0) hz]
    omega
  exact (congrFun (hπ i1) j).trans (ht _ hne)

/-! ### The concrete setting: `n + 1` keys, zeroing the last one -/

/-- The first `j` bits of the last key. -/
def Tj (n w j : ℕ) : Finset (Fin ((n + 1) * w)) :=
  Finset.univ.filter fun p => ∃ j' : Fin w, (j' : ℕ) < j ∧ p = pos (Fin.last n) j'

theorem mem_Tj {n w j : ℕ} {p : Fin ((n + 1) * w)} :
    p ∈ Tj n w j ↔ ∃ j' : Fin w, (j' : ℕ) < j ∧ p = pos (Fin.last n) j' := by
  simp [Tj]

theorem pos_mem_Tj {n w j : ℕ} (i : Fin (n + 1)) (l : Fin w) :
    pos i l ∈ Tj n w j ↔ i = Fin.last n ∧ (l : ℕ) < j := by
  rw [mem_Tj]
  constructor
  · rintro ⟨j', hj', e⟩
    obtain ⟨e1, e2⟩ := pos_injective e
    subst e2
    exact ⟨e1, hj'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨l, h2, by rw [h1]⟩

theorem zeroOn_Tj_pos {n w j : ℕ} (z : Fin ((n + 1) * w) → Bool) (i : Fin (n + 1)) (l : Fin w) :
    zeroOn (Tj n w j) z (pos i l) = if i = Fin.last n ∧ (l : ℕ) < j then false else z (pos i l) := by
  simp only [zeroOn, pos_mem_Tj]

theorem upd_pos {k w : ℕ} (a : Fin k) (b : Fin w) (c : Bool) (z : Fin (k * w) → Bool)
    (i : Fin k) (l : Fin w) :
    upd (pos a b) c z (pos i l) = if i = a ∧ l = b then c else z (pos i l) := by
  by_cases h : i = a ∧ l = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have hne : pos i l ≠ pos a b := fun e => h (pos_injective e)
    simp [h, upd_ne hne]

theorem zeroOn_Tj_upd {n w j : ℕ} (hj : j < w) (y : Fin ((n + 1) * w) → Bool) :
    zeroOn (Tj n w j) (upd (pos (Fin.last n) ⟨j, hj⟩) false y) = zeroOn (Tj n w (j + 1)) y := by
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  rw [zeroOn_Tj_pos, zeroOn_Tj_pos, upd_pos]
  by_cases hi : i = Fin.last n
  · subst hi
    by_cases hl : (l : ℕ) < j
    · have : l ≠ ⟨j, hj⟩ := fun e => by rw [e] at hl; simp at hl
      simp [hl]
      omega
    · by_cases hl' : l = ⟨j, hj⟩
      · subst hl'; simp
      · have : ¬ (l : ℕ) < j + 1 := by
          intro h
          apply hl'
          apply Fin.ext
          simp only; omega
        simp [hl, hl', this]
  · simp [hi]

/-- **Fixing the next bit of the last key to `0` loses two classes** (`n ≥ 2`). -/
theorem step_kill {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    {S : Finset (BF ((n + 1) * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    {j : ℕ} (hj : j < w) :
    N ((S.image (precomp (zeroOn (Tj n w j)))).image
        (precomp (upd (pos (Fin.last n) ⟨j, hj⟩) false))) + 2 ≤
      N (S.image (precomp (zeroOn (Tj n w j)))) := by
  set e : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool := zeroOn (Tj n w j) with he
  let jj : Fin w := ⟨j, hj⟩
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hi0 : (i0 : ℕ) = 0 := rfl
  have hi1 : (i1 : ℕ) = 1 := rfl
  have h0L : i0 ≠ (Fin.last n) := fun h => by
    have := congrArg Fin.val h; simp [i0] at this; omega
  have h1L : i1 ≠ (Fin.last n) := fun h => by
    have := congrArg Fin.val h; simp [i1] at this; omega
  have h10 : i1 ≠ i0 := fun h => by
    have := congrArg Fin.val h; simp [i1, i0] at this
  have hts : pos (Fin.last n) jj ≠ pos i0 jj := fun h => h0L (pos_injective h).1.symm
  have epj : ∀ z i, e z (pos i jj) = z (pos i jj) := by
    intro z i
    simp [he, zeroOn_Tj_pos, jj]
  have eK : ∀ z (i : Fin (n + 1)), i ≠ (Fin.last n) → ∀ l, e z (pos i l) = z (pos i l) := by
    intro z i hi l
    simp [he, zeroOn_Tj_pos, hi]
  have hzK : ∀ z (i : Fin (n + 1)), i ≠ (Fin.last n) → (∀ l, z (pos i l) = false) → Zp j (key (e z) i) := by
    intro z i hi hz k _
    change e z (pos i k) = false
    rw [eK z i hi, hz]
  have hzL : ∀ z, z (pos (Fin.last n) jj) = false → Zp j (key (e z) (Fin.last n)) := by
    intro z hz k hk
    change e z (pos (Fin.last n) k) = false
    simp only [he, zeroOn_Tj_pos, true_and]
    by_cases hkj : (k : ℕ) < j
    · simp [hkj]
    · have : k = jj := Fin.ext (by simp only [jj]; omega)
      subst this
      simp [hz]
  have F0const : ∀ z, F (e (upd (pos (Fin.last n) jj) false z)) (pos i0 jj) = false := fun z =>
    hF.bit_zero_of_one _ hj (Fin.last n) i0 (hzL _ (by simp)) hi0
  -- the base points
  let z2 : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l, p ≠ pos i0 l)
  have z2_0 : ∀ l, z2 (pos i0 l) = false := fun l => by simp [z2]
  have z2_ne : ∀ i, i ≠ i0 → ∀ l, z2 (pos i l) = true := by
    intro i hi l
    simp only [z2, decide_eq_true_eq]
    intro l' h
    exact hi (pos_injective h).1
  let A := upd (pos i0 jj) true z2
  have hA : ∀ i, A (pos i jj) = true := by
    intro i
    simp only [A, upd_pos]
    by_cases hi : i = i0
    · simp [hi]
    · simp [hi, z2_ne i hi]
  have hf0A : F (e A) (pos i0 jj) = true := hF.all_true _ jj (fun i => by rw [epj, hA]) i0
  have hf0s : F (e (upd (pos i0 jj) false A)) (pos i0 jj) = false := by
    refine hF.bit_zero_of_one _ hj i0 i0 (hzK _ i0 h0L fun l => ?_) hi0
    simp only [A, upd_pos]
    by_cases hl : l = jj
    · simp [hl]
    · simp [hl, z2_0]
  have hf0z2 : F (e z2) (pos i0 jj) = false :=
    hF.bit_zero_of_one _ hj i0 i0 (hzK _ i0 h0L z2_0) hi0
  -- f0
  set f0 : BF ((n + 1) * w) := fun z => F (e z) (pos i0 jj) with hf0
  have hf0T : ¬Triv f0 := fun hT =>
    triv_dep_unique hT hts (z := A) (z' := A) (c := false) (c' := false)
      (by change F (e (upd (pos (Fin.last n) jj) false A)) _ ≠ F (e A) _
          rw [F0const, hf0A]; simp)
      (by change F (e (upd (pos i0 jj) false A)) _ ≠ F (e A) _
          rw [hf0s, hf0A]; simp)
  have hf0I : ¬IndepOf (pos (Fin.last n) jj) f0 := fun h => by
    have := h A false
    change F (e (upd (pos (Fin.last n) jj) false A)) _ = F (e A) _ at this
    rw [F0const, hf0A] at this; simp at this
  have hf0c : ∃ b, precomp (upd (pos (Fin.last n) jj) false) f0 = fun _ => b :=
    ⟨false, funext fun z => F0const z⟩
  -- f1
  set f1 : BF ((n + 1) * w) := fun z => F (e z) (pos i1 jj) with hf1
  have hf1_false : F (e (upd (pos (Fin.last n) jj) false z2)) (pos i1 jj) = false := by
    refine hF.bit_zero_of_two _ hj (Fin.last n) i0 i1 h0L.symm (hzL _ (by simp)) (hzK _ i0 h0L fun l => ?_) hi1
    rw [upd_ne (fun h => h0L (pos_injective h).1)]
    exact z2_0 l
  have hf1_true : F (e z2) (pos i1 jj) = true :=
    hF.bit_one_true _ jj i0 i1 hi1 (fun l => by rw [eK _ _ h0L]; exact z2_0 l)
      (fun i hi => by rw [epj]; exact z2_ne i hi jj)
  have hf1I : ¬IndepOf (pos (Fin.last n) jj) f1 := fun h => by
    have := h z2 false
    change F (e (upd (pos (Fin.last n) jj) false z2)) _ = F (e z2) _ at this
    rw [hf1_false, hf1_true] at this; simp at this
  have hf1norm : norm f1 ≠ norm f0 := by
    intro h
    rcases norm_eq_cases h with h | h
    · have := congrFun h z2
      change F (e z2) (pos i1 jj) = F (e z2) (pos i0 jj) at this
      rw [hf1_true, hf0z2] at this; simp at this
    · have := congrFun h (upd (pos (Fin.last n) jj) false z2)
      change F (e (upd (pos (Fin.last n) jj) false z2)) (pos i1 jj) =
        !F (e (upd (pos (Fin.last n) jj) false z2)) (pos i0 jj) at this
      rw [hf1_false, F0const] at this; simp at this
  let Y : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l, p ≠ pos i0 l ∧ p ≠ pos i1 l)
  have Y_0 : ∀ l, Y (pos i0 l) = false := fun l => by simp [Y]; exact ⟨l, by simp⟩
  have Y_1 : ∀ l, Y (pos i1 l) = false := fun l => by simp [Y]; exact ⟨l, by simp⟩
  have Y_ne : ∀ i, i ≠ i0 → i ≠ i1 → ∀ l, Y (pos i l) = true := by
    intro i hi hi' l
    simp only [Y, decide_eq_true_eq]
    intro l'
    exact ⟨fun h => hi (pos_injective h).1, fun h => hi' (pos_injective h).1⟩
  have hfY : F (e Y) (pos i1 jj) = false :=
    hF.bit_zero_of_two _ hj i0 i1 i1 h10.symm (hzK _ i0 h0L Y_0) (hzK _ i1 h1L Y_1) hi1
  have hf1T : ¬Triv f1 := by
    intro hT
    have a1 : F (e z2) (pos i1 jj) = f1 z2 := rfl
    have a2 : F (e (upd (pos (Fin.last n) jj) false z2)) (pos i1 jj) =
      f1 (upd (pos (Fin.last n) jj) false z2) := rfl
    have aY : F (e Y) (pos i1 jj) = f1 Y := rfl
    rw [hf1_true] at a1; rw [hf1_false] at a2; rw [hfY] at aY
    rcases hT with ⟨b, hb⟩ | ⟨k, b, hk⟩
    · rw [hb] at a1 a2; rw [← a1] at a2; simp at a2
    · rw [hk] at a1 a2 aY
      beta_reduce at a1 a2 aY
      by_cases hkt : k = pos (Fin.last n) jj
      · subst hkt
        have hz : z2 (pos (Fin.last n) jj) = true := z2_ne _ h0L.symm jj
        have hy : Y (pos (Fin.last n) jj) = true := Y_ne _ h0L.symm h1L.symm jj
        simp only [hz] at a1
        simp only [hy] at aY
        rw [a1] at aY; simp at aY
      · simp only [upd_ne hkt] at a2
        rw [← a1] at a2; simp at a2
  have hw0 := isWire_cmp e (zeroOn_atom (Tj n w j)) (hW (pos i0 jj))
  have hw1 := isWire_cmp e (zeroOn_atom (Tj n w j)) (hW (pos i1 jj))
  have hf0mem : f0 ∈ S.image (precomp e) := hw0.resolve_left fun ha => hf0T (atom_triv ha)
  have hf1mem : f1 ∈ S.image (precomp e) := hw1.resolve_left fun ha => hf1T (atom_triv ha)
  exact kill_two (sl_cmp e (zeroOn_atom _) hS) (pos (Fin.last n) jj) hf0mem hf0T hf0I hf0c
    ⟨f1, hf1mem, hf1T, hf1I, hf1norm⟩

/-- **Zeroing the first `j` bits of the last key loses `2 * j` classes** (`n ≥ 2`). -/
theorem kill_zeros {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    {S : Finset (BF ((n + 1) * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    ∀ j, j ≤ w → N (S.image (precomp (zeroOn (Tj n w j)))) + 2 * j ≤ N S
  | 0, _ => by
    have := N_cmp_le (zeroOn (Tj n w 0)) (zeroOn_atom _) S
    omega
  | j + 1, hj => by
    have ih := kill_zeros hn hF hS hW j (by omega)
    have hs := step_kill hn hF hS hW (j := j) (by omega)
    have e : (S.image (precomp (zeroOn (Tj n w j)))).image
        (precomp (upd (pos (Fin.last n) ⟨j, by omega⟩) false)) =
        S.image (precomp (zeroOn (Tj n w (j + 1)))) := by
      rw [Finset.image_image]
      congr 1
      funext f y
      simp only [Function.comp, precomp]
      rw [zeroOn_Tj_upd]
    rw [e] at hs
    omega

/-! ### Embedding `n` keys with a zero key -/

/-- `n` keys, followed by the key `0`. -/
def embK (n w : ℕ) (z : Fin (n * w) → Bool) : Fin ((n + 1) * w) → Bool :=
  ofKeys (Fin.snoc (α := fun _ => Fin w → Bool) (key z) (fun _ => false))

@[simp] theorem embK_cast (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) (l : Fin w) :
    embK n w z (pos i.castSucc l) = z (pos i l) := by
  simp [embK, key]

@[simp] theorem embK_last (n w : ℕ) (z : Fin (n * w) → Bool) (l : Fin w) :
    embK n w z (pos (Fin.last n) l) = false := by
  simp [embK]

theorem embK_atom (n w : ℕ) (p : Fin ((n + 1) * w)) : Atom (fun z => embK n w z p) := by
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  cases i using Fin.lastCases with
  | last => exact Or.inl ⟨false, by funext z; simp⟩
  | cast i => exact Or.inr ⟨pos i l, by funext z; simp⟩

theorem zeroOn_embK (n w : ℕ) (z : Fin (n * w) → Bool) :
    zeroOn (Tj n w w) (embK n w z) = embK n w z := by
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  rw [zeroOn_Tj_pos]
  by_cases h : i = Fin.last n
  · subst h; simp [l.isLt]
  · simp [h]

/-- **Fixing the last key to `0` loses `2 * w` classes** (`n ≥ 2`). -/
theorem kill_all {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    {S : Finset (BF ((n + 1) * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    N (S.image (precomp (embK n w))) + 2 * w ≤ N S := by
  have h1 := kill_zeros hn hF hS hW w le_rfl
  have e : S.image (precomp (embK n w)) =
      (S.image (precomp (zeroOn (Tj n w w)))).image (precomp (embK n w)) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    simp only [Function.comp, precomp]
    rw [zeroOn_embK]
  rw [e]
  have := N_cmp_le (embK n w) (embK_atom n w) (S.image (precomp (zeroOn (Tj n w w))))
  omega

/-! ### The sorter of the remaining keys -/

/-- The sorter of `n` keys obtained by dropping the smallest output key (the zero key). -/
def dropMin {n w : ℕ} (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool)
    (z : Fin (n * w) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i l => F (embK n w z) (pos i.succ l)

theorem dropMin_pos {n w : ℕ} (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool)
    (i : Fin n) (l : Fin w) :
    (fun z => dropMin F z (pos i l)) = precomp (embK n w) (fun z => F z (pos i.succ l)) := by
  funext z
  simp [dropMin, precomp]

theorem IsSort.dropMin {n w : ℕ} {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool}
    (hF : IsSort F) : IsSort (SortVsCheck.dropMin F) := by
  intro z
  set x := embK n w z with hx
  obtain ⟨π, hπ⟩ := (hF x).1
  have hsort := (hF x).2
  have hkx : key x (Fin.last n) = fun _ => false := by
    funext l; simp [key, hx]
  have hv0 : val (key (F x) 0) = 0 := by
    have := hsort 0 (π.symm (Fin.last n)) (Fin.zero_le _)
    rw [hπ (π.symm (Fin.last n)), Equiv.apply_symm_apply, hkx, val_const_false] at this
    omega
  have hk0 : key x (π 0) = fun _ => false := by
    apply val_injective
    rw [← hπ 0, hv0, val_const_false]
  let π2 : Equiv.Perm (Fin (n + 1)) := π.trans (Equiv.swap (π 0) (Fin.last n))
  have hπ2 : ∀ i, key (F x) i = key x (π2 i) := by
    intro i
    rw [hπ i]
    simp only [π2, Equiv.trans_apply]
    by_cases h1 : π i = π 0
    · rw [h1, Equiv.swap_apply_left, hk0, hkx]
    · by_cases h2 : π i = Fin.last n
      · rw [h2, Equiv.swap_apply_right, hk0, hkx]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hπ20 : π2 0 = Fin.last n := by simp [π2]
  have hne : ∀ i : Fin n, π2 i.succ ≠ Fin.last n := fun i h => by
    have := π2.injective (h.trans hπ20.symm)
    exact Fin.succ_ne_zero _ this
  let σ : Fin n → Fin n := fun i => (π2 i.succ).castPred (hne i)
  have hσ : ∀ i, (σ i).castSucc = π2 i.succ := fun i => Fin.castSucc_castPred _ _
  have hinj : Function.Injective σ := by
    intro a b h
    have : π2 a.succ = π2 b.succ := by rw [← hσ a, ← hσ b, h]
    exact Fin.succ_injective _ (π2.injective this)
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  have hkey : ∀ i, key (SortVsCheck.dropMin F z) i = key (F x) i.succ := by
    intro i
    funext l
    simp [SortVsCheck.dropMin, key, hx]
  refine ⟨⟨ρ, fun i => ?_⟩, fun i i' hii => ?_⟩
  · rw [hkey, hπ2]
    funext l
    have : ρ i = σ i := rfl
    rw [this, ← hσ i]
    simp [key, hx]
  · rw [hkey, hkey]
    exact hsort _ _ (Fin.succ_le_succ_iff.2 hii)

/-- **The family statement.** For `n ≥ 2`, a family containing the outputs of a sorter of
`n + 1` keys becomes, after fixing the last key to `0`, a family containing the outputs of a
sorter of `n` keys, and loses at least `2 * w` classes. -/
theorem sl_key_zero {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    {S : Finset (BF ((n + 1) * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    SL (S.image (precomp (embK n w))) ∧ IsSort (dropMin F) ∧
      (∀ p, IsWire (S.image (precomp (embK n w))) (fun z => dropMin F z p)) ∧
      N (S.image (precomp (embK n w))) + 2 * w ≤ N S := by
  refine ⟨sl_cmp _ (embK_atom n w) hS, hF.dropMin, ?_, kill_all hn hF hS hW⟩
  intro p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  rw [dropMin_pos]
  exact isWire_cmp _ (embK_atom n w) (hW _)

/-- Every straight-line family containing the outputs of a sorter of `n` keys of `w` bits has at
least `B` non-trivial classes. -/
def SortFamBound (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ N S

/-- **One more key costs `2 * w` more classes** (`n ≥ 2`). -/
theorem sortFamBound_succ {n : ℕ} (hn : 2 ≤ n) (w B : ℕ) (h : SortFamBound n w B) :
    SortFamBound (n + 1) w (B + 2 * w) := by
  intro S F hF hS hW
  obtain ⟨h1, h2, h3, h4⟩ := sl_key_zero hn hF hS hW
  have := h _ _ h2 h1 h3
  omega

/-- Iterated form, from `2` keys. -/
theorem sortFamBound_iter (w B2 : ℕ) (h : SortFamBound 2 w B2) :
    ∀ k : ℕ, SortFamBound (2 + k) w (B2 + 2 * w * k)
  | 0 => by simpa using h
  | k + 1 => by
    have := sortFamBound_succ (n := 2 + k) (by omega) w _ (sortFamBound_iter w B2 h k)
    have e : B2 + 2 * w * (k + 1) = B2 + 2 * w * k + 2 * w := by ring
    rw [e]
    exact this

/-- From `2` keys to `n ≥ 2` keys: `N ≥ B2 + 2 * w * (n - 2)`. -/
theorem sortFamBound_of_two {n : ℕ} (hn : 2 ≤ n) (w B2 : ℕ) (h : SortFamBound 2 w B2) :
    SortFamBound n w (B2 + 2 * w * (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have := sortFamBound_iter w B2 h k
  rwa [Nat.add_sub_cancel_left]

end SortVsCheck
