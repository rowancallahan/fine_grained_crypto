module

public import SortVsCheck.Cell35Bridge

/-!
# L1 (one-loss case): at least two dependent non-output classes

For a straight-line family `S` computing a family of "outputs" `o i` that all depend on a control
variable `t`, if fixing `t := 0` loses at most one class (`N S ≤ N (S|t:=0) + 1`), and the outputs
satisfy a *row condition* (for every output `o i` there are two rows `R0, R1` on which `o i` does
not change with `t`, takes different values, and on each of which some output does change), then
`S` has two distinct classes that depend on `t`, are non-trivial and are not output classes.

The row condition holds for the single-control sorting projection at low width `≥ 2`
(`sortBit`, width two proved below), and fails at width one.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace AstraL1

/-- The literal `x_t` up to sign. -/
def lit {m : ℕ} (t : Fin m) (b : Bool) : BF m := fun z => xor b (z t)

theorem norm_eq_iff {m : ℕ} (f : BF m) (a b : Fin m → Bool) :
    norm f a = norm f b ↔ f a = f b := by
  rcases norm_cases f with h | h <;> rw [h] <;> simp

theorem indepOf_norm_iff {m : ℕ} {t : Fin m} (f : BF m) :
    IndepOf t (norm f) ↔ IndepOf t f := by
  unfold IndepOf
  simp only [norm_eq_iff]

theorem triv_cases_t {m : ℕ} {t : Fin m} {W : BF m} (h : Triv W) :
    IndepOf t W ∨ ∃ b, W = lit t b := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl fun _ _ => rfl
  · by_cases hi : i = t
    · subst hi; exact Or.inr ⟨b, rfl⟩
    · exact Or.inl fun z c => by simp [upd_ne hi]

theorem bool_cov (p q y : Bool) (h : p ≠ q) : y = p ∨ y = q := by
  cases p <;> cases q <;> cases y <;> simp_all

/-- **Two constant columns.**  If `h = ψ(x, w)` with `w` independent of `t`, `x` toggles with `t`
on two rows `R0, R1`, and `h` does not change with `t` on either row but takes different values
there, then `h` is independent of `t`: the gate `ψ` would need two different constant columns,
leaving no changing row. -/
theorem cols {m : ℕ} {t : Fin m} (ψ : Bool → Bool → Bool) (x w h : BF m)
    (hh : h = fun z => ψ (x z) (w z)) (hw : IndepOf t w) (R0 R1 : Fin m → Bool)
    (hx0 : x (upd t false R0) ≠ x (upd t true R0))
    (hx1 : x (upd t false R1) ≠ x (upd t true R1))
    (h0 : h (upd t false R0) = h (upd t true R0))
    (h1 : h (upd t false R1) = h (upd t true R1))
    (hne : h (upd t false R0) ≠ h (upd t false R1)) : IndepOf t h := by
  subst hh
  have a0 := hw R0
  have a1 := hw R1
  simp only [a0, a1] at h0 h1 hne
  have C0 : ∀ y, ψ y (w R0) = ψ (x (upd t false R0)) (w R0) := by
    intro y
    rcases bool_cov _ _ y hx0 with rfl | rfl
    · rfl
    · exact h0.symm
  have C1 : ∀ y, ψ y (w R1) = ψ (x (upd t false R1)) (w R1) := by
    intro y
    rcases bool_cov _ _ y hx1 with rfl | rfl
    · rfl
    · exact h1.symm
  have hne01 : w R0 ≠ w R1 := by
    intro e
    apply hne
    calc ψ (x (upd t false R0)) (w R0) = ψ (x (upd t false R1)) (w R0) := (C0 _).symm
      _ = ψ (x (upd t false R1)) (w R1) := by rw [e]
  intro z c
  show ψ (x (upd t c z)) (w (upd t c z)) = ψ (x z) (w z)
  rw [hw z c]
  rcases bool_cov _ _ (w z) hne01 with e | e
  · rw [e]; exact (C0 _).trans (C0 _).symm
  · rw [e]; exact (C1 _).trans (C1 _).symm

theorem gate_form {m : ℕ} {t : Fin m} (x : BF m) (f : Bool → Bool → Bool) (u v : BF m)
    (hu : IndepOf t u ∨ ∃ b, u = fun z => xor b (x z))
    (hv : IndepOf t v ∨ ∃ b, v = fun z => xor b (x z))
    (hnot : ¬(IndepOf t u ∧ IndepOf t v)) :
    ∃ (ψ : Bool → Bool → Bool) (w : BF m), IndepOf t w ∧
      (fun z => f (u z) (v z)) = fun z => ψ (x z) (w z) := by
  rcases hu with hu | ⟨b, rfl⟩
  · rcases hv with hv | ⟨b', rfl⟩
    · exact absurd ⟨hu, hv⟩ hnot
    · exact ⟨fun a y => f y (xor b' a), u, hu, by funext z; rfl⟩
  · rcases hv with hv | ⟨b', rfl⟩
    · exact ⟨fun a y => f (xor b a) y, v, hv, by funext z; rfl⟩
    · exact ⟨fun a _ => f (xor b a) (xor b' a), fun _ => false, fun _ _ => rfl, by funext z; rfl⟩

section Der

variable {m : ℕ} {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
  {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m}

/-- A gate reading the raw control (up to sign) is non-new after fixing the control. -/
theorem reader_nonnew (D : Theta.Der S n g op U V) (t : Fin m) (c : Bool) {j : ℕ} (hj : j < n)
    (h : (∃ b, U j = lit t b) ∨ ∃ b, V j = lit t b) : Theta.NonNew g (upd t c) j := by
  have hat := upd_atom t c
  have hgj := D.gate j hj
  rcases h with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine nonnew_of_phi hat (fun x => op j (xor b c) x) (D.wV j hj) ?_
    funext z
    simp only [precomp]
    rw [hgj]
    simp [hb, lit]
  · refine nonnew_of_phi hat (fun x => op j x (xor b c)) (D.wU j hj) ?_
    funext z
    simp only [precomp]
    rw [hgj]
    simp [hb, lit]

/-- With at most one loss, at most one index is non-new. -/
theorem nonnew_unique (D : Theta.Der S n g op U V) (t : Fin m) (c : Bool)
    (hloss : N S ≤ N (S.image (precomp (upd t c))) + 1) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (ni : Theta.NonNew g (upd t c) i) (nj : Theta.NonNew g (upd t c) j) :
    False := by
  have := Theta.kill_of_nonnew D (upd t c) (upd_atom t c) {i, j} (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨hi, ni⟩
    · exact ⟨hj, nj⟩)
  rw [Finset.card_pair hij] at this
  omega

end Der

/-- **L1, one-loss case, abstract form.** -/
theorem l1_core {m : ℕ} {ι : Type} [Nonempty ι] {S : Finset (BF m)} (hS : SL S) (t : Fin m)
    (hloss : N S ≤ N (S.image (precomp (upd t false))) + 1)
    (o : ι → BF m) (ho : ∀ i, o i ∈ S ∧ ¬Triv (o i) ∧ ¬IndepOf t (o i))
    (hrows : ∀ i, ∃ R0 R1 : Fin m → Bool,
      o i (upd t false R0) = o i (upd t true R0) ∧ o i (upd t false R1) = o i (upd t true R1) ∧
      o i (upd t false R0) ≠ o i (upd t false R1) ∧
      (∃ j, o j (upd t false R0) ≠ o j (upd t true R0)) ∧
      (∃ j, o j (upd t false R1) ≠ o j (upd t true R1))) :
    ∃ f1 ∈ S, ∃ f2 ∈ S, ¬Triv f1 ∧ ¬Triv f2 ∧ ¬IndepOf t f1 ∧ ¬IndepOf t f2 ∧
      norm f1 ≠ norm f2 ∧ (∀ i, norm f1 ≠ norm (o i)) ∧ (∀ i, norm f2 ≠ norm (o i)) := by
  obtain ⟨n, g, op, U, V, D⟩ := Theta.exists_der hS
  suffices key : ∃ i < n, ∃ i' < n, i ≠ i' ∧ ¬IndepOf t (g i) ∧ ¬IndepOf t (g i') ∧
      (∀ k, g i ≠ norm (o k)) ∧ (∀ k, g i' ≠ norm (o k)) by
    obtain ⟨i, hi, i', hi', hne, hd, hd', ho1, ho2⟩ := key
    obtain ⟨f1, hf1, e1⟩ := D.mem i hi
    obtain ⟨f2, hf2, e2⟩ := D.mem i' hi'
    refine ⟨f1, hf1, f2, hf2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← triv_norm, e1]; exact D.nt i hi
    · rw [← triv_norm, e2]; exact D.nt i' hi'
    · intro h; apply hd; rw [← e1]; exact (indepOf_norm_iff f1).2 h
    · intro h; apply hd'; rw [← e2]; exact (indepOf_norm_iff f2).2 h
    · rw [e1, e2]; exact fun h => hne (D.inj i hi i' hi' h)
    · intro k h; rw [e1] at h; exact ho1 k h
    · intro k h; rw [e2] at h; exact ho2 k h
  by_contra hcon
  have hcon' : ∀ i < n, ∀ i' < n, ¬IndepOf t (g i) → ¬IndepOf t (g i') →
      (∀ k, g i ≠ norm (o k)) → (∀ k, g i' ≠ norm (o k)) → i = i' := by
    intro i hi i' hi' h1 h2 h3 h4
    by_contra hne
    exact hcon ⟨i, hi, i', hi', hne, h1, h2, h3, h4⟩
  have hout : ∀ k, ∃ i < n, norm (o k) = g i := fun k => D.cover _ (ho k).1 (ho k).2.1
  have hdep_out : ∀ i k, norm (o k) = g i → ¬IndepOf t (g i) := by
    intro i k h hind
    rw [← h] at hind
    exact (ho k).2.2 ((indepOf_norm_iff _).1 hind)
  obtain ⟨k0⟩ := ‹Nonempty ι›
  have hex : ∃ i, i < n ∧ ¬IndepOf t (g i) := by
    obtain ⟨i, hi, e⟩ := hout k0
    exact ⟨i, hi, hdep_out i k0 e⟩
  obtain ⟨i1, ⟨hi1, hd1⟩, hmin⟩ : ∃ i1, (i1 < n ∧ ¬IndepOf t (g i1)) ∧
      ∀ l < i1, ¬(l < n ∧ ¬IndepOf t (g l)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
  have hearly : ∀ l < i1, IndepOf t (g l) := fun l hl => by
    by_contra h
    exact hmin l hl ⟨lt_trans hl hi1, h⟩
  have opcls : ∀ W : BF m, (Triv W ∨ ∃ l < i1, W = g l) →
      IndepOf t W ∨ ∃ b, W = fun z => xor b (z t) := by
    rintro W (hT | ⟨l, hl, rfl⟩)
    · exact triv_cases_t hT
    · exact Or.inl (hearly l hl)
  have hnot : ¬(IndepOf t (U i1) ∧ IndepOf t (V i1)) := by
    rintro ⟨hu, hv⟩
    apply hd1
    rw [D.gate i1 hi1]
    exact indepOf_op _ _ _ hu hv
  have hreader : (∃ b, U i1 = lit t b) ∨ ∃ b, V i1 = lit t b := by
    rcases opcls _ (D.wU i1 hi1) with hu | ⟨b, hb⟩
    · rcases opcls _ (D.wV i1 hi1) with hv | ⟨b, hb⟩
      · exact absurd ⟨hu, hv⟩ hnot
      · exact Or.inr ⟨b, hb⟩
    · exact Or.inl ⟨b, hb⟩
  have nn1 := reader_nonnew D t false hi1 hreader
  have H4 : ∀ j < n, j ≠ i1 → (∀ b, U j ≠ lit t b) ∧ (∀ b, V j ≠ lit t b) := by
    intro j hj hne
    constructor
    · intro b hb
      exact nonnew_unique D t false hloss hi1 hj (Ne.symm hne) nn1
        (reader_nonnew D t false hj (Or.inl ⟨b, hb⟩))
    · intro b hb
      exact nonnew_unique D t false hloss hi1 hj (Ne.symm hne) nn1
        (reader_nonnew D t false hj (Or.inr ⟨b, hb⟩))
  -- propagation of "no toggle"
  have prop : ∀ R, g i1 (upd t false R) = g i1 (upd t true R) →
      ∀ i < n, g i (upd t false R) = g i (upd t true R) := by
    intro R hR i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases hii : i = i1
      · subst hii; exact hR
      · have hgate := D.gate i hi
        have e : ∀ W : BF m, (∀ b, W ≠ lit t b) → (Triv W ∨ ∃ l < i, W = g l) →
            W (upd t false R) = W (upd t true R) := by
          intro W hW
          rintro (hT | ⟨l, hl, rfl⟩)
          · rcases triv_cases_t (t := t) hT with hI | ⟨b, hb⟩
            · rw [hI R false, hI R true]
            · exact absurd hb (hW b)
          · exact ih l hl (lt_trans hl hi)
        rw [hgate]
        show op i (U i (upd t false R)) (V i (upd t false R)) =
          op i (U i (upd t true R)) (V i (upd t true R))
        rw [e (U i) (H4 i hi hii).1 (D.wU i hi), e (V i) (H4 i hi hii).2 (D.wV i hi)]
  have outTog : ∀ j R, o j (upd t false R) ≠ o j (upd t true R) →
      g i1 (upd t false R) ≠ g i1 (upd t true R) := by
    intro j R hj hc
    obtain ⟨i, hi, e⟩ := hout j
    have := prop R hc i hi
    rw [← e] at this
    exact hj ((norm_eq_iff _ _ _).1 this)
  -- the first dependent gate is not an output class
  have hi1not : ∀ k, g i1 ≠ norm (o k) := by
    intro k hk
    obtain ⟨R0, R1, u0, u1, d01, -, -⟩ := hrows k
    obtain ⟨ψ, w, hw, hform⟩ := gate_form (t := t) (fun z => z t) (op i1) (U i1) (V i1)
      (opcls _ (D.wU i1 hi1)) (opcls _ (D.wV i1 hi1)) hnot
    have hg1 : g i1 = fun z => ψ (z t) (w z) := (D.gate i1 hi1).trans hform
    apply hd1
    refine cols ψ (fun z => z t) w (g i1) hg1 hw R0 R1 (by simp) (by simp) ?_ ?_ ?_
    · rw [hk]; exact (norm_eq_iff _ _ _).2 u0
    · rw [hk]; exact (norm_eq_iff _ _ _).2 u1
    · rw [hk]; exact fun h => d01 ((norm_eq_iff _ _ _).1 h)
  -- the first output class
  have hexo : ∃ j, j < n ∧ ∃ k, norm (o k) = g j := by
    obtain ⟨i, hi, e⟩ := hout k0
    exact ⟨i, hi, k0, e⟩
  obtain ⟨j1, ⟨hj1, k1, hk1⟩, hminj⟩ : ∃ j1, (j1 < n ∧ ∃ k, norm (o k) = g j1) ∧
      ∀ l < j1, ¬(l < n ∧ ∃ k, norm (o k) = g l) :=
    ⟨Nat.find hexo, Nat.find_spec hexo, fun l hl => Nat.find_min hexo hl⟩
  have hj1d : ¬IndepOf t (g j1) := hdep_out j1 k1 hk1
  have hj1ne : j1 ≠ i1 := by
    intro h
    exact hi1not k1 (by rw [← h]; exact hk1.symm)
  have hearly2 : ∀ l < j1, IndepOf t (g l) ∨ l = i1 := by
    intro l hl
    by_cases hdl : IndepOf t (g l)
    · exact Or.inl hdl
    · refine Or.inr (hcon' l (lt_trans hl hj1) i1 hi1 hdl hd1 ?_ hi1not)
      intro k hk
      exact hminj l hl ⟨lt_trans hl hj1, k, hk.symm⟩
  have opcls2 : ∀ W : BF m, (∀ b, W ≠ lit t b) → (Triv W ∨ ∃ l < j1, W = g l) →
      IndepOf t W ∨ ∃ b, W = fun z => xor b (g i1 z) := by
    intro W hW
    rintro (hT | ⟨l, hl, rfl⟩)
    · rcases triv_cases_t (t := t) hT with h | ⟨b, hb⟩
      · exact Or.inl h
      · exact absurd hb (hW b)
    · rcases hearly2 l hl with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨false, by funext z; simp⟩
  have hnot2 : ¬(IndepOf t (U j1) ∧ IndepOf t (V j1)) := by
    rintro ⟨hu, hv⟩
    apply hj1d
    rw [D.gate j1 hj1]
    exact indepOf_op _ _ _ hu hv
  obtain ⟨ψ, w, hw, hform⟩ := gate_form (t := t) (g i1) (op j1) (U j1) (V j1)
    (opcls2 _ (H4 j1 hj1 hj1ne).1 (D.wU j1 hj1)) (opcls2 _ (H4 j1 hj1 hj1ne).2 (D.wV j1 hj1))
    hnot2
  have hg2 : g j1 = fun z => ψ (g i1 z) (w z) := (D.gate j1 hj1).trans hform
  obtain ⟨R0, R1, u0, u1, d01, ⟨j0, t0⟩, ⟨j0', t1⟩⟩ := hrows k1
  apply hj1d
  refine cols ψ (g i1) w (g j1) hg2 hw R0 R1 (outTog j0 R0 t0) (outTog j0' R1 t1) ?_ ?_ ?_
  · rw [← hk1]; exact (norm_eq_iff _ _ _).2 u0
  · rw [← hk1]; exact (norm_eq_iff _ _ _).2 u1
  · rw [← hk1]; exact fun h => d01 ((norm_eq_iff _ _ _).1 h)

/-! ### The width-two single-control sorting projection -/

/-- Low words `a, b, c` (two bits each, `z 0 + 2 z 1`, ...); the control is `z 6`. -/
def wa (z : Fin 7 → Bool) : ℕ := (z 0).toNat + 2 * (z 1).toNat
def wb (z : Fin 7 → Bool) : ℕ := (z 2).toNat + 2 * (z 3).toNat
def wc (z : Fin 7 → Bool) : ℕ := (z 4).toNat + 2 * (z 5).toNat

/-- Output words: control `0` gives `sort(a,b,c)`; control `1` gives `(min(a,b), max(a,b), c)`. -/
def sOut (z : Fin 7 → Bool) : Fin 3 → ℕ :=
  if z 6 then ![min (wa z) (wb z), max (wa z) (wb z), wc z]
  else ![min (wa z) (min (wb z) (wc z)),
    wa z + wb z + wc z - min (wa z) (min (wb z) (wc z)) - max (wa z) (max (wb z) (wc z)),
    max (wa z) (max (wb z) (wc z))]

/-- Output bit `p` of output word `k`. -/
def sortBit (k : Fin 3) (p : Fin 2) : BF 7 := fun z => (sOut z k).testBit p

/-- Witness rows (as bit masks). -/
def r0 : Fin 3 → Fin 2 → ℕ := ![![1, 1], ![2, 1], ![2, 1]]
def r1 : Fin 3 → Fin 2 → ℕ := ![![22, 43], ![5, 10], ![19, 35]]
def rowN (a : ℕ) : Fin 7 → Bool := fun i => a.testBit i

theorem sortBit_nt : ∀ k p, ¬Triv (sortBit k p) := by
  intro k p
  rw [triv7_iff]
  revert k p
  decide +kernel

theorem sortBit_dep : ∀ k p, ¬IndepOf 6 (sortBit k p) := by
  intro k p h
  have key : ∀ k p, ∃ (z : Fin 7 → Bool) (c : Bool), sortBit k p (upd 6 c z) ≠ sortBit k p z := by
    decide +kernel
  obtain ⟨z, c, hne⟩ := key k p
  exact hne (h z c)

theorem sortBit_rows : ∀ (k : Fin 3) (p : Fin 2),
    sortBit k p (upd 6 false (rowN (r0 k p))) = sortBit k p (upd 6 true (rowN (r0 k p))) ∧
    sortBit k p (upd 6 false (rowN (r1 k p))) = sortBit k p (upd 6 true (rowN (r1 k p))) ∧
    sortBit k p (upd 6 false (rowN (r0 k p))) ≠ sortBit k p (upd 6 false (rowN (r1 k p))) ∧
    (∃ j : Fin 3 × Fin 2, sortBit j.1 j.2 (upd 6 false (rowN (r0 k p))) ≠
      sortBit j.1 j.2 (upd 6 true (rowN (r0 k p)))) ∧
    (∃ j : Fin 3 × Fin 2, sortBit j.1 j.2 (upd 6 false (rowN (r1 k p))) ≠
      sortBit j.1 j.2 (upd 6 true (rowN (r1 k p)))) := by
  decide +kernel

/-- **L1 at low width two, one-loss case.**  Every straight-line family containing the six
outputs of the single-control sorting projection (control `z 6 = 0`: `sort(a,b,c)`; control `1`:
`(min(a,b), max(a,b), c)`; 2-bit low words) as wires, for which fixing the control to `0` loses at
most one class, has two distinct non-trivial classes that depend on the control and are not
output classes. -/
theorem l1_width_two_le {S : Finset (BF 7)} (hS : SL S) (hW : ∀ k p, IsWire S (sortBit k p))
    (hloss : N S ≤ N (S.image (precomp (upd 6 false))) + 1) :
    ∃ f1 ∈ S, ∃ f2 ∈ S, ¬Triv f1 ∧ ¬Triv f2 ∧ ¬IndepOf 6 f1 ∧ ¬IndepOf 6 f2 ∧
      norm f1 ≠ norm f2 ∧ (∀ k p, norm f1 ≠ norm (sortBit k p)) ∧
      (∀ k p, norm f2 ≠ norm (sortBit k p)) := by
  have hmem : ∀ k p, sortBit k p ∈ S := fun k p =>
    (hW k p).resolve_left fun h => sortBit_nt k p (atom_triv h)
  obtain ⟨f1, hf1, f2, hf2, a1, a2, a3, a4, a5, a6, a7⟩ :=
    l1_core (ι := Fin 3 × Fin 2) hS 6 hloss (fun j => sortBit j.1 j.2)
      (fun j => ⟨hmem _ _, sortBit_nt _ _, sortBit_dep _ _⟩)
      (fun j => ⟨rowN (r0 j.1 j.2), rowN (r1 j.1 j.2), sortBit_rows j.1 j.2⟩)
  exact ⟨f1, hf1, f2, hf2, a1, a2, a3, a4, a5, fun k p => a6 (k, p), fun k p => a7 (k, p)⟩

/-- The same with the loss written as an equation. -/
theorem l1_width_two {S : Finset (BF 7)} (hS : SL S) (hW : ∀ k p, IsWire S (sortBit k p))
    (hloss : N (S.image (precomp (upd 6 false))) + 1 = N S) :
    ∃ f1 ∈ S, ∃ f2 ∈ S, ¬Triv f1 ∧ ¬Triv f2 ∧ ¬IndepOf 6 f1 ∧ ¬IndepOf 6 f2 ∧
      norm f1 ≠ norm f2 ∧ (∀ k p, norm f1 ≠ norm (sortBit k p)) ∧
      (∀ k p, norm f2 ≠ norm (sortBit k p)) :=
  l1_width_two_le hS hW hloss.ge

end AstraL1

#print axioms AstraL1.cols
#print axioms AstraL1.l1_core
#print axioms AstraL1.l1_width_two

end SortVsCheck
