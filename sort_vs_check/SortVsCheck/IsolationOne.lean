module

public import SortVsCheck.Isolation
public import SortVsCheck.KeyZero

/-!
# The isolation step with `(a, b, K) = (1, 1, 1)`

`isolationSem_one : IsolationSem 1 1 1 w0` for every `w0`.

Restriction `ι`: the last key becomes `0` (all bits), and every other key gets top bit `1`
(its low bits stay free).  Then the output is `0` followed by the sorted other keys, so

* the top bits of the `n + 1` output keys, `(r, 0)`, become constants (`0, 1, …, 1`);
* the bits `(0, j)`, `j = 1 … w`, of the smallest output key become the constant `0`.

These `n + 1 + w` output functions are pairwise distinct non-trivial classes of `S`
(each is `0` on the all-zero input; tops are distinct thresholds; the low bits are told apart
by inputs with all keys equal), so `drop_set` gives `N (image) + (n + w + 1) ≤ N S`.
The image family contains the outputs of the `n`-key `w`-bit sorter `lowSort1 (dropMin F)`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Prepending the top bit `1` -/

/-- Prepend a `1` bit to every key. -/
def emb1n (n w : ℕ) (z : Fin (n * w) → Bool) : Fin (n * (w + 1)) → Bool :=
  ofKeys fun i => Fin.cons (α := fun _ => Bool) true (key z i)

@[simp] theorem emb1n_zero (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) :
    emb1n n w z (pos i 0) = true := by
  simp [emb1n]

@[simp] theorem emb1n_succ (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) (j : Fin w) :
    emb1n n w z (pos i j.succ) = z (pos i j) := by
  simp [emb1n, key]

theorem emb1n_atom (n w : ℕ) (p : Fin (n * (w + 1))) : Atom (fun z => emb1n n w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero => exact Or.inl ⟨true, by funext z; simp⟩
  | succ j => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem val_key_emb1n (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) :
    val (key (emb1n n w z) i) = 2 ^ w + val (key z i) := by
  rw [val_cons]
  simp [key]
  rfl

/-- The sorter of the low bits obtained from a sorter by fixing all top bits to `1`. -/
def lowSort1 {n w : ℕ} (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool)
    (z : Fin (n * w) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i j => F (emb1n n w z) (pos i j.succ)

theorem IsSort.lowSort1 {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) : IsSort (lowSort1 F) := by
  intro z
  obtain ⟨π, hπ⟩ := (hF (emb1n n w z)).1
  have hk : ∀ i, key (SortVsCheck.lowSort1 F z) i = key z (π i) := by
    intro i
    funext j
    have := congrFun (hπ i) j.succ
    change F (emb1n n w z) (pos i j.succ) = emb1n n w z (pos (π i) j.succ) at this
    rw [emb1n_succ] at this
    simpa [SortVsCheck.lowSort1, key] using this
  refine ⟨⟨π, hk⟩, fun i j hij => ?_⟩
  have := (hF (emb1n n w z)).2 i j hij
  rw [hπ, hπ, val_key_emb1n, val_key_emb1n] at this
  rw [hk, hk]
  omega

/-! ### The restriction and the residual sorter -/

/-- The restriction: low bits free, tops of the first `n` keys `1`, the last key `0`. -/
def isoE (n w : ℕ) (z : Fin (n * w) → Bool) : Fin ((n + 1) * (w + 1)) → Bool :=
  embK n (w + 1) (emb1n n w z)

theorem isoE_atom (n w : ℕ) (p : Fin ((n + 1) * (w + 1))) : Atom (fun z => isoE n w z p) := by
  rcases embK_atom n (w + 1) p with ⟨b, hb⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨b, by funext z; simpa [isoE] using congrFun hb (emb1n n w z)⟩
  · rcases emb1n_atom n w q with ⟨b, hb⟩ | ⟨q', hq'⟩
    · exact Or.inl ⟨b, by
        funext z
        have h1 := congrFun hq (emb1n n w z)
        have h2 := congrFun hb z
        simp only [isoE]; rw [h1, h2]⟩
    · exact Or.inr ⟨q', by
        funext z
        have h1 := congrFun hq (emb1n n w z)
        have h2 := congrFun hq' z
        simp only [isoE]; rw [h1, h2]⟩

/-- The residual `n`-key `w`-bit sorter. -/
def isoF {n w : ℕ} (F : (Fin ((n + 1) * (w + 1)) → Bool) → Fin ((n + 1) * (w + 1)) → Bool) :
    (Fin (n * w) → Bool) → Fin (n * w) → Bool :=
  lowSort1 (dropMin F)

theorem isoF_pos {n w : ℕ}
    (F : (Fin ((n + 1) * (w + 1)) → Bool) → Fin ((n + 1) * (w + 1)) → Bool)
    (i : Fin n) (l : Fin w) :
    (fun z => isoF F z (pos i l)) = precomp (isoE n w) (fun z => F z (pos i.succ l.succ)) := by
  funext z
  simp [isoF, lowSort1, SortVsCheck.dropMin, isoE, precomp]

/-! ### Facts about sorter outputs -/

theorem isoValPos : ∀ {w : ℕ} (b : Fin w → Bool) (j : Fin w), b j = true → 0 < val b
  | 0, _, j, _ => j.elim0
  | w + 1, b, j, h => by
    simp only [val]
    induction j using Fin.lastCases with
    | last => rw [h]; simp
    | cast j =>
      have := isoValPos (fun j : Fin w => b j.castSucc) j h
      omega

/-- If all keys of `x` are `b`, all output keys are `b`. -/
theorem out_all_eq {k W : ℕ} {F : (Fin (k * W) → Bool) → Fin (k * W) → Bool} (hF : IsSort F)
    {x : Fin (k * W) → Bool} {b : Fin W → Bool} (hx : ∀ i l, x (pos i l) = b l)
    (i : Fin k) (l : Fin W) : F x (pos i l) = b l := by
  obtain ⟨π, hπ⟩ := (hF x).1
  have := congrFun (hπ i) l
  change F x (pos i l) = x (pos (π i) l) at this
  rw [this, hx]

/-- If some key of `x` is `0`, the smallest output key is `0`. -/
theorem out_zero_key {n W : ℕ} {F : (Fin ((n + 1) * W) → Bool) → Fin ((n + 1) * W) → Bool}
    (hF : IsSort F) {x : Fin ((n + 1) * W) → Bool} (i : Fin (n + 1))
    (h : ∀ l, x (pos i l) = false) (l : Fin W) : F x (pos 0 l) = false := by
  have hr := rank_lemma (hF x).1 (hF x).2 1 0
  have hi : val (key x i) < 1 := by
    have : key x i = fun _ => false := funext fun l => h l
    rw [this, val_const_false]; omega
  have hc : 0 < (Finset.univ.filter fun t : Fin (n + 1) => val (key x t) < 1).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have h0 : val (key (F x) 0) < 1 := hr.2 (by simpa using hc)
  by_contra hne
  have ht : F x (pos 0 l) = true := by simpa using hne
  have := isoValPos (key (F x) 0) l ht
  omega

/-- Input with top bits `false` exactly on `Z`, all other bits `false`. -/
def topIn {m W : ℕ} (Z : Finset (Fin m)) : Fin (m * (W + 1)) → Bool :=
  ofKeys fun i l => if l = 0 then decide (i ∉ Z) else false

theorem topIn_pos {m W : ℕ} (Z : Finset (Fin m)) (i : Fin m) (l : Fin (W + 1)) :
    (topIn Z : Fin (m * (W + 1)) → Bool) (pos i l) = if l = 0 then decide (i ∉ Z) else false := by
  simp [topIn]

theorem top_out {n W : ℕ} {F : (Fin ((n + 1) * (W + 1)) → Bool) → Fin ((n + 1) * (W + 1)) → Bool}
    (hF : IsSort F) (Z : Finset (Fin (n + 1))) (r : Fin (n + 1)) :
    F (topIn Z) (pos r 0) = false ↔ (r : ℕ) < Z.card := by
  rw [hF.top]
  have : (Finset.univ.filter fun t : Fin (n + 1) => topIn (W := W) Z (pos t 0) = false) = Z := by
    ext t; simp [topIn_pos]
  rw [this]

theorem topIn_dep {m W : ℕ} (Z : Finset (Fin m)) (a : Fin m)
    (k : Fin (m * (W + 1))) (hk : k ≠ pos a 0) : topIn Z k = topIn (insert a Z) k := by
  obtain ⟨t, l, rfl⟩ := pos_surjective k
  rw [topIn_pos, topIn_pos]
  by_cases hl : l = 0
  · subst hl
    have : t ≠ a := fun h => hk (by rw [h])
    simp [this]
  · simp [hl]

/-- All keys equal to the unit vector `e_j`. -/
def unitAll {m W : ℕ} (j : Fin W) : Fin (m * W) → Bool := ofKeys fun _ l => decide (l = j)

/-- All keys equal to `e_j` except key `a`, which is `0`. -/
def unitExc {m W : ℕ} (a : Fin m) (j : Fin W) : Fin (m * W) → Bool :=
  ofKeys fun t l => if t = a then false else decide (l = j)

theorem unitExc_dep {m W : ℕ} (a : Fin m) (j : Fin W) (k : Fin (m * W)) (hk : k ≠ pos a j) :
    unitAll j k = unitExc a j k := by
  obtain ⟨t, l, rfl⟩ := pos_surjective k
  simp only [unitAll, unitExc, ofKeys_pos]
  by_cases ht : t = a
  · subst ht
    have : l ≠ j := fun h => hk (by rw [h])
    simp [this]
  · simp [ht]

theorem not_triv_two {m : ℕ} {g : BF m} {p q : Fin m} (hpq : p ≠ q)
    {y y' z z' : Fin m → Bool} (h1 : ∀ k, k ≠ p → y k = y' k) (h2 : g y ≠ g y')
    (h3 : ∀ k, k ≠ q → z k = z' k) (h4 : g z ≠ g z') : ¬ Triv g := by
  rintro (⟨b, rfl⟩ | ⟨k, b, rfl⟩)
  · exact h2 rfl
  · by_cases hk : k = p
    · have hkq : k ≠ q := fun h => hpq (hk.symm.trans h)
      exact h4 (by simp only [h3 k hkq])
    · exact h2 (by simp only [h1 k hk])

/-! ### The `n + w + 1` classes -/

section classes

variable {n w : ℕ}
variable {F : (Fin ((n + 1) * (w + 1)) → Bool) → Fin ((n + 1) * (w + 1)) → Bool}

/-- The output functions that die: top bits of all output keys, low bits of the smallest key. -/
def isoPsi (F : (Fin ((n + 1) * (w + 1)) → Bool) → Fin ((n + 1) * (w + 1)) → Bool) :
    Fin (n + 1) ⊕ Fin w → BF ((n + 1) * (w + 1))
  | Sum.inl r => fun z => F z (pos r 0)
  | Sum.inr j => fun z => F z (pos 0 j.succ)

theorem isoPsi_zero (hF : IsSort F) (a : Fin (n + 1) ⊕ Fin w) :
    isoPsi F a (fun _ => false) = false := by
  rcases a with r | j
  · exact out_all_eq hF (b := fun _ => false) (fun _ _ => rfl) r 0
  · exact out_all_eq hF (b := fun _ => false) (fun _ _ => rfl) 0 j.succ

theorem unitAll_pos (j : Fin (w + 1)) (i : Fin (n + 1)) (l : Fin (w + 1)) :
    (unitAll j : Fin ((n + 1) * (w + 1)) → Bool) (pos i l) = decide (l = j) := by
  simp [unitAll]

theorem isoPsi_ne_top (hF : IsSort F) {r r' : Fin (n + 1)} (h : r < r') :
    isoPsi F (Sum.inl r) ≠ isoPsi F (Sum.inl r') := by
  obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n + 1))))
    (n := (r : ℕ) + 1) (by
      have := r'.isLt
      have : (r : ℕ) < r' := h
      simp; omega)
  intro e
  have h1 := (top_out hF Z r).2 (by omega)
  have h2 : ¬ (r' : ℕ) < Z.card := by
    have : (r : ℕ) < r' := h
    omega
  have h3 := congrFun e (topIn Z)
  simp only [isoPsi] at h3
  rw [h1] at h3
  exact h2 ((top_out hF Z r').1 h3.symm)

theorem isoPsi_ne_mixed (hF : IsSort F) (r : Fin (n + 1)) (j : Fin w) :
    isoPsi F (Sum.inl r) ≠ isoPsi F (Sum.inr j) := by
  intro e
  have h3 := congrFun e (unitAll j.succ)
  simp only [isoPsi] at h3
  rw [out_all_eq hF (unitAll_pos j.succ) r 0, out_all_eq hF (unitAll_pos j.succ) 0 j.succ] at h3
  simp at h3
  exact Fin.succ_ne_zero j h3.symm

theorem isoPsi_ne_low (hF : IsSort F) {j j' : Fin w} (h : j ≠ j') :
    isoPsi F (Sum.inr j) ≠ isoPsi F (Sum.inr j') := by
  intro e
  have h3 := congrFun e (unitAll j.succ)
  simp only [isoPsi] at h3
  rw [out_all_eq hF (unitAll_pos j.succ) 0 j.succ, out_all_eq hF (unitAll_pos j.succ) 0 j'.succ]
    at h3
  simp [Fin.succ_inj] at h3
  exact h h3.symm

theorem isoPsi_inj (hF : IsSort F) : Function.Injective (isoPsi F) := by
  intro a b e
  rcases a with r | j <;> rcases b with r' | j'
  · by_contra hne
    have hne' : r ≠ r' := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · exact isoPsi_ne_top hF h e
    · exact isoPsi_ne_top hF h e.symm
  · exact absurd e (isoPsi_ne_mixed hF r j')
  · exact absurd e.symm (isoPsi_ne_mixed hF r' j)
  · by_contra hne
    exact isoPsi_ne_low hF (fun h => hne (by rw [h])) e

theorem top_dep (hF : IsSort F) (r a : Fin (n + 1)) :
    ∃ y y' : Fin ((n + 1) * (w + 1)) → Bool, (∀ k, k ≠ pos a 0 → y k = y' k) ∧
      F y (pos r 0) ≠ F y' (pos r 0) := by
  obtain ⟨Z, hZs, hZ⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (n + 1))).erase a) (n := (r : ℕ)) (by
      have := r.isLt
      simp; omega)
  have haZ : a ∉ Z := fun h => by simpa using hZs h
  refine ⟨topIn Z, topIn (insert a Z), fun k hk => topIn_dep Z a k hk, ?_⟩
  have h1 : F (topIn Z) (pos r 0) ≠ false := fun h => by
    have := (top_out hF Z r).1 h
    omega
  have h2 : F (topIn (insert a Z)) (pos r 0) = false :=
    (top_out hF _ r).2 (by rw [Finset.card_insert_of_notMem haZ]; omega)
  rw [h2]
  exact h1

theorem low_dep (hF : IsSort F) (j : Fin w) (a : Fin (n + 1)) :
    ∃ y y' : Fin ((n + 1) * (w + 1)) → Bool, (∀ k, k ≠ pos a j.succ → y k = y' k) ∧
      F y (pos 0 j.succ) ≠ F y' (pos 0 j.succ) := by
  refine ⟨unitAll j.succ, unitExc a j.succ, fun k hk => unitExc_dep a _ k hk, ?_⟩
  have h1 := out_all_eq hF (unitAll_pos j.succ) 0 j.succ
  have h2 : F (unitExc a j.succ : Fin ((n + 1) * (w + 1)) → Bool) (pos 0 j.succ) = false :=
    out_zero_key hF a (fun l => by simp [unitExc]) _
  rw [h1, h2]
  simp

theorem isoPsi_nontriv (hn : 2 ≤ n) (hF : IsSort F) (a : Fin (n + 1) ⊕ Fin w) :
    ¬ Triv (isoPsi F a) := by
  have h0 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  rcases a with r | j
  · obtain ⟨y, y', h1, h2⟩ := top_dep hF r 0
    obtain ⟨z, z', h3, h4⟩ := top_dep hF r ⟨1, by omega⟩
    exact not_triv_two (g := isoPsi F (Sum.inl r)) (p := pos 0 0) (q := pos ⟨1, by omega⟩ 0)
      (fun h => h0 (pos_injective h).1) h1 h2 h3 h4
  · obtain ⟨y, y', h1, h2⟩ := low_dep hF j 0
    obtain ⟨z, z', h3, h4⟩ := low_dep hF j ⟨1, by omega⟩
    exact not_triv_two (g := isoPsi F (Sum.inr j)) (p := pos 0 j.succ)
      (q := pos ⟨1, by omega⟩ j.succ)
      (fun h => h0 (pos_injective h).1) h1 h2 h3 h4

/-- Under the restriction every dying output becomes constant. -/
theorem isoPsi_const (hF : IsSort F) (a : Fin (n + 1) ⊕ Fin w) :
    ∃ b, precomp (isoE n w) (isoPsi F a) = fun _ => b := by
  have hz : ∀ z l, F (isoE n w z) (pos 0 l) = false := fun z l =>
    out_zero_key hF (Fin.last n) (fun l => by simp [isoE]) l
  rcases a with r | j
  · refine ⟨decide ((r : ℕ) ≠ 0), funext fun z => ?_⟩
    simp only [precomp, isoPsi]
    have hc : (Finset.univ.filter fun t : Fin (n + 1) => isoE n w z (pos t 0) = false) =
        {Fin.last n} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases t using Fin.lastCases with
      | last => simp [isoE]
      | cast t => simp [isoE, Fin.castSucc_ne_last]
    have := hF.top (isoE n w z) r
    rw [hc, Finset.card_singleton] at this
    by_cases hr : (r : ℕ) = 0
    · have : F (isoE n w z) (pos r 0) = false := this.2 (by omega)
      simp [this, hr]
    · have : F (isoE n w z) (pos r 0) ≠ false := fun h => hr (by have := this.1 h; omega)
      simpa [hr] using this
  · exact ⟨false, funext fun z => hz z _⟩

end classes

/-- **The isolation step for `(a, b, K) = (1, 1, 1)`**, for every `w0`. -/
theorem isolationSem_one (w0 : ℕ) : IsolationSem 1 1 1 w0 := by
  intro n w hn _ S F hF hS hW
  refine ⟨isoF F, S.image (precomp (isoE n w)), hF.dropMin.lowSort1, sl_cmp _ (isoE_atom n w) hS,
    ?_, ?_⟩
  · intro p
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    have := isWire_cmp _ (isoE_atom n w) (hW (pos i.succ l.succ))
    rwa [← isoF_pos] at this
  · set K : Finset (BF ((n + 1) * (w + 1))) := Finset.univ.image (fun a => norm (isoPsi F a))
      with hKdef
    have hKc : K.card = n + w + 1 := by
      rw [hKdef, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
      · omega
      · intro a b e
        apply isoPsi_inj hF
        rcases norm_eq_cases e with h | h
        · exact h
        · have := congrFun h (fun _ => false)
          rw [isoPsi_zero hF, isoPsi_zero hF] at this
          simp at this
    have key := drop_set (isoE n w) (isoE_atom n w) (S := S) K ?_ ?_
    · omega
    · intro k hk
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hk
      have hmem : isoPsi F a ∈ S := by
        have hw : IsWire S (isoPsi F a) := by
          rcases a with r | j
          · exact hW (pos r 0)
          · exact hW (pos 0 j.succ)
        exact hw.resolve_left fun ha => isoPsi_nontriv hn hF a (atom_triv ha)
      exact ⟨_, hmem, isoPsi_nontriv hn hF a, rfl⟩
    · intro f hf hfK
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hfK
      left
      obtain ⟨b, hb⟩ := isoPsi_const hF a
      exact (triv_congr (cmp_congr (isoE n w) ha.symm)).2 (Or.inl ⟨b, hb⟩)

end SortVsCheck
