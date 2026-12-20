module

public import SortVsCheck.PairGap

/-!
# The top-tie lemma for one comparison (rubric row R10)

`TopTieOpen`: every straight-line family `S` over exactly the `2 (w+1)` inputs of `LE (w+1)` that
has `LE (w+1)` as a wire loses at least four classes under the top tie `a_top := c, b_top := c`
for some `c : Bool`.  The residual of `LE (w+1)` is `LE w` on the remaining inputs
(`LE_tie_lift`, `tie_residual`), so induction gives `4 w - 3` (`cmpLowerOpen_of_topTie`).

Proved here (no `sorry`, no axiom, no `native_decide`):
* `kill_mono`: for `S ⊆ S'` and any substitution `e` with atomic coordinates,
  `N S' - N (S'|e) ≥ N S - N (S|e)`.  Adding functions over the same inputs never decreases a
  kill, so padding with gates over the same `2 w` inputs cannot refute `TopTieOpen`
  (`topTie_mono`), and the statement reduces to subset-minimal families, i.e. to the cone of the
  output (`topTieOpen_of_min`).
* `TopTieOpen → CmpLowerOpen (4 w - 3)` and `→ TwoKeyCheckerTarget w` for every `w`
  (`cmpLowerOpen_of_topTie`, `twoKeyCheckerTarget_of_topTie`); the same from the weaker
  `TopTieMinN` (only minimum families, `cmpLowerOpen_of_topTieMinN`) and from `TopTieMinOpen`.

Why the refutation of `PairKillOpen` does not apply: the padded family of `PAIRCOUNTER.md`
contains the chain `F` as a wire, but the cone of `F` inside it is a masked circuit over 186
variables; the tie fixes two of its inputs and only unmasks two classes.  By `kill_mono` the
padding is irrelevant; what matters is the cone, and there the masks are auxiliary inputs.
With exactly the `2 w` inputs of `LE w` there are no fresh masks.
-/

@[expose] public section
namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ### Part 1: kill monotonicity -/

/-- **Kill monotonicity.**  For a family `S ⊆ S'` and a substitution `e` with atomic coordinates,
`N S' - N (S'|e) ≥ N S - N (S|e)`: adding functions to a family never decreases the kill. -/
theorem kill_mono {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S S' : Finset (BF m)} (hS : S ⊆ S') :
    N (S'.image (precomp e)) + N S ≤ N S' + N (S.image (precomp e)) := by
  set A := (S.image norm).filter (fun f => ¬Triv f) with hA
  set A' := (S'.image norm).filter (fun f => ¬Triv f) with hA'
  set B := ((S.image (precomp e)).image norm).filter (fun f => ¬Triv f) with hB
  set B' := ((S'.image (precomp e)).image norm).filter (fun f => ¬Triv f) with hB'
  have hAA : A ⊆ A' := Finset.filter_subset_filter _ (Finset.image_subset_image hS)
  have hBB : B ⊆ B' :=
    Finset.filter_subset_filter _
      (Finset.image_subset_image (Finset.image_subset_image hS))
  have sub : B' \ B ⊆ (A' \ A).image (fun a => norm (precomp e a)) := by
    intro z hz
    simp only [hB, hB', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hzT⟩, hzB⟩ := hz
    have hfT : ¬Triv f := fun h => hzT (triv_norm.2 (triv_cmp e he h))
    refine Finset.mem_image.2 ⟨norm f, Finset.mem_sdiff.2 ⟨?_, ?_⟩, norm_cmp_norm e f⟩
    · simp only [hA', Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
    · intro hfA
      simp only [hA, Finset.mem_filter, Finset.mem_image] at hfA
      obtain ⟨⟨f0, hf0, hf0e⟩, _⟩ := hfA
      apply hzB
      exact ⟨⟨precomp e f0, ⟨f0, hf0, rfl⟩, cmp_congr e hf0e⟩, hzT⟩
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_image_le (s := A' \ A) (f := fun a => norm (precomp e a))
  have h3 := Finset.card_sdiff_add_card_eq_card hAA
  have h4 := Finset.card_sdiff_add_card_eq_card hBB
  change B'.card + A.card ≤ A'.card + B.card
  omega

/-- Single-function version: adding any function `g` never decreases the kill. -/
theorem kill_mono_insert {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (S : Finset (BF m)) (g : BF m) :
    N ((insert g S).image (precomp e)) + N S ≤ N (insert g S) + N (S.image (precomp e)) :=
  kill_mono e he (Finset.subset_insert g S)

/-! ### The top tie -/

/-- Fix both `a` and `b` to the constant `c` (a substitution with atomic coordinates). -/
def tieMap {m : ℕ} (a b : Fin m) (c : Bool) (y : Fin m → Bool) : Fin m → Bool :=
  upd a c (upd b c y)

theorem tieMap_atom_comp {m k : ℕ} (a b : Fin m) (c : Bool) (g : (Fin k → Bool) → (Fin m → Bool))
    (hg : ∀ p, Atom (fun y => g y p)) (p : Fin m) :
    Atom (fun y => tieMap a b c (g y) p) := by
  by_cases hpa : p = a
  · subst hpa; exact Or.inl ⟨c, by funext y; simp [tieMap]⟩
  · by_cases hpb : p = b
    · subst hpb; exact Or.inl ⟨c, by funext y; simp [tieMap, upd_ne hpa]⟩
    · have : ∀ y, tieMap a b c (g y) p = g y p := fun y => by
        simp only [tieMap, upd_ne hpa, upd_ne hpb]
      simp only [this]
      exact hg p

theorem tieMap_atom {m : ℕ} (a b : Fin m) (c : Bool) (p : Fin m) :
    Atom (fun y => tieMap a b c y p) :=
  tieMap_atom_comp a b c id (fun p => Or.inr ⟨p, rfl⟩) p

/-- The restriction of `S` to the tie `a = b = c`, as two successive single fixings (the form used
by `PairKillOpen`). -/
theorem tie_image_eq {m : ℕ} (a b : Fin m) (c : Bool) (S : Finset (BF m)) :
    (S.image (precomp (upd a c))).image (precomp (upd b c)) =
      S.image (precomp (tieMap a b c)) := by
  rw [Finset.image_image]
  rfl

/-- **Padding cannot break the top tie.**  If a subfamily `S₀ ⊆ S` loses four classes under the
tie `a = b = c`, so does `S`. -/
theorem topTie_mono {m : ℕ} (a b : Fin m) (c : Bool) {S₀ S : Finset (BF m)} (h : S₀ ⊆ S)
    (hk : N (S₀.image (precomp (tieMap a b c))) + 4 ≤ N S₀) :
    N (S.image (precomp (tieMap a b c))) + 4 ≤ N S := by
  have := kill_mono (tieMap a b c) (tieMap_atom a b c) h
  omega

/-- The same for any number `k` of killed classes. -/
theorem kill_ge_mono {m k : ℕ} (a b : Fin m) (c : Bool) {S₀ S : Finset (BF m)} (h : S₀ ⊆ S)
    (hk : N (S₀.image (precomp (tieMap a b c))) + k ≤ N S₀) :
    N (S.image (precomp (tieMap a b c))) + k ≤ N S := by
  have := kill_mono (tieMap a b c) (tieMap_atom a b c) h
  omega

/-! ### Part 2: the open statement -/

/-- **OPEN (R10, the top-tie lemma).**  A straight-line family over exactly the inputs of
`LE (w + 1)` (`w ≥ 1`, no auxiliary inputs) with `LE (w + 1)` as a wire loses at least four
classes under `a_top := c, b_top := c` for some `c`.  This is stronger than the target (it is
about every family, not a minimum one); `kill_mono` shows padding with extra functions of the
same inputs cannot refute it, so it is really a statement about the circuits computing `LE`. -/
def TopTieOpen : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 1))), SL S → IsWire S (LE (w + 1)) →
    ∃ c : Bool, N (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c))) + 4 ≤ N S

/-! ### Part 3: `TopTieOpen` gives `4 w - 3` -/

/-- Reindexing of the inputs: forget the top pair and shift the other bit positions up. -/
def shiftIdx (v : ℕ) (p : Fin (2 * (v + 2))) : Fin (2 * (v + 1)) :=
  pos (⟨p / (v + 2), Nat.div_lt_of_lt_mul (by have := p.isLt; linarith)⟩ : Fin 2)
    (⟨(p % (v + 2)) - 1, by have := Nat.mod_lt (p : ℕ) (show 0 < v + 2 by omega); omega⟩ :
      Fin (v + 1))

theorem shiftIdx_pos (v : ℕ) (i : Fin 2) (j : Fin (v + 1)) :
    shiftIdx v (pos i j.succ) = pos i j := by
  have hv : ((pos i j.succ : Fin (2 * (v + 2))) : ℕ) = (j : ℕ) + 1 + (i : ℕ) * (v + 2) := by
    simp only [pos, Fin.val_succ]; ring
  have hj : (j : ℕ) + 1 < v + 2 := by omega
  have hd : (pos i j.succ : ℕ) / (v + 2) = i := by
    rw [hv, Nat.add_mul_div_right _ _ (by omega : 0 < v + 2), Nat.div_eq_of_lt hj]; simp
  have hm : (pos i j.succ : ℕ) % (v + 2) = j + 1 := by
    rw [hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold shiftIdx
  congr 1
  · exact Fin.ext hd
  · exact Fin.ext (by simp only [hm]; omega)

/-- Embedding of the smaller input space. -/
def liftIn (v : ℕ) (y : Fin (2 * (v + 1)) → Bool) : Fin (2 * (v + 2)) → Bool :=
  fun p => y (shiftIdx v p)

theorem liftIn_atom (v : ℕ) (p : Fin (2 * (v + 2))) : Atom (fun y => liftIn v y p) :=
  Or.inr ⟨shiftIdx v p, rfl⟩

theorem LE_tie_lift (v : ℕ) (c : Bool) (y : Fin (2 * (v + 1)) → Bool) :
    LE (v + 2) (tieMap (pos 0 0) (pos 1 0) c (liftIn v y)) = LE (v + 1) y := by
  have hne : ∀ (i : Fin 2) (j : Fin (v + 1)), pos i j.succ ≠ pos (0 : Fin 2) (0 : Fin (v + 2)) ∧
      pos i j.succ ≠ pos (1 : Fin 2) (0 : Fin (v + 2)) := by
    intro i j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Fin.succ_ne_zero j (pos_injective h).2
    · exact Fin.succ_ne_zero j (pos_injective h).2
  have hk : ∀ i : Fin 2, ∀ j : Fin (v + 1),
      key (tieMap (pos 0 0) (pos 1 0) c (liftIn v y)) i j.succ = key y i j := by
    intro i j
    obtain ⟨h1, h2⟩ := hne i j
    simp only [key, tieMap, upd_ne h1, upd_ne h2, liftIn, shiftIdx_pos]
  have h0 : ∀ i : Fin 2, (i = 0 ∨ i = 1) →
      key (tieMap (pos 0 0) (pos 1 0) c (liftIn v y)) i 0 = c := by
    intro i hi
    have hab : (pos (0 : Fin 2) (0 : Fin (v + 2))) ≠ pos (1 : Fin 2) (0 : Fin (v + 2)) := by
      intro h; exact absurd (pos_injective h).1 (by decide)
    rcases hi with rfl | rfl
    · simp [key, tieMap]
    · simp [key, tieMap, upd_ne hab.symm]
  unfold LE
  rw [val_cons (key _ _), val_cons (key _ _)]
  simp only [h0 0 (Or.inl rfl), h0 1 (Or.inr rfl), hk]
  have : ∀ A B K : ℕ, decide (K + A ≤ K + B) = decide (A ≤ B) := fun A B K => by
    simp
  rw [this]

/-- If a family has a nontrivial wire, it has a class. -/
theorem one_le_N_of_mem {m : ℕ} {S : Finset (BF m)} {f : BF m} (hf : f ∈ S) (hT : ¬Triv f) :
    1 ≤ N S := by
  unfold N
  apply Finset.card_pos.2
  exact ⟨norm f, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨f, hf, rfl⟩, by rwa [triv_norm]⟩⟩

/-- **The residual of the tie is again a comparison.**  Tying the top pair of a family with wire
`LE (v + 2)` gives (after forgetting the two dead inputs) a family over the inputs of `LE (v + 1)`
with `LE (v + 1)` as a wire and no more classes than the tied family. -/
theorem tie_residual (v : ℕ) (c : Bool) {S : Finset (BF (2 * (v + 1 + 1)))} (hS : SL S)
    (hW : IsWire S (LE (v + 1 + 1))) :
    ∃ T : Finset (BF (2 * (v + 1))), SL T ∧ IsWire T (LE (v + 1)) ∧
      N T ≤ N (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c))) := by
  set e : (Fin (2 * (v + 1)) → Bool) → (Fin (2 * (v + 1 + 1)) → Bool) :=
    fun y => tieMap (pos 0 0) (pos 1 0) c (liftIn v y) with he_def
  have he : ∀ p, Atom (fun y => e y p) := fun p =>
    tieMap_atom_comp _ _ c (liftIn v) (liftIn_atom v) p
  refine ⟨S.image (precomp e), sl_cmp e he hS, ?_, ?_⟩
  · have := isWire_cmp e he hW
    have eq : precomp e (LE (v + 1 + 1)) = LE (v + 1) := by
      funext y; exact LE_tie_lift v c y
    rwa [eq] at this
  · have h2 : S.image (precomp e) =
        (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c))).image (precomp (liftIn v)) := by
      rw [Finset.image_image]; rfl
    have h3 := N_cmp_le (liftIn v) (liftIn_atom v)
      (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c)))
    rw [← h2] at h3
    exact h3

/-- The family-level induction: `TopTieOpen` gives `4 w - 3` classes for every family that has
`LE w` as a wire over exactly its own inputs. -/
theorem famLower_of_topTie (H : TopTieOpen) : ∀ v : ℕ, ∀ S : Finset (BF (2 * (v + 1))),
    SL S → IsWire S (LE (v + 1)) → 4 * (v + 1) - 3 ≤ N S := by
  intro v
  induction v with
  | zero =>
    intro S hS hW
    have hT : ¬Triv (LE (0 + 1)) := (ch_LE_four 0).not_triv (by norm_num) (by omega)
    have hf : LE (0 + 1) ∈ S := hW.resolve_left fun ha => hT (atom_triv ha)
    have := one_le_N_of_mem hf hT
    omega
  | succ v ih =>
    intro S hS hW
    obtain ⟨c, hc⟩ := H (v + 1) (by omega) S hS hW
    obtain ⟨T, hT, hTW, hN⟩ := tie_residual v c hS hW
    have h1 := ih T hT hTW
    omega

/-- **Subset-minimal form.**  Only families with no proper subfamily that is still straight-line
with the wire `LE (w + 1)` (the cone of the output: irredundant circuits) need be considered. -/
def TopTieMinOpen : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 1))), SL S → IsWire S (LE (w + 1)) →
    (∀ S₀ : Finset (BF (2 * (w + 1))), S₀ ⊆ S → SL S₀ → IsWire S₀ (LE (w + 1)) → S₀ = S) →
    ∃ c : Bool, N (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c))) + 4 ≤ N S

/-- **Reduction to irredundant families** (by `kill_mono`: padding cannot break the top tie). -/
theorem topTieOpen_of_min (H : TopTieMinOpen) : TopTieOpen := by
  intro w hw
  have key : ∀ k : ℕ, ∀ S : Finset (BF (2 * (w + 1))), S.card ≤ k → SL S →
      IsWire S (LE (w + 1)) →
      ∃ c : Bool, N (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c))) + 4 ≤ N S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro S hk hS hW
    by_cases hmin : ∀ S₀ : Finset (BF (2 * (w + 1))), S₀ ⊆ S → SL S₀ →
        IsWire S₀ (LE (w + 1)) → S₀ = S
    · exact H w hw S hS hW hmin
    · push Not at hmin
      obtain ⟨S₀, hsub, hS0, hW0, hne⟩ := hmin
      have hlt : S₀.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      obtain ⟨c, hc⟩ := ih S₀.card (by omega) S₀ le_rfl hS0 hW0
      exact ⟨c, topTie_mono _ _ c hsub hc⟩
  intro S hS hW
  exact key _ S le_rfl hS hW

/-- **Minimum-size form** (the weakest hypothesis that still gives `4 w - 3`): only families of
least `N` among those with the wire `LE (w + 1)` need lose four classes. -/
def TopTieMinN : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 1))), SL S → IsWire S (LE (w + 1)) →
    (∀ S' : Finset (BF (2 * (w + 1))), SL S' → IsWire S' (LE (w + 1)) → N S ≤ N S') →
    ∃ c : Bool, N (S.image (precomp (tieMap (pos 0 0) (pos 1 0) c))) + 4 ≤ N S

theorem topTieMinN_of_open (H : TopTieOpen) : TopTieMinN :=
  fun w hw S hS hW _ => H w hw S hS hW

/-- Minimum families of `LE (w + 1)` over its own inputs. -/
theorem famLower_of_topTieMinN (H : TopTieMinN) : ∀ v : ℕ, ∀ S : Finset (BF (2 * (v + 1))),
    SL S → IsWire S (LE (v + 1)) → 4 * (v + 1) - 3 ≤ N S := by
  intro v
  induction v with
  | zero =>
    intro S hS hW
    have hT : ¬Triv (LE (0 + 1)) := (ch_LE_four 0).not_triv (by norm_num) (by omega)
    have hf : LE (0 + 1) ∈ S := hW.resolve_left fun ha => hT (atom_triv ha)
    have := one_le_N_of_mem hf hT
    omega
  | succ v ih =>
    intro S hS hW
    obtain ⟨S0, h0, h0W, hle, hmin⟩ := exists_min_family (LE (v + 1 + 1)) S hS hW
    obtain ⟨c, hc⟩ := H (v + 1) (by omega) S0 h0 h0W hmin
    obtain ⟨T, hT, hTW, hN⟩ := tie_residual v c h0 h0W
    have h1 := ih T hT hTW
    omega

/-- Family bounds for `LE` over its own inputs give the circuit bound. -/
theorem cmpLowerOpen_of_famLower
    (H : ∀ v : ℕ, ∀ S : Finset (BF (2 * (v + 1))), SL S → IsWire S (LE (v + 1)) →
      4 * (v + 1) - 3 ≤ N S) : CmpLowerOpen (fun w => 4 * w - 3) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := H w' _ hSL hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  show 4 * (w' + 1) - 3 ≤ C.size
  omega

/-- `TopTieOpen` gives `4 w - 3` gates for one comparison of width `w`. -/
theorem cmpLowerOpen_of_topTie (H : TopTieOpen) : CmpLowerOpen (fun w => 4 * w - 3) :=
  cmpLowerOpen_of_famLower (famLower_of_topTie H)

theorem cmpLowerOpen_of_topTieMinN (H : TopTieMinN) : CmpLowerOpen (fun w => 4 * w - 3) :=
  cmpLowerOpen_of_famLower (famLower_of_topTieMinN H)

theorem twoKeyCheckerTarget_of_topTie (H : TopTieOpen) : ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_of_topTie H)

theorem twoKeyCheckerTarget_of_topTieMinN (H : TopTieMinN) : ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_of_topTieMinN H)

theorem twoKeyCheckerTarget_of_topTieMin (H : TopTieMinOpen) : ∀ w, TwoKeyCheckerTarget w :=
  twoKeyCheckerTarget_of_topTie (topTieOpen_of_min H)

end SortVsCheck

#print axioms SortVsCheck.kill_mono
#print axioms SortVsCheck.topTie_mono
#print axioms SortVsCheck.tie_residual
#print axioms SortVsCheck.topTieOpen_of_min
#print axioms SortVsCheck.famLower_of_topTieMinN
#print axioms SortVsCheck.twoKeyCheckerTarget_of_topTieMin
#print axioms SortVsCheck.famLower_of_topTie
#print axioms SortVsCheck.cmpLowerOpen_of_topTie
#print axioms SortVsCheck.twoKeyCheckerTarget_of_topTie
