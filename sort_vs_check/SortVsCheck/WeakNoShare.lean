module

public import SortVsCheck.PhiDual
public import SortVsCheck.KeyZeroSep
public import SortVsCheck.TwoKeyWidth
public import SortVsCheck.Tiny.Sort22c
public import SortVsCheck.Nand.Lower

/-!
# A weak "no sharing" route for three keys

Fix one key of a three-key sorter to `0^w` (side `false`) or to `1^w` (side `true`).  The
residual family contains a two-key sorter, so it has `≥ 4w` non-trivial classes
(`two_key_lower_bound_4w`'s class form `sortFamBound_two_4w`), and the restriction loses `≥ 2w`
classes (`KeyZero.kill_all`).

**Proved here (unconditional).**
* `sortFamBound_two_4w`, `sortFamBound_three_6w`, `three_key_size_6w`: three `w`-bit keys need
  `6w = 4w + 2w` gates (`w ≥ 2`).  This is NOT better than the previously proved `7w - 1`
  (`three_key_size_best`, `w ≥ 3`; `six_le_best`).
* `rmap_bound`: for every key `σ` and side `c`, the restricted family has `≥ 4w` classes and loses
  `≥ 2w` classes.  (General key via `permInp`, side `true` via the dual family.)
* `exists_partTransv`, `exists_four_w_transv`: for every sorter circuit, every key and side, there are
  `4w` gates of the circuit with pairwise distinct non-trivial restricted classes.

**Open.**  `NoShareOpen a K` / `WeakNoShareOpen K`: for every `B₂` sorter of three keys, some key
`σ` has gate sets `T₀`, `T₁` (`a w` gates each, distinct non-trivial classes under the `0` and the
`1` restriction) that share at most `K w` gates.  `size_ge_of_noShare`: then the circuit has
`≥ 2 a w - K w` gates, and `strictSeparation_three_of_weakNoShare`: `K ≤ 4` gives
`StrictSeparation 3 w`.  `weakNoShare_trivial` shows the Prop is not vacuous (`K w = 4w` holds).
Data (`data/external/comparisons/weak_b.md`): overlap `0` on every stored circuit, every key, for
`a w = 4w` (and for the optimal two-key size at `w = 2, 3, 4`, key choice `≤ 1`).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ### Two keys with `4w` classes; three keys with `6w` -/

theorem sortFamBound_two_4w {w : ℕ} (hw : 2 ≤ w) : SortFamBound 2 w (4 * w) := by
  have h := two_key_N_of_base (w₀ := 2) (B := 8) (by omega) sort22_N8 hw
  rw [show 8 + 4 * (w - 2) = 4 * w by omega] at h
  exact twoKeyN_iff.2 h

theorem sortFamBound_three_6w {w : ℕ} (hw : 2 ≤ w) : SortFamBound 3 w (6 * w) := by
  have h : SortFamBound (2 + 1) w (4 * w + 2 * w) :=
    sortFamBound_succ (n := 2) le_rfl w _ (sortFamBound_two_4w hw)
  rw [show 4 * w + 2 * w = 6 * w by omega] at h
  exact h

/-- Three `w`-bit keys need `6w = 4w + 2w` gates in `B₂` (`w ≥ 2`): two-key bound `4w` plus the
`2w` classes killed by fixing a key. -/
theorem three_key_size_6w {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hC : Sorts B2 C) : 6 * w ≤ C.size :=
  size_of_sortFamBound (sortFamBound_three_6w hw) C hC

/-- The previously proved three-key bound `7w - 1` (`w ≥ 3`). -/
theorem three_key_size_best {w : ℕ} (hw : 3 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hC : Sorts B2 C) : 7 * w - 1 ≤ C.size :=
  size_of_sortFamBound (Nand.sortFamBound_three_seven hw) C hC

/-- Honest comparison: the key-fixing route `6w` is weaker than the proved `7w - 1`. -/
theorem six_le_best (w : ℕ) (hw : 1 ≤ w) : 6 * w ≤ 7 * w - 1 := by omega

/-! ### Restrictions of a three-key sorter family: any key, either side -/

theorem permInp_atom {k w : ℕ} (σ : Equiv.Perm (Fin k)) (p : Fin (k * w)) :
    Atom (fun x : Fin (k * w) → Bool => permInp σ x p) :=
  Or.inr ⟨keyIdx σ w p, rfl⟩

/-- The restriction fixing key `σ 2` to `0^w` (side `false`), or to `1^w` with the other inputs
complemented (side `true`, the dual restriction; complementing the remaining inputs only renames
variables, so the classes are those of the `1^w` fixing). -/
def rmap (w : ℕ) (σ : Equiv.Perm (Fin 3)) (c : Bool) :
    (Fin (2 * w) → Bool) → (Fin (3 * w) → Bool) :=
  if c then fun z => negIn (psi 2 w σ z) else psi 2 w σ

theorem restrict_zero_bound {w : ℕ} (hw : 2 ≤ w) (σ : Equiv.Perm (Fin 3))
    {F : (Fin (3 * w) → Bool) → Fin (3 * w) → Bool} (hF : IsSort F)
    {S : Finset (BF (3 * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    4 * w ≤ N (S.image (precomp (psi 2 w σ))) ∧ N (S.image (precomp (psi 2 w σ))) + 2 * w ≤ N S := by
  have hF' := hF.perm σ
  have hS' : SL (S.image (precomp (permInp σ))) := sl_cmp _ (permInp_atom σ) hS
  have hW' : ∀ p, IsWire (S.image (precomp (permInp σ))) (fun z => F (permInp σ z) p) :=
    fun p => isWire_cmp _ (permInp_atom σ) (hW p)
  obtain ⟨h1, h2, h3, h4⟩ := sl_key_zero (n := 2) le_rfl hF' hS' hW'
  have e : (S.image (precomp (permInp σ))).image (precomp (embK 2 w)) =
      S.image (precomp (psi 2 w σ)) := by
    rw [Finset.image_image]; rfl
  have h5 := sortFamBound_two_4w hw _ _ h2 h1 h3
  have h6 : N (S.image (precomp (permInp σ))) ≤ N S := N_cmp_le _ (permInp_atom σ) S
  rw [e] at h4 h5
  omega

theorem N_image_not {m : ℕ} (T : Finset (BF m)) : N (T.image (fun g => fun z => !g z)) = N T := by
  unfold N
  rw [Finset.image_image]
  have : (norm ∘ fun g : BF m => fun z => !g z) = norm := funext fun g => norm_not g
  rw [this]

/-- **Both sides, every key.**  The restricted family has `≥ 4w` classes and the restriction loses
`≥ 2w` classes. -/
theorem rmap_bound {w : ℕ} (hw : 2 ≤ w) (σ : Equiv.Perm (Fin 3)) (c : Bool)
    {F : (Fin (3 * w) → Bool) → Fin (3 * w) → Bool} (hF : IsSort F)
    {S : Finset (BF (3 * w))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    4 * w ≤ N (S.image (precomp (rmap w σ c))) ∧ N (S.image (precomp (rmap w σ c))) + 2 * w ≤ N S := by
  cases c
  · simpa [rmap] using restrict_zero_bound hw σ hF hS hW
  · obtain ⟨a, b⟩ := restrict_zero_bound hw σ hF.dualSort (sl_dual hS) (wires_dualSort hW)
    have e : N ((S.image dual).image (precomp (psi 2 w σ))) =
        N (S.image (precomp (rmap w σ true))) := by
      rw [← N_image_not (S.image (precomp (rmap w σ true))), Finset.image_image, Finset.image_image]
      congr 2
    have hd : N (S.image dual) ≤ N S := (N_dual S).le
    rw [e] at a b
    exact ⟨a, by omega⟩

/-! ### Partial transversals: gates with distinct non-trivial restricted classes -/

/-- `T ⊆ S`, every member non-trivial after the restriction `e`, and distinct members have
distinct restricted classes (up to complement). -/
def PartTransv {m m' : ℕ} (e : (Fin m' → Bool) → (Fin m → Bool)) (S T : Finset (BF m)) : Prop :=
  T ⊆ S ∧ (∀ f ∈ T, ¬ Triv (precomp e f)) ∧
    Set.InjOn (fun f => norm (precomp e f)) (T : Set (BF m))

theorem exists_partTransv {m m' : ℕ} (e : (Fin m' → Bool) → (Fin m → Bool)) (S : Finset (BF m))
    {k : ℕ} (hk : k ≤ N (S.image (precomp e))) :
    ∃ T, PartTransv e S T ∧ T.card = k := by
  set A := ((S.image (precomp e)).image norm).filter (fun f => ¬Triv f) with hA
  have hAc : A.card = N (S.image (precomp e)) := rfl
  have hex : ∀ a ∈ A, ∃ f ∈ S, norm (precomp e f) = a := by
    intro a ha
    simp only [hA, Finset.mem_filter, Finset.mem_image] at ha
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, _⟩ := ha
    exact ⟨f, hf, rfl⟩
  choose! g hgS hgn using hex
  have hinj : Set.InjOn g (A : Set (BF m')) := by
    intro a ha b hb h
    rw [← hgn a ha, ← hgn b hb, h]
  obtain ⟨t, htA, htc⟩ := Finset.exists_subset_card_eq (s := A) (n := k) (by omega)
  refine ⟨t.image g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
    exact hgS a (htA ha)
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
    have h1 := (Finset.mem_filter.1 (htA ha)).2
    rw [← hgn a (htA ha)] at h1
    exact fun h => h1 (triv_norm.2 h)
  · intro f hf f' hf' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hf'
    simp only at h
    rw [hgn a (htA ha), hgn b (htA hb)] at h
    rw [h]
  · rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast htA))]
    exact htc

/-! ### From circuits to families -/

theorem circuit_family {n w : ℕ} (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) :
    SL (gateSet C.program B2) ∧
      (∀ p, IsWire (gateSet C.program B2) (fun z => C.eval B2 z p)) ∧
      (gateSet C.program B2).card ≤ C.size := by
  refine ⟨sl_gateSet C.program B2 (fanInAtMost_two_full C.program),
    fun p => isWire_wireFunction _ _ _, ?_⟩
  simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
    (f := fun j => C.program.gateFunction B2 j))

/-- Unconditional, each side alone: `4w` gates with distinct non-trivial classes. -/
theorem exists_four_w_transv {w : ℕ} (hw : 2 ≤ w) (σ : Equiv.Perm (Fin 3)) (c : Bool)
    (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hC : Sorts B2 C) :
    ∃ T, PartTransv (rmap w σ c) (gateSet C.program B2) T ∧ T.card = 4 * w := by
  obtain ⟨h1, h2, _⟩ := circuit_family C
  exact exists_partTransv _ _ (rmap_bound hw σ c hC h1 h2).1

/-! ### The open overlap claim and its consequences -/

/-- **OPEN.**  "Weak no sharing": every `B₂` sorter of three `w`-bit keys (`w ≥ 2`) has a key `σ`
and two sets of its gates, `a w` of them with distinct non-trivial classes under the `0`-fixing
and `a w` under the `1`-fixing, that share at most `K w` gates. -/
def NoShareOpen (a K : ℕ → ℕ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w), Sorts B2 C →
    ∃ (σ : Equiv.Perm (Fin 3)) (T0 T1 : Finset (BF (3 * w))),
      PartTransv (rmap w σ false) (gateSet C.program B2) T0 ∧
      PartTransv (rmap w σ true) (gateSet C.program B2) T1 ∧
      a w ≤ T0.card ∧ a w ≤ T1.card ∧ (T0 ∩ T1).card ≤ K w

/-- The `4w` form: `4w` is what the two-key lower bound proves for each side. -/
abbrev WeakNoShareOpen (K : ℕ → ℕ) : Prop := NoShareOpen (fun w => 4 * w) K

/-- Conditional: `NoShareOpen a K` gives `2 a w - K w` gates. -/
theorem size_ge_of_noShare {a K : ℕ → ℕ} (h : NoShareOpen a K) {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hC : Sorts B2 C) :
    2 * a w - K w ≤ C.size := by
  obtain ⟨σ, T0, T1, h0, h1, c0, c1, hK⟩ := h w hw C hC
  have hsub : T0 ∪ T1 ⊆ gateSet C.program B2 := Finset.union_subset h0.1 h1.1
  have hu := Finset.card_union_add_card_inter T0 T1
  have hc := (Finset.card_le_card hsub).trans (circuit_family C).2.2
  omega

/-- Conditional: `WeakNoShareOpen K` gives `8w - K w` gates. -/
theorem size_ge_of_weakNoShare {K : ℕ → ℕ} (h : WeakNoShareOpen K) {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * w)) (hC : Sorts B2 C) :
    8 * w - K w ≤ C.size := by
  have := size_ge_of_noShare h hw C hC
  omega

/-- **Conditional (separation).**  `WeakNoShareOpen K` with `K w ≤ 4` gives `StrictSeparation 3 w`
(checker size `8w - 5`) for `w ≥ 2`. -/
theorem strictSeparation_three_of_weakNoShare {K : ℕ → ℕ} (h : WeakNoShareOpen K) {w : ℕ}
    (hw : 2 ≤ w) (hK : K w ≤ 4) : StrictSeparation 3 w := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := 3) (w := w) (by omega) (by omega)
  refine ⟨C, hC, fun S hS => ?_⟩
  have := size_ge_of_weakNoShare h hw S hS
  have h2 : (3 - 1) * (4 * w - 3) + (3 - 2) = 8 * w - 5 := by omega
  omega

/-- If `K w ≤ w`, the conditional bound `8w - K w ≥ 7w` beats the proved `7w - 1`. -/
theorem weakNoShare_beats_best {K : ℕ → ℕ} {w : ℕ} (hw : 3 ≤ w) (hK : K w ≤ w) :
    7 * w - 1 < 8 * w - K w := by omega

/-- Sanity: the Prop is not vacuous.  With `K w = 4w` it holds (take two `4w`-transversals), and
`size_ge_of_weakNoShare` then only returns the two-key bound `4w`. -/
theorem weakNoShare_trivial : WeakNoShareOpen (fun w => 4 * w) := by
  intro w hw C hC
  obtain ⟨T0, h0, c0⟩ := exists_four_w_transv hw 1 false C hC
  obtain ⟨T1, h1, c1⟩ := exists_four_w_transv hw 1 true C hC
  refine ⟨1, T0, T1, h0, h1, c0.ge, c1.ge, ?_⟩
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T0) (s₂ := T1))
  show (T0 ∩ T1).card ≤ 4 * w
  omega

theorem noShare_mono {a K K' : ℕ → ℕ} (h : NoShareOpen a K) (hK : ∀ w, K w ≤ K' w) :
    NoShareOpen a K' := by
  intro w hw C hC
  obtain ⟨σ, T0, T1, h0, h1, c0, c1, hk⟩ := h w hw C hC
  exact ⟨σ, T0, T1, h0, h1, c0, c1, hk.trans (hK w)⟩

#print axioms sortFamBound_two_4w
#print axioms three_key_size_6w
#print axioms three_key_size_best
#print axioms rmap_bound
#print axioms exists_partTransv
#print axioms exists_four_w_transv
#print axioms size_ge_of_noShare
#print axioms size_ge_of_weakNoShare
#print axioms strictSeparation_three_of_weakNoShare
#print axioms weakNoShare_trivial

end SortVsCheck
