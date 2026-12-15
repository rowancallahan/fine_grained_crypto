module

public import SortVsCheck.Nand.TwoKeyNand

/-!
# SIDE STATEMENT: per-bit deaths for bit-by-bit key removal (NAND)

Fix one variable `x := 0` (`fix0 x`). A member *dies* if it is not an atom but becomes one.

* `NF_image_merge`: the merge-aware form of `NF_image_add`. Deaths and merges both lower `NF`.
* `three_deaths`: in a NAND family with a member `mo ≤ x` that is not an atom (the output bit
  `min_j`, when key `k` has prefix `0`), and a point with `x = 1`, `mo = 0` where some wire other
  than `x` changes when `x` is flipped, at least three members die:
  - `mo` itself (it becomes `0`);
  - if `mo = NAND(u, v)` with `u ≠ v` both non-atoms, then `u` and `v` (they become `1`);
  - otherwise `mo = ¬t` and `t` dies, plus a third member different from `mo` and `t`
    (`agree`: if only `mo` and `t` died, nothing could see `x` at a point with `x = 1`, `mo = 0`).
Data (`data/perbit/PERBIT.md`): three is attained by real three-key sorters, so a fourth and
fifth unit per bit must come from merges.
-/

@[expose] public section

namespace SortVsCheck.Nand.PerBit
open SortVsCheck SortVsCheck.Nand.TwoKey

open scoped Classical

/-- Set the variable `x` to `0`. -/
def fix0 {m : ℕ} (x : Fin m) (z : Fin m → Bool) : Fin m → Bool := Function.update z x false

theorem fix0_atom {m : ℕ} (x : Fin m) (p : Fin m) : Atom (fun y => fix0 x y p) := by
  by_cases h : p = x
  · subst h; exact Or.inl ⟨false, by funext y; simp [fix0]⟩
  · exact Or.inr ⟨p, by funext y; simp [fix0, h]⟩

/-- A member dies under `x := 0`: not an atom, but its restriction is one. -/
def Dies {m : ℕ} (x : Fin m) (f : BF m) : Prop := ¬Atom f ∧ Atom (precomp (fix0 x) f)

/-- **Counting with merges.** `D` dies; each member of `E` merges with a surviving member
outside `D ∪ E`. -/
theorem NF_image_merge {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S D E : Finset (BF m)} (hDS : D ⊆ S) (hES : E ⊆ S)
    (hDE : Disjoint D E) (hD : ∀ d ∈ D, ¬Atom d ∧ Atom (precomp e d))
    (hE : ∀ f ∈ E, ¬Atom f ∧ ∃ g ∈ S, ¬Atom g ∧ g ∉ D ∧ g ∉ E ∧ precomp e g = precomp e f) :
    NF (S.image (precomp e)) + D.card + E.card ≤ NF S := by
  have hsub : (S.image (precomp e)).filter (fun f => ¬Atom f) ⊆
      ((S.filter fun f => ¬Atom f) \ (D ∪ E)).image (precomp e) := by
    intro f' hf'
    obtain ⟨hmem, hna⟩ := Finset.mem_filter.1 hf'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hmem
    have hfD : f ∉ D := fun h => hna (hD f h).2
    by_cases hfE : f ∈ E
    · obtain ⟨-, g, hg, hga, hgD, hgE, hgf⟩ := hE f hfE
      refine Finset.mem_image.2 ⟨g, ?_, hgf⟩
      simp [Finset.mem_sdiff, hg, hga, hgD, hgE]
    · refine Finset.mem_image.2 ⟨f, ?_, rfl⟩
      have : ¬Atom f := fun ha => hna (atom_precomp e he ha)
      simp [Finset.mem_sdiff, hf, this, hfD, hfE]
  have hDEf : D ∪ E ⊆ S.filter fun f => ¬Atom f := by
    intro d hd
    rcases Finset.mem_union.1 hd with hd | hd
    · exact Finset.mem_filter.2 ⟨hDS hd, (hD d hd).1⟩
    · exact Finset.mem_filter.2 ⟨hES hd, (hE d hd).1⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hDEf, Finset.card_union_of_disjoint hDE] at h1
  have := Finset.card_le_card hDEf
  rw [Finset.card_union_of_disjoint hDE] at this
  unfold NF
  omega

/-! ### Three deaths per bit -/

theorem fix0_zero {m : ℕ} (x : Fin m) : fix0 x (fun _ => false) = fun _ => false := by
  funext p; by_cases h : p = x <;> simp [fix0, Function.update, h]

theorem fix0_ne {m : ℕ} {x i : Fin m} (h : i ≠ x) (z : Fin m → Bool) : fix0 x z i = z i := by
  simp [fix0, h]

/-- A positive literal that is `true` at every restricted point is impossible. -/
theorem lit_not_one {m : ℕ} (x i : Fin m) (h : ∀ z, fix0 x z i = true) : False := by
  have := h (fun _ => false); rw [fix0_zero] at this; simp at this

/-- **Agreement.** If every dying member lies in `T`, every other member agrees at `z` and
`fix0 x z` whenever all members of `T` do. -/
theorem agree {m : ℕ} {x : Fin m} {S T : Finset (BF m)} (hS : NSL S)
    (hT : ∀ f ∈ S, Dies x f → f ∈ T) :
    ∀ f ∈ S, f ∈ T ∨ ∀ z, (∀ k ∈ T, k z = k (fix0 x z)) → f z = f (fix0 x z) := by
  induction hS with
  | empty => simp
  | @step S u v hS hu hv ih =>
    have ih' := ih (fun f hf hd => hT f (Finset.mem_insert_of_mem hf) hd)
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · by_cases hfT : (fun z => !(u z && v z)) ∈ T
      · exact Or.inl hfT
      right
      intro z hz
      have hw : ∀ w, IsWire S w → w ≠ (fun z => z x) → w z = w (fix0 x z) := by
        intro w hw hwx
        rcases hw with (⟨b, rfl⟩ | ⟨i, rfl⟩) | hw
        · rfl
        · have hi : i ≠ x := fun h => hwx (by subst h; rfl)
          exact (fix0_ne hi z).symm
        · rcases ih' w hw with h | h
          · exact hz w h
          · exact h z hz
      -- a reader `NAND(x, g)` restricts to `1`; it does not die, so it is the constant `1`
      have hread : ∀ g : BF m, ((fun z => !(z x && g z)) = fun z => !(u z && v z)) →
          (fun z => !(u z && v z)) z = (fun z => !(u z && v z)) (fix0 x z) := by
        intro g hg
        rw [← hg]
        have hone : Atom (precomp (fix0 x) (fun z => !(z x && g z))) :=
          Or.inl ⟨true, by funext y; simp [precomp, fix0]⟩
        have hat : Atom (fun z => !(z x && g z)) := by
          by_contra hna
          have hd : Dies x (fun z => !(u z && v z)) := by rw [← hg]; exact ⟨hna, hone⟩
          exact hfT (hT _ (Finset.mem_insert_self _ _) hd)
        rcases hat with ⟨b, hb⟩ | ⟨i, hi⟩
        · rw [hb]
        · have := congrFun hi (fun _ => false); simp at this
      by_cases hux : u = fun z => z x
      · exact hread v (by rw [hux])
      by_cases hvx : v = fun z => z x
      · exact hread u (by funext z; rw [hvx]; simp [Bool.and_comm])
      simp only [hw u hu hux, hw v hv hvx]
    · exact ih' f hf

/-- **Three deaths.** -/
theorem three_deaths {m : ℕ} {x : Fin m} {S : Finset (BF m)} (hS : NSL S) {mo : BF m}
    (hm : mo ∈ S) (hmx : ∀ z, mo z = true → z x = true) (hmna : ¬Atom mo)
    (hsens : ∃ z0, z0 x = true ∧ mo z0 = false ∧
      ∃ f, IsWire S f ∧ f ≠ (fun z => z x) ∧ f z0 ≠ f (fix0 x z0)) :
    ∃ D ⊆ S, 3 ≤ D.card ∧ ∀ d ∈ D, Dies x d := by
  have hm0 : ∀ z, mo (fix0 x z) = false := by
    intro z; by_contra h
    have := hmx _ (by simpa using h); simp [fix0] at this
  have hmD : Dies x mo := ⟨hmna, Or.inl ⟨false, by funext z; exact hm0 z⟩⟩
  obtain ⟨z0, hz0x, hz0m, f, hfW, hfx, hfne⟩ := hsens
  -- inverter case
  have hinv : ∀ t, IsWire S t → (∀ z, mo z = !(t z)) → ∃ D ⊆ S, 3 ≤ D.card ∧ ∀ d ∈ D, Dies x d := by
    intro t htW hmt
    have ht1 : ∀ z, t (fix0 x z) = true := fun z => by
      have := hmt (fix0 x z); rw [hm0] at this; revert this; cases t (fix0 x z) <;> simp
    have htna : ¬Atom t := by
      rintro (⟨b, rfl⟩ | ⟨i, rfl⟩)
      · exact hmna (Or.inl ⟨!b, funext fun z => by simp [hmt z]⟩)
      · exact lit_not_one x i ht1
    have htS : t ∈ S := htW.resolve_left htna
    have htD : Dies x t := ⟨htna, Or.inl ⟨true, funext fun z => ht1 z⟩⟩
    have hmt' : mo ≠ t := fun h => by have := hmt z0; rw [h] at this; simp at this
    obtain ⟨d, hdS, hdD, hdm, hdt⟩ : ∃ d ∈ S, Dies x d ∧ d ≠ mo ∧ d ≠ t := by
      by_contra hno; push Not at hno
      have hT : ∀ f ∈ S, Dies x f → f ∈ ({mo, t} : Finset (BF m)) := by
        intro f hf hd
        by_cases h1 : f = mo
        · simp [h1]
        · simp [hno f hf hd h1]
      have hk : ∀ k ∈ ({mo, t} : Finset (BF m)), k z0 = k (fix0 x z0) := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · rw [hz0m, hm0]
        · rw [Finset.mem_singleton.1 hk, ht1]
          have := hmt z0; rw [hz0m] at this; revert this; cases t z0 <;> simp
      rcases hfW with (⟨b, rfl⟩ | ⟨i, rfl⟩) | hf
      · exact hfne rfl
      · have hi : i ≠ x := fun h => hfx (by subst h; rfl)
        exact hfne (fix0_ne hi z0).symm
      rcases agree hS hT f hf with h | h
      · exact hfne (hk f h)
      · exact hfne (h z0 hk)
    refine ⟨{mo, t, d}, ?_, ?_, ?_⟩
    · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hmt', Ne.symm hdm]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hdt]), Finset.card_singleton]
    · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
  obtain ⟨u, v, hu, hv, hmuv⟩ := nsl_mem hS hm
  have huv1 : ∀ z, u (fix0 x z) = true ∧ v (fix0 x z) = true := fun z => by
    have := congrFun hmuv (fix0 x z); rw [hm0] at this
    revert this; cases u (fix0 x z) <;> cases v (fix0 x z) <;> simp
  -- an atom input is the constant `1`
  have hat1 : ∀ w : BF m, Atom w → (∀ z, w (fix0 x z) = true) → w = fun _ => true := by
    rintro w (⟨b, rfl⟩ | ⟨i, rfl⟩) h
    · have := h (fun _ => false); simp at this; subst this; rfl
    · exact (lit_not_one x i h).elim
  by_cases hua : Atom u
  · have := hat1 u hua (fun z => (huv1 z).1); subst this
    exact hinv v hv (fun z => by rw [hmuv]; simp)
  by_cases hva : Atom v
  · have := hat1 v hva (fun z => (huv1 z).2); subst this
    exact hinv u hu (fun z => by rw [hmuv]; simp)
  by_cases huv : u = v
  · subst huv; exact hinv u hu (fun z => by rw [hmuv]; simp)
  have huS : u ∈ S := hu.resolve_left hua
  have hvS : v ∈ S := hv.resolve_left hva
  have hne : ∀ w : BF m, (∀ z, w (fix0 x z) = true) → mo ≠ w := fun w hw h => by
    have := hm0 (fun _ => false); rw [h, hw] at this; simp at this
  refine ⟨{mo, u, v}, ?_, ?_, ?_⟩
  · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hne u (fun z => (huv1 z).1),
        hne v (fun z => (huv1 z).2)]),
      Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact hmD
    · exact ⟨hua, Or.inl ⟨true, funext fun z => (huv1 z).1⟩⟩
    · exact ⟨hva, Or.inl ⟨true, funext fun z => (huv1 z).2⟩⟩

/-- **Per-bit bound.** `NF` drops by at least three when `x := 0`. -/
theorem nf_perbit_three {m : ℕ} {x : Fin m} {S : Finset (BF m)} (hS : NSL S) {mo : BF m}
    (hm : mo ∈ S) (hmx : ∀ z, mo z = true → z x = true) (hmna : ¬Atom mo)
    (hsens : ∃ z0, z0 x = true ∧ mo z0 = false ∧
      ∃ f, IsWire S f ∧ f ≠ (fun z => z x) ∧ f z0 ≠ f (fix0 x z0)) :
    NF (S.image (precomp (fix0 x))) + 3 ≤ NF S := by
  obtain ⟨D, hDS, hD3, hD⟩ := three_deaths hS hm hmx hmna hsens
  have := NF_image_add (fix0 x) (fix0_atom x) hDS hD
  omega

/-- **Extra death.** If all members of a set `T` agree at `z0` and `fix0 x z0`, but some wire
other than `x` does not, some dying member lies outside `T`. -/
theorem extra_death {m : ℕ} {x : Fin m} {S T : Finset (BF m)} (hS : NSL S) {z0 : Fin m → Bool}
    (hk : ∀ k ∈ T, k z0 = k (fix0 x z0)) {f : BF m} (hfW : IsWire S f)
    (hfx : f ≠ (fun z => z x)) (hfne : f z0 ≠ f (fix0 x z0)) :
    ∃ d ∈ S, Dies x d ∧ d ∉ T := by
  by_contra hno; push Not at hno
  rcases hfW with (⟨b, rfl⟩ | ⟨i, rfl⟩) | hf
  · exact hfne rfl
  · have hi : i ≠ x := fun h => hfx (by subst h; rfl)
    exact hfne (fix0_ne hi z0).symm
  rcases agree hS hno f hf with h | h
  · exact hfne (hk f h)
  · exact hfne (h z0 hk)

/-- **Four deaths unless the output gate is an inverter.** If `mo` is not `¬t` for a member `t`,
then `mo`, both inputs of its gate and one more member die. -/
theorem four_or_inverter {m : ℕ} {x : Fin m} {S : Finset (BF m)} (hS : NSL S) {mo : BF m}
    (hm : mo ∈ S) (hmx : ∀ z, mo z = true → z x = true) (hmna : ¬Atom mo)
    (hsens : ∃ z0, z0 x = true ∧ mo z0 = false ∧
      ∃ f, IsWire S f ∧ f ≠ (fun z => z x) ∧ f z0 ≠ f (fix0 x z0)) :
    (∃ D ⊆ S, 4 ≤ D.card ∧ ∀ d ∈ D, Dies x d) ∨ ∃ t ∈ S, ∀ z, mo z = !(t z) := by
  have hm0 : ∀ z, mo (fix0 x z) = false := by
    intro z; by_contra h
    have := hmx _ (by simpa using h); simp [fix0] at this
  obtain ⟨z0, hz0x, hz0m, f, hfW, hfx, hfne⟩ := hsens
  obtain ⟨u, v, hu, hv, hmuv⟩ := nsl_mem hS hm
  have huv1 : ∀ z, u (fix0 x z) = true ∧ v (fix0 x z) = true := fun z => by
    have := congrFun hmuv (fix0 x z); rw [hm0] at this
    revert this; cases u (fix0 x z) <;> cases v (fix0 x z) <;> simp
  -- a wire whose negation is `mo` is a member
  have hneg : ∀ t, IsWire S t → (∀ z, mo z = !(t z)) → t ∈ S := by
    intro t ht hmt
    refine ht.resolve_left ?_
    rintro (⟨b, rfl⟩ | ⟨i, rfl⟩)
    · exact hmna (Or.inl ⟨!b, funext fun z => by simp [hmt z]⟩)
    · have := hmt (fun _ => false); rw [← fix0_zero x, hm0] at this
      simp [fix0_zero] at this
  have hat1 : ∀ w : BF m, Atom w → (∀ z, w (fix0 x z) = true) → w = fun _ => true := by
    rintro w (⟨b, rfl⟩ | ⟨i, rfl⟩) h
    · have := h (fun _ => false); simp at this; subst this; rfl
    · exact (lit_not_one x i h).elim
  by_cases hua : Atom u
  · have := hat1 u hua (fun z => (huv1 z).1); subst this
    exact Or.inr ⟨v, hneg v hv (fun z => by rw [hmuv]; simp), fun z => by rw [hmuv]; simp⟩
  by_cases hva : Atom v
  · have := hat1 v hva (fun z => (huv1 z).2); subst this
    exact Or.inr ⟨u, hneg u hu (fun z => by rw [hmuv]; simp), fun z => by rw [hmuv]; simp⟩
  by_cases huv : u = v
  · subst huv
    exact Or.inr ⟨u, hneg u hu (fun z => by rw [hmuv]; simp), fun z => by rw [hmuv]; simp⟩
  left
  have huS : u ∈ S := hu.resolve_left hua
  have hvS : v ∈ S := hv.resolve_left hva
  have hne : ∀ w : BF m, (∀ z, w (fix0 x z) = true) → mo ≠ w := fun w hw h => by
    have := hm0 (fun _ => false); rw [h, hw] at this; simp at this
  have hz0uv : u z0 = true ∧ v z0 = true := by
    have := congrFun hmuv z0; rw [hz0m] at this
    revert this; cases u z0 <;> cases v z0 <;> simp
  set T : Finset (BF m) := {mo, u, v} with hT
  have hk : ∀ k ∈ T, k z0 = k (fix0 x z0) := by
    intro k hk; simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [hz0m, hm0]
    · rw [hz0uv.1, (huv1 z0).1]
    · rw [hz0uv.2, (huv1 z0).2]
  obtain ⟨d, hdS, hdD, hdT⟩ := extra_death hS hk hfW hfx hfne
  have hT3 : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hne u (fun z => (huv1 z).1),
        hne v (fun z => (huv1 z).2)]),
      Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  refine ⟨insert d T, ?_, ?_, ?_⟩
  · intro g hg; rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hdS
    · simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem hdT, hT3]
  · intro g hg; rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hdD
    · simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨hmna, Or.inl ⟨false, funext fun z => hm0 z⟩⟩
      · exact ⟨hua, Or.inl ⟨true, funext fun z => (huv1 z).1⟩⟩
      · exact ⟨hva, Or.inl ⟨true, funext fun z => (huv1 z).2⟩⟩

end SortVsCheck.Nand.PerBit
