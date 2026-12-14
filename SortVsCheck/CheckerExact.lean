module

public import SortVsCheck.CheckerLower
public import SortVsCheck.TwoKey

/-!
# One-bit sortedness checkers: the masking dichotomy and a reduction of `2n - 3`

Target (open): every `B₂` checker for `n ≥ 2` one-bit keys has at least `2n - 3` gates
(`OneBitCheckerTarget n` in `CheckerLower.lean`). **This file does not prove it.** It proves:

* `Mask.masking_dichotomy` (general, any straight-line family, any variable `t`, any constant
  `c`): if some non-trivial gate depends on `t`, then fixing `t := c` kills two classes, or the
  family is *masked* at `t := c` (`Mask.Masked`): there is one gate `g = op (z t) (h z)`, `h` a
  wire not depending on `t`, through which every non-trivial gate depends on `t`
  (`Mask.Thru`), and `g` is the only class depending on `t` or does not become constant.
  `Mask.Masked.strict`: if some non-trivial gate depending on `t` is not itself of the shape
  `op (z t) (h z)`, then `op c` is the identity or the negation (`Mask.StrictMasked`): the
  masking gate is `z t ⊕ h`, or an AND-type gate that is constant only under `t := !c`.
  `Mask.drop_one`: one class always dies.
* `srtI_bound_of_maskedTarget`, `one_bit_checker_lower_of_maskedTarget`,
  `one_bit_checker_exact_of_maskedTarget`: the bound `2n - 3` (and the exact value) follows from
  `MaskedTarget`, the same bound restricted to families that are strictly masked at **both** ends
  of the window (first bit `:= 0` and last bit `:= 1`). `MaskedTarget` is a `Prop`-valued
  definition, not a theorem, and it is open.

No `sorry`, no axiom beyond the standard three.

## Why the remaining case is not a formality

* It occurs in optimal circuits. `srt₃(x₀,x₁,x₂) = ¬((x₁ ∨ (x₀ ⊕ x₂)) ⊕ x₂)` has three gates and
  reads `x₀` and `x₁` once each. Hence, for `n ≥ 6`,
  `srt₃(x₀,x₁,x₂) ∧ srt(x₂ … x_{n-3}) ∧ srt₃(x_{n-3},x_{n-2},x_{n-1})` (mirror form on the right)
  is a `2n - 3` gate checker that is strictly masked at both ends: `x₀ := 0` and `x_{n-1} := 1`
  each kill exactly one class.
* No bounded number of family-preserving steps can be shown to kill two classes per step by a
  local argument: exhaustive search over class sets for `n = 4` finds families with `2n - 2` and
  `2n - 1` classes in which none of `x₀ := 0`, `x₃ := 1`, `xᵢ := xᵢ₊₁` kills two classes
  (e.g. `g₀ = x₀ ⊕ x₂, g₁ = x₁ ∨ g₀, g₂ = ¬x₂ ∧ g₁, g₃ = x₃ ∧ g₁, g₄ = x₂ ∧ ¬g₃, g₅ = g₂ ∨ g₄`).
  Enlarging the family to "sorted and constant on blocks" (closed under all identifications)
  does not help: there are 5-class families for blocks `{0},{1,2},{3}` (`n = 4`) with no
  two-class step.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

namespace Mask

/-! ## Factoring through a gate -/

/-- `f` depends on the variable `t` only through the value of `g`. -/
def Thru {m : ℕ} (t : Fin m) (g f : BF m) : Prop :=
  ∃ K : Bool → BF m, ∀ z, f z = K (g z) (upd t false z)

theorem thru_self {m : ℕ} (t : Fin m) (g : BF m) : Thru t g g := ⟨fun b _ => b, fun _ => rfl⟩

theorem thru_indep {m : ℕ} {t : Fin m} (g : BF m) {f : BF m} (h : IndepOf t f) : Thru t g f :=
  ⟨fun _ => f, fun z => (h z false).symm⟩

theorem thru_op {m : ℕ} {t : Fin m} {g : BF m} (op : Bool → Bool → Bool) {u v : BF m}
    (hu : Thru t g u) (hv : Thru t g v) : Thru t g (fun z => op (u z) (v z)) := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨L, hL⟩ := hv
  exact ⟨fun b z => op (K b z) (L b z), fun z => by
    change op (u z) (v z) = _; rw [hK z, hL z]⟩

theorem thru_congr {m : ℕ} {t : Fin m} {g f f' : BF m} (h : norm f = norm f')
    (hf : Thru t g f) : Thru t g f' := by
  rcases norm_eq_cases h.symm with rfl | rfl
  · exact hf
  · exact thru_op (fun a _ => !a) hf hf

theorem indepOf_congr {m : ℕ} {t : Fin m} {f f' : BF m} (h : norm f = norm f')
    (hf : IndepOf t f) : IndepOf t f' := by
  rcases norm_eq_cases h.symm with rfl | rfl
  · exact hf
  · exact indepOf_op (fun a _ => !a) f f hf hf

/-- A trivial function is independent of `t` or a function of `z t` alone. -/
theorem triv_dep {m : ℕ} (t : Fin m) {w : BF m} (h : Triv w) :
    IndepOf t w ∨ ∃ φ : Bool → Bool, w = fun z => φ (z t) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl fun _ _ => rfl
  · by_cases hi : i = t
    · subst hi; exact Or.inr ⟨fun a => xor b a, rfl⟩
    · exact Or.inl fun z c => by simp only [upd_ne hi]

theorem isWire_insert {m : ℕ} {S : Finset (BF m)} {w : BF m} (T : BF m) (h : IsWire S w) :
    IsWire (insert T S) w := h.imp id (Finset.mem_insert_of_mem)

/-! ## Two classes die -/

/-- Witness that fixing `t := c` kills two classes: two distinct non-trivial classes, each of
which becomes trivial or merges with a third class. -/
def TwoKill {m : ℕ} (t : Fin m) (c : Bool) (S : Finset (BF m)) : Prop :=
  ∃ a₁ ∈ S, ∃ a₂ ∈ S, ¬Triv a₁ ∧ ¬Triv a₂ ∧ norm a₁ ≠ norm a₂ ∧
    ∀ a, a = a₁ ∨ a = a₂ → Triv (precomp (upd t c) a) ∨
      ∃ w ∈ S, ¬Triv w ∧ norm w ≠ norm a₁ ∧ norm w ≠ norm a₂ ∧
        norm (precomp (upd t c) w) = norm (precomp (upd t c) a)

theorem TwoKill.mono {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)} (T : BF m)
    (h : TwoKill t c S) : TwoKill t c (insert T S) := by
  obtain ⟨a₁, h1, a₂, h2, hT1, hT2, hne, hk⟩ := h
  refine ⟨a₁, Finset.mem_insert_of_mem h1, a₂, Finset.mem_insert_of_mem h2, hT1, hT2, hne, ?_⟩
  intro a ha
  rcases hk a ha with h | ⟨w, hw, hrest⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, hrest⟩

theorem TwoKill.drop {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)} (h : TwoKill t c S) :
    N (S.image (precomp (upd t c))) + 2 ≤ N S := by
  obtain ⟨a₁, h1, a₂, h2, hT1, hT2, hne, hk⟩ := h
  have := drop_set (upd t c) (upd_atom t c) (S := S) {norm a₁, norm a₂} (by
    intro k hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl
    · exact ⟨a₁, h1, hT1, rfl⟩
    · exact ⟨a₂, h2, hT2, rfl⟩) (by
    intro f hf hfK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
    have key : ∀ a, (a = a₁ ∨ a = a₂) → norm f = norm a → Triv (precomp (upd t c) f) ∨
        ∃ h ∈ S, ¬Triv h ∧ norm h ∉ ({norm a₁, norm a₂} : Finset (BF m)) ∧
          norm (precomp (upd t c) h) = norm (precomp (upd t c) f) := by
      intro a ha hfa
      rcases hk a ha with h | ⟨w, hw, hwT, hw1, hw2, hweq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ hfa)).2 h)
      · refine Or.inr ⟨w, hw, hwT, ?_, hweq.trans (cmp_congr _ hfa).symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    rcases hfK with h | h
    · exact key a₁ (Or.inl rfl) h
    · exact key a₂ (Or.inr rfl) h)
  rwa [Finset.card_pair hne] at this

/-! ## The masked configuration -/

/-- **Masking at `t := c`.** There is a gate `g = op (z t) (h z)`, with `h` a wire that does not
depend on `t`, such that every non-trivial gate depends on `t` only through `g`, and either `g`
is the only class depending on `t` or `g` does not become constant under `t := c`. -/
def Masked {m : ℕ} (t : Fin m) (c : Bool) (S : Finset (BF m)) : Prop :=
  ∃ g ∈ S, ∃ (op : Bool → Bool → Bool) (h : BF m), IsWire S h ∧ IndepOf t h ∧
    g = (fun z => op (z t) (h z)) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
    (∀ f ∈ S, ¬Triv f → Thru t g f) ∧
    ((∀ f ∈ S, ¬Triv f → ¬IndepOf t f → norm f = norm g) ∨
      ¬∃ b, precomp (upd t c) g = fun _ => b)

/-- In the masked shape, `g` becomes trivial or merges with the class of `h`. -/
theorem kill_g {m : ℕ} {t : Fin m} (c : Bool) {S : Finset (BF m)} {g h : BF m}
    {op : Bool → Bool → Bool} (hw : IsWire S h) (hI : IndepOf t h)
    (hg : g = fun z => op (z t) (h z)) :
    Triv (precomp (upd t c) g) ∨ ∃ w ∈ S, ¬Triv w ∧ IndepOf t w ∧
      norm (precomp (upd t c) w) = norm (precomp (upd t c) g) := by
  have e : precomp (upd t c) g = fun z => op c (precomp (upd t c) h z) := by
    subst hg; funext z; simp [precomp]
  rw [e]
  rcases comp_bool (op c) (precomp (upd t c) h) with h' | h'
  · exact Or.inl (Or.inl h')
  · by_cases hT : Triv h
    · exact Or.inl ((triv_congr h').2 (triv_cmp _ (upd_atom t c) hT))
    · exact Or.inr ⟨h, hw.resolve_left fun ha => hT (atom_triv ha), hT, hI, h'.symm⟩

/-- The invariant of the induction along a straight-line family. -/
theorem mask_inv {m : ℕ} (t : Fin m) (c : Bool) {S : Finset (BF m)} (hS : SL S) :
    (∀ f ∈ S, Triv f ∨ IndepOf t f) ∨ Masked t c S ∨ TwoKill t c S := by
  induction hS with
  | empty => exact Or.inl (by simp)
  | @step S op u v _ hu hv ih =>
    set T : BF m := fun x => op (u x) (v x) with hTdef
    rcases ih with hA | hB | hC
    · -- no gate depends on `t` yet
      have wire : ∀ w, IsWire S w → IndepOf t w ∨ ∃ φ : Bool → Bool, w = fun z => φ (z t) := by
        intro w hw
        rcases hw with hw | hw
        · exact triv_dep t (atom_triv hw)
        · rcases hA w hw with h | h
          · exact triv_dep t h
          · exact Or.inl h
      by_cases hT : Triv T ∨ IndepOf t T
      · left
        intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hT
        · exact hA f hf
      · right; left
        push Not at hT
        obtain ⟨hTT, hTI⟩ := hT
        have build : ∀ (op' : Bool → Bool → Bool) (h : BF m), IsWire S h → IndepOf t h →
            T = (fun z => op' (z t) (h z)) → Masked t c (insert T S) := by
          intro op' h hw hI hTe
          refine ⟨T, Finset.mem_insert_self _ _, op', h, isWire_insert T hw, hI, hTe, hTT, hTI,
            ?_, Or.inl ?_⟩
          · intro f hf hfT
            rcases Finset.mem_insert.1 hf with rfl | hf
            · exact thru_self t _
            · exact thru_indep _ ((hA f hf).resolve_left hfT)
          · intro f hf hfT hfI
            rcases Finset.mem_insert.1 hf with rfl | hf
            · rfl
            · exact absurd ((hA f hf).resolve_left hfT) hfI
        rcases wire u hu with hui | ⟨φ, rfl⟩ <;> rcases wire v hv with hvi | ⟨ψ, rfl⟩
        · exact absurd (indepOf_op op u v hui hvi) hTI
        · exact build (fun a b => op b (ψ a)) u hu hui rfl
        · exact build (fun a b => op (φ a) b) v hv hvi rfl
        · exact absurd (triv_comp (fun a => op (φ a) (ψ a)) (triv_proj t)) hTT
    · -- masked so far
      obtain ⟨g, hg, op₀, h, hw, hI, hge, hgT, hgI, hthru, hdis⟩ := hB
      have hkg := kill_g c hw hI hge
      -- the masked state persists
      have persist : (¬Triv T → Thru t g T) →
          ((∀ f ∈ S, ¬Triv f → ¬IndepOf t f → norm f = norm g) →
            (∃ b, precomp (upd t c) g = fun _ => b) → ¬Triv T → ¬IndepOf t T →
              norm T = norm g) → Masked t c (insert T S) := by
        intro h1 h2
        refine ⟨g, Finset.mem_insert_of_mem hg, op₀, h, isWire_insert T hw, hI, hge, hgT, hgI,
          ?_, ?_⟩
        · intro f hf hfT
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact h1 hfT
          · exact hthru f hf hfT
        · rcases hdis with hd | hd
          · by_cases hc : ∃ b, precomp (upd t c) g = fun _ => b
            · left
              intro f hf hfT hfI
              rcases Finset.mem_insert.1 hf with rfl | hf
              · exact h2 hd hc hfT hfI
              · exact hd f hf hfT hfI
            · exact Or.inr hc
          · exact Or.inr hd
      by_cases hTT : Triv T
      · right; left
        exact persist (fun h => absurd hTT h) (fun _ _ h => absurd hTT h)
      by_cases hold : ∃ f ∈ S, norm f = norm T
      · right; left
        obtain ⟨f, hf, hfe⟩ := hold
        have hfT : ¬Triv f := fun h => hTT ((triv_congr hfe).1 h)
        refine persist (fun _ => thru_congr hfe (hthru f hf hfT)) (fun hd _ _ hTI => ?_)
        rw [← hfe]
        exact hd f hf hfT fun h => hTI (indepOf_congr hfe h)
      · -- `T` is a new class
        have hnew : ∀ f ∈ S, norm f ≠ norm T := fun f hf e => hold ⟨f, hf, e⟩
        -- two kills from a collapse of `T`
        have two : (Triv (precomp (upd t c) T) ∨ ∃ w, IsWire S w ∧
            norm (precomp (upd t c) T) = norm (precomp (upd t c) w)) →
            TwoKill t c (insert T S) := by
          intro hcol
          have gk : Triv (precomp (upd t c) g) ∨
              ∃ w ∈ insert T S, ¬Triv w ∧ norm w ≠ norm g ∧ norm w ≠ norm T ∧
                norm (precomp (upd t c) w) = norm (precomp (upd t c) g) := by
            rcases hkg with h' | ⟨w, hwS, hwT, hwI, hwe⟩
            · exact Or.inl h'
            · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwS, hwT,
                fun e => hgI (indepOf_congr e hwI), hnew w hwS, hwe⟩
          refine ⟨g, Finset.mem_insert_of_mem hg, T, Finset.mem_insert_self _ _, hgT, hTT,
            hnew g hg, ?_⟩
          rintro a (rfl | rfl)
          · exact gk
          · rcases hcol with h' | ⟨w, hwW, hwe⟩
            · exact Or.inl h'
            · by_cases hwT : Triv w
              · exact Or.inl ((triv_congr hwe).2 (triv_cmp _ (upd_atom t c) hwT))
              · have hwS : w ∈ S := hwW.resolve_left fun ha => hwT (atom_triv ha)
                by_cases hwg : norm w = norm g
                · have e2 : norm (precomp (upd t c) T) = norm (precomp (upd t c) g) :=
                    hwe.trans (cmp_congr _ hwg)
                  rcases gk with h' | ⟨w', hw'S, hw'T, hw'1, hw'2, hw'e⟩
                  · exact Or.inl ((triv_congr e2).2 h')
                  · exact Or.inr ⟨w', hw'S, hw'T, hw'1, hw'2, hw'e.trans e2.symm⟩
                · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwS, hwT, hwg, hnew w hwS,
                    hwe.symm⟩
        -- classify the two input wires
        have wire : ∀ w, IsWire S w → IndepOf t w ∨ (∃ φ : Bool → Bool, w = fun z => φ (z t)) ∨
            (w ∈ S ∧ ¬Triv w ∧ ¬IndepOf t w) := by
          intro w hw'
          by_cases hwT : Triv w
          · exact (triv_dep t hwT).imp id Or.inl
          · by_cases hwI : IndepOf t w
            · exact Or.inl hwI
            · exact Or.inr (Or.inr ⟨hw'.resolve_left fun ha => hwT (atom_triv ha), hwT, hwI⟩)
        have thruW : ∀ w, IndepOf t w ∨ (w ∈ S ∧ ¬Triv w ∧ ¬IndepOf t w) → Thru t g w := by
          rintro w (h' | ⟨h1, h2, _⟩)
          · exact thru_indep g h'
          · exact hthru w h1 h2
        -- a literal of `t` against any wire: collapse
        have lit : ∀ (op' : Bool → Bool → Bool) (φ : Bool → Bool) (w : BF m), IsWire S w →
            T = (fun z => op' (φ (z t)) (w z)) → TwoKill t c (insert T S) := by
          intro op' φ w hwW hTe
          apply two
          have e : precomp (upd t c) T = fun z => op' (φ c) (precomp (upd t c) w z) := by
            rw [hTe]; funext z; simp [precomp]
          rw [e]
          rcases comp_bool (op' (φ c)) (precomp (upd t c) w) with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨w, hwW, h'⟩
        -- both wires factor through `g`
        have both : (IndepOf t u ∨ (u ∈ S ∧ ¬Triv u ∧ ¬IndepOf t u)) →
            (IndepOf t v ∨ (v ∈ S ∧ ¬Triv v ∧ ¬IndepOf t v)) →
            Masked t c (insert T S) ∨ TwoKill t c (insert T S) := by
          intro hu' hv'
          by_cases hfin : (∀ f ∈ S, ¬Triv f → ¬IndepOf t f → norm f = norm g) ∧
              (∃ b, precomp (upd t c) g = fun _ => b) ∧ ¬IndepOf t T
          · obtain ⟨hd, ⟨b₀, hb₀⟩, hTI⟩ := hfin
            -- a dependent wire is `± g`
            have dep : ∀ w, (w ∈ S ∧ ¬Triv w ∧ ¬IndepOf t w) →
                ∃ ψ : Bool → Bool, w = fun z => ψ (g z) := by
              rintro w ⟨h1, h2, h3⟩
              rcases norm_eq_cases (hd w h1 h2 h3) with rfl | rfl
              · exact ⟨id, rfl⟩
              · exact ⟨fun a => !a, rfl⟩
            have hgc : ∀ z, g (upd t c z) = b₀ := fun z => congrFun hb₀ z
            have one : ∀ (op' : Bool → Bool → Bool) (ψ : Bool → Bool) (w : BF m), IsWire S w →
                T = (fun z => op' (w z) (ψ (g z))) → TwoKill t c (insert T S) := by
              intro op' ψ w hwW hTe
              apply two
              have e : precomp (upd t c) T = fun z => op' (precomp (upd t c) w z) (ψ b₀) := by
                rw [hTe]; funext z; simp [precomp, hgc]
              rw [e]
              rcases comp_bool (fun a => op' a (ψ b₀)) (precomp (upd t c) w) with h' | h'
              · exact Or.inl (Or.inl h')
              · exact Or.inr ⟨w, hwW, h'⟩
            rcases hu' with hui | hud <;> rcases hv' with hvi | hvd
            · exact absurd (indepOf_op op u v hui hvi) hTI
            · obtain ⟨ψ, hψ⟩ := dep v hvd
              exact Or.inr (one op ψ u hu (by rw [hTdef, hψ]))
            · obtain ⟨ψ, hψ⟩ := dep u hud
              exact Or.inr (one (fun a b => op b a) ψ v hv (by rw [hTdef, hψ]))
            · obtain ⟨ψ, hψ⟩ := dep u hud
              obtain ⟨χ, hχ⟩ := dep v hvd
              exfalso
              have e : T = fun z => (fun a => op (ψ a) (χ a)) (g z) := by rw [hTdef, hψ, hχ]
              rcases comp_bool (fun a => op (ψ a) (χ a)) g with h' | h'
              · exact hTT (Or.inl (by rw [e]; exact h'))
              · exact hnew g hg (by rw [e]; exact h'.symm)
          · left
            refine persist (fun _ => thru_op op (thruW u hu') (thruW v hv')) ?_
            intro hd hc _ hTI
            exact absurd ⟨hd, hc, hTI⟩ hfin
        right
        rcases wire u hu with hui | ⟨φ, hφ⟩ | hud
        · rcases wire v hv with hvi | ⟨ψ, hψ⟩ | hvd
          · exact both (Or.inl hui) (Or.inl hvi)
          · exact Or.inr (lit (fun a b => op b a) ψ u hu (by rw [hTdef, hψ]))
          · exact both (Or.inl hui) (Or.inr hvd)
        · exact Or.inr (lit op φ v hv (by rw [hTdef, hφ]))
        · rcases wire v hv with hvi | ⟨ψ, hψ⟩ | hvd
          · exact both (Or.inr hud) (Or.inl hvi)
          · exact Or.inr (lit (fun a b => op b a) ψ u hu (by rw [hTdef, hψ]))
          · exact both (Or.inr hud) (Or.inr hvd)
    · exact Or.inr (Or.inr (TwoKill.mono _ hC))

/-- **The masking dichotomy.** Let `S` be a straight-line family in which some non-trivial gate
depends on the variable `t`. Then fixing `t := c` either kills two classes, or `S` is masked at
`t := c`. -/
theorem masking_dichotomy {m : ℕ} {S : Finset (BF m)} (hS : SL S) (t : Fin m) (c : Bool)
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬IndepOf t f) :
    N (S.image (precomp (upd t c))) + 2 ≤ N S ∨ Masked t c S := by
  rcases mask_inv t c hS with hA | hB | hC
  · obtain ⟨f, hf, hfT, hfI⟩ := hex
    exact absurd (hA f hf) (by tauto)
  · exact Or.inr hB
  · exact Or.inl hC.drop

/-- A masked family still loses one class. -/
theorem Masked.drop_one {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)}
    (h : Masked t c S) : N (S.image (precomp (upd t c))) + 1 ≤ N S := by
  obtain ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, -, -⟩ := h
  have := drop_set (upd t c) (upd_atom t c) (S := S) {norm g} (by
    intro k hk
    rw [Finset.mem_singleton] at hk
    exact ⟨g, hg, hgT, hk.symm⟩) (by
    intro f hf hfK
    rw [Finset.mem_singleton] at hfK
    rcases kill_g c hw hI hge with h' | ⟨w, hwS, hwT, hwI, hwe⟩
    · exact Or.inl ((triv_congr (cmp_congr _ hfK)).2 h')
    · refine Or.inr ⟨w, hwS, hwT, ?_, hwe.trans (cmp_congr _ hfK).symm⟩
      rw [Finset.mem_singleton]
      exact fun e => hgI (indepOf_congr e hwI))
  simpa using this

/-- Fixing a variable on which some non-trivial gate depends always kills a class. -/
theorem drop_one {m : ℕ} {S : Finset (BF m)} (hS : SL S) (t : Fin m) (c : Bool)
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬IndepOf t f) : N (S.image (precomp (upd t c))) + 1 ≤ N S := by
  rcases masking_dichotomy hS t c hex with h | h
  · omega
  · exact h.drop_one

/-- `f` is a single gate reading the variable `t`: `f = op (z t) (h z)` with `h` independent
of `t`. -/
def Shape {m : ℕ} (t : Fin m) (f : BF m) : Prop :=
  ∃ (op : Bool → Bool → Bool) (h : BF m), IndepOf t h ∧ f = fun z => op (z t) (h z)

/-- **Strict masking at `t := c`.** The masking gate `g = op (z t) (h z)` passes `h` through
(possibly negated) when `t := c`: `op c` is the identity or the negation. So `g` is
`z t ⊕ h`, or an AND-type gate that is constant only under `t := !c`. -/
def StrictMasked {m : ℕ} (t : Fin m) (c : Bool) (S : Finset (BF m)) : Prop :=
  ∃ g ∈ S, ∃ (op : Bool → Bool → Bool) (h : BF m), IsWire S h ∧ IndepOf t h ∧
    g = (fun z => op (z t) (h z)) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
    (∀ f ∈ S, ¬Triv f → Thru t g f) ∧ (op c = id ∨ op c = not)

/-- A masked family containing a non-trivial function that depends on `t` and is not itself a
single gate reading `t` is strictly masked. -/
theorem Masked.strict {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)} (h : Masked t c S)
    {f : BF m} (hf : f ∈ S) (hfT : ¬Triv f) (hfI : ¬IndepOf t f) (hsh : ¬Shape t f) :
    StrictMasked t c S := by
  obtain ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, hthru, hdis⟩ := h
  refine ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, hthru, ?_⟩
  rcases hdis with hd | hd
  · exfalso
    apply hsh
    rcases norm_eq_cases (hd f hf hfT hfI) with rfl | rfl
    · exact ⟨op, h, hI, hge⟩
    · exact ⟨fun a b => !op a b, h, hI, by rw [hge]⟩
  · by_cases hc : op c false = op c true
    · exfalso
      apply hd
      refine ⟨op c false, ?_⟩
      rw [hge]
      funext z
      simp only [precomp, upd_same]
      cases h (upd t c z)
      · rfl
      · exact hc.symm
    · cases h0 : op c false <;> cases h1 : op c true <;> simp_all
      · left; funext a; cases a <;> simp [h0, h1]
      · right; funext a; cases a <;> simp [h0, h1]

theorem StrictMasked.masked {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)}
    (h : StrictMasked t c S) : Masked t c S := by
  obtain ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, hthru, hop⟩ := h
  refine ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, hthru, Or.inr ?_⟩
  rintro ⟨b, hb⟩
  apply hgT
  -- `g` restricted to `t := c` is `± h`, so `h` is constant, so `g` depends on `z t` only
  have hb' : ∀ z, op c (h z) = b := fun z => by
    have := congrFun hb z
    simp only [hge, precomp, upd_same] at this
    rwa [hI z c] at this
  obtain ⟨b', hb''⟩ : ∃ b', ∀ z, h z = b' := by
    rcases hop with e | e
    · exact ⟨b, fun z => by simpa [e] using hb' z⟩
    · exact ⟨!b, fun z => by have := hb' z; rw [e] at this; simp [← this]⟩
  have e : g = fun z => (fun a => op a b') (z t) := by rw [hge]; funext z; simp [hb'']
  rw [e]
  exact triv_comp (fun a => op a b') (triv_proj t)

end Mask

/-! ## One-bit sortedness on a window -/

/-- Sortedness of the bits in positions `a, …, b` (inclusive). -/
def srtI {m : ℕ} (a b : ℕ) : BF m :=
  fun z => decide (∀ i j : Fin m, a ≤ i.val → i < j → j.val ≤ b → z i = true → z j = true)

theorem srtI_eq_true_iff {m : ℕ} (a b : ℕ) (z : Fin m → Bool) :
    srtI a b z = true ↔
      ∀ i j : Fin m, a ≤ i.val → i < j → j.val ≤ b → z i = true → z j = true := by
  simp [srtI]

theorem srtI_eq_false_of {m : ℕ} {a b : ℕ} {z : Fin m → Bool} (i j : Fin m) (hai : a ≤ i.val)
    (hij : i < j) (hjb : j.val ≤ b) (hi : z i = true) (hj : z j = false) :
    srtI a b z = false := by
  rw [← Bool.not_eq_true, srtI_eq_true_iff]
  intro h
  rw [h i j hai hij hjb hi] at hj
  exact Bool.noConfusion hj

theorem oneBit_eq_srtI (n : ℕ) : oneBit n = srtI 0 (n - 1) := by
  funext z
  rw [Bool.eq_iff_iff, oneBit_eq_true_iff, srtI_eq_true_iff]
  constructor
  · intro h i j _ hij _; exact h i j hij
  · intro h i j hij; exact h i j (Nat.zero_le _) hij (by have := j.isLt; omega)

/-- Fixing the first bit of the window to `0` shortens the window. -/
theorem srtI_upd_left {m : ℕ} (a b : ℕ) (ha : a < m) :
    precomp (upd ⟨a, ha⟩ false) (srtI a b) = srtI (a + 1) b := by
  funext z
  rw [Bool.eq_iff_iff]
  change srtI a b (upd ⟨a, ha⟩ false z) = true ↔ _
  rw [srtI_eq_true_iff, srtI_eq_true_iff]
  constructor
  · intro h i j hai hij hjb hi
    have hia : i ≠ ⟨a, ha⟩ := fun e => by rw [e] at hai; simp at hai
    have hja : j ≠ ⟨a, ha⟩ := fun e => by
      rw [e, Fin.lt_def] at hij; simp at hij; omega
    have := h i j (by omega) hij hjb
    rw [upd_ne hia, upd_ne hja] at this
    exact this hi
  · intro h i j hai hij hjb hi
    by_cases hia : i = ⟨a, ha⟩
    · rw [hia, upd_same] at hi; exact Bool.noConfusion hi
    · have hja : j ≠ ⟨a, ha⟩ := fun e => by
        rw [e, Fin.lt_def] at hij; simp at hij; omega
      have hai' : a + 1 ≤ i.val := by
        have : i.val ≠ a := fun e => hia (Fin.ext e)
        omega
      rw [upd_ne hia] at hi
      rw [upd_ne hja]
      exact h i j hai' hij hjb hi

/-- Fixing the last bit of the window to `1` shortens the window. -/
theorem srtI_upd_right {m : ℕ} (a b : ℕ) (hb : b + 1 < m) :
    precomp (upd ⟨b + 1, hb⟩ true) (srtI a (b + 1)) = srtI a b := by
  funext z
  rw [Bool.eq_iff_iff]
  change srtI a (b + 1) (upd ⟨b + 1, hb⟩ true z) = true ↔ _
  rw [srtI_eq_true_iff, srtI_eq_true_iff]
  constructor
  · intro h i j hai hij hjb hi
    have hjn : j ≠ ⟨b + 1, hb⟩ := fun e => by rw [e] at hjb; simp at hjb
    have hin : i ≠ ⟨b + 1, hb⟩ := fun e => by
      rw [e, Fin.lt_def] at hij; simp at hij; omega
    have := h i j hai hij (by omega)
    rw [upd_ne hin, upd_ne hjn] at this
    exact this hi
  · intro h i j hai hij hjb hi
    by_cases hjn : j = ⟨b + 1, hb⟩
    · rw [hjn, upd_same]
    · have hjb' : j.val ≤ b := by
        have : j.val ≠ b + 1 := fun e => hjn (Fin.ext e)
        omega
      have hin : i ≠ ⟨b + 1, hb⟩ := fun e => by
        rw [e, Fin.lt_def] at hij; simp at hij; omega
      rw [upd_ne hin] at hi
      rw [upd_ne hjn]
      exact h i j hai hij hjb' hi

theorem srtI_dep_left {m : ℕ} {a b : ℕ} (hab : a < b) (hb : b < m) :
    ¬IndepOf (⟨a, by omega⟩ : Fin m) (srtI a b) := by
  intro h
  have h1 := h (fun _ => false) true
  have e1 : srtI (m := m) a b (fun _ => false) = true := by
    rw [srtI_eq_true_iff]; intro i j _ _ _ hi; exact Bool.noConfusion hi
  have e2 : srtI a b (upd (⟨a, by omega⟩ : Fin m) true (fun _ => false)) = false :=
    srtI_eq_false_of ⟨a, by omega⟩ ⟨a + 1, by omega⟩ le_rfl (by simp [Fin.lt_def])
      (by simpa using hab) (by simp) (by rw [upd_ne (by simp [Fin.ext_iff])])
  rw [e1, e2] at h1
  exact Bool.noConfusion h1

theorem srtI_dep_right {m : ℕ} {a b : ℕ} (hab : a < b) (hb : b < m) :
    ¬IndepOf (⟨b, hb⟩ : Fin m) (srtI a b) := by
  intro h
  have h1 := h (fun _ => true) false
  have e1 : srtI (m := m) a b (fun _ => true) = true := by
    rw [srtI_eq_true_iff]; intro i j _ _ _ _; rfl
  have e2 : srtI a b (upd (⟨b, hb⟩ : Fin m) false (fun _ => true)) = false :=
    srtI_eq_false_of ⟨b - 1, by omega⟩ ⟨b, hb⟩ (by simp; omega) (by simp [Fin.lt_def]; omega)
      le_rfl (by rw [upd_ne (by simp [Fin.ext_iff]; omega)]) (by simp)
  rw [e1, e2] at h1
  exact Bool.noConfusion h1

theorem srtI_not_triv {m : ℕ} {a b : ℕ} (hab : a < b) (hb : b < m) :
    ¬Triv (srtI (m := m) a b) := by
  intro hT
  have h1 := srtI_dep_left (m := m) hab hb
  have h2 := srtI_dep_right (m := m) hab hb
  simp only [IndepOf, not_forall] at h1 h2
  obtain ⟨z, c, hz⟩ := h1
  obtain ⟨z', c', hz'⟩ := h2
  exact triv_dep_unique hT (i := (⟨a, by omega⟩ : Fin m)) (j := ⟨b, hb⟩)
    (by simp [Fin.ext_iff]; omega) hz hz'

theorem one_le_N {m : ℕ} {S : Finset (BF m)} {f : BF m} (hf : f ∈ S) (hT : ¬Triv f) :
    1 ≤ N S := by
  refine Finset.card_pos.2 ⟨norm f, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩

theorem srtI_not_shape_left {m : ℕ} {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < m) :
    ¬Mask.Shape (⟨a, by omega⟩ : Fin m) (srtI a b) := by
  rintro ⟨op, h, hI, he⟩
  set t : Fin m := ⟨a, by omega⟩ with ht
  have ev : ∀ z, srtI a b z = op (z t) (h z) := fun z => congrFun he z
  have eP := ev (fun _ => true)
  have eQ := ev (upd t false (fun _ => true))
  have eR := ev (fun _ => false)
  have eR' := ev (upd t true (fun _ => false))
  have eW := ev (fun p => decide (p.val = a + 1))
  rw [hI] at eQ eR'
  have sP : srtI (m := m) a b (fun _ => true) = true := by
    rw [srtI_eq_true_iff]; intro i j _ _ _ _; rfl
  have sQ : srtI a b (upd t false (fun _ => true)) = true := by
    rw [srtI_eq_true_iff]
    intro i j hai hij _ _
    exact upd_ne (fun e => by rw [e, ht, Fin.lt_def] at hij; simp at hij; omega) _ _
  have sR : srtI (m := m) a b (fun _ => false) = true := by
    rw [srtI_eq_true_iff]; intro i j _ _ _ hi; exact Bool.noConfusion hi
  have sR' : srtI a b (upd t true (fun _ => false)) = false :=
    srtI_eq_false_of t ⟨a + 1, by omega⟩ le_rfl (by simp [ht, Fin.lt_def])
      (by simp; omega) (by simp) (by rw [upd_ne (by simp [ht, Fin.ext_iff])])
  have sW : srtI (m := m) a b (fun p => decide (p.val = a + 1)) = false :=
    srtI_eq_false_of ⟨a + 1, by omega⟩ ⟨a + 2, by omega⟩ (by simp) (by simp [Fin.lt_def])
      (by simpa using hab) (by simp) (by simp)
  rw [sP] at eP; rw [sQ] at eQ; rw [sR] at eR; rw [sR'] at eR'; rw [sW] at eW
  simp only [upd_same, ht] at eP eQ eR eR' eW
  revert eP eQ eR eR' eW
  generalize h (fun _ => true) = α
  generalize h (fun _ => false) = β
  generalize h (fun p => decide (p.val = a + 1)) = γ
  have : decide ((a : ℕ) = a + 1) = false := by simp
  simp only [this]
  cases α <;> cases β <;> cases γ <;> simp_all

theorem srtI_not_shape_right {m : ℕ} {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < m) :
    ¬Mask.Shape (⟨b, hb⟩ : Fin m) (srtI a b) := by
  rintro ⟨op, h, hI, he⟩
  set t : Fin m := ⟨b, hb⟩ with ht
  have ev : ∀ z, srtI a b z = op (z t) (h z) := fun z => congrFun he z
  have eP := ev (fun _ => true)
  have eQ := ev (upd t false (fun _ => true))
  have eR := ev (fun _ => false)
  have eR' := ev (upd t true (fun _ => false))
  have eW := ev (fun p => decide (p.val + 2 = b ∨ p.val = b))
  rw [hI] at eQ eR'
  have sP : srtI (m := m) a b (fun _ => true) = true := by
    rw [srtI_eq_true_iff]; intro i j _ _ _ _; rfl
  have sQ : srtI a b (upd t false (fun _ => true)) = false :=
    srtI_eq_false_of ⟨b - 1, by omega⟩ t (by simp; omega) (by simp [ht, Fin.lt_def]; omega)
      le_rfl (by rw [upd_ne (by simp [ht, Fin.ext_iff]; omega)]) (by simp)
  have sR : srtI (m := m) a b (fun _ => false) = true := by
    rw [srtI_eq_true_iff]; intro i j _ _ _ hi; exact Bool.noConfusion hi
  have sR' : srtI a b (upd t true (fun _ => false)) = true := by
    rw [srtI_eq_true_iff]
    intro i j hai hij hjb hi
    by_cases hit : i = t
    · rw [hit, ht, Fin.lt_def] at hij; simp at hij; omega
    · rw [upd_ne hit] at hi; exact Bool.noConfusion hi
  have sW : srtI (m := m) a b (fun p => decide (p.val + 2 = b ∨ p.val = b)) = false :=
    srtI_eq_false_of ⟨b - 2, by omega⟩ ⟨b - 1, by omega⟩ (by simp; omega)
      (by simp [Fin.lt_def]; omega) (by simp) (by simp; omega) (by simp; omega)
  rw [sP] at eP; rw [sQ] at eQ; rw [sR] at eR; rw [sR'] at eR'; rw [sW] at eW
  simp only [upd_same, ht] at eP eQ eR eR' eW
  revert eP eQ eR eR' eW
  generalize h (fun _ => true) = α
  generalize h (fun _ => false) = β
  generalize h (fun p => decide (p.val + 2 = b ∨ p.val = b)) = γ
  simp only [or_true, decide_true]
  cases α <;> cases β <;> cases γ <;> simp_all

/-! ## The reduction to masked families -/

/-- **The remaining case.** Every straight-line family that contains sortedness of a window of
at least three bits and is strictly masked at both ends of the window (first bit `:= 0`, last
bit `:= 1`) has at least `2 * size - 3` classes. This is a `Prop`, not a theorem. -/
def MaskedTarget : Prop :=
  ∀ (m a b : ℕ) (_ : a + 2 ≤ b) (hb : b < m) (S : Finset (BF m)), SL S → srtI a b ∈ S →
    Mask.StrictMasked (⟨a, by omega⟩ : Fin m) false S →
    Mask.StrictMasked (⟨b, hb⟩ : Fin m) true S →
    2 * (b - a) - 1 ≤ N S

/-- **Reduction.** If the bound holds for families masked at both ends, it holds for all
families: sortedness of a window of `d + 2` bits needs `2 * (d + 2) - 3 = 2 * d + 1` classes. -/
theorem srtI_bound_of_maskedTarget (H : MaskedTarget) (m : ℕ) :
    ∀ (d a b : ℕ), b = a + (d + 1) → b < m → ∀ S : Finset (BF m), SL S → srtI a b ∈ S →
      2 * d + 1 ≤ N S := by
  intro d
  induction d with
  | zero =>
    intro a b hab hb S _ hf
    simpa using one_le_N hf (srtI_not_triv (by omega) hb)
  | succ d ih =>
    intro a b hab hb S hS hf
    have hnt : ¬Triv (srtI (m := m) a b) := srtI_not_triv (by omega) hb
    have hdl := srtI_dep_left (m := m) (a := a) (b := b) (by omega) hb
    have hdr := srtI_dep_right (m := m) (a := a) (b := b) (by omega) hb
    rcases Mask.masking_dichotomy hS ⟨a, by omega⟩ false ⟨_, hf, hnt, hdl⟩ with h2 | hL
    · have := ih (a + 1) b (by omega) hb _ (sl_cmp _ (upd_atom _ _) hS) (by
        rw [← srtI_upd_left a b (by omega)]; exact Finset.mem_image_of_mem _ hf)
      omega
    · rcases Mask.masking_dichotomy hS ⟨b, hb⟩ true ⟨_, hf, hnt, hdr⟩ with h2 | hR
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have := ih a b' (by omega) (by omega) _ (sl_cmp _ (upd_atom _ _) hS) (by
          rw [← srtI_upd_right a b' hb]; exact Finset.mem_image_of_mem _ hf)
        omega
      · have := H m a b (by omega) hb S hS hf
          (hL.strict hf hnt hdl (srtI_not_shape_left (by omega) hb))
          (hR.strict hf hnt hdr (srtI_not_shape_right (by omega) hb))
        omega

universe v

/-- The reduction at circuit level, for any fan-in-2 basis. -/
theorem one_bit_checker_lower_of_maskedTarget_of_fanIn (H : MaskedTarget) {σ : Signature.{v}}
    (I : Interpretation σ Bool) {n : ℕ} (hn : 2 ≤ n) (C : Circuit σ (n * 1) 1)
    (hC : C.FanInAtMost 2) (h : ChecksSorted I C) : 2 * n - 3 ≤ C.size := by
  have hw : oneBit (n * 1) = C.program.wireFunction I (C.outputs 0) := by
    funext x
    rw [Bool.eq_iff_iff, ← sortedKeys_one_iff]
    exact (h x).symm
  have hnt : ¬Triv (oneBit (n * 1)) := by
    rw [oneBit_eq_srtI]; exact srtI_not_triv (by omega) (by omega)
  have hmem : oneBit (n * 1) ∈ gateSet C.program I := by
    have := isWire_wireFunction C.program I (C.outputs 0)
    rw [← hw] at this
    exact this.resolve_left fun ha => hnt (atom_triv ha)
  rw [oneBit_eq_srtI] at hmem
  have hb := srtI_bound_of_maskedTarget H (n * 1) (n - 2) 0 (n * 1 - 1) (by omega) (by omega) _
    (sl_gateSet C.program I hC) hmem
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  have := (N_le_card _).trans hc
  omega

/-- **Conditional `2n - 3`.** If the bound holds for families masked at both ends, every `B₂`
checker for `n ≥ 2` one-bit keys has at least `2n - 3` gates. -/
theorem one_bit_checker_lower_of_maskedTarget (H : MaskedTarget) (n : ℕ) (hn : 2 ≤ n)
    (C : Circuit (fullSignature 2 Bool) (n * 1) 1) (h : ChecksSorted B2 C) :
    2 * n - 3 ≤ C.size :=
  one_bit_checker_lower_of_maskedTarget_of_fanIn H B2 hn C (fanInAtMost_two_full C.program) h

theorem oneBitCheckerTarget_of_maskedTarget (H : MaskedTarget) {n : ℕ} (hn : 2 ≤ n) :
    OneBitCheckerTarget n :=
  fun C h => one_bit_checker_lower_of_maskedTarget H n hn C h

/-- **Conditional exact value** `2n - 3`. -/
theorem one_bit_checker_exact_of_maskedTarget (H : MaskedTarget) {n : ℕ} (hn : 2 ≤ n) :
    (∃ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C ∧ C.size ≤ 2 * n - 3) ∧
    (∀ C : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 C → 2 * n - 3 ≤ C.size) :=
  one_bit_checker_exact_of_target hn (oneBitCheckerTarget_of_maskedTarget H hn)

end SortVsCheck
