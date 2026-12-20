module

public import SortVsCheck.SeedFree
public import SortVsCheck.Cell33ThetaA

/-!
# Degenerate gates under the top tie (derivation level)

For a normalised derivation `Theta.Der S n g op U V` (distinct non-trivial classes `g i`, each a
gate of the wires `U i`, `V i`), gate `i` is *degenerate* under an atom substitution `e` if its
restriction is trivial or equals, up to complement, the restriction of one of its two inputs.

`degenerate_drop`: `k` degenerate gates remove at least `k` classes (follow absorbed inputs down
to a trivial wire or to a non-degenerate gate; `drop_set`).

`TwoKeyTieSixDegenerate` (OPEN): for every derivation of a two-key sorter family of width
`w + 2 ≥ 3`, six gates are degenerate under the `0`-tie, or six gates of every derivation of the
dual family are degenerate under its `0`-tie (the `1`-tie of the original). It implies
`TwoKeyTopSixFrom1`, hence three-key separation at every width.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Gate `i` of a derivation is degenerate under `e`. -/
def Degen {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (g U V : ℕ → BF m) (i : ℕ) : Prop :=
  Triv (precomp e (g i)) ∨ norm (precomp e (g i)) = norm (precomp e (U i)) ∨
    norm (precomp e (g i)) = norm (precomp e (V i))

/-- Absorbed-input chains end at a trivial restriction or at a non-degenerate-set gate. -/
theorem degen_chain {n m k : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} {g U V : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < k ∧ Degen e g U V i) :
    ∀ i, i ∈ I → Triv (precomp e (g i)) ∨
      ∃ j < k, j ∉ I ∧ norm (precomp e (g j)) = norm (precomp e (g i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨hik, hd⟩ := hI i hi
    -- an input wire `X` with `norm (g i | e) = norm (X | e)`
    have wire : ∀ X : BF m, (Triv X ∨ ∃ j < i, X = g j) →
        norm (precomp e (g i)) = norm (precomp e X) →
        Triv (precomp e (g i)) ∨
          ∃ j < k, j ∉ I ∧ norm (precomp e (g j)) = norm (precomp e (g i)) := by
      intro X hX he'
      rcases hX with hT | ⟨j, hj, rfl⟩
      · exact Or.inl ((triv_congr he').2 (triv_cmp e he hT))
      · by_cases hjI : j ∈ I
        · rcases ih j hj hjI with hT | ⟨l, hl, hlI, hle⟩
          · exact Or.inl ((triv_congr he').2 hT)
          · exact Or.inr ⟨l, hl, hlI, hle.trans he'.symm⟩
        · exact Or.inr ⟨j, by omega, hjI, he'.symm⟩
    rcases hd with hT | hU | hV
    · exact Or.inl hT
    · exact wire _ (D.wU i hik) hU
    · exact wire _ (D.wV i hik) hV

/-- **Degenerate gates are kills.** -/
theorem degenerate_drop {n m k : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} {g U V : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < k ∧ Degen e g U V i) :
    N (S.image (precomp e)) + I.card ≤ N S := by
  have inj : Set.InjOn g (I : Set ℕ) := fun i hi j hj h =>
    D.inj i (hI i hi).1 j (hI j hj).1 h
  have hc : (I.image g).card = I.card := Finset.card_image_of_injOn inj
  rw [← hc]
  refine drop_set e he (I.image g) ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, hf, hfe⟩ := D.mem i (hI i hi).1
    exact ⟨f, hf, fun hT => D.nt i (hI i hi).1 (hfe ▸ (triv_norm.2 hT)), hfe⟩
  · intro f hf hfK
    obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp hfK
    have hn : norm f = norm (g i) := by rw [← hgi, norm_eq_self (D.z0 i (hI i hi).1)]
    have hfe := cmp_congr e hn
    rcases degen_chain e he D I hI i hi with hT | ⟨j, hj, hjI, hje⟩
    · exact Or.inl ((triv_congr hfe).2 hT)
    · obtain ⟨h, hh, hhe⟩ := D.mem j hj
      refine Or.inr ⟨h, hh, fun hT => D.nt j hj (hhe ▸ triv_norm.2 hT), ?_, ?_⟩
      · rw [hhe]
        intro hm
        obtain ⟨i', hi', he'⟩ := Finset.mem_image.mp hm
        exact hjI (D.inj i' (hI i' hi').1 j hj he' ▸ hi')
      · have h1 : norm h = norm (g j) := by rw [hhe, norm_eq_self (D.z0 j hj)]
        rw [cmp_congr e h1, hje, hfe]

/-- A gate with one input constant after the substitution is degenerate. -/
theorem degen_of_const_input {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (g U V : ℕ → BF m)
    (op : ℕ → Bool → Bool → Bool) (i : ℕ) (hg : g i = fun z => op i (U i z) (V i z))
    (hU : ∃ b, precomp e (U i) = fun _ => b) : Degen e g U V i := by
  obtain ⟨b, hb⟩ := hU
  have hfun : precomp e (g i) = fun y => op i b (precomp e (V i) y) := by
    funext y
    have := congrFun hb y
    simp only [precomp] at this ⊢
    simp only [hg, this]
  rcases h0 : op i b false <;> rcases h1 : op i b true
  · exact Or.inl (Or.inl ⟨false, by funext y; simp only [hfun]; generalize precomp e (V i) y = v; cases v <;> simp [h0, h1]⟩)
  · refine Or.inr (Or.inr ?_)
    congr 1; funext y; simp only [hfun]; generalize precomp e (V i) y = v; cases v <;> simp [h0, h1]
  · refine Or.inr (Or.inr ?_)
    have : precomp e (g i) = fun y => !precomp e (V i) y := by
      funext y; simp only [hfun]; generalize precomp e (V i) y = v; cases v <;> simp [h0, h1]
    rw [this, norm_not]
  · exact Or.inl (Or.inl ⟨true, by funext y; simp only [hfun]; generalize precomp e (V i) y = v; cases v <;> simp [h0, h1]⟩)

/-- Cascade: a gate reading a gate whose restriction is constant is degenerate. -/
theorem degen_of_const_parent {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (g U V : ℕ → BF m)
    (op : ℕ → Bool → Bool → Bool) (i j : ℕ) (hg : g i = fun z => op i (U i z) (V i z))
    (hU : U i = g j) (hc : ∃ b, precomp e (g j) = fun _ => b) : Degen e g U V i :=
  degen_of_const_input e g U V op i hg (hU ▸ hc)

/-- Every gate reading a top bit directly is degenerate under the `0`-tie. -/
theorem degen_of_top_reader {w : ℕ} (g U V : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
    (i : ℕ) (hg : g i = fun z => op i (U i z) (V i z)) (r : Fin 2)
    (hU : U i = fun z => z (pos r 0)) : Degen (emb0 (w + 1)) g U V i :=
  degen_of_const_input _ g U V op i hg ⟨false, by rw [hU]; funext y; simp [precomp]⟩

/-- **OPEN (the atom at derivation level).** -/
def TwoKeyTieSixDegenerate : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
      (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k ∧ Degen (emb0 (w + 1)) g U V i) ∨
        (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k' ∧ Degen (emb0 (w + 1)) g' U' V' i)

theorem twoKeyTopSixFrom1_of_degenerate (H : TwoKeyTieSixDegenerate) : TwoKeyTopSixFrom1 := by
  intro w hw S hS hW
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  obtain ⟨k', g', op', U', V', D'⟩ := exists_der (sl_dual hS)
  rcases H w hw S hS hW k g op U V D k' g' op' U' V' D' with ⟨I, hI6, hI⟩ | ⟨I, hI6, hI⟩
  · have := degenerate_drop (emb0 (w + 1)) (emb0_atom (w + 1)) D I hI
    exact Or.inl (by omega)
  · have := degenerate_drop (emb0 (w + 1)) (emb0_atom (w + 1)) D' I hI
    have hd := N_dual S
    exact Or.inr (by omega)

theorem strictSeparation_three_of_degenerate (H : TwoKeyTieSixDegenerate) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_from1 (twoKeyTopSixFrom1_of_degenerate H) hW

end SortVsCheck

#print axioms SortVsCheck.degenerate_drop
#print axioms SortVsCheck.strictSeparation_three_of_degenerate
