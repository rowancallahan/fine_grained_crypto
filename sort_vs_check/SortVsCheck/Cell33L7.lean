module

public import SortVsCheck.Cell33
public import SortVsCheck.BlockZero

/-!
# The cell `(3, 3)`, part 1: the reader lemma, Claim B, and the conditional assembly

`data/cell33/PROOF.md` proves on paper (Theorem T): for three keys of `w' ≥ 2` bits some
`c ∈ {0, 1}` has `kill(Z(0, c)) ≥ 7`.  This file formalises

* `reader_drop` (PROOF.md B3 / Lemma 1, single variable): a set `D` of classes each of which
  reads `±t` directly (the other input being a wire whose class is outside `D` or lower in a rank)
  or has a trivial restriction under `t := c`, costs `|D|` classes;
* `claimB_kill`, `claimB`, `claimB_readers` (PROOF.md Claim B, `n = 3`): if fixing one top bit
  to `c` kills `≥ 3` classes, then peeling the top layer (all three top bits `c`) costs `≥ 7`
  and leaves a family containing a sorter of one bit less (`Peel 3 w 7 F S`);
  `c = 1` is obtained from `c = 0` by the duality `f ↦ ¬ f ∘ ¬`;
* `Cell33Theta` (OPEN): the THETA case of PROOF.md;
* `widthStep_three_seven_of_theta`, `sortFamBound_three_three_of_theta`,
  `strictSeparation_three_three_of_theta`: the conditional assembly `7 + 7 + 6 = 20`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

open scoped Classical

/-! ### The reader lemma -/

/-- **Reader lemma (single variable).**  Let `D` be a set of classes (`norm`-representatives) and
`lvl` a rank on classes.  Every class `k ∈ D` has a non-trivial member `f ∈ S` that either has a
trivial restriction under `t := c`, or whose gate reads `±t` directly, `f = op (b ⊕ t) w`, with
`w` a wire that is trivial, or has its class outside `D`, or has its class in `D` of smaller
rank.  Then fixing `t := c` costs at least `|D|` classes. -/
theorem reader_drop {m : ℕ} {S : Finset (BF m)} (t : Fin m) (c : Bool) (D : Finset (BF m))
    (lvl : BF m → ℕ)
    (hD : ∀ k ∈ D, ∃ f ∈ S, ¬Triv f ∧ norm f = k ∧
      (Triv (precomp (upd t c) f) ∨
        ∃ (op : Bool → Bool → Bool) (b : Bool) (w : BF m), IsWire S w ∧
          f = (fun z => op (xor b (z t)) (w z)) ∧
          (¬Triv w → w ∈ S ∧ (norm w ∉ D ∨ (norm w ∈ D ∧ lvl (norm w) < lvl k))))) :
    N (S.image (precomp (upd t c))) + D.card ≤ N S := by
  have main : ∀ (r : ℕ) (k : BF m), k ∈ D → lvl k = r → ∀ f ∈ S, norm f = k →
      Triv (precomp (upd t c) f) ∨
        ∃ h ∈ S, ¬Triv h ∧ norm h ∉ D ∧ norm (precomp (upd t c) h) = norm (precomp (upd t c) f) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro k hk hr f hf hfk
      obtain ⟨f0, hf0, hf0T, hf0k, hcase⟩ := hD k hk
      have e0 : norm (precomp (upd t c) f0) = norm (precomp (upd t c) f) :=
        cmp_congr _ (hf0k.trans hfk.symm)
      rcases hcase with hT | ⟨op, b, w, hw, rfl, hwc⟩
      · exact Or.inl ((triv_congr e0).1 hT)
      · have e : precomp (upd t c) (fun z => op (xor b (z t)) (w z)) =
            fun z => op (xor b c) (precomp (upd t c) w z) := by
          funext z; simp [precomp]
        by_cases hwT : Triv w
        · refine Or.inl ((triv_congr e0).1 ?_)
          rw [e]
          exact triv_comp _ (triv_cmp _ (upd_atom t c) hwT)
        · obtain ⟨hwS, hwD⟩ := hwc hwT
          rcases comp_bool (op (xor b c)) (precomp (upd t c) w) with h | h
          · refine Or.inl ((triv_congr e0).1 ?_)
            rw [e]; exact Or.inl h
          · have e1 : norm (precomp (upd t c) w) = norm (precomp (upd t c) f) := by
              rw [← e0, e]; exact h.symm
            rcases hwD with hnD | ⟨hnD, hlt⟩
            · exact Or.inr ⟨w, hwS, hwT, hnD, e1⟩
            · rcases ih (lvl (norm w)) (hr ▸ hlt) (norm w) hnD rfl w hwS rfl with h1 | ⟨h', hh', hh'T, hh'D, hh'e⟩
              · exact Or.inl ((triv_congr e1).1 h1)
              · exact Or.inr ⟨h', hh', hh'T, hh'D, hh'e.trans e1⟩
  have key := drop_set (upd t c) (upd_atom t c) (S := S) D ?_ ?_
  · exact key
  · intro k hk
    obtain ⟨f, hf, hfT, hfk, -⟩ := hD k hk
    exact ⟨f, hf, hfT, hfk⟩
  · intro f hf hfD
    exact main _ _ hfD rfl f hf rfl

/-- **Reader lemma, independent form** (PROOF.md B3): classes that depend on `t` and each have a
member that has a trivial restriction under `t := c`, or reads `±t` with the other input a wire
independent of `t`. -/
theorem reader_drop_indep {m : ℕ} {S : Finset (BF m)} (t : Fin m) (c : Bool) (D : Finset (BF m))
    (hD : ∀ k ∈ D, ∃ f ∈ S, ¬Triv f ∧ norm f = k ∧ ¬IndepOf t f ∧
      (Triv (precomp (upd t c) f) ∨
        ∃ (op : Bool → Bool → Bool) (b : Bool) (w : BF m), IsWire S w ∧ IndepOf t w ∧
          f = (fun z => op (xor b (z t)) (w z)))) :
    N (S.image (precomp (upd t c))) + D.card ≤ N S := by
  refine reader_drop t c D (fun _ => 0) ?_
  intro k hk
  obtain ⟨f, hf, hfT, hfk, hfI, hcase⟩ := hD k hk
  refine ⟨f, hf, hfT, hfk, ?_⟩
  rcases hcase with h | ⟨op, b, w, hw, hwI, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨op, b, w, hw, rfl, fun hwT => ⟨hw.resolve_left fun ha => hwT (atom_triv ha),
      Or.inl fun hwD => ?_⟩⟩
    obtain ⟨f', -, -, hf'k, hf'I, -⟩ := hD _ hwD
    exact hf'I (closed_norm (fun op u v => indepOf_op op u v) hf'k.symm hwI)


/-! ### The two-free-top base case of `ManyKey.layer`, standalone -/

/-- `ManyKey.layer`, base case `k = 0`, standalone: with exactly two free top bits `a ≠ b` (the
others `0`), fixing them as well costs `4` classes. -/
theorem base_two {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool} (hF : IsSort F)
    {S : Finset (BF (n * (w + 2)))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    {a b : Fin n} (hab : a ≠ b) :
    N (S.image (precomp (zero (∅ : Finset (Fin n))))) + 4 ≤
      N (S.image (precomp (zero ({a, b} : Finset (Fin n))))) := by
  let lst : Fin n := ⟨n - 1, by omega⟩
  have hlst : (lst : ℕ) + 1 = n := by simp only [lst]; omega
  have hSR : ∀ R : Finset (Fin n), SL (S.image (precomp (zero R))) := fun R =>
    sl_cmp _ (zero_atom R) hS
  have hWR : ∀ (R : Finset (Fin n)) p,
      IsWire (S.image (precomp (zero R))) (precomp (zero R) (fun z => F z p)) := fun R p =>
    isWire_cmp _ (zero_atom R) (hW p)
  have hxy : (pos a 0 : Fin (n * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have ha : a ∈ ({a, b} : Finset (Fin n)) := by simp
  have hb : b ∈ ({a, b} : Finset (Fin n)) := by simp
  have hm : (fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) && z (pos b 0)) ∈
      S.image (precomp (zero {a, b})) := by
    have := hWR {a, b} (pos ⟨n - 2, by omega⟩ 0)
    have e : precomp (zero {a, b}) (fun z => F z (pos ⟨n - 2, by omega⟩ 0)) =
        fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) && z (pos b 0) := by
      funext z
      change F (zero {a, b} z) _ = _
      rw [hF.top_and {a, b} _ (by rw [Finset.card_pair hab])]
      simp
    rw [e] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  have hM : (fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) || z (pos b 0)) ∈
      S.image (precomp (zero {a, b})) := by
    have := hWR {a, b} (pos lst 0)
    have e : precomp (zero {a, b}) (fun z => F z (pos lst 0)) =
        fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) || z (pos b 0) := by
      funext z
      change F (zero {a, b} z) _ = _
      rw [hF.top_or {a, b} _ hlst]
      simp
    rw [e] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  have hoT := fun (R : Finset (Fin n)) (c : Fin n) (hc : c ∈ R) =>
    hF.low_dep hn lst hlst R hc
  have hoS : ∀ (R : Finset (Fin n)) (c : Fin n), c ∈ R →
      precomp (zero R) (fun z => F z (pos lst 1)) ∈ S.image (precomp (zero R)) :=
    fun R c hc => (hWR R (pos lst 1)).resolve_left fun h => (hoT R c hc).1 (atom_triv h)
  have key := last_two (hSR {a, b}) hxy hm hM
    ⟨_, hoS _ a ha, (hoT _ a ha).1, hF.low_nonsym lst hlst _ ha hb hab⟩
    (by
      rw [image_zero_upd]
      have : a ∈ ({a, b} : Finset (Fin n)).erase b := Finset.mem_erase.2 ⟨hab, ha⟩
      exact ⟨_, hoS _ a this, hoT _ a this⟩)
    (by
      rw [image_zero_upd]
      have : b ∈ ({a, b} : Finset (Fin n)).erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
      exact ⟨_, hoS _ b this, hoT _ b this⟩)
  rw [image_zero_upd, image_zero_upd] at key
  have e : (({a, b} : Finset (Fin n)).erase a).erase b = ∅ := by
    ext t; simp; tauto
  rw [e] at key
  exact key

/-! ### Peeling a layer -/

/-- `Peel n w k S`: `S` can be replaced by a straight-line family on keys of one bit less that
contains the outputs of a sorter of them and has `k` fewer classes. -/
def Peel (n w k : ℕ) (S : Finset (BF (n * (w + 2)))) : Prop :=
  ∃ (S' : Finset (BF (n * (w + 1)))) (G : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool),
    IsSort G ∧ SL S' ∧ (∀ p, IsWire S' (fun z => G z p)) ∧ N S' + k ≤ N S

/-- Fixing all top bits to `0` is `emb0n` followed by nothing: the peeled family is `S ∘ emb0n`. -/
theorem peel_of_zero {n w k : ℕ}
    {F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool} (hF : IsSort F)
    {S : Finset (BF (n * (w + 2)))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (h : N (S.image (precomp (zero (∅ : Finset (Fin n))))) + k ≤ N S) : Peel n w k S := by
  refine ⟨S.image (precomp (emb0n n (w + 1))), lowSort F, hF.lowSort,
    sl_cmp _ (emb0n_atom n (w + 1)) hS, ?_, ?_⟩
  · intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    rw [lowSort_pos]
    exact isWire_cmp _ (emb0n_atom n (w + 1)) (hW _)
  · have e2 : S.image (precomp (emb0n n (w + 1))) =
        (S.image (precomp (zero (∅ : Finset (Fin n))))).image (precomp (emb0n n (w + 1))) := by
      rw [Finset.image_image]
      congr 1
      funext f z
      change f (emb0n n (w + 1) z) = f (zero ∅ (emb0n n (w + 1) z))
      rw [zero_emb0n]
    have h2 := N_cmp_le (emb0n n (w + 1)) (emb0n_atom n (w + 1))
      (S.image (precomp (zero (∅ : Finset (Fin n)))))
    rw [e2]
    omega

/-- **Claim B for `c = 0`** (kill form, `n = 3`): if fixing one top bit to `0` loses `≥ 3` classes,
then peeling the top layer loses `≥ 7`. -/
theorem claimB_zero {w : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3)
    (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) : Peel 3 w 7 S := by
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hb := base_two (by omega) hF hS hW hab
  have e1 : S.image (precomp (zero (Finset.univ : Finset (Fin 3)))) = S := by
    have : precomp (zero (Finset.univ : Finset (Fin 3))) = (id : BF (3 * (w + 2)) → _) := by
      funext f z
      change f (zero Finset.univ z) = f z
      rw [zero_univ]
    rw [this, Finset.image_id]
  have e2 := image_zero_upd S (Finset.univ : Finset (Fin 3)) i
  rw [e1, hR] at e2
  rw [← e2] at hb
  exact peel_of_zero hF hS hW (by omega)


/-! ### Duality `f ↦ ¬ f ∘ ¬` (the symmetry `c = 0 ↔ c = 1`) -/

/-- Complement every input bit. -/
def negIn {m : ℕ} (z : Fin m → Bool) : Fin m → Bool := fun p => !z p

/-- The dual function `z ↦ ¬ f (¬ z)`. -/
def dual {m : ℕ} (f : BF m) : BF m := fun z => !f (negIn z)

theorem negIn_negIn {m : ℕ} (z : Fin m → Bool) : negIn (negIn z) = z := by
  funext p; simp [negIn]

theorem dual_dual {m : ℕ} (f : BF m) : dual (dual f) = f := by
  funext z; simp [dual, negIn_negIn]

theorem dual_not {m : ℕ} (f : BF m) : dual (fun z => !f z) = fun z => !dual f z := by
  funext z; simp [dual]

theorem triv_dual {m : ℕ} {f : BF m} (h : Triv f) : Triv (dual f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨i, b, by funext z; cases b <;> simp [dual, negIn]⟩

theorem triv_dual_iff {m : ℕ} {f : BF m} : Triv (dual f) ↔ Triv f :=
  ⟨fun h => by simpa [dual_dual] using triv_dual h, triv_dual⟩

theorem norm_dual {m : ℕ} (f : BF m) : norm (dual f) = norm (dual (norm f)) := by
  rcases norm_cases f with h | h
  · rw [h]
  · rw [h, dual_not, norm_not]

theorem isWire_dual {m : ℕ} {S : Finset (BF m)} {u : BF m} (h : IsWire S u) :
    IsWire (S.image dual) (dual u) := by
  rcases h with (⟨b, rfl⟩ | ⟨i, rfl⟩) | h
  · exact Or.inl (Or.inl ⟨!b, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, by funext z; simp [dual, negIn]⟩)
  · exact Or.inr (Finset.mem_image_of_mem _ h)

theorem sl_dual {m : ℕ} {S : Finset (BF m)} (h : SL S) : SL (S.image dual) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact SL.empty
  | step op u v _ hu hv ih =>
    have e : dual (fun x => op (u x) (v x)) =
        fun x => (fun a b => !op (!a) (!b)) (dual u x) (dual v x) := by
      funext x; simp [dual]
    rw [Finset.image_insert, e]
    exact SL.step (fun a b => !op (!a) (!b)) (dual u) (dual v) ih (isWire_dual hu) (isWire_dual hv)

theorem N_dual_le {m : ℕ} (T : Finset (BF m)) : N (T.image dual) ≤ N T := by
  set A := (T.image norm).filter (fun f => ¬Triv f) with hA
  have sub : ((T.image dual).image norm).filter (fun f => ¬Triv f) ⊆
      A.image (fun a => norm (dual a)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hxT⟩ := hx
    have hfT : ¬Triv f := fun h => hxT (triv_norm.2 (triv_dual h))
    refine Finset.mem_image.2 ⟨norm f, ?_, (norm_dual f).symm⟩
    simp only [hA, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem N_dual {m : ℕ} (T : Finset (BF m)) : N (T.image dual) = N T := by
  refine le_antisymm (N_dual_le T) ?_
  have := N_dual_le (T.image dual)
  rwa [Finset.image_image, show (dual ∘ dual : BF m → BF m) = id from funext dual_dual,
    Finset.image_id] at this

theorem negIn_upd {m : ℕ} (t : Fin m) (c : Bool) (z : Fin m → Bool) :
    negIn (upd t c z) = upd t (!c) (negIn z) := by
  funext p
  by_cases h : p = t
  · subst h; simp [negIn]
  · simp [negIn, upd_ne h]

theorem dual_precomp_upd {m : ℕ} (t : Fin m) (c : Bool) (f : BF m) :
    dual (precomp (upd t c) f) = precomp (upd t (!c)) (dual f) := by
  funext z
  simp [dual, precomp, negIn_upd]

theorem N_image_upd_dual {m : ℕ} (S : Finset (BF m)) (t : Fin m) (c : Bool) :
    N ((S.image dual).image (precomp (upd t (!c)))) = N (S.image (precomp (upd t c))) := by
  rw [← N_dual (S.image (precomp (upd t c))), Finset.image_image, Finset.image_image]
  congr 2
  funext f
  exact (dual_precomp_upd t c f).symm

theorem val_compl : ∀ {w : ℕ} (b : Fin w → Bool),
    val (fun j => !b j) + val b + 1 = 2 ^ w
  | 0, _ => by simp [val]
  | w + 1, b => by
    have ih := val_compl (fun j : Fin w => b j.castSucc)
    cases h : b (Fin.last w) <;> simp [val, h, pow_succ] <;> omega

/-- The dual sorter: complement the input, sort, complement and reverse the output. -/
def dualSort {n w : ℕ} (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool)
    (z : Fin (n * w) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i j => !F (negIn z) (pos (Fin.rev i) j)

theorem IsSort.dualSort {n w : ℕ} {F : (Fin (n * w) → Bool) → Fin (n * w) → Bool}
    (hF : IsSort F) : IsSort (dualSort F) := by
  intro z
  obtain ⟨π, hπ⟩ := (hF (negIn z)).1
  refine ⟨⟨Fin.revPerm.trans π, fun i => ?_⟩, fun i j hij => ?_⟩
  · funext j
    have := congrFun (hπ (Fin.rev i)) j
    simp only [key] at this
    simp [SortVsCheck.dualSort, key, this, negIn]
  · have h := (hF (negIn z)).2 (Fin.rev j) (Fin.rev i) (Fin.rev_le_rev.2 hij)
    have e : ∀ k : Fin n, key (SortVsCheck.dualSort F z) k =
        fun l => !key (F (negIn z)) (Fin.rev k) l := by
      intro k; funext l; simp [SortVsCheck.dualSort, key]
    rw [e, e]
    have := val_compl (key (F (negIn z)) (Fin.rev i))
    have := val_compl (key (F (negIn z)) (Fin.rev j))
    omega

theorem dualSort_wire {n w : ℕ} (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool) (i : Fin n)
    (j : Fin w) :
    (fun z => dualSort F z (pos i j)) = dual (fun z => F z (pos (Fin.rev i) j)) := by
  funext z; simp [SortVsCheck.dualSort, dual]

/-- Dualising a family and a sorter. -/
theorem peel_dual {n w k : ℕ}
    {S : Finset (BF (n * (w + 2)))}
    (h : Peel n w k (S.image dual)) : Peel n w k S := by
  obtain ⟨S', G, hG, hS', hW', hN⟩ := h
  exact ⟨S', G, hG, hS', hW', by rwa [N_dual] at hN⟩

/-- **Claim B** (kill form, `n = 3`, `c` arbitrary): if fixing the top bit `pos i 0` to `c` loses
`≥ 3` classes, then peeling the top layer loses `≥ 7`, leaving a family with a sorter of one bit
less.  (`c = 1` by duality.) -/
theorem claimB_kill {w : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S) : Peel 3 w 7 S := by
  cases c
  · exact claimB_zero hF hS hW i hk
  · refine peel_dual (claimB_zero hF.dualSort (sl_dual hS) ?_ i ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · have e := N_image_upd_dual S (pos i 0) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega


/-- **Claim B, reader form** (PROOF.md): `≥ 3` classes that read `±t` directly (or have a trivial
restriction under `t := c`, e.g. the top-bit output `a_c`) give a peel of cost `7`. -/
theorem claimB_readers {w : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3) (c : Bool) (D : Finset (BF (3 * (w + 2))))
    (lvl : BF (3 * (w + 2)) → ℕ)
    (hD : ∀ k ∈ D, ∃ f ∈ S, ¬Triv f ∧ norm f = k ∧
      (Triv (precomp (upd (pos i 0) c) f) ∨
        ∃ (op : Bool → Bool → Bool) (b : Bool) (w' : BF (3 * (w + 2))), IsWire S w' ∧
          f = (fun z => op (xor b (z (pos i 0))) (w' z)) ∧
          (¬Triv w' → w' ∈ S ∧ (norm w' ∉ D ∨ (norm w' ∈ D ∧ lvl (norm w') < lvl k)))))
    (hcard : 3 ≤ D.card) : Peel 3 w 7 S := by
  have := reader_drop (pos i 0) c D lvl hD
  exact claimB_kill hF hS hW i c (by omega)

/-! ### The open THETA case and the conditional assembly -/

/-- **OPEN (PROOF.md, THETA case).**  For three keys of `w + 2 ≥ 2` bits: if no single top bit
fixed to a constant loses `3` classes (this is implied by the paper's THETA hypothesis
`|R_t ∪ {a_c}| ≤ 2` for all `t, c`, by the reader lemma, so this statement is implied by the
paper's THETA theorem), then the top layer can be peeled at cost `7`. -/
def Cell33Theta : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    (∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) →
    Peel 3 w 7 S

/-- With the proved Claim B, `Cell33Theta` gives the peel unconditionally (Theorem T). -/
theorem peel_seven_of_theta (h : Cell33Theta) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool} (hF : IsSort F)
    {S : Finset (BF (3 * (w + 2)))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    Peel 3 w 7 S := by
  by_cases hk : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
  · obtain ⟨i, c, hk⟩ := hk
    exact claimB_kill hF hS hW i c hk
  · exact h w F S hF hS hW fun i c h' => hk ⟨i, c, h'⟩

/-- `Cell33Theta` makes a bit layer cost `7` for three keys. -/
theorem widthStep_three_seven_of_theta (h : Cell33Theta) : WidthStep 3 7 := by
  intro w B hw hB S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  obtain ⟨S', G, hG, hS', hW', hN⟩ := peel_seven_of_theta h hF hS hW
  have := hB S' G hG hS' hW'
  omega

/-- **Conditional:** `Cell33Theta ⇒` three 3-bit keys need `20 = 7 + 7 + 6` classes. -/
theorem sortFamBound_three_three_of_theta (h : Cell33Theta) : SortFamBound 3 3 20 := by
  have h1 : SortFamBound 3 1 6 := sortFamBound_general (n := 3) (by omega) 1 (by omega)
  have h2 := widthStep_three_seven_of_theta h 1 6 (by omega) h1
  exact widthStep_three_seven_of_theta h 2 (6 + 7) (by omega) h2

/-- **Conditional:** `Cell33Theta ⇒ StrictSeparation 3 3`. -/
theorem strictSeparation_three_three_of_theta (h : Cell33Theta) : StrictSeparation 3 3 :=
  strictSeparation_of_sortFamBound (by omega) (by omega) (sortFamBound_three_three_of_theta h)
    (by omega)

end SortVsCheck
