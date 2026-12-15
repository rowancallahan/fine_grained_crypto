module

public import SortVsCheck.ManyKey
public import SortVsCheck.Threshold
public import SortVsCheck.CoreAnd

/-!
# A necessary reuse condition for a minimum three-key sorter family

For three keys of `w + 1` bits, the three most significant output bits depend only on the three
top input bits (AND, majority, OR).  A family `S` may contain "private" non-output classes:
gates whose only role is to feed the three MSB outputs.  Precisely, `P ⊆ S` is MSB-private when
it contains no output and the rest `(S \ P) \ M` is a straight-line family *over the three MSB
output functions `M` taken as free wires* (`SLo M`): all other gates, including all lower outputs,
can be derived without ever reading a member of `P`.  (Any derivation of `S` yields such a `P`:
mark backwards from the lower outputs, stopping at the MSB outputs.)

Results:

* `sl_union_of_slo`: replacing the derivation of `M` by any `SL` family containing `M` keeps the
  remainder derivable.
* `reuse_replace`: removing an MSB-private `P` and adding the six threshold gates gives a
  straight-line family containing all outputs with `N ≤ N (S \ P) + 3`.
* `reuse_bound`: in a family of minimum `N` (among straight-line families containing the sorter
  outputs), `N S ≤ N (S \ P) + 3` for every MSB-private `P`; and if the classes of `P` are
  disjoint from those of `S \ P`, then `P` has at most three nontrivial classes.
-/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Straight-line families over a set `B` of extra free wires. -/
inductive SLo {n : ℕ} (B : Finset (BF n)) : Finset (BF n) → Prop
  | empty : SLo B ∅
  | step {S : Finset (BF n)} (op : Bool → Bool → Bool) (u v : BF n) :
      SLo B S → (Atom u ∨ u ∈ B ∨ u ∈ S) → (Atom v ∨ v ∈ B ∨ v ∈ S) →
      SLo B (insert (fun x => op (u x) (v x)) S)

/-- If `T` is straight-line and contains `B`, then adding a family derivable over `B` stays
straight-line. -/
theorem sl_union_of_slo {n : ℕ} {B T R : Finset (BF n)} (hT : SL T) (hB : B ⊆ T)
    (hR : SLo B R) : SL (T ∪ R) := by
  induction hR with
  | empty => simpa using hT
  | @step R op u v _ hu hv ih =>
    have e : T ∪ insert (fun x => op (u x) (v x)) R
        = insert (fun x => op (u x) (v x)) (T ∪ R) := by
      ext f; simp
    rw [e]
    have wire : ∀ y, (Atom y ∨ y ∈ B ∨ y ∈ R) → IsWire (T ∪ R) y := by
      rintro y (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Finset.mem_union_left _ (hB h))
      · exact Or.inr (Finset.mem_union_right _ h)
    exact SL.step op u v ih (wire u hu) (wire v hv)

theorem N_mono {n : ℕ} {A B : Finset (BF n)} (h : A ⊆ B) : N A ≤ N B := by
  unfold N
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image h))

theorem N_union_le {n : ℕ} (A B : Finset (BF n)) : N (A ∪ B) ≤ N A + N B := by
  unfold N
  rw [Finset.image_union, Finset.filter_union]
  exact Finset.card_union_le _ _

theorem N_eq_zero_of_triv {n : ℕ} {X : Finset (BF n)} (h : ∀ f ∈ X, Triv f) : N X = 0 := by
  unfold N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
  exact fun ht => ht ((triv_norm).2 (h f hf))

/-! ### The MSB outputs and the six threshold gates -/

section Msb
variable {w : ℕ}

/-- The top bit of the `i`-th output key. -/
def msb (F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool) (i : Fin 3) :
    BF (3 * (w + 1)) := fun z => F z (pos i 0)

/-- The three MSB output functions. -/
def msbSet (F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool) :
    Finset (BF (3 * (w + 1))) := {msb F 0, msb F 1, msb F 2}

/-- The raw top bits. -/
def topA : BF (3 * (w + 1)) := fun z => z (pos 0 0)
def topB : BF (3 * (w + 1)) := fun z => z (pos 1 0)
def topC : BF (3 * (w + 1)) := fun z => z (pos 2 0)

/-- A binary gate on two functions. -/
def gate {m : ℕ} (op : Bool → Bool → Bool) (u v : BF m) : BF m := fun x => op (u x) (v x)

/-- `A ∧ B`. -/
def gP : BF (3 * (w + 1)) := gate (· && ·) topA topB
/-- `A ∨ B`. -/
def gZ : BF (3 * (w + 1)) := gate (· || ·) topA topB
/-- `(A ∨ B) ∧ C`. -/
def gZC : BF (3 * (w + 1)) := gate (· && ·) gZ topC
/-- Minimum of the tops. -/
def gMin : BF (3 * (w + 1)) := gate (· && ·) gP topC
/-- Maximum of the tops. -/
def gMax : BF (3 * (w + 1)) := gate (· || ·) gZ topC
/-- Median of the tops. -/
def gMed : BF (3 * (w + 1)) := gate (· || ·) gP gZC

/-- The six gates: minimum, maximum and median of the tops, with their three helpers. -/
def thr6 : Finset (BF (3 * (w + 1))) :=
  insert gMed (insert gZC (insert gMax (insert gMin (insert gZ (insert gP ∅)))))

theorem sl_thr6 : SL (thr6 (w := w)) := by
  have hA : Atom (topA (w := w)) := Or.inr ⟨pos 0 0, rfl⟩
  have hB : Atom (topB (w := w)) := Or.inr ⟨pos 1 0, rfl⟩
  have hC : Atom (topC (w := w)) := Or.inr ⟨pos 2 0, rfl⟩
  have h1 : SL (insert gP (∅ : Finset (BF (3 * (w + 1))))) :=
    SL.step (fun a b => a && b) topA topB SL.empty (Or.inl hA) (Or.inl hB)
  have h2 : SL (insert gZ (insert gP (∅ : Finset (BF (3 * (w + 1)))))) :=
    SL.step (fun a b => a || b) topA topB h1 (Or.inl hA) (Or.inl hB)
  have h3 : SL (insert gMin (insert gZ (insert gP (∅ : Finset (BF (3 * (w + 1))))))) :=
    SL.step (fun a b => a && b) gP topC h2
      (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (Or.inl hC)
  have h4 : SL (insert gMax (insert gMin (insert gZ (insert gP
      (∅ : Finset (BF (3 * (w + 1)))))))) :=
    SL.step (fun a b => a || b) gZ topC h3
      (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (Or.inl hC)
  have h5 : SL (insert gZC (insert gMax (insert gMin (insert gZ (insert gP
      (∅ : Finset (BF (3 * (w + 1))))))))) :=
    SL.step (fun a b => a && b) gZ topC h4
      (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)))) (Or.inl hC)
  exact SL.step (fun a b => a || b) gP gZC h5
    (Or.inr (by simp)) (Or.inr (Finset.mem_insert_self _ _))

/-- The three MSB outputs of a three-key sorter are the min, median, max of the three tops. -/
theorem msb_eq {F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool}
    (hF : IsSort F) :
    msb F 0 = gMin ∧ msb F 1 = gMed ∧ msb F 2 = gMax := by
  have key : ∀ (i : Fin 3) (z : Fin (3 * (w + 1)) → Bool), F z (pos i 0) = false ↔
      (i : ℕ) < (if z (pos 0 0) = false then 1 else 0) + (if z (pos 1 0) = false then 1 else 0)
        + (if z (pos 2 0) = false then 1 else 0) := by
    intro i z
    rw [hF.top z i, Finset.card_filter, Fin.sum_univ_three]
  refine ⟨funext fun z => ?_, funext fun z => ?_, funext fun z => ?_⟩
  · have h := key 0 z
    simp only [msb, gMin, gP, gate, topA, topB, topC]
    cases hv : F z (pos 0 0) <;> rw [hv] at h <;>
      cases h0 : z (pos 0 0) <;> cases h1 : z (pos 1 0) <;> cases h2 : z (pos 2 0) <;>
      simp_all
  · have h := key 1 z
    simp only [msb, gMed, gP, gZC, gZ, gate, topA, topB, topC]
    cases hv : F z (pos 1 0) <;> rw [hv] at h <;>
      cases h0 : z (pos 0 0) <;> cases h1 : z (pos 1 0) <;> cases h2 : z (pos 2 0) <;>
      simp_all
  · have h := key 2 z
    simp only [msb, gMax, gZ, gate, topA, topB, topC]
    cases hv : F z (pos 2 0) <;> rw [hv] at h <;>
      cases h0 : z (pos 0 0) <;> cases h1 : z (pos 1 0) <;> cases h2 : z (pos 2 0) <;>
      simp_all

theorem msbSet_subset_thr6 {F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool}
    (hF : IsSort F) : msbSet F ⊆ thr6 := by
  obtain ⟨h0, h1, h2⟩ := msb_eq hF
  intro f hf
  simp only [msbSet, Finset.mem_insert, Finset.mem_singleton] at hf
  simp only [thr6, Finset.mem_insert, Finset.notMem_empty, or_false]
  rcases hf with rfl | rfl | rfl
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; simp

theorem thr6_subset {F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool}
    (hF : IsSort F) : thr6 ⊆ ({gP, gZ, gZC} : Finset (BF (3 * (w + 1)))) ∪ msbSet F := by
  obtain ⟨h0, h1, h2⟩ := msb_eq hF
  intro f hf
  simp only [thr6, Finset.mem_insert, Finset.notMem_empty, or_false] at hf
  simp only [msbSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [h0, h1, h2]

/-- **Replacement lemma.**  Let `P` be a set of non-output functions such that everything in
`S \ P` other than the three MSB outputs is derivable over those outputs.  Then discarding `P`,
discarding the old MSB derivations and adding the six threshold gates gives a straight-line
family containing all outputs, with at most three more classes than `S \ P`. -/
theorem reuse_replace {F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool}
    (hF : IsSort F) {S P : Finset (BF (3 * (w + 1)))}
    (hW : ∀ p, IsWire S (fun z => F z p))
    (hPo : ∀ p ∈ P, ∀ q, p ≠ fun z => F z q)
    (hP : SLo (msbSet F) ((S \ P) \ msbSet F)) :
    ∃ S' : Finset (BF (3 * (w + 1))), SL S' ∧ (∀ p, IsWire S' (fun z => F z p)) ∧
      N S' ≤ N (S \ P) + 3 := by
  have hsub := msbSet_subset_thr6 hF
  refine ⟨thr6 ∪ ((S \ P) \ msbSet F), sl_union_of_slo sl_thr6 hsub hP, ?_, ?_⟩
  · intro p
    rcases hW p with ha | hm
    · exact Or.inl ha
    · right
      have hnP : (fun z => F z p) ∉ P := fun h => hPo _ h p rfl
      by_cases hM : (fun z => F z p) ∈ msbSet F
      · exact Finset.mem_union_left _ (hsub hM)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hm, hnP⟩, hM⟩)
  · set X : Finset (BF (3 * (w + 1))) := msbSet F \ (S \ P) with hX
    have hXt : ∀ f ∈ X, Triv f := by
      intro f hf
      obtain ⟨hfM, hfn⟩ := Finset.mem_sdiff.1 hf
      simp only [msbSet, Finset.mem_insert, Finset.mem_singleton] at hfM
      have key : ∀ i : Fin 3, msb F i ∉ S \ P → Triv (msb F i) := by
        intro i hi
        rcases hW (pos i 0) with ha | hm
        · exact atom_triv ha
        · exact absurd (Finset.mem_sdiff.2 ⟨hm, fun h => hPo _ h (pos i 0) rfl⟩) hi
      rcases hfM with rfl | rfl | rfl <;> exact key _ hfn
    have hcov : thr6 ∪ ((S \ P) \ msbSet F) ⊆
        (S \ P) ∪ ({gP, gZ, gZC} : Finset (BF (3 * (w + 1)))) ∪ X := by
      intro f hf
      rcases Finset.mem_union.1 hf with h | h
      · rcases Finset.mem_union.1 (thr6_subset hF h) with hq | hm
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
        · by_cases hS : f ∈ S \ P
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hS)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hm, hS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1)
    have hQ : N ({gP, gZ, gZC} : Finset (BF (3 * (w + 1)))) ≤ 3 :=
      (N_le_card _).trans Finset.card_le_three
    calc N (thr6 ∪ ((S \ P) \ msbSet F))
        ≤ N ((S \ P) ∪ ({gP, gZ, gZC} : Finset (BF (3 * (w + 1)))) ∪ X) := N_mono hcov
      _ ≤ N ((S \ P) ∪ ({gP, gZ, gZC} : Finset (BF (3 * (w + 1))))) + N X := N_union_le _ _
      _ ≤ N (S \ P) + N ({gP, gZ, gZC} : Finset (BF (3 * (w + 1)))) + N X :=
          Nat.add_le_add_right (N_union_le _ _) _
      _ ≤ N (S \ P) + 3 := by rw [N_eq_zero_of_triv hXt]; omega

/-- **Reuse bound.**  If `S` is straight-line, contains the sorter outputs as wires, and has the
least `N` among all such families, then every MSB-private set `P` accounts for at most three
classes: `N S ≤ N (S \ P) + 3`. -/
theorem reuse_bound {F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool}
    (hF : IsSort F) {S P : Finset (BF (3 * (w + 1)))}
    (hW : ∀ p, IsWire S (fun z => F z p))
    (hmin : ∀ S' : Finset (BF (3 * (w + 1))), SL S' → (∀ p, IsWire S' (fun z => F z p)) →
      N S ≤ N S')
    (hPo : ∀ p ∈ P, ∀ q, p ≠ fun z => F z q)
    (hP : SLo (msbSet F) ((S \ P) \ msbSet F)) :
    N S ≤ N (S \ P) + 3 := by
  obtain ⟨S', h1, h2, h3⟩ := reuse_replace hF hW hPo hP
  exact (hmin S' h1 h2).trans h3

/-- Class-count form: if `P ⊆ S` is MSB-private and none of its nontrivial classes occurs in
`S \ P`, then `P` has at most three nontrivial classes. -/
theorem reuse_classes {F : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool}
    (hF : IsSort F) {S P : Finset (BF (3 * (w + 1)))} (hPS : P ⊆ S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    (hmin : ∀ S' : Finset (BF (3 * (w + 1))), SL S' → (∀ p, IsWire S' (fun z => F z p)) →
      N S ≤ N S')
    (hPo : ∀ p ∈ P, ∀ q, p ≠ fun z => F z q)
    (hP : SLo (msbSet F) ((S \ P) \ msbSet F))
    (hdisj : Disjoint ((P.image norm).filter fun f => ¬Triv f)
      (((S \ P).image norm).filter fun f => ¬Triv f)) :
    ((P.image norm).filter fun f => ¬Triv f).card ≤ 3 := by
  have h := reuse_bound hF hW hmin hPo hP
  have e : S = P ∪ (S \ P) := by
    ext f; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hf => by tauto, fun hf => hf.elim (fun h => hPS h) (fun h => h.1)⟩
  have hN : N S = ((P.image norm).filter fun f => ¬Triv f).card + N (S \ P) := by
    conv_lhs => rw [e]
    unfold N
    rw [Finset.image_union, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  omega

end Msb

/-! ### Transfer to the residual of the tight double-zero case

In the tight case (`N (twoTopZeroW S i j) = B + 1`) the fully zero-fixed image, read as a family
of the `(w + 1)`-bit three-key problem, has exactly `B` classes, hence is a *minimum* family
there, and `reuse_bound` applies to it. -/

/-- The all-tops-zero image of `S`, as a family over `3 * (w + 1)` variables. -/
noncomputable def residualFamily {w : ℕ} (S : Finset (BF (3 * (w + 2)))) :
    Finset (BF (3 * (w + 1))) :=
  S.image (precomp (emb0n 3 (w + 1)))

theorem tight_residual_minimum {w B : ℕ} (hB : SortFamBound 3 (w + 1) B)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : N (twoTopZeroW S i j) = B + 1) :
    SL (residualFamily S) ∧ (∀ p, IsWire (residualFamily S) (fun z => lowSort F z p)) ∧
      IsSort (n := 3) (w := w + 1) (lowSort F) ∧
      N (residualFamily S) = B ∧
      (∀ S'' : Finset (BF (3 * (w + 1))), SL S'' →
        (∀ p, IsWire S'' (fun z => lowSort F z p)) → N (residualFamily S) ≤ N S'') := by
  let T := twoTopZeroW S i j
  let U := T.image (precomp (upd (pos k 0) false))
  have hR := univ_erase_pair i j k hjk hij hik
  obtain ⟨_, _, _, _, hex⟩ := two_data hF hS hW hjk hR
  have hT : SL T := sl_cmp _ (upd_atom (pos j 0) false) (sl_cmp _ (upd_atom (pos i 0) false) hS)
  have hU : U = S.image (precomp (zero (∅ : Finset (Fin 3)))) := by
    have hz : (({j, k} : Finset (Fin 3)).erase j).erase k = ∅ := by
      ext a
      simp
      tauto
    rw [← hz, ← image_zero_upd, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  let e := emb0n 3 (w + 1)
  have hEq : U.image (precomp e) = S.image (precomp e) := by
    rw [hU, Finset.image_image]
    congr 1
    funext f z
    change f (zero ∅ (emb0n 3 (w + 1) z)) = f (emb0n 3 (w + 1) z)
    rw [zero_emb0n]
  have hV : ∀ p, IsWire (S.image (precomp e)) (fun z => lowSort F z p) := by
    intro p
    obtain ⟨r, s, rfl⟩ := pos_surjective p
    rw [lowSort_pos]
    exact isWire_cmp e (emb0n_atom 3 (w + 1)) (hW _)
  have hSV : SL (S.image (precomp e)) := sl_cmp e (emb0n_atom 3 (w + 1)) hS
  have lower : B ≤ N (S.image (precomp e)) := hB _ _ hF.lowSort hSV hV
  have hVU : N (S.image (precomp e)) ≤ N U := by
    rw [← hEq]; exact N_cmp_le e (emb0n_atom 3 (w + 1)) U
  have hd := Mask.drop_one hT (pos k 0) false hex
  change N U + 1 ≤ N T at hd
  have hN2 : N T = B + 1 := hN
  have hVB : N (S.image (precomp e)) = B := by omega
  refine ⟨hSV, hV, hF.lowSort, hVB, fun S'' h1 h2 => ?_⟩
  have := hB S'' _ hF.lowSort h1 h2
  show N (S.image (precomp e)) ≤ N S''
  omega

/-- **Named content of the combination.**  In the tight AND-masked configuration, the residual
family has at least four classes that are private to the MSB level of the residual sorter. -/
def TightAndPrivateForced (w : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        MaskedOp AndType (pos k 0) false (twoTopZeroW S i j) →
        N (twoTopZeroW S i j) = B + 1 →
        ∃ P : Finset (BF (3 * (w + 1))),
          (∀ p ∈ P, ∀ q, p ≠ fun z => lowSort F z q) ∧
          SLo (msbSet (lowSort F)) ((residualFamily S \ P) \ msbSet (lowSort F)) ∧
          N (residualFamily S \ P) + 4 ≤ N (residualFamily S)

/-- The reuse bound turns the forced-private statement into `AndTightImpossible`. -/
theorem andTightImpossible_of_forced {w : ℕ} (h : TightAndPrivateForced w) :
    AndTightImpossible w := by
  intro B hB S F hF hS hW i j k hij hik hjk hm hN
  have hN' := hN
  obtain ⟨P, hPo, hP, hlt⟩ := h B hB S F hF hS hW i j k hij hik hjk hm hN'
  obtain ⟨hSV, hVW, hVs, _, hmin⟩ := tight_residual_minimum hB hF hS hW hij hik hjk hN'
  have := reuse_bound hVs hVW hmin hPo hP
  omega
