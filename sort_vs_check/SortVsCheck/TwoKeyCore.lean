module

public import SortVsCheck.TwoKeyFive

/-!
# Two keys: the all-readers bound and the reduced open core

Paper source: `data/twokey/theory/notes.md` section 10 and the reader lemma (B1)-(B3) of the
`k8-column` proof. Members of a straight-line family are given in a derivation order, a list `L`.
A member is a *reader* of a variable in `T` if it is `op (± z t) w` for `t ∈ T` and a wire `w`
available earlier. A class is a *reader class* if its first occurrence in `L` is a non-trivial
reader.

* `readers_drop`: every substitution that fixes the variables of `T` to constants kills every
  reader class, together with any extra set `E` of classes that become trivial.
* `top_readers_bound`: for the peeling substitution `emb0` this gives
  `N (S|emb0) + |R ∪ {AND, OR}| ≤ N S`.
* `step5_of_readers5`: five classes in `R ∪ {AND, OR}` give the fifth kill.
* `TwoKeyCoreOpen`: the thin masked statement with the extra hypothesis `|R ∪ {AND, OR}| ≤ 4`;
  `twoKeyThinMaskedOpen_of_core` derives the old open proposition from it, and the conditional
  width step `5` is restated from the core.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Readers -/

/-- `f = op (± z t) w` with `t ∈ T` and `w` an atom or a member of the earlier prefix `P`. -/
def ReaderCond {m : ℕ} (T : Fin m → Prop) (P : List (BF m)) (f : BF m) : Prop :=
  ∃ (t : Fin m) (op : Bool → Bool → Bool) (b : Bool) (w : BF m), T t ∧
    f = (fun z => op (xor b (z t)) (w z)) ∧ (Atom w ∨ w ∈ P)

/-- `k` is a reader class of `L`: its first occurrence is a non-trivial reader. -/
def ReaderClass {m : ℕ} (T : Fin m → Prop) (L : List (BF m)) (k : BF m) : Prop :=
  ∃ (i : ℕ) (f : BF m), L[i]? = some f ∧ norm f = k ∧ ¬Triv f ∧
    ReaderCond T (L.take i) f ∧ ∀ g ∈ L.take i, norm g ≠ k

/-- The reader classes of `L`. -/
noncomputable def RK {m : ℕ} (T : Fin m → Prop) (L : List (BF m)) : Finset (BF m) :=
  (L.toFinset.image norm).filter (ReaderClass T L)

theorem mem_of_getElem?_take {m : ℕ} {L : List (BF m)} {i j : ℕ} {w : BF m}
    (hj : j < i) (h : L[j]? = some w) : w ∈ L.take i := by
  rw [List.mem_iff_getElem?]
  exact ⟨j, by rw [List.getElem?_take]; simpa [hj] using h⟩

theorem exists_getElem?_of_mem_take {m : ℕ} {L : List (BF m)} {i : ℕ} {w : BF m}
    (h : w ∈ L.take i) : ∃ j, j < i ∧ L[j]? = some w := by
  rw [List.mem_iff_getElem?] at h
  obtain ⟨j, hj⟩ := h
  rw [List.getElem?_take] at hj
  by_cases hji : j < i
  · exact ⟨j, hji, by simpa [hji] using hj⟩
  · simp [hji] at hj

/-- Every reader dies: its image is trivial or equals the image of a non-reader member. -/
theorem reader_claim {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (T : Fin m → Prop)
    (hT : ∀ t, T t → ∃ b, ∀ y, e y t = b) (L : List (BF m)) (E : Finset (BF m))
    (hE2 : ∀ f ∈ L.toFinset, norm f ∈ E → Triv (precomp e f)) :
    ∀ i f0, L[i]? = some f0 → ReaderCond T (L.take i) f0 →
      Triv (precomp e f0) ∨ ∃ h ∈ L.toFinset, ¬Triv h ∧ norm h ∉ RK T L ∪ E ∧
        norm (precomp e h) = norm (precomp e f0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro f0 _ hrd
  obtain ⟨t, op, b, w, htT, hf, hw⟩ := hrd
  obtain ⟨b0, hb0⟩ := hT t htT
  have ef : precomp e f0 = fun y => (fun a => op (xor b b0) a) (precomp e w y) := by
    rw [hf]; funext y; simp [precomp, hb0 y]
  have hn : Triv (precomp e f0) ∨ norm (precomp e f0) = norm (precomp e w) := by
    rcases comp_bool (op (xor b b0)) (precomp e w) with h | h
    · left; rw [ef]; exact Or.inl h
    · right; rw [ef]; exact h
  rcases hn with hn | hnorm
  · exact Or.inl hn
  rcases hw with hwa | hwm
  · exact Or.inl ((triv_congr hnorm).2 (triv_cmp e he (atom_triv hwa)))
  obtain ⟨j, hji, hj⟩ := exists_getElem?_of_mem_take hwm
  have hwS : w ∈ L.toFinset := List.mem_toFinset.2 (List.mem_of_getElem? hj)
  by_cases hwT : Triv w
  · exact Or.inl ((triv_congr hnorm).2 (triv_cmp e he hwT))
  by_cases hE : norm w ∈ E
  · exact Or.inl ((triv_congr hnorm).2 (hE2 w hwS hE))
  by_cases hR : norm w ∈ RK T L
  · simp only [RK, Finset.mem_filter] at hR
    obtain ⟨_, i1, f1, hi1, hn1, hT1, hrc, hfirst⟩ := hR
    have hle : i1 ≤ j := by
      by_contra hlt
      exact hfirst w (mem_of_getElem?_take (by omega) hj) rfl
    rcases ih i1 (by omega) f1 hi1 hrc with h | ⟨h, hh, hhT, hhK, heq⟩
    · exact Or.inl ((triv_congr hnorm).2 ((triv_congr (cmp_congr e hn1)).1 h))
    · exact Or.inr ⟨h, hh, hhT, hhK, heq.trans ((cmp_congr e hn1).trans hnorm.symm)⟩
  · exact Or.inr ⟨w, hwS, hwT, by simp [Finset.mem_union, hR, hE], hnorm.symm⟩

/-- **All-readers bound.** A substitution fixing the variables of `T` to constants loses at least
one class per reader class of `L`, plus the classes in `E` (which become trivial). -/
theorem readers_drop {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (T : Fin m → Prop)
    (hT : ∀ t, T t → ∃ b, ∀ y, e y t = b) (L : List (BF m)) (E : Finset (BF m))
    (hE1 : ∀ k ∈ E, ∃ f ∈ L.toFinset, ¬Triv f ∧ norm f = k)
    (hE2 : ∀ f ∈ L.toFinset, norm f ∈ E → Triv (precomp e f)) :
    N (L.toFinset.image (precomp e)) + (RK T L ∪ E).card ≤ N L.toFinset := by
  refine drop_set e he (S := L.toFinset) (RK T L ∪ E) ?_ ?_
  · intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · simp only [RK, Finset.mem_filter] at hk
      obtain ⟨_, i, f, hi, hn, hTr, _, _⟩ := hk
      exact ⟨f, List.mem_toFinset.2 (List.mem_of_getElem? hi), hTr, hn⟩
    · exact hE1 k hk
  · intro f hf hfK
    rcases Finset.mem_union.1 hfK with hk | hk
    · simp only [RK, Finset.mem_filter] at hk
      obtain ⟨_, i, f0, hi, hn, _, hrc, _⟩ := hk
      rcases reader_claim e he T hT L E hE2 i f0 hi hrc with h | ⟨h, hh, hhT, hhK, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr e hn)).1 h)
      · exact Or.inr ⟨h, hh, hhT, hhK, heq.trans (cmp_congr e hn)⟩
    · exact Or.inl (hE2 f hf hk)

/-! ### Derivation orders -/

/-- `L` is a derivation order: each entry is a gate on two atoms or earlier entries. -/
def SLOrder {m : ℕ} (L : List (BF m)) : Prop :=
  ∀ i f, L[i]? = some f → ∃ (op : Bool → Bool → Bool) (u v : BF m),
    (Atom u ∨ u ∈ L.take i) ∧ (Atom v ∨ v ∈ L.take i) ∧ f = fun z => op (u z) (v z)

theorem exists_list_of_sl {m : ℕ} {S : Finset (BF m)} (hS : SL S) :
    ∃ L : List (BF m), L.toFinset = S ∧ SLOrder L := by
  induction hS with
  | empty => exact ⟨[], rfl, fun i f h => by simp at h⟩
  | @step S op u v _ hu hv ih =>
    obtain ⟨L, rfl, hL⟩ := ih
    refine ⟨L ++ [fun z => op (u z) (v z)], ?_, ?_⟩
    · ext f; simp
    · intro i f hi
      by_cases hlt : i < L.length
      · rw [List.getElem?_append_left hlt] at hi
        obtain ⟨op', u', v', hu', hv', rfl⟩ := hL i f hi
        refine ⟨op', u', v', ?_, ?_, rfl⟩ <;> simpa [List.take_append_of_le_length hlt.le] using ‹_›
      · have hi' : i = L.length := by
          by_contra hne
          have : L.length < i := by omega
          rw [List.getElem?_append_right (by omega)] at hi
          obtain ⟨k, hk⟩ : ∃ k, i - L.length = k + 1 := ⟨i - L.length - 1, by omega⟩
          rw [hk] at hi
          simp at hi
        subst hi'
        rw [List.getElem?_append_right (by omega)] at hi
        simp at hi
        subst hi
        refine ⟨op, u, v, ?_, ?_, rfl⟩
        · simpa [IsWire] using hu
        · simpa [IsWire] using hv

/-! ### The top layer -/

/-- The two top variables. -/
def TopVar (w : ℕ) (p : Fin (2 * (w + 2))) : Prop := p = pos 0 0 ∨ p = pos 1 0

/-- Reader classes of the top variables together with `AND` and `OR` of the tops. -/
noncomputable def TopKills (w : ℕ) (L : List (BF (2 * (w + 2)))) : Finset (BF (2 * (w + 2))) :=
  RK (TopVar w) L ∪
    {norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)),
     norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))}

/-- **All-readers bound for the top layer.** -/
theorem top_readers_bound {w : ℕ} {L : List (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire L.toFinset (fun z => sort2 (w + 2) z p)) :
    N (L.toFinset.image (precomp (emb0 (w + 1)))) + (TopKills w L).card ≤ N L.toFinset := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, _⟩ := top_data hW
  have ha : Triv (precomp (emb0 (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have ho : Triv (precomp (emb0 (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  refine readers_drop (emb0 (w + 1)) (emb0_atom (w + 1)) (TopVar w)
    (fun t ht => ⟨false, fun y => by rcases ht with rfl | rfl <;> simp⟩) L _ ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, hm, and_not_triv' hxy, rfl⟩
    · exact ⟨_, hM, or_not_triv' hxy, rfl⟩
  · intro f _ hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with e | e
    · exact (triv_congr (cmp_congr _ e)).2 ha
    · exact (triv_congr (cmp_congr _ e)).2 ho

/-- **Five reader classes give the fifth kill.** -/
theorem step5_of_readers5 {w : ℕ} {S : Finset (BF (2 * (w + 2)))} {L : List (BF (2 * (w + 2)))}
    (hL : L.toFinset = S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p))
    (h5 : 5 ≤ (TopKills w L).card) : N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S := by
  subst hL
  have := top_readers_bound hW
  omega

/-- **Forced death (form used by Lemma O).** One more non-trivial member `p`, outside the reader
classes and `AND`, `OR`, that becomes trivial under the peeling gives one more kill. -/
theorem top_readers_bound_extra {w : ℕ} {L : List (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire L.toFinset (fun z => sort2 (w + 2) z p))
    {p : BF (2 * (w + 2))} (hp : p ∈ L.toFinset) (hpT : ¬Triv p)
    (hpd : Triv (precomp (emb0 (w + 1)) p)) (hpK : norm p ∉ TopKills w L) :
    N (L.toFinset.image (precomp (emb0 (w + 1)))) + (TopKills w L).card + 1 ≤
      N L.toFinset := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, _⟩ := top_data hW
  have ha : Triv (precomp (emb0 (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have ho : Triv (precomp (emb0 (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have key := readers_drop (emb0 (w + 1)) (emb0_atom (w + 1)) (TopVar w)
    (fun t ht => ⟨false, fun y => by rcases ht with rfl | rfl <;> simp⟩) L
    {norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)),
     norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0)), norm p} ?_ ?_
  · have e : RK (TopVar w) L ∪
        {norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)),
         norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0)), norm p} =
        insert (norm p) (TopKills w L) := by
      ext k; simp only [TopKills, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e, Finset.card_insert_of_notMem hpK] at key
    omega
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨_, hm, and_not_triv' hxy, rfl⟩
    · exact ⟨_, hM, or_not_triv' hxy, rfl⟩
    · exact ⟨p, hp, hpT, rfl⟩
  · intro f _ hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with e | e | e
    · exact (triv_congr (cmp_congr _ e)).2 ha
    · exact (triv_congr (cmp_congr _ e)).2 ho
    · exact (triv_congr (cmp_congr _ e)).2 hpd

/-- **OPEN (core).** The thin masked statement of `TwoKeyThinMaskedOpen`, for a derivation
order `L` of `S`, in the remaining case that the top layer has at most four reader classes
together with `AND`, `OR` (`|R ∪ {AND, OR}| ≤ 4`; five would be done by `step5_of_readers5`). In
the paper picture the readers are then exactly `AND`, `OR` (direct gates of the two tops) and one
XOR mask per top. -/
def TwoKeyCoreOpen : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))) (L : List (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → L.toFinset = S → SLOrder L →
    ∀ (g : BF (2 * (w + 2))) (t t' : Fin (2 * (w + 2))), g ∈ S → ¬Triv g →
      ¬Sym2 (pos 0 0) (pos 1 0) g →
      ((t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S (pos 0 0) (pos 1 0) g).card = 3 →
      Mask.Masked t' false (S.image (precomp (upd t false))) →
      (TopKills w L).card ≤ 4 →
      N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S

/-- The core proposition implies the thin masked one. -/
theorem twoKeyThinMaskedOpen_of_core (H : TwoKeyCoreOpen) : TwoKeyThinMaskedOpen := by
  intro w S hS hW g t t' hg hgT hgP hrel hgc hK hMk
  obtain ⟨L, hL, hLo⟩ := exists_list_of_sl hS
  by_cases h5 : 5 ≤ (TopKills w L).card
  · exact step5_of_readers5 hL hW h5
  · exact H w S L hS hW hL hLo g t t' hg hgT hgP hrel hgc hK hMk (by omega)

/-- **CONDITIONAL on `TwoKeyCoreOpen`.** The width step for two keys costs five. -/
theorem widthStep_two_five_of_core (H : TwoKeyCoreOpen) : WidthStep 2 5 :=
  widthStep_two_five_of_open (twoKeyThinMaskedOpen_of_core H)

/-- **CONDITIONAL on `TwoKeyCoreOpen`.** Two keys of `w ≥ 2` bits: `5 * w - 3` classes. -/
theorem sortFamBound_two_5w_of_core (H : TwoKeyCoreOpen) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 2 w (5 * w - 3) :=
  sortFamBound_two_5w (twoKeyThinMaskedOpen_of_core H) hw

end SortVsCheck
