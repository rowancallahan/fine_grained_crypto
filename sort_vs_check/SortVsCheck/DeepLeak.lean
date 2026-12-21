module

public import SortVsCheck.DeepSplit
public import SortVsCheck.DeepCShape

/-!
# Leaks: a dead gate feeding a live gate gives the carrier

Tie at level `j`, value `0` (value `1` = value `0` on the dual family), on the `Der` layer. A gate is
*dead* if its restriction to the tie cube is constant. A *leak* at `j` is an edge from a dead gate
to a live gate. (If level `j` is not isolated in the channel's sense — some dead gate has a path to
an output of another level, and such outputs are live — the first live gate on that path gives a
leak; so `LeakyDeep` is weaker than the channel's `NoIsolatedDeep`.)

PROVED:
* `sort2_embIns_same`: both level-`j` outputs are constant `c` on the tie cube.
* `untyped_lost_of_leak` (path lemma P3, one edge): the live end of a leak is lost and untyped
  (not a level-`j` output, not a swap, not a reader of level `j`).
* `carrier_of_leakyDeep : LeakyDeep → Carrier`, hence `deepSix_of_typedFive_leakyDeep`.

OPEN: `LeakyDeep`.

Data (`lake exe isolated`, exact, 5442 held circuits of widths 3–8): the channel's interior
`NoIsolatedDeep` FAILS at width 4 (`data/longkeys/masked/m4_j2.json`, 28 gates: level 2, the only
interior deep level, is isolated at both values, loss 5). No circuit has every deep level
(bottom included) isolated at both values, so the bottom-inclusive form, and hence `LeakyDeep`,
holds on all data.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Both level-`j` sorter outputs equal `c` on the tie cube. -/
theorem sort2_embIns_same (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    sort2 (m + 1) (embIns m c j z) (pos i j) = c := by
  rcases le_or_gt (val (key (embIns m c j z) 0)) (val (key (embIns m c j z) 1)) with h | h
  · rw [sort2_of_le h, embIns_same]
  · rw [sort2_of_gt h, embIns_same]

/-- Gate `i` is dead under the tie at `j` (value `0`). -/
def DeadAt {w : ℕ} (j : Fin (w + 2)) (f : BF (2 * (w + 2))) : Prop :=
  ∃ b, precomp (embIns (w + 1) false j) f = fun _ => b

/-- A leak at level `j`: a dead gate is an input of a live gate. -/
def Leaky {w k : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) : Prop :=
  ∃ i i', i < k ∧ i' < k ∧ (U i' = g i ∨ V i' = g i) ∧ DeadAt j (g i) ∧ ¬ DeadAt j (g i')

/-- **OPEN (LeakyDeep).** Some deep level leaks, in `S` or in its dual. -/
def LeakyDeep : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
        ∃ j : Fin (w + 2), 2 ≤ j.val ∧ (Leaky (k := k) j g U V ∨ Leaky (k := k') j g' U' V')

theorem deadAt_of_norm_eq {w : ℕ} {j : Fin (w + 2)} {f h : BF (2 * (w + 2))}
    (hf : f (fun _ => false) = false) (hn : norm f = norm h) (hd : DeadAt j h) : DeadAt j f := by
  obtain ⟨b, hb⟩ := hd
  have hfe : f = norm h := by rw [← hn]; simp [norm, hf]
  have hb' : ∀ z, h (embIns (w + 1) false j z) = b := fun z => congrFun hb z
  by_cases h0 : h (fun _ => false)
  · simp only [norm, h0, if_pos] at hfe
    exact ⟨!b, funext fun z => by simp [precomp, hfe, hb']⟩
  · simp only [norm, h0] at hfe
    exact ⟨b, funext fun z => by simp [precomp, hfe, hb']⟩

/-- **Path lemma (one edge).** The live end of a leak is lost and untyped. -/
theorem untyped_lost_of_leak {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    {j : Fin (w + 2)} (hL : Leaky (k := k) j g U V) :
    ∃ t ∈ Lost (k := k) g j false, ¬ TypedAt j g U V t := by
  obtain ⟨i, t, hi, ht, hin, hdi, hlive⟩ := hL
  refine ⟨t, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩
    obtain ⟨b, hb⟩ := hdi
    exact lost_of_const_input _ (embIns_atom (w + 1) false j) D ht
      (hin.elim (fun h => Or.inl ⟨b, by rw [h]; exact hb⟩) (fun h => Or.inr ⟨b, by rw [h]; exact hb⟩))
  · have hz := D.z0 t ht
    have hgate := D.gate t ht
    intro hty
    apply hlive
    rcases hty with ⟨q, hq⟩ | ⟨q, q', hq⟩ | ⟨q', hr⟩
    · exact deadAt_of_norm_eq hz hq ⟨false, funext fun z => by simp [precomp, sort2_embIns_same]⟩
    · exact deadAt_of_norm_eq hz hq ⟨false, funext fun z => by simp [precomp, sort2_embIns_same]⟩
    · -- reader: one input is `±` a level-`j` literal, the other the dead gate `g i`
      have hlit : ∀ f : BF (2 * (w + 2)), (f = (fun z => z (pos q' j)) ∨ f = (fun z => !z (pos q' j))) →
          (∃ b, precomp (embIns (w + 1) false j) f = fun _ => b) ∧ Triv f := by
        rintro f (rfl | rfl)
        · exact ⟨⟨false, funext fun z => by simp [precomp]⟩, Or.inr ⟨pos q' j, false, by funext x; simp⟩⟩
        · exact ⟨⟨true, funext fun z => by simp [precomp]⟩, Or.inr ⟨pos q' j, true, by funext x; simp⟩⟩
      have hnt := D.nt i hi
      have both : (∃ b, precomp (embIns (w + 1) false j) (U t) = fun _ => b) ∧
          (∃ b, precomp (embIns (w + 1) false j) (V t) = fun _ => b) := by
        rcases hr with hU | hU | hV | hV
        · rcases hin with h | h
          · exact absurd (h ▸ (hlit _ (Or.inl hU)).2) hnt
          · exact ⟨(hlit _ (Or.inl hU)).1, h ▸ hdi⟩
        · rcases hin with h | h
          · exact absurd (h ▸ (hlit _ (Or.inr hU)).2) hnt
          · exact ⟨(hlit _ (Or.inr hU)).1, h ▸ hdi⟩
        · rcases hin with h | h
          · exact ⟨h ▸ hdi, (hlit _ (Or.inl hV)).1⟩
          · exact absurd (h ▸ (hlit _ (Or.inl hV)).2) hnt
        · rcases hin with h | h
          · exact ⟨h ▸ hdi, (hlit _ (Or.inr hV)).1⟩
          · exact absurd (h ▸ (hlit _ (Or.inr hV)).2) hnt
      obtain ⟨⟨b1, h1⟩, ⟨b2, h2⟩⟩ := both
      refine ⟨op t b1 b2, funext fun z => ?_⟩
      have e1 := congrFun h1 z
      have e2 := congrFun h2 z
      simp only [precomp] at e1 e2 ⊢
      rw [hgate]
      simp only [e1, e2]

/-- A leaky deep level gives the carrier. -/
theorem carrier_of_leakyDeep (H : LeakyDeep) : Carrier := by
  intro w hw S hS k g op U V D k' g' op' U' V' D'
  obtain ⟨j, hj, h | h⟩ := H w hw S hS k g op U V D k' g' op' U' V' D'
  · exact ⟨j, hj, Or.inl (untyped_lost_of_leak D h)⟩
  · exact ⟨j, hj, Or.inr (untyped_lost_of_leak D' h)⟩

/-- **`TypedFive` and `LeakyDeep` give `DeepSix`.** -/
theorem deepSix_of_typedFive_leakyDeep (A : TypedFive) (H : LeakyDeep) : DeepSix :=
  deepSix_of_typedFive_carrier A (carrier_of_leakyDeep H)

/-- **OPEN (Leak23), simplest form true on all data.** Level `2` or level `3` leaks (in `S` or its
dual). At width `4` level `3` is the bottom level; the masked design `m4_j2` leaks only there. -/
def Leak23 : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
        ∃ j : Fin (w + 2), (j.val = 2 ∨ j.val = 3) ∧ (Leaky (k := k) j g U V ∨ Leaky (k := k') j g' U' V')

theorem leakyDeep_of_leak23 (H : Leak23) : LeakyDeep := by
  intro w hw S hS k g op U V D k' g' op' U' V' D'
  obtain ⟨j, hj, h⟩ := H w hw S hS k g op U V D k' g' op' U' V' D'
  exact ⟨j, by omega, h⟩

theorem deepSix_of_typedFive_leak23 (A : TypedFive) (H : Leak23) : DeepSix :=
  deepSix_of_typedFive_leakyDeep A (leakyDeep_of_leak23 H)

end SortVsCheck

#print axioms SortVsCheck.untyped_lost_of_leak
#print axioms SortVsCheck.deepSix_of_typedFive_leakyDeep
#print axioms SortVsCheck.deepSix_of_typedFive_leak23
