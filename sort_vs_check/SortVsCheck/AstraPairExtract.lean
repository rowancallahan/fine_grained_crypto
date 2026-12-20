module

public import SortVsCheck.AstraPairLive

@[expose] public section
namespace SortVsCheck.PairWiring
open scoped Classical
variable {m : ℕ} {L : List (BF m)} (W : PairWiring L)

abbrev Labels (m : ℕ) := Fin m ⊕ BF m

def gateForm (F : Labels m → PairFormula (Labels m)) (i : Fin L.length) :=
  PairFormula.gate (W.op i) (F (W.left i)) (F (W.right i))

/-- Inline each gate except those selected as cut points. Every gate, including
a cut point, still has a defining formula given by gateForm. -/
theorem extract (hn : L.Nodup) (C : Finset (BF m)) :
    ∃ F : Labels m → PairFormula (Labels m),
      (∀ t, F (.inl t) = .leaf (.inl t)) ∧
      (∀ g ∈ C, F (.inr g) = .leaf (.inr g)) ∧
      (∀ i : Fin L.length, L.get i ∉ C → F (.inr (L.get i)) = W.gateForm F i) ∧
      ∀ i z, (W.gateForm F i).eval (fun p => pairParentVal p z) = L.get i z := by
  have build (n : ℕ) : ∃ F : Labels m → PairFormula (Labels m),
      (∀ t, F (.inl t) = .leaf (.inl t)) ∧
      (∀ g ∈ C, F (.inr g) = .leaf (.inr g)) ∧
      (∀ i : Fin L.length, i.val < n → L.get i ∉ C →
        F (.inr (L.get i)) = W.gateForm F i) ∧
      ∀ i : Fin L.length, i.val < n → ∀ z,
        (W.gateForm F i).eval (fun p => pairParentVal p z) = L.get i z := by
    induction n with
    | zero => exact ⟨PairFormula.leaf,fun _ => rfl,fun _ _ => rfl,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨F,hr,hc,hf,he⟩ := ih
      by_cases hlt : n < L.length
      · let k : Fin L.length := ⟨n,hlt⟩
        have parent (p : Labels m) (hp : pairAvailable (L.take n) p) (z : Fin m → Bool) :
            (F p).eval (fun a => pairParentVal a z) = pairParentVal p z := by
          cases p with
          | inl t => rw [hr]; rfl
          | inr g =>
            by_cases h : g ∈ C
            · rw [hc g h]; rfl
            obtain ⟨j,hj,hg⟩ := exists_getElem?_of_mem_take (show g ∈ L.take n from hp)
            obtain ⟨hj',rfl⟩ := List.getElem?_eq_some_iff.mp hg
            let l : Fin L.length := ⟨j,hj'⟩
            rw [show L[j] = L.get l from rfl,hf l hj h]
            exact he l hj z
        have evalK (z) : (W.gateForm F k).eval (fun a => pairParentVal a z) = L.get k z := by
          change W.op k _ _ = L[k.val] z
          rw [W.gate k]
          simp only [parent _ (W.earlierL k) z,parent _ (W.earlierR k) z]
        let G (p : Labels m) :=
          if p = .inr (L.get k) ∧ L.get k ∉ C then W.gateForm F k else F p
        have unchanged (i : Fin L.length) (hi : i.val < n+1) :
            W.gateForm G i = W.gateForm F i := by
          have old (p : Labels m) (hp : pairAvailable (L.take i.val) p) : G p = F p := by
            suffices h : p ≠ .inr (L.get k) by simp [-List.get_eq_getElem,G,h]
            rintro rfl
            obtain ⟨j,hj,hg⟩ := exists_getElem?_of_mem_take
              (show L.get k ∈ L.take i.val from hp)
            obtain ⟨hj',hjg⟩ := List.getElem?_eq_some_iff.mp hg
            have eq := hn.get_inj_iff.mp (show L.get ⟨j,hj'⟩ = L.get k from hjg)
            have : j = n := congrArg Fin.val eq
            omega
          unfold gateForm
          rw [old _ (W.earlierL i),old _ (W.earlierR i)]
        refine ⟨G,fun t => by simp [-List.get_eq_getElem,G,hr],?_,?_,?_⟩
        · intro g hg
          by_cases e : g = L.get k
          · subst g; simp [-List.get_eq_getElem,G,hg,hc _ hg]
          · simp [-List.get_eq_getElem,G,e,hc _ hg]
        · intro i hi h
          rw [unchanged i hi]
          by_cases e : i = k
          · subst i; simp [-List.get_eq_getElem,G,h]
          · have ne := mt hn.get_inj_iff.mp e
            have : i.val ≠ n := fun heq => e (Fin.ext heq)
            simp [-List.get_eq_getElem,G,ne,hf i (by omega) h]
        · intro i hi z
          rw [unchanged i hi]
          by_cases e : i = k
          · subst i; exact evalK z
          · have : i.val ≠ n := fun heq => e (Fin.ext heq)
            exact he i (by omega) z
      · exact ⟨F,hr,hc,fun i _ => hf i (by omega),fun i _ => he i (by omega)⟩
  obtain ⟨F,hr,hc,hf,he⟩ := build L.length
  exact ⟨F,hr,hc,fun i => hf i i.isLt,fun i => he i i.isLt⟩

end SortVsCheck.PairWiring
