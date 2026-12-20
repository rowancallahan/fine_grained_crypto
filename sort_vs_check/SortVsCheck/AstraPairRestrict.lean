module

public import SortVsCheck.AstraPairExtract

@[expose] public section
namespace SortVsCheck.PairFormula

/-- Restrict the alphabet to a set of labels covering all reads. -/
theorem restrict_labels {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : PairFormula α) (e : β → α) (hinj : Function.Injective e)
    (hs : ∀ a, 0 < f.reads a → ∃ b, e b = a) :
    ∃ g : PairFormula β, (∀ b, g.reads b = f.reads (e b)) ∧
      ∀ (z : α → Bool) (w : β → Bool), (∀ b, w b = z (e b)) → g.eval w = f.eval z := by
  induction f with
  | leaf a =>
    obtain ⟨b,rfl⟩ := hs a (by simp [reads])
    exact ⟨.leaf b,fun i => by simp [reads,hinj.eq_iff],fun _ _ h => h b⟩
  | gate op l r ihl ihr =>
    obtain ⟨u,hu,eu⟩ := ihl (fun a ha => hs a (by rw [reads]; omega))
    obtain ⟨v,hv,ev⟩ := ihr (fun a ha => hs a (by rw [reads]; omega))
    refine ⟨.gate op u v,fun b => by simp only [reads,hu,hv],?_⟩
    intro z w h
    simp only [eval,eu z w h,ev z w h]

end SortVsCheck.PairFormula
