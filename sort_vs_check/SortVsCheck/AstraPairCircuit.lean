module

public import SortVsCheck.AstraPairNormalize
public import SortVsCheck.AstraPairEdges

@[expose] public section
namespace SortVsCheck
open scoped Classical

theorem canonicalTwoPair_wiring {S : Finset (BF 5)} (hs : SL S)
    (hw : IsWire S canonicalTwoPair) (hN : N S ≤ 7) :
    ∃ (L : List (BF 5)) (W : PairWiring L), L.length ≤ 7 ∧ canonicalTwoPair ∈ L ∧
      (L.map norm).Nodup ∧ (∀ f ∈ L, ¬Triv f) ∧
      ∀ t, 1 ≤ (W.users (.inl t)).card ∧ (W.users (.inl t)).card ≤ 2 := by
  have hnt : ¬Triv canonicalTwoPair := by
    rintro (⟨b,he⟩ | ⟨p,b,he⟩)
    · exact canonicalTwoPair_essential 0 (by rw [he]; intro _ _; rfl)
    · let j : Fin 5 := if p = 0 then 1 else 0
      have hpj : p ≠ j := by by_cases hp : p = 0 <;> simp [j,hp]
      exact canonicalTwoPair_essential j (by rw [he]; intro z c; simp [upd_ne hpj])
  obtain ⟨L,ho,hl,hn,ht,hr,hc⟩ := sl_normalize_target canonicalTwoPair hs
  have hm := hw.resolve_left (fun a => hnt (atom_triv a))
  obtain ⟨g,hg,he⟩ := List.mem_map.mp ((hc _ hnt).mpr (Finset.mem_image_of_mem norm hm))
  have hf : canonicalTwoPair ∈ L := hr g hg he ▸ hg
  have sub : (L.map norm).toFinset ⊆ (S.image norm).filter (fun f => ¬Triv f) := by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact Finset.mem_filter.mpr ⟨(hc f (ht f hf)).mp (List.mem_map.mpr ⟨f,hf,rfl⟩),
      fun h => ht f hf (triv_norm.mp h)⟩
  have hlen := (Finset.card_le_card sub).trans hN
  rw [List.toFinset_card_of_nodup hn, List.length_map] at hlen
  have hsize := (N_le_card L.toFinset).trans ((List.toFinset_card_le L).trans hlen)
  obtain ⟨W⟩ := pairWiring_exists ho hn ht
  exact ⟨L,W,hlen,hf,hn,ht,canonicalTwoPair_raw_edges W hn hl hf hsize⟩

end SortVsCheck
