module

public import SortVsCheck.AstraTight

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- A surviving class that becomes a unary function of the restricted
mask forces a nontrivial mask image and agrees with every surviving
representative of that image. -/
theorem tight_unary_filter {n m : ℕ} {e : (Fin n → Bool) → (Fin m → Bool)}
    {S K : Finset (BF m)} {u g : BF m}
    (hs : ¬Triv (precomp e u) ∧ ∀ v ∈ S, ¬Triv v → norm v ∉ K →
      norm (precomp e v) = norm (precomp e u) → norm v = norm u)
    (φ : Bool → Bool) (he : precomp e u = fun z => φ (precomp e g z)) :
    ¬Triv (precomp e g) ∧ ∀ h ∈ S, ¬Triv h → norm h ∉ K →
      norm (precomp e h) = norm (precomp e g) → norm h = norm u := by
  rcases comp_bool φ (precomp e g) with ⟨b,hb⟩ | h
  · exact (hs.1 (Or.inl ⟨b, he.trans hb⟩)).elim
  rw [← he] at h
  exact ⟨fun ht => hs.1 ((triv_congr h).mpr ht),
    fun v hv ht hk hv' => hs.2 v hv ht hk (hv'.trans h.symm)⟩

/-- A second parent that becomes constant or agrees with the mask up to
sign cannot produce a fresh surviving class in a tight restriction. -/
theorem tight_mask_gate_filter {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (K : Finset (BF m))
    (hK : ∀ k ∈ K, ∃ f ∈ S, ¬Triv f ∧ norm f = k)
    (hdead : ∀ f ∈ S, norm f ∈ K → Triv (precomp e f) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ∉ K ∧ norm (precomp e h) = norm (precomp e f))
    (htight : N (S.image (precomp e)) + K.card = N S)
    {u g v : BF m} (hu : u ∈ S) (huT : ¬Triv u) (huK : norm u ∉ K)
    (hg : g ∈ S) (hgK : norm g ∈ K)
    (op : Bool → Bool → Bool) (hop : u = fun z => op (g z) (v z))
    (hv : (∃ b, precomp e v = fun _ => b) ∨ norm (precomp e v) = norm (precomp e g)) :
    ¬Triv (precomp e g) ∧ norm (precomp e u) = norm (precomp e g) ∧
      ∀ h ∈ S, ¬Triv h → norm h ∉ K →
        norm (precomp e h) = norm (precomp e g) → norm h = norm u := by
  have hs := drop_set_tight e he K hK hdead htight hu huT huK
  obtain ⟨φ,hφ⟩ : ∃ φ : Bool → Bool, precomp e v = fun z => φ (precomp e g z) := by
    rcases hv with ⟨b,hb⟩ | h
    · exact ⟨fun _ => b,hb⟩
    rcases norm_eq_cases h with h | h
    · exact ⟨id,h⟩
    · exact ⟨Bool.not,h⟩
  have eq : precomp e u = fun z => op (precomp e g z) (φ (precomp e g z)) := by
    funext z
    rw [← congrFun hφ z,hop]
    rfl
  have h := tight_unary_filter (g := g) hs (fun a => op a (φ a)) eq
  refine ⟨h.1,?_,h.2⟩
  obtain ⟨r,hr,ht,hk,her⟩ := (hdead g hg hgK).resolve_left h.1
  exact (cmp_congr e (h.2 r hr ht hk her)).symm.trans her

end SortVsCheck
