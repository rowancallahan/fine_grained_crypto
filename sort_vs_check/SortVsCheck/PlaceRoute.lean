module

public import SortVsCheck.Place
public import SortVsCheck.Relative

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- The circuit routes arbitrary payloads using binary per-key ranks. The only promise is
that the advice encodes a permutation. The input layout is payloads followed by advice. -/
def IsPermutationRouter {n t : ℕ} (b : ℕ)
    (C : Circuit (fullSignature 2 Bool) (n * t + n * b) (n * t)) : Prop :=
  ∀ (z : Fin (n * t + n * b) → Bool) (π : Equiv.Perm (Fin n)),
    (∀ i, placeRank z i = (π i).val) →
    ∀ r, key (C.eval B2 z) r = key (placeKeys z) (π.symm r)

/-- Rewire a PLACE input to copy ranks into the prefixes and the advice block. -/
def prefixRankInputs (n b t : ℕ) :
    Fin (n * (b + t) + n * b) → Fin (n * t + n * b) :=
  Fin.addCases
    (fun p =>
      let (i, j) := (finProdFinEquiv.symm p : Fin n × Fin (b + t))
      Fin.addCases (fun l => Fin.natAdd (n * t) (pos i l))
        (fun l => Fin.castAdd (n * b) (pos i l)) j)
    (Fin.natAdd (n * t))

/-- Translate a payload wire to its position in an output key with a prefix. -/
def payloadOutputs (n b t : ℕ) : Fin (n * t) → Fin (n * (b + t)) :=
  fun p => let (i, j) := (finProdFinEquiv.symm p : Fin n × Fin t)
           pos i (Fin.natAdd b j)

/-- Prefix each payload with its rank, pass the same advice through, and keep only the payload
bits of each output. All three operations are wire maps. -/
def placeToPermutationRouter {n b t : ℕ}
    (C : Circuit (fullSignature 2 Bool) (n * (b + t) + n * b) (n * (b + t))) :
    Circuit (fullSignature 2 Bool) (n * t + n * b) (n * t) :=
  (C.mapInputs (prefixRankInputs n b t)).comapOutputs (payloadOutputs n b t)

private theorem prefixRank_key {n b t : ℕ} (z : Fin (n * t + n * b) → Bool) (i : Fin n) :
    key (placeKeys (z ∘ prefixRankInputs n b t)) i =
      Fin.append (key (placeAdvice z) i) (key (placeKeys z) i) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · rw [Fin.append_left]
    simp only [key, placeKeys, placeAdvice, Function.comp_apply, prefixRankInputs,
      Fin.addCases_left, pos_eq, Equiv.symm_apply_apply]
  · rw [Fin.append_right]
    simp only [key, placeKeys, Function.comp_apply, prefixRankInputs,
      Fin.addCases_left, pos_eq, Equiv.symm_apply_apply, Fin.addCases_right]

private theorem prefixRank_rank {n b t : ℕ} (z : Fin (n * t + n * b) → Bool) (i : Fin n) :
    placeRank (z ∘ prefixRankInputs n b t) i = placeRank z i := by
  unfold placeRank
  congr 1
  funext j
  simp [key, placeAdvice, prefixRankInputs]

private theorem prefixRank_order {n b t : ℕ} (z : Fin (n * t + n * b) → Bool)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ i, placeRank z i = (π i).val)
    {i j : Fin n} (h : π i ≤ π j) :
    val (key (placeKeys (z ∘ prefixRankInputs n b t)) i) ≤
      val (key (placeKeys (z ∘ prefixRankInputs n b t)) j) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · simp only [prefixRank_key, val_append]
    change placeRank z i * 2 ^ t + _ ≤ placeRank z j * 2 ^ t + _
    rw [hπ i, hπ j]
    have hp := val_lt (key (placeKeys z) i)
    have hm := Nat.mul_le_mul_right (2 ^ t) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hm
    omega
  · rw [π.injective heq]

/-- Any PLACE circuit at width `b+t` gives a size-preserving permutation router on
`t`-bit payloads with `b`-bit rank advice. -/
theorem permutationRouter_of_place {n b t : ℕ}
    (C : Circuit (fullSignature 2 Bool) (n * (b + t) + n * b) (n * (b + t)))
    (hC : IsPlace b C) :
    IsPermutationRouter b (placeToPermutationRouter C) ∧
      (placeToPermutationRouter C).size = C.size := by
  refine ⟨?_, rfl⟩
  intro z π hπ
  let x := z ∘ prefixRankInputs n b t
  have hrank (i : Fin n) : placeRank x i = (π i).val := (prefixRank_rank z i).trans (hπ i)
  have hpromise : PlacePromise x := by
    refine ⟨fun i => ?_, fun i j he => ?_, fun i j hlt => ?_⟩
    · rw [hrank]
      exact (π i).isLt
    · rw [hrank, hrank] at he
      exact π.injective (Fin.ext he)
    · rw [hrank, hrank] at hlt
      exact prefixRank_order z π hπ hlt.le
  let y := ofKeys (fun r => key (placeKeys x) (π.symm r))
  have hy (r : Fin n) : key y r = key (placeKeys x) (π.symm r) := by
    funext j
    simp [y, key]
  have hsorted : SortedKeys y := by
    intro i j hij
    rw [hy, hy]
    apply prefixRank_order z π hπ
    simpa using hij
  obtain ⟨hout, hs⟩ := hC x hpromise
  have heval : C.eval B2 x = y :=
    sorted_rearrangement_unique hs hsorted hout ⟨π.symm, hy⟩
  intro r
  funext j
  have hbit := congrFun (hy r) (Fin.natAdd b j)
  rw [show key (placeKeys x) (π.symm r) =
      Fin.append (key (placeAdvice z) (π.symm r)) (key (placeKeys z) (π.symm r)) from
    prefixRank_key z (π.symm r), Fin.append_right] at hbit
  simp only [key, placeToPermutationRouter, Circuit.eval_comapOutputs, Function.comp_apply,
    Circuit.eval_mapInputs, payloadOutputs, pos_eq, Equiv.symm_apply_apply]
  rw [← pos_eq, ← pos_eq, show z ∘ prefixRankInputs n b t = x from rfl, heval]
  exact hbit

end SortVsCheck
