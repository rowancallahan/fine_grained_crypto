import SortVsCheck.CircuitLayer

/-! Decide-checked examples for the circuit layer (no `native_decide`). -/

namespace SortVsCheck.AtomTests
open SortVsCheck Theta

instance trivDec {n : ℕ} : DecidablePred (Triv (n := n)) := fun f => by unfold Triv; infer_instance

instance ldDec {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) :
    DecidablePred (LocalDegen j g U V) := fun i => by unfold LocalDegen; infer_instance

/-- Toy model, width `w + 2 = 2`, inputs `a = x 0`, `z = x 1`, `b = x 2` (`x 3` unused).
Gates (nontrivial): `k = b ⊕ z`, `g = a ⊕ k`, `AND(u,v)`, `OR(u,v)` with `u = k ⊕ z = b`,
`v = g ⊕ k = a` literals (free in `N`). -/
def tg : ℕ → BF 4
  | 0 => fun x => xor (x 2) (x 1)
  | 1 => fun x => xor (x 0) (xor (x 2) (x 1))
  | 2 => fun x => x 0 && x 2
  | 3 => fun x => x 0 || x 2
  | _ => fun _ => false
def tU : ℕ → BF 4
  | 0 => fun x => x 2
  | 1 => fun x => x 0
  | 2 => fun x => x 2
  | 3 => fun x => x 2
  | _ => fun _ => false
def tV : ℕ → BF 4
  | 0 => fun x => x 1
  | 1 => tg 0
  | 2 => fun x => x 0
  | 3 => fun x => x 0
  | _ => fun _ => false
def top : ℕ → Bool → Bool → Bool
  | 0 => xor
  | 1 => xor
  | 2 => and
  | 3 => or
  | _ => fun _ _ => false
def tS : Finset (BF 4) := (Finset.range 4).image tg

/-- `u = k ⊕ z` and `v = g ⊕ k` are the literals `b` and `a`. -/
theorem toy_u : (fun x : Fin 4 → Bool => xor (tg 0 x) (x 1)) = fun x => x 2 := by decide
theorem toy_v : (fun x : Fin 4 → Bool => xor (tg 1 x) (tg 0 x)) = fun x => x 0 := by decide

theorem toy_der : Der tS 4 tg top tU tV where
  gate := by decide
  wU := by decide
  wV := by decide
  nt := by decide
  z0 := by decide
  inj := by decide
  cover := by
    intro f hf hT
    simp only [tS, Finset.mem_image, Finset.mem_range] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    refine ⟨i, hi, ?_⟩
    have : ∀ i < 4, ¬Triv (tg i) → norm (tg i) = tg i := by decide
    exact this i hi hT
  mem := by
    intro i hi
    refine ⟨tg i, ?_, ?_⟩
    · simp only [tS, Finset.mem_image, Finset.mem_range]; exact ⟨i, hi, rfl⟩
    · revert hi; revert i; decide

theorem toy_local : ∀ i ∈ Finset.range 4, i < 4 ∧ LocalDegen (0 : Fin 2) tg tU tV i := by decide

theorem toy_N : N tS = 4 := by
  have h1 := der_le_N toy_der
  have h2 : N tS ≤ 4 := (N_le_card tS).trans (Finset.card_image_le.trans (by simp))
  omega

/-- The tie `a = b = 0` kills all four gates; `N` drops from `4` to `0`. -/
theorem toy_kill : N (tS.image (precomp (embAt 0 0))) = 0 := by
  have := lemmaD_local (0 : Fin 2) toy_der (Finset.range 4) toy_local
  simp only [Finset.card_range, toy_N] at this
  omega

/-! ### The 134-family fragment (width 3, top pair `a0 = x 0`, `b0 = x 3`) -/

/-- indices: 0 `g4 = a1 ∧ b2`, 1 `g0 = a0 ∧ b0`, 2 `g8 = a0 ∨ b0`, 3 `g6 = a0 ⊕ g4`,
4 `g7 = b0 ⊕ g4`, 5 `g9 = g6 ∧ g7`, 6 `g10 = b0 ⊕ g9`. -/
def fg : ℕ → BF 6
  | 0 => fun x => x 1 && x 5
  | 1 => fun x => x 0 && x 3
  | 2 => fun x => x 0 || x 3
  | 3 => fun x => xor (x 0) (x 1 && x 5)
  | 4 => fun x => xor (x 3) (x 1 && x 5)
  | 5 => fun x => xor (x 0) (x 1 && x 5) && xor (x 3) (x 1 && x 5)
  | 6 => fun x => xor (x 3) (xor (x 0) (x 1 && x 5) && xor (x 3) (x 1 && x 5))
  | _ => fun _ => false
def fU : ℕ → BF 6
  | 0 => fun x => x 1
  | 1 => fun x => x 0
  | 2 => fun x => x 0
  | 3 => fun x => x 0
  | 4 => fun x => x 3
  | 5 => fg 3
  | 6 => fun x => x 3
  | _ => fun _ => false
def fV : ℕ → BF 6
  | 0 => fun x => x 5
  | 1 => fun x => x 3
  | 2 => fun x => x 3
  | 3 => fg 0
  | 4 => fg 0
  | 5 => fg 4
  | 6 => fg 5
  | _ => fun _ => false
def fop : ℕ → Bool → Bool → Bool
  | 0 => and
  | 1 => and
  | 2 => or
  | 3 => xor
  | 4 => xor
  | 5 => and
  | 6 => xor
  | _ => fun _ _ => false
def fS : Finset (BF 6) := (Finset.range 7).image fg

theorem frag_gate : ∀ i < 7, fg i = fun z => fop i (fU i z) (fV i z) := by decide
theorem frag_wires : ∀ i < 7, (Triv (fU i) ∨ ∃ j < i, fU i = fg j) ∧ (Triv (fV i) ∨ ∃ j < i, fV i = fg j) := by decide

/-- Exactly six of the seven gates are `LocalDegen` under the top tie (all but `g4`). -/
theorem frag_exact :
    (Finset.range 7).filter (fun i => LocalDegen (0 : Fin 3) fg fU fV i) = {1, 2, 3, 4, 5, 6} := by
  decide

/-- The meeting gate `g9 = g6 ∧ g7` is `LocalDegen` only through a merged-input twin. -/
theorem frag_g9_twin : norm (precomp (embAt 1 0) (fU 5)) = norm (precomp (embAt 1 0) (fV 5)) := by decide


/-! ### A meeting gate that is not `LocalDegen`: `G = (b0 ⊕ p) ∧ (h ∧ s)` -/

/-- 0 `A = b0 ⊕ p` (`b0 = x 3`, `p = x 1`), 1 `h = x 2 ∧ x 4`, 2 `B = h ∧ s` (`s = x 5`),
3 `G = A ∧ B`. -/
def mg : ℕ → BF 6
  | 0 => fun x => xor (x 3) (x 1)
  | 1 => fun x => x 2 && x 4
  | 2 => fun x => (x 2 && x 4) && x 5
  | 3 => fun x => xor (x 3) (x 1) && ((x 2 && x 4) && x 5)
  | _ => fun _ => false
def mU : ℕ → BF 6
  | 0 => fun x => x 3
  | 1 => fun x => x 2
  | 2 => mg 1
  | 3 => mg 0
  | _ => fun _ => false
def mV : ℕ → BF 6
  | 0 => fun x => x 1
  | 1 => fun x => x 4
  | 2 => fun x => x 5
  | 3 => mg 2
  | _ => fun _ => false

theorem meet_wires : ∀ i < 4, (Triv (mU i) ∨ ∃ j < i, mU i = mg j) ∧ (Triv (mV i) ∨ ∃ j < i, mV i = mg j) := by decide
theorem meet_gate : ∀ i < 4, mg i = fun z => (match i with | 0 => xor | _ => and) (mU i z) (mV i z) := by decide

/-- Only the masked reader `A` is `LocalDegen` under the top tie; the meeting gate `G` is not. -/
theorem meet_exact :
    (Finset.range 4).filter (fun i => LocalDegen (0 : Fin 3) mg mU mV i) = {0} := by decide

end SortVsCheck.AtomTests

#print axioms SortVsCheck.AtomTests.toy_kill
#print axioms SortVsCheck.AtomTests.frag_exact
#print axioms SortVsCheck.AtomTests.meet_exact
