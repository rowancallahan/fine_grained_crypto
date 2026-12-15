import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Hold
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.RetagStore
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.ChannelPlan
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood

section
/-! Truncate or zero-extend little-endian addresses. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring

variable (F : Type)
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-! Read both endpoints in the port table, then expand each dyadic level in parallel. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace Peers
variable {p q : ℕ}

end Peers

namespace Channels
variable {A D : Format}
variable (S : Channels A D)
variable (n : S.Levels → ℕ)
variable (R : S.Levels → Format)

end Channels
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! Parallel indirect reads with different numbers of rows and queries. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Peers
open Coloring
open Intervals

variable (F : Type)
variable [Field F]
variable {a b n t : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Peers
end

/-!
# Placing logical fragments in a packet buffer

A fragment specifies the contact, offset on the contact, length
and starting bank address. Group ranks determine the physical lane.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Fragments

open Coloring
variable {p w n t : ℕ}

abbrev Rank (w p : ℕ) := Format.pair (.addr w) (.addr p)
abbrev Entry (w p : ℕ) := Format.pair (.addr p) (Intervals.span w)
abbrev Item (w p : ℕ) := Format.pair (Rank w p) (Intervals.span w)
abbrev Input (w p n : ℕ) := Format.pair (.vec p (.addr w)) (.vec n (Entry w p))

private def shift (s : ℕ) (x : B t) := (fun y : B t => y + y)^[s] x

def adjust (s t : ℕ) (x : (Item w p).obj) : (Intervals.span t).obj :=
  (Intervals.shrink t x.2.1 + shift s (Intervals.shrink t x.1.2),
    if x.1.1.val = s then Intervals.shrink t x.2.2.1 else 0,
    Intervals.shrink t x.2.2.2)

variable (F : Type)
variable [Field F]
variable {b s : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Fragments
end

/-! Translating a lane's local ordinal into its global packet address. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links

open Coloring
variable {A D : Format}
variable {P : Bank A D}
variable {k d h p w : ℕ}
variable (L : P.Links k d)
variable (i : P.Level k d)
variable (host : P.Slot ↪ B h)
variable (hd : d ≤ 2 ^ p)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links
end

/-! # Uniform size allowance for a bank of controlled transfers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical
variable {A D : Format}

namespace Bank

end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Realizing a bounded number of payload contacts per host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open Transcript
open scoped Classical

def payloadBank (m V k m' V' k' : ℕ) : Bank (Fmt.payload m V k) (Fmt.payload m' V' k') where
  Slot := Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k'
  depth := Sum.elim (fun s => s.1.val) (fun s => s.1.val)
  atBit
    | .inl s, i => .inl ⟨s, i⟩
    | .inr s, i => .inr ⟨s, i⟩

variable {m V k m' V' k' d : ℕ}
variable {x : Payload m V k}
variable {y : Payload m' V' k'}

namespace Payload

namespace Traffic
variable (p : Traffic x y d)

end Traffic
end Payload
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Ordering a contact by destination offset

Given an assignment of destinations to contacts, use their relative
ranks to index packets. The source list for the same packet uses
exactly this order. Source and destination positions do not overlap between contacts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {m V k m' V' k' d : ℕ}
variable {x : Payload m V k}
variable {y : Payload m' V' k'}

namespace Contacts
variable {f : y.Bit → x.Bit}
variable (M : Contacts f d)

end Contacts
end Payload

namespace Scheme
variable {F : Type}
variable (S S' : Scheme F)
variable {r : S.format.obj}
variable {r' : S'.format.obj}
variable {V k V' k' d : ℕ}
variable (h : S.Fits r V k)
variable (h' : S'.Fits r' V' k')
variable (f : S'.exposed r' → S.exposed r)

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Logical endpoint addresses

An address contains the side, dyadic host level, ordinal in that
level and ordinal of the contact at its packet level. Both directions
of a contact are generated from a single forward peer index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ}

abbrev lengths (m p w : ℕ) := Format.pair (.vec m (.addr w)) (.vec m (.vec p (.addr w)))
abbrev input (m m' p w : ℕ) := Format.pair (.pair (lengths m p w) (lengths m' p w))
  (.vec (m + p) (.addr (m' + p)))

abbrev hostFmt (a b : ℕ) := Format.pair .bit (.pair (.addr b) (.addr a))
abbrev keyFmt (a b p : ℕ) := Bank.pairCode (hostFmt a b).width p
abbrev bits (k k' : ℕ) := Nat.clog 2 (max k k' + 1)

def hostCode (a b : ℕ) (side : Bool) (v : B w × B m) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Intervals.shrink b v.1, Intervals.shrink a v.2)

def address (a b : ℕ) (side : Bool) (x : (lengths m p w).obj) (i : B (m + p)) :
    (keyFmt a b p).obj :=
  let h := Match.rowIndex m p i
  (hostCode a b side (PackRank.assign x.1 h.1), (PackRank.lanes (x.2 h.1) h.2).2)

def slotCode (a b : ℕ) (side : Bool) (u : Transcript.Slot (2 ^ m) V k) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Fin.ofNat (2 ^ b) u.1.val, Fin.ofNat (2 ^ a) u.2.val)

private theorem slotCode_inj (a b : ℕ) (side : Bool) (hm : m ≤ a) (hk : k < 2 ^ b) :
    Function.Injective (slotCode (m := m) (V := V) (k := k) a b side) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have h := (Prod.mk.inj ((hostFmt a b).serial.injective he)).2
  have hi : i.val < 2 ^ b := (Nat.le_of_lt_succ i.isLt).trans_lt hk
  have hj : j.val < 2 ^ b := (Nat.le_of_lt_succ j.isLt).trans_lt hk
  have hij : i = j := by
    apply Fin.ext
    have hv := congrArg (fun z => z.1.val) h
    change i.val % 2 ^ b = j.val % 2 ^ b at hv
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
  subst j
  have hr : Transcript.seats (2 ^ m) V i.val ≤ 2 ^ a :=
    (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) hm)
  have hst : s = t := by
    apply Fin.ext
    have hv := congrArg (fun z => z.2.val) h
    change s.val % 2 ^ a = t.val % 2 ^ a at hv
    rwa [Nat.mod_eq_of_lt (s.isLt.trans_le hr), Nat.mod_eq_of_lt (t.isLt.trans_le hr)] at hv
  rw [hst]

def host (m V k m' V' k' : ℕ) :
    (payloadBank m V k m' V' k').Slot ↪ B (hostFmt (max m m') (bits k k')).width where
  toFun := Sum.elim (slotCode _ _ false) (slotCode _ _ true)
  inj' := by
    have h : max k k' < 2 ^ bits k k' := Nat.le_pow_clog (by decide : 1 < 2) (max k k' + 1)
    rintro (s|s) (t|t) he
    · exact congrArg Sum.inl (slotCode_inj _ _ _ (le_max_left _ _) ((le_max_left _ _).trans_lt h) he)
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he)).1 |>.elim
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he.symm)).1 |>.elim
    · exact congrArg Sum.inr (slotCode_inj _ _ _ (le_max_right _ _) ((le_max_right _ _).trans_lt h) he)

variable {x : Payload m V k}
variable {y : Payload m' V' k'}
variable (L : Payload.Traffic x y d)
variable (hd : d ≤ 2 ^ p)

abbrev P (m V k m' V' k' : ℕ) := payloadBank m V k m' V' k'
abbrev S (m V k m' V' k' d : ℕ) := (P m V k m' V' k').channels (max k k') d

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

/-! Local addresses and activity flags in parallel at every host and contact. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout

open Coloring
variable (F : Type)
variable [Field F]
variable {p m w a b t : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end
