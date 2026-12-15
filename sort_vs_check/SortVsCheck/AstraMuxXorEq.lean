module

public import SortVsCheck.AstraMuxXor
public import SortVsCheck.CoreAnd

/-! # `MuxXorOpen` (k2) and `XorTightImpossible` (k8) are the same statement -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

theorem xorTight_of_muxXor {w : ℕ} (H : MuxXorOpen w) : XorTightImpossible w := by
  intro B hB S F hF hS hW i j k hij hik hjk hM hN
  have hb := muxResidual_base hB hF hS hW hij hik hjk
  have hd := Mask.Masked.drop_one (maskedOp_masked hM)
  exact H B hB S F hF hS hW i j k hij hik hjk hM (by omega) (by omega)

theorem muxXor_of_xorTight {w : ℕ} (H : XorTightImpossible w) : MuxXorOpen w := by
  intro B hB S F hF hS hW i j k hij hik hjk hM e1 e2
  exact H B hB S F hF hS hW i j k hij hik hjk hM (by omega)

end SortVsCheck
