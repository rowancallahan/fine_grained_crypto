
/-! ### Concrete data -/

theorem cfg3 : TabCfg 3 V3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bitsOf; decide +kernel
  · intro v hv
    simp only [V3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨1, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨2, by unfold Rep bitsOf; decide +kernel⟩
  · intro i
    fin_cases i
    · exact ⟨170, by simp [V3], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨204, by simp [V3], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨240, by simp [V3], by unfold Rep bitsOf; decide +kernel⟩

theorem cfg4 : TabCfg 4 V4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bitsOf; decide +kernel
  · intro v hv
    simp only [V4, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨1, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨2, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨3, by unfold Rep bitsOf; decide +kernel⟩
  · intro i
    fin_cases i
    · exact ⟨43690, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨52428, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨61680, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨65280, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩

theorem MM3 : MM 3 = 255 := by decide
theorem MM4 : MM 4 = 65535 := by decide

theorem rep_min : Rep fourInputMin 34944 := by
  unfold Rep bitsOf fourInputMin; decide +kernel
theorem rep_mid : Rep fourInputMid 61160 := by
  unfold Rep bitsOf fourInputMid; decide +kernel
theorem rep_max : Rep fourInputMax 61694 := by
  unfold Rep bitsOf fourInputMax; decide +kernel

end Chain27
end SortVsCheck
