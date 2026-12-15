def root3 : List (List Nat × List Nat × List Nat) :=
  kids 255 okT V3 [] [] (initC 255 okT V3 V3) []

theorem root3_eq : root3 =
  [([102], [150, 246, 144, 6, 96, 238, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], []),
   ([238], [30, 254, 16, 14, 224, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [102]),
   ([34], [210, 242, 208, 2, 32, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [238, 102]),
   ([68], [180, 244, 176, 4, 64, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [34, 238, 102]),
   ([136], [120, 248, 112, 8, 128, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [68, 34, 238, 102]),
   ([60], [150, 190, 130, 20, 40, 252, 12, 48, 192, 90, 250, 10, 80, 160], [136, 68, 34, 238, 102]),
   ([252], [86, 254, 2, 84, 168, 12, 48, 192, 90, 250, 10, 80, 160], [60, 136, 68, 34, 238, 102]),
   ([12], [166, 174, 162, 4, 8, 48, 192, 90, 250, 10, 80, 160], [252, 60, 136, 68, 34, 238, 102]),
   ([48], [154, 186, 138, 16, 32, 192, 90, 250, 10, 80, 160], [12, 252, 60, 136, 68, 34, 238, 102]),
   ([192], [106, 234, 42, 64, 128, 90, 250, 10, 80, 160], [48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([90], [150, 222, 132, 18, 72, 250, 10, 80, 160], [192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([250], [54, 254, 4, 50, 200, 10, 80, 160], [90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([10], [198, 206, 196, 2, 8, 80, 160], [250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([80], [156, 220, 140, 16, 64, 160], [10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([160], [108, 236, 76, 32, 128], [80, 10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102])] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_0 : enum 255 okT V3 chk3 5 [102] [150, 246, 144, 6, 96, 238, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_1 : enum 255 okT V3 chk3 5 [238] [30, 254, 16, 14, 224, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_2 : enum 255 okT V3 chk3 5 [34] [210, 242, 208, 2, 32, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_3 : enum 255 okT V3 chk3 5 [68] [180, 244, 176, 4, 64, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_4 : enum 255 okT V3 chk3 5 [136] [120, 248, 112, 8, 128, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_5 : enum 255 okT V3 chk3 5 [60] [150, 190, 130, 20, 40, 252, 12, 48, 192, 90, 250, 10, 80, 160] [136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_6 : enum 255 okT V3 chk3 5 [252] [86, 254, 2, 84, 168, 12, 48, 192, 90, 250, 10, 80, 160] [60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_7 : enum 255 okT V3 chk3 5 [12] [166, 174, 162, 4, 8, 48, 192, 90, 250, 10, 80, 160] [252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_8 : enum 255 okT V3 chk3 5 [48] [154, 186, 138, 16, 32, 192, 90, 250, 10, 80, 160] [12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_9 : enum 255 okT V3 chk3 5 [192] [106, 234, 42, 64, 128, 90, 250, 10, 80, 160] [48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_10 : enum 255 okT V3 chk3 5 [90] [150, 222, 132, 18, 72, 250, 10, 80, 160] [192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_11 : enum 255 okT V3 chk3 5 [250] [54, 254, 4, 50, 200, 10, 80, 160] [90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_12 : enum 255 okT V3 chk3 5 [10] [198, 206, 196, 2, 8, 80, 160] [250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_13 : enum 255 okT V3 chk3 5 [80] [156, 220, 140, 16, 64, 160] [10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_14 : enum 255 okT V3 chk3 5 [160] [108, 236, 76, 32, 128] [80, 10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

theorem hs3 : enum 255 okT V3 chk3 6 [] (initC 255 okT V3 V3) [] = true := by
  have hc : chk3 6 [] = none := by decide
  unfold enum
  rw [hc]
  show (root3.all (fun s => enum 255 okT V3 chk3 5 s.1 s.2.1 s.2.2)) = true
  rw [root3_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true, c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10, c3_11, c3_12, c3_13, c3_14]

set_option maxRecDepth 100000 in
theorem s4_0 : enum 65535 (allowed [128, 168, 192, 232, 252, 254]) V4 (chk4 [128, 168, 192, 232, 252, 254]) 7 [] (initC 65535 (allowed [128, 168, 192, 232, 252, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_1 : enum 65535 (allowed [128, 136, 224, 232, 238, 254]) V4 (chk4 [128, 136, 224, 232, 238, 254]) 7 [] (initC 65535 (allowed [128, 136, 224, 232, 238, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_2 : enum 65535 (allowed [128, 136, 232, 238, 248, 254]) V4 (chk4 [128, 136, 232, 238, 248, 254]) 7 [] (initC 65535 (allowed [128, 136, 232, 238, 248, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_3 : enum 65535 (allowed [128, 160, 200, 232, 250, 254]) V4 (chk4 [128, 160, 200, 232, 250, 254]) 7 [] (initC 65535 (allowed [128, 160, 200, 232, 250, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_4 : enum 65535 (allowed [128, 192, 232, 234, 252, 254]) V4 (chk4 [128, 192, 232, 234, 252, 254]) 7 [] (initC 65535 (allowed [128, 192, 232, 234, 252, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_5 : enum 65535 (allowed [128, 160, 232, 236, 250, 254]) V4 (chk4 [128, 160, 232, 236, 250, 254]) 7 [] (initC 65535 (allowed [128, 160, 232, 236, 250, 254]) V4 V4) [] = true := by
  decide +kernel

theorem hs4 : ∀ F ∈ Flist,
    enum 65535 (allowed F) V4 (chk4 F) 7 [] (initC 65535 (allowed F) V4 V4) [] = true := by
  intro F hF
  simp only [Flist, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s4_0, s4_1, s4_2, s4_3, s4_4, s4_5]

end Chain27

/-- **Four-input truth tables need at least eight classes.** -/
theorem four8 : Four8 := fun S hS h1 h2 h3 => Chain27.four8_aux Chain27.hs3 Chain27.hs4 S hS h1 h2 h3

end SortVsCheck
