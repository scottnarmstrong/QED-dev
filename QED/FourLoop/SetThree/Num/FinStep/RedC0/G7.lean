/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `6`, group 7

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the denominator for the master 50. -/
def denRed50 : Poly3 := [(3, 7, 0, 2801664), (4, 7, 0, -405504), (5, 7, 0, -774144), (6, 7, 0,
  101376), (7, 7, 0, 18432)]

theorem certRed50 : certOk lev 102 23 11 128 [4] RowsC0.G7.L011111200.box (RowsC0.G7.L011111200.q
    ++ denRed50) 2 (-1 * powSign [0, 1, 1, 1, 1, 1, 2, 0, 0]) 6 RowsC0.G7.L011111200.masters 2
    red50 = true := by
  decide +kernel

/-- The reduction of the master 50, `-1` times the label `[0, 1, 1, 1, 1, 1, 2, 0, 0]` of the
sector `6`. -/
theorem redHolds_50 (hL : LevHolds) : RedHolds 50 :=
  redHolds_of (b := 50) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed50 RowsC0.G7.L011111200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L011111200.q_low RowsC0.G7.L011111200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 51. -/
def denRed51 : Poly3 := [(3, 8, 0, 344064), (3, 9, 0, 180224), (4, 8, 0, 12288), (4, 9, 0, 28672),
  (5, 8, 0, -110592), (5, 9, 0, -63488), (6, 8, 0, -3072), (6, 9, 0, -7168), (7, 8, 0, 6144), (7,
  9, 0, 4608)]

theorem certRed51 : certOk lev 102 24 13 128 [5] RowsC0.G7.L011112100.box (RowsC0.G7.L011112100.q
    ++ denRed51) 3 (-1 * powSign [0, 1, 1, 1, 1, 2, 1, 0, 0]) 6 RowsC0.G7.L011112100.masters 2
    red51 = true := by
  decide +kernel

/-- The reduction of the master 51, `-1` times the label `[0, 1, 1, 1, 1, 2, 1, 0, 0]` of the
sector `6`. -/
theorem redHolds_51 (hL : LevHolds) : RedHolds 51 :=
  redHolds_of (b := 51) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed51 RowsC0.G7.L011112100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L011112100.q_low RowsC0.G7.L011112100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 66. -/
def denRed66 : Poly3 := [(4, 8, 0, -36238786560), (5, 8, 0, 64852328448), (6, 8, 0, -29293019136),
  (7, 8, 0, -19534970880), (8, 8, 0, 26695434240), (9, 8, 0, -9623273472), (10, 8, 0,
  -1052098560), (11, 8, 0, 2059517952), (12, 8, 0, -756301824), (13, 8, 0, 136673280), (14, 8, 0,
  -12469248), (15, 8, 0, 451584)]

theorem certRed66 : certOk lev 134 50 12 128 [4, 2, 0, 0, 3, 0, 0, 5] RowsC0.G7.L111111200.box
    (RowsC0.G7.L111111200.q ++ denRed66) 3 (1 * powSign [1, 1, 1, 1, 1, 1, 2, 0, 0]) 6
    RowsC0.G7.L111111200.masters 2 red66 = true := by
  decide +kernel

/-- The reduction of the master 66, `1` times the label `[1, 1, 1, 1, 1, 1, 2, 0, 0]` of the
sector `6`. -/
theorem redHolds_66 (hL : LevHolds) : RedHolds 66 :=
  redHolds_of (b := 66) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed66 RowsC0.G7.L111111200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L111111200.q_low RowsC0.G7.L111111200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 67. -/
def denRed67 : Poly3 := [(4, 8, 0, 14302576640), (4, 9, 0, 14772338688), (5, 8, 0, -32984006656),
  (5, 9, 0, -31314673664), (6, 8, 0, 29869735936), (6, 9, 0, 24043847680), (7, 8, 0,
  -10668998656), (7, 9, 0, -4203479040), (8, 8, 0, -2232844288), (8, 9, 0, -5372280832), (9, 8, 0,
  3764305920), (9, 9, 0, 3891085312), (10, 8, 0, -1549058048), (10, 9, 0, -870006784), (11, 8, 0,
  274358272), (11, 9, 0, -118530048), (12, 8, 0, -821248), (12, 9, 0, 109336576), (13, 8, 0,
  -8053760), (13, 9, 0, -25127936), (14, 8, 0, 1263616), (14, 9, 0, 2635776), (15, 8, 0, -64512),
  (15, 9, 0, -107520)]

theorem certRed67 : certOk lev 138 54 13 128 [5, 2, 0, 0, 3, 0, 0, 6] RowsC0.G7.L111112100.box
    (RowsC0.G7.L111112100.q ++ denRed67) 3 (1 * powSign [1, 1, 1, 1, 1, 2, 1, 0, 0]) 6
    RowsC0.G7.L111112100.masters 2 red67 = true := by
  decide +kernel

/-- The reduction of the master 67, `1` times the label `[1, 1, 1, 1, 1, 2, 1, 0, 0]` of the
sector `6`. -/
theorem redHolds_67 (hL : LevHolds) : RedHolds 67 :=
  redHolds_of (b := 67) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed67 RowsC0.G7.L111112100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L111112100.q_low RowsC0.G7.L111112100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 68. -/
def denRed68 : Poly3 := [(3, 8, 0, -34603008), (3, 9, 0, -25165824), (4, 8, 0, 42729472), (4, 9,
  0, 23068672), (5, 8, 0, -8060928), (5, 9, 0, 3670016), (6, 8, 0, -9814016), (6, 9, 0, -9043968),
  (7, 8, 0, 5144576), (7, 9, 0, 1966080), (8, 8, 0, -450560), (8, 9, 0, 638976), (9, 8, 0,
  -225280), (9, 9, 0, -319488), (10, 8, 0, 58368), (10, 9, 0, 45056), (11, 8, 0, -4096), (11, 9,
  0, -2048)]

theorem certRed68 : certOk lev 133 48 13 128 [5, 1, 0, 0, 3, 0, 0, 6] RowsC0.G7.L111121100.box
    (RowsC0.G7.L111121100.q ++ denRed68) 3 (1 * powSign [1, 1, 1, 1, 2, 1, 1, 0, 0]) 6
    RowsC0.G7.L111121100.masters 2 red68 = true := by
  decide +kernel

/-- The reduction of the master 68, `1` times the label `[1, 1, 1, 1, 2, 1, 1, 0, 0]` of the
sector `6`. -/
theorem redHolds_68 (hL : LevHolds) : RedHolds 68 :=
  redHolds_of (b := 68) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed68 RowsC0.G7.L111121100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L111121100.q_low RowsC0.G7.L111121100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 69. -/
def denRed69 : Poly3 := [(4, 8, 0, -7151288320), (4, 9, 0, -7386169344), (5, 8, 0, 12916359168),
  (5, 9, 0, 11964252160), (6, 8, 0, -8476688384), (6, 9, 0, -6039797760), (7, 8, 0, 1096155136),
  (7, 9, 0, -918159360), (8, 8, 0, 1664499712), (8, 9, 0, 2227060736), (9, 8, 0, -1049903104), (9,
  9, 0, -832012288), (10, 8, 0, 249577472), (10, 9, 0, 18997248), (11, 8, 0, -12390400), (11, 9,
  0, 68763648), (12, 8, 0, -5784576), (12, 9, 0, -20286464), (13, 8, 0, 1134592), (13, 9, 0,
  2420736), (14, 8, 0, -64512), (14, 9, 0, -107520)]

theorem certRed69 : certOk lev 137 53 13 128 [5, 2, 0, 0, 3, 0, 0, 6] RowsC0.G7.L111211100.box
    (RowsC0.G7.L111211100.q ++ denRed69) 3 (1 * powSign [1, 1, 1, 2, 1, 1, 1, 0, 0]) 6
    RowsC0.G7.L111211100.masters 2 red69 = true := by
  decide +kernel

/-- The reduction of the master 69, `1` times the label `[1, 1, 1, 2, 1, 1, 1, 0, 0]` of the
sector `6`. -/
theorem redHolds_69 (hL : LevHolds) : RedHolds 69 :=
  redHolds_of (b := 69) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed69 RowsC0.G7.L111211100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L111211100.q_low RowsC0.G7.L111211100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 66. -/
def denSlope66 : Poly3 := [(5, 8, 0, 144955146240), (6, 8, 0, -295648100352), (7, 8, 0,
  182024404992), (8, 8, 0, 48846864384), (9, 8, 0, -126316707840), (10, 8, 0, 65188528128), (11,
  8, 0, -5414879232), (12, 8, 0, -9290170368), (13, 8, 0, 5084725248), (14, 8, 0, -1302994944),
  (15, 8, 0, 186550272), (16, 8, 0, -14275584), (17, 8, 0, 451584)]

theorem certSlope66 : certOk lev 140 57 12 128 [4, 3, 0, 0, 4, 0, 0, 5] RowsC0.G7.L211111200.box
    (RowsC0.G7.L211111200.q ++ denSlope66) 3 (-1 * powSign [2, 1, 1, 1, 1, 1, 2, 0, 0]) 6
    RowsC0.G7.L211111200.masters 2 slope66 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 66, `-1` times the label `[2, 1, 1, 1, 1, 1, 2,
0, 0]` of the sector `6`. -/
theorem slopeHolds_66 (hL : LevHolds) : SlopeHolds 66 :=
  slopeHolds_of (a := 66) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope66 RowsC0.G7.L211111200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L211111200.q_low RowsC0.G7.L211111200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 67. -/
def denSlope67 : Poly3 := [(5, 8, 0, 129050345472), (5, 9, 0, 692160823296), (6, 8, 0,
  -428070666240), (6, 9, 0, -1736240529408), (7, 8, 0, 611403694080), (7, 9, 0, 1754636746752),
  (8, 8, 0, -468184989696), (8, 9, 0, -775484866560), (9, 8, 0, 175283896320), (9, 9, 0,
  -36218339328), (10, 8, 0, 10599333888), (10, 9, 0, 218420477952), (11, 8, 0, -48182525952), (11,
  9, 0, -111758180352), (12, 8, 0, 26895015936), (12, 9, 0, 25006080000), (13, 8, 0, -8251736064),
  (13, 9, 0, -831160320), (14, 8, 0, 1557270528), (14, 9, 0, -912089088), (15, 8, 0, -177702912),
  (15, 9, 0, 224987136), (16, 8, 0, 11014656), (16, 9, 0, -22892544), (17, 8, 0, -271872), (17, 9,
  0, 903168)]

theorem certSlope67 : certOk lev 143 60 13 128 [5, 3, 0, 0, 4, 0, 0, 6] RowsC0.G7.L211112100.box
    (RowsC0.G7.L211112100.q ++ denSlope67) 3 (-1 * powSign [2, 1, 1, 1, 1, 2, 1, 0, 0]) 6
    RowsC0.G7.L211112100.masters 2 slope67 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 67, `-1` times the label `[2, 1, 1, 1, 1, 2, 1,
0, 0]` of the sector `6`. -/
theorem slopeHolds_67 (hL : LevHolds) : SlopeHolds 67 :=
  slopeHolds_of (a := 67) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope67 RowsC0.G7.L211112100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L211112100.q_low RowsC0.G7.L211112100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 68. -/
def denSlope68 : Poly3 := [(4, 8, 0, 1107296256), (4, 9, 0, 352321536), (5, 8, 0, -2038431744),
  (5, 9, 0, -616562688), (6, 8, 0, 1291845632), (6, 9, 0, 333447168), (7, 8, 0, -39845888), (7, 9,
  0, 59244544), (8, 8, 0, -384172032), (8, 9, 0, -148307968), (9, 8, 0, 205422592), (9, 9, 0,
  60309504), (10, 8, 0, -29048832), (10, 9, 0, -507904), (11, 8, 0, -11972608), (11, 9, 0,
  -7372800), (12, 8, 0, 6285312), (12, 9, 0, 2670592), (13, 8, 0, -1242112), (13, 9, 0, -439296),
  (14, 8, 0, 119296), (14, 9, 0, 34816), (15, 8, 0, -4608), (15, 9, 0, -1024)]

theorem certSlope68 : certOk lev 139 55 13 128 [5, 2, 0, 0, 4, 0, 0, 6] RowsC0.G7.L211121100.box
    (RowsC0.G7.L211121100.q ++ denSlope68) 3 (-1 * powSign [2, 1, 1, 1, 2, 1, 1, 0, 0]) 6
    RowsC0.G7.L211121100.masters 2 slope68 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 68, `-1` times the label `[2, 1, 1, 1, 2, 1, 1,
0, 0]` of the sector `6`. -/
theorem slopeHolds_68 (hL : LevHolds) : SlopeHolds 68 :=
  slopeHolds_of (a := 68) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope68 RowsC0.G7.L211121100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L211121100.q_low RowsC0.G7.L211121100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 69. -/
def denSlope69 : Poly3 := [(5, 8, 0, 129050345472), (5, 9, 0, 692160823296), (6, 8, 0,
  -428070666240), (6, 9, 0, -1736240529408), (7, 8, 0, 611403694080), (7, 9, 0, 1754636746752),
  (8, 8, 0, -468184989696), (8, 9, 0, -775484866560), (9, 8, 0, 175283896320), (9, 9, 0,
  -36218339328), (10, 8, 0, 10599333888), (10, 9, 0, 218420477952), (11, 8, 0, -48182525952), (11,
  9, 0, -111758180352), (12, 8, 0, 26895015936), (12, 9, 0, 25006080000), (13, 8, 0, -8251736064),
  (13, 9, 0, -831160320), (14, 8, 0, 1557270528), (14, 9, 0, -912089088), (15, 8, 0, -177702912),
  (15, 9, 0, 224987136), (16, 8, 0, 11014656), (16, 9, 0, -22892544), (17, 8, 0, -271872), (17, 9,
  0, 903168)]

theorem certSlope69 : certOk lev 143 60 13 128 [5, 3, 0, 0, 4, 0, 0, 6] RowsC0.G7.L211211100.box
    (RowsC0.G7.L211211100.q ++ denSlope69) 3 (-1 * powSign [2, 1, 1, 2, 1, 1, 1, 0, 0]) 6
    RowsC0.G7.L211211100.masters 2 slope69 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 69, `-1` times the label `[2, 1, 1, 2, 1, 1, 1,
0, 0]` of the sector `6`. -/
theorem slopeHolds_69 (hL : LevHolds) : SlopeHolds 69 :=
  slopeHolds_of (a := 69) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope69 RowsC0.G7.L211211100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L211211100.q_low RowsC0.G7.L211211100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope70 : certOk lev 140 55 10 128 [3, 3, 0, 0, 4, 0, 0, 5] RowsC0.G7.L311111100.box
    RowsC0.G7.L311111100.q 2 (-2 * powSign [3, 1, 1, 1, 1, 1, 1, 0, 0]) 6
    RowsC0.G7.L311111100.masters 2 slope70 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 70, `-2` times the label `[3, 1, 1, 1, 1, 1, 1,
0, 0]` of the sector `6`. -/
theorem slopeHolds_70 (hL : LevHolds) : SlopeHolds 70 :=
  slopeHolds_of (a := 70) (c := -2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope70 RowsC0.G7.L311111100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G7.L311111100.q_low RowsC0.G7.L311111100.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
