/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertExtra

/-!
# Reductions of masters from the certificates of the sector `7`, group 5

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the denominator for the master 84. -/
def denRed84 : Poly3 := [(6, 8, 0, 164302599518945280), (7, 8, 0, -830905859142844416), (8, 8, 0,
  1553765863130136576), (9, 8, 0, -1114190860699828224), (10, 8, 0, -417331892535164928), (11, 8,
  0, 1487791721671557120), (12, 8, 0, -1320077465531449344), (13, 8, 0, 579275623369801728), (14,
  8, 0, -57338049847099392), (15, 8, 0, -93902368294305792), (16, 8, 0, 70023027555827712), (17,
  8, 0, -27113612179931136), (18, 8, 0, 6607100234170368), (19, 8, 0, -963953021288448), (20, 8,
  0, 50924427411456), (21, 8, 0, 9134317043712), (22, 8, 0, -2101436448768), (23, 8, 0,
  173979795456), (24, 8, 0, -5516328960)]

/-- Terms of higher order in `d - 4` of the coefficients for the master 84. -/
def extraRed84 : List (ℕ × Poly3) := [(508809410424, [(5, 8, 0, 112203864534417408), (6, 8, 0,
  -937281309175185408), (7, 8, 0, 2240113202304122880), (8, 8, 0, -2004743406999306240), (9, 8, 0,
  -257521269086355456), (10, 8, 0, 2151138986343530496), (11, 8, 0, -2088129268675510272), (12, 8,
  0, 973766588790472704), (13, 8, 0, -128534164549926912), (14, 8, 0, -136731860130594816), (15,
  8, 0, 110498141854236672), (16, 8, 0, -44361707354062848), (17, 8, 0, 11214450999558144), (18,
  8, 0, -1784481021591552), (19, 8, 0, 155693740032000), (20, 8, 0, -2851036102656), (21, 8, 0,
  -651120574464), (22, 8, 0, 40582840320)])]

theorem certRed84 : certOkX lev 189 73 13 36864 [5, 3, 0, 2, 4, 0, 0, 6, 0, 0, 0, 0, 0, 1]
    RowsC1.G5.L111111210.box (RowsC1.G5.L111111210.q ++ denRed84) 4 (-1 * powSign [1, 1, 1, 1, 1,
    1, 2, 1, 0]) 7 RowsC1.G5.L111111210.masters extraRed84 1 red84 = true := by
  decide +kernel

/-- The reduction of the master 84, `-1` times the label `[1, 1, 1, 1, 1, 1, 2, 1, 0]` of the
sector `7`. -/
theorem redHolds_84 (hL : LevHolds) : RedHolds 84 :=
  redHolds_of (b := 84) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_extra (p := 3) (w := 1) certRed84 RowsC1.G5.L111111210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G5.L111111210.q_low RowsC1.G5.L111111210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num)
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 84. -/
def denSlope84 : Poly3 := [(7, 8, 0, -657210398075781120), (8, 8, 0, 4145136434166104064), (9, 8,
  0, -10533895347753713664), (10, 8, 0, 13056498617592840192), (11, 8, 0, -5455392596488617984),
  (12, 8, 0, -6923635488662224896), (13, 8, 0, 13136600363018747904), (14, 8, 0,
  -10405281542808010752), (15, 8, 0, 4445807781768855552), (16, 8, 0, -490356399428075520), (17,
  8, 0, -692265901847740416), (18, 8, 0, 552471954793168896), (19, 8, 0, -232019489392164864),
  (20, 8, 0, 64004925435936768), (21, 8, 0, -11630563050258432), (22, 8, 0, 1182037890170880),
  (23, 8, 0, 3152903602176), (24, 8, 0, -20337418469376), (25, 8, 0, 2993400741888), (26, 8, 0,
  -201561440256), (27, 8, 0, 5516328960)]

/-- Terms of higher order in `d - 4` of the coefficients for the derivative of the master 84. -/
def extraSlope84 : List (ℕ × Poly3) := [(508809410424, [(5, 8, 0, 679993636212965376), (6, 8, 0,
  -4774624798326128640), (7, 8, 0, 13604328007652081664), (8, 8, 0, -19448107972662657024), (9, 8,
  0, 11495358148714168320), (10, 8, 0, 6634720119836639232), (11, 8, 0, -18809231247358820352),
  (12, 8, 0, 17140765778019090432), (13, 8, 0, -8369268609389690880), (14, 8, 0,
  1507279847974502400), (15, 8, 0, 950602139229487104), (16, 8, 0, -933569323667030016), (17, 8,
  0, 424337321399943168), (18, 8, 0, -123752151809851392), (19, 8, 0, 23778705336238080), (20, 8,
  0, -2727950942011392), (21, 8, 0, 104288951402496), (22, 8, 0, 16353601781760), (23, 8, 0,
  -2390747774976), (24, 8, 0, 97975664640)])]

theorem certSlope84 : certOkX lev 200 80 13 36864 [5, 4, 0, 2, 5, 0, 0, 6, 0, 0, 0, 0, 0, 1]
    RowsC1.G5.L121111210.box (RowsC1.G5.L121111210.q ++ denSlope84) 4 (1 * powSign [1, 2, 1, 1, 1,
    1, 2, 1, 0]) 7 RowsC1.G5.L121111210.masters extraSlope84 1 slope84 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 84, `1` times the label `[1, 2, 1, 1, 1, 1, 2,
1, 0]` of the sector `7`. -/
theorem slopeHolds_84 (hL : LevHolds) : SlopeHolds 84 :=
  slopeHolds_of (a := 84) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_extra (p := 3) (w := 1) certSlope84 RowsC1.G5.L121111210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G5.L121111210.q_low RowsC1.G5.L121111210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num)
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)))

theorem certSlope90 : certOk lev 204 87 14 18432 [5, 5, 0, 3, 5, 0, 0, 6, 0, 0, 0, 0, 0, 2]
    RowsC1.G5.L131111110.box RowsC1.G5.L131111110.q 4 (-2 * powSign [1, 3, 1, 1, 1, 1, 1, 1, 0]) 7
    RowsC1.G5.L131111110.masters 2 slope90 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 90, `-2` times the label `[1, 3, 1, 1, 1, 1, 1,
1, 0]` of the sector `7`. -/
theorem slopeHolds_90 (hL : LevHolds) : SlopeHolds 90 :=
  slopeHolds_of (a := 90) (c := -2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope90 RowsC1.G5.L131111110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G5.L131111110.q_low RowsC1.G5.L131111110.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
