/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Slope
public import QED.FourLoop.SetThree.Num.CtRed.Total

/-!
# The derivatives of the masters of the counterterms

The derivatives in the squared mass `T`, exactly in `d` and `T`, of twelve of the fourteen masters:
all except the labels `031302000` and `021303000` of the sector 26.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num.CtRed

/-- The derivative of a master in the squared mass. -/
theorem slope25_300030300 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745525237353) (-((3 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [0, 0, 3, 0, 3])])) / facs (d : ℂ)
  (t : ℂ) qM1J40)) t := slope_red h (k := 25) (j := 0) (κ' := 1745525237354) [3, 0, 0, 0, 3, 0, 3,
  0, 0] (by decide +kernel) (by unfold qM1J40; isFacs) (der40_00303 h)

/-- The derivative of a master in the squared mass. -/
theorem slope25_100230300 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745525245543) (-((1 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [0, 0, 3, 0, 3])])) / facs (d : ℂ)
  (t : ℂ) qM1J22)) t := slope_red h (k := 25) (j := 0) (κ' := 1745525245544) [1, 0, 0, 2, 3, 0, 3,
  0, 0] (by decide +kernel) (by unfold qM1J22; isFacs) (der22_00303 h)

/-- The derivative of a master in the squared mass. -/
theorem slope25_000330300 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745525249638) 0 t := slope_zero h [0, 0, 0, 3,
  3, 0, 3, 0, 0] (by decide +kernel)

/-- The derivative of a master in the squared mass. -/
theorem slope25_311001000 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745475757945) (-((3 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [1, 1, 0, 1, 0])])) / facs (d : ℂ)
  (t : ℂ) qM1J40)) t := slope_red h (k := 25) (j := 0) (κ' := 1745475757946) [3, 1, 1, 0, 0, 1, 0,
  0, 0] (by decide +kernel) (by unfold qM1J40; isFacs) (der40_11010 h)

/-- The derivative of a master in the squared mass. -/
theorem slope25_111201000 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745475766135) (-((1 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [1, 1, 0, 1, 0])])) / facs (d : ℂ)
  (t : ℂ) qM1J22)) t := slope_red h (k := 25) (j := 0) (κ' := 1745475766136) [1, 1, 1, 2, 0, 1, 0,
  0, 0] (by decide +kernel) (by unfold qM1J22; isFacs) (der22_11010 h)

/-- The derivative of a master in the squared mass. -/
theorem slope25_011301000 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745475770230) 0 t := slope_zero h [0, 1, 1, 3,
  0, 1, 0, 0, 0] (by decide +kernel)

/-- The derivative of a master in the squared mass. -/
theorem slope25_300022100 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745493714537) (-((3 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [0, 0, 2, 2, 1])])) / facs (d : ℂ)
  (t : ℂ) qM1J40)) t := slope_red h (k := 25) (j := 0) (κ' := 1745493714538) [3, 0, 0, 0, 2, 2, 1,
  0, 0] (by decide +kernel) (by unfold qM1J40; isFacs) (der40_00221 h)

/-- The derivative of a master in the squared mass. -/
theorem slope25_100222100 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745493722727) (-((1 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [0, 0, 2, 2, 1])])) / facs (d : ℂ)
  (t : ℂ) qM1J22)) t := slope_red h (k := 25) (j := 0) (κ' := 1745493722728) [1, 0, 0, 2, 2, 2, 1,
  0, 0] (by decide +kernel) (by unfold qM1J22; isFacs) (der22_00221 h)

/-- The derivative of a master in the squared mass. -/
theorem slope25_000322100 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1745493726822) 0 t := slope_zero h [0, 0, 0, 3,
  2, 2, 1, 0, 0] (by decide +kernel)

theorem pa26_000303300 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814247675494 1745525249638) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(3, 3), (5, 4), (6, 6)],
  [[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, -1], [0, 0, 1]],
  (1, 1), ([[1, 0, 0], [0, 1, -1], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def xL1_30021_000303300 : PolyXY := [(0, 2, -384), (1, 2, 128)]

/-- The coefficient of an equality of two labels. -/
def xL1_30021_030300300 : PolyXY := [(0, 2, 384), (0, 3, -384), (1, 2, -128), (1, 3, 64)]

theorem pa26_030303000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814197343894 1745525237353) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(1, 0), (3, 4), (5, 6)],
  [[0, 1, 0, 0], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [-1, 0, 1]],
  (1, 1), ([[0, 1, 0], [1, 0, 0], [-1, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def xL1_30021_030303000 : PolyXY := [(0, 2, -384), (0, 4, 512), (1, 2, 128), (1, 3, 256), (1, 4,
  -256), (2, 3, -64), (2, 4, 32)]

/-- The denominator of a reduction, as a list of factors. -/
def dS30021 : List PolyXY := [fc (2), fd 2, fd 4, fm, ft 0, ft 4]

/-- A reduced combination. -/
def rS30021 : CombL := [(1745525237353, [(0, 1, 96), (0, 2, -128), (1, 1, -80), (1, 2, 64), (2, 1,
  16), (2, 2, -8)]), (1745525249638, [(0, 0, 96), (1, 0, -32)]), (1814213072518, [(0, 0, -480),
  (0, 1, 480), (0, 2, -160), (1, 0, 616), (1, 1, -616), (1, 2, 192), (2, 0, -284), (2, 1, 284),
  (2, 2, -82), (3, 0, 56), (3, 1, -56), (3, 2, 15), (4, 0, -4), (4, 1, 4), (4, 2, -1)])]

/-- The relations used in an elimination, with their factors. -/
def zS30021 : List (List PolyXY × List (List PolyXY × CombL)) := [([xL1_30021_000303300], eqC
  1814247675494 1745525249638), ([xL1_30021_030300300], eqC 1814244529814 1745525237353),
  ([xL1_30021_030303000], eqC 1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def tS30021 : T := .nd 1814197343894 (.nd 1745525249638 (.nd 1745525237353 (.lf 1745525237353 0 0)
  (.lf 1745525249638 0 0)) (.lf 1814197343894 0 0)) (.nd 1814244529814 (.nd 1814213072518 (.lf
  1814213072518 0 0) (.lf 1814244529814 0 0)) (.lf 1814247675494 0 0))

theorem chkS30021 : checkI 18 5 tS30021 (([], (keys 26 (prodLabs pat25 [(fc 1, [0, 3])]
  yL1_30021))) :: (fc (-1) :: [fc (4), ft 0, ft 0], rS30021) :: flatC zS30021) = true :=
  by decide +kernel

theorem red30021 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dS30021 * prob.value d t
  1814213072534 = cmb (prob.value d t) (d : ℂ) (t : ℂ) rS30021 := reduce_sound (Z := zS30021) h
  chkS30021 (q := qL1_30021) (W' := 100) (D' := 6) (by rw [der30021 h]; simp [evL_fc])
  (List.forall_mem_cons.2 ⟨pa26_000303300 h, List.forall_mem_cons.2 ⟨pa26_030300300 h,
  List.forall_mem_cons.2 ⟨pa26_030303000 h, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)
  (by isFacs)

/-- The derivative of a master in the squared mass. -/
theorem slope26_020302100 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1814213072518) (-((2 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) rS30021 / facs (d : ℂ) (t : ℂ) dS30021)) t := slope_red h (k := 26) (j :=
  1) (κ' := 1814213072534) [0, 2, 0, 3, 0, 2, 1, 0, 0] (by decide +kernel)
  (by unfold dS30021; isFacs) (red30021 h)

/-- The coefficient of an equality of two labels. -/
def xL1_20121_000303300 : PolyXY := [(0, 1, 6144), (0, 2, -7168), (0, 3, 1408), (1, 1, -3584), (1,
  2, 3840), (1, 3, -736), (2, 1, 512), (2, 2, -512), (2, 3, 96)]

/-- The coefficient of an equality of two labels. -/
def xL1_20121_000322100 : PolyXY := [(0, 1, -24576), (0, 2, 22528), (0, 3, -4096), (1, 1, 26624),
  (1, 2, -23040), (1, 3, 4096), (2, 1, -10752), (2, 2, 8832), (2, 3, -1536), (3, 1, 1920), (3, 2,
  -1504), (3, 3, 256), (4, 1, -128), (4, 2, 96), (4, 3, -16)]

/-- The coefficient of an equality of two labels. -/
def xL1_20121_000330300 : PolyXY := [(0, 0, -3072), (0, 1, 3584), (0, 2, -1216), (0, 3, 128), (1,
  0, 1024), (1, 1, -1024), (1, 2, 320), (1, 3, -32)]

theorem pa26_000333000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814197540454 1745525249638) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(3, 3), (4, 4), (5, 6)],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1, 1]],
  (1, 1), ([[1, 0, 0], [0, 1, 0], [0, -1, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def xL1_20121_000333000 : PolyXY := [(0, 0, 3072), (0, 1, -3584), (0, 2, 1216), (0, 3, -128), (1,
  0, -1024), (1, 1, 1024), (1, 2, -320), (1, 3, 32)]

/-- The coefficient of an equality of two labels. -/
def xL1_20121_010320300 : PolyXY := [(0, 0, -6144), (0, 1, 7168), (0, 2, -2432), (0, 3, 256), (1,
  0, 3584), (1, 1, -3840), (1, 2, 1248), (1, 3, -128), (2, 0, -512), (2, 1, 512), (2, 2, -160),
  (2, 3, 16)]

theorem pa26_010323000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814197474934 1745525245543) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(1, 0), (3, 4), (4, 3), (5,
  6)], [[0, 1, 0, 0], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [-1, 0,
  1]], (1, 1), ([[0, 1, 0, 0], [1, 0, 0, 0], [-1, 0, 0, 1]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  0, 1]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def xL1_20121_010323000 : PolyXY := [(0, 0, 6144), (0, 1, 5120), (0, 2, -11904), (0, 3, 4608), (0,
  4, -512), (1, 0, -3584), (1, 1, -6400), (1, 2, 10016), (1, 3, -3584), (1, 4, 384), (2, 0, 512),
  (2, 1, 2304), (2, 2, -2784), (2, 3, 928), (2, 4, -96), (3, 1, -256), (3, 2, 256), (3, 3, -80),
  (3, 4, 8)]

/-- The coefficient of an equality of two labels. -/
def xL1_20121_030300300 : PolyXY := [(0, 1, 3072), (0, 2, -3584), (0, 3, 704), (1, 1, -1024), (1,
  2, 1024), (1, 3, -192)]

/-- The coefficient of an equality of two labels. -/
def xL1_20121_030303000 : PolyXY := [(0, 1, -3072), (0, 2, -2560), (0, 3, 6464), (0, 4, -1408),
  (1, 1, 1024), (1, 2, 2560), (1, 3, -3648), (1, 4, 736), (2, 2, -512), (2, 3, 512), (2, 4, -96)]

/-- The denominator of a reduction, as a list of factors. -/
def dS20121 : List PolyXY := [fc (-2), fd 3, fd 4, fm, ft 0, ft 4]

/-- A reduced combination. -/
def rS20121 : CombL := [(1745493726822, [(0, 0, 768), (0, 1, -512), (1, 0, -640), (1, 1, 384), (2,
  0, 176), (2, 1, -96), (3, 0, -16), (3, 1, 8)]), (1745525237353, [(0, 1, 192), (0, 2, -176), (1,
  1, -64), (1, 2, 48)]), (1745525245543, [(0, 0, -384), (0, 1, 352), (0, 2, -64), (1, 0, 224), (1,
  1, -184), (1, 2, 32), (2, 0, -32), (2, 1, 24), (2, 2, -4)]), (1745525249638, [(0, 0, -192), (0,
  1, 176), (1, 0, 64), (1, 1, -48)]), (1814213072518, [(0, 1, -96), (0, 2, 24), (1, 1, 104), (1,
  2, -26), (2, 1, -36), (2, 2, 9), (3, 1, 4), (3, 2, -1)]), (1814213138038, [(0, 0, 1152), (0, 1,
  -1632), (0, 2, 576), (1, 0, -1344), (1, 1, 1840), (1, 2, -624), (2, 0, 584), (2, 1, -774), (2,
  2, 252), (3, 0, -112), (3, 1, 144), (3, 2, -45), (4, 0, 8), (4, 1, -10), (4, 2, 3)])]

/-- The relations used in an elimination, with their factors. -/
def zS20121 : List (List PolyXY × List (List PolyXY × CombL)) := [([xL1_20121_000303300], eqC
  1814247675494 1745525249638), ([xL1_20121_000322100], eqC 1814213203558 1745493726822),
  ([xL1_20121_000330300], eqC 1814244726374 1745525249638), ([xL1_20121_000333000], eqC
  1814197540454 1745525249638), ([xL1_20121_010320300], eqC 1814244660854 1745525245543),
  ([xL1_20121_010323000], eqC 1814197474934 1745525245543), ([xL1_20121_030300300], eqC
  1814244529814 1745525237353), ([xL1_20121_030303000], eqC 1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def tS20121 : T := .nd 1814197540454 (.nd 1745525249638 (.nd 1745525237353 (.nd 1745493726822 (.lf
  1745493726822 0 0) (.lf 1745525237353 0 0)) (.nd 1745525245543 (.lf 1745525245543 0 0) (.lf
  1745525249638 0 0))) (.nd 1814197474934 (.nd 1814197343894 (.lf 1814197343894 0 0) (.lf
  1814197474934 0 0)) (.lf 1814197540454 0 0))) (.nd 1814244529814 (.nd 1814213138038 (.nd
  1814213072518 (.lf 1814213072518 0 0) (.lf 1814213138038 0 0)) (.nd 1814213203558 (.lf
  1814213203558 0 0) (.lf 1814244529814 0 0))) (.nd 1814244726374 (.nd 1814244660854 (.lf
  1814244660854 0 0) (.lf 1814244726374 0 0)) (.lf 1814247675494 0 0)))

theorem chkS20121 : checkI 23 6 tS20121 (([], (keys 26 (prodLabs pat25 [(fc 1, [0, 3])]
  yL1_20121))) :: (fc (-1) :: [fc (2), fd 4, ft 0, ft 4], rS20121) :: flatC zS20121) = true :=
  by decide +kernel

theorem red20121 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dS20121 * prob.value d t
  1814213138054 = cmb (prob.value d t) (d : ℂ) (t : ℂ) rS20121 := reduce_sound (Z := zS20121) h
  chkS20121 (q := qL1_20121) (W' := 100) (D' := 7) (by rw [der20121 h]; simp [evL_fc])
  (List.forall_mem_cons.2 ⟨pa26_000303300 h, List.forall_mem_cons.2 ⟨pa26_000322100 h,
  List.forall_mem_cons.2 ⟨pa26_000330300 h, List.forall_mem_cons.2 ⟨pa26_000333000 h,
  List.forall_mem_cons.2 ⟨pa26_010320300 h, List.forall_mem_cons.2 ⟨pa26_010323000 h,
  List.forall_mem_cons.2 ⟨pa26_030300300 h, List.forall_mem_cons.2 ⟨pa26_030303000 h,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by isFacs)

/-- The derivative of a master in the squared mass. -/
theorem slope26_010312100 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1814213138038) (-((1 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) rS20121 / facs (d : ℂ) (t : ℂ) dS20121)) t := slope_red h (k := 26) (j :=
  1) (κ' := 1814213138054) [0, 1, 0, 3, 1, 2, 1, 0, 0] (by decide +kernel)
  (by unfold dS20121; isFacs) (red20121 h)

/-- The derivative of a master in the squared mass. -/
theorem slope26_021302000 {d t : ℝ} (h :
  Gen d t) : HasDerivAt (fun t => prob.value d t 1814196295558) (-((2 : ℤ) : ℂ) * (cmb (prob.value
  d t) (d : ℂ) (t : ℂ) [(1814196295574, fc 1)] / facs (d : ℂ) (t : ℂ) [])) t := slope_red h (k :=
  26) (j := 1) (κ' := 1814196295574) [0, 2, 1, 3, 0, 2, 0, 0, 0] (by decide +kernel)
  (List.forall_mem_nil _) (by simp [evL_fc])

end QED.FourLoop.SetThree.Num.CtRed
