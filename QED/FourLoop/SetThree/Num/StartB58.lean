/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartSpecial
public import QED.FourLoop.SetThree.Num.StartRed.B58
import QED.ThreeLoopD.SetDMastersI5Final
import QED.ThreeLoopD.SetDMastersI9RemKuWire
import QED.ThreeLoopD.SetDMastersI12Final
import QED.ThreeLoopD.SetDMastersI15Final

/-!
# One integral on the mass shell at `d = 4`

The label `[0, 1, 1, 1, 0, 3, 1, 1, 0]` of the sector 6 has only massless photons. It is reduced to
seven of the eleven masters, and it tends to `π² log 2 / 8 + ζ(3) / 16` for `d → 4`.
-/

@[expose] public section

open Filter Topology Set
open QED.DimReg QED.DimReg.GaussCert QED.ThreeLoopD QED.ThreeLoopE QED.Polylog
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

noncomputable section

/-- The label as a label of the first sector of `shell`. -/
theorem value_b58 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 440093013878 = shell.value d t 27759441527 :=
  value_perm (r := ⟨27, 0, [(1, 1), (2, 0), (3, 7), (5, 5), (6, 4), (7, 3)],
  [[0, 0, 1, 0], [0, 1, 0, 0],
  [1, 0, 0, 0], [0, 0, 0, 1]], [[0, 0, 1], [0, 1, 0], [1, 0, 0]], (1, -1), ([[0, 0, 1, 0, 0, 0],
  [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]],
  [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I5` with a remainder of the order `1`. -/
theorem laurentI5 : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI5 ε = ((1/6) *
    ε ^ 0 + (3/2) * ε ^ 1 + (55/6 - (Real.pi : ℂ) ^ 2/3) * ε ^ 2 + (-4 * (Real.pi : ℂ) ^ 4/45 - 7
    * (Real.pi : ℂ) ^ 2/3 - 14 * (zeta3 : ℂ)/3 + 95/2) * ε ^ 3 + ε ^ 4 * r ε) / ε ^ 3 := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI5
  have := hR.continuousAt
  refine ⟨fun ε => (2 * laportaC1 - 2 * (Real.pi : ℂ) ^ 4/9 - 29 * (Real.pi : ℂ) ^ 2/3 - 44 *
    (zeta3 : ℂ) + 1351/6) + ε ^ 1 * R ε, by fun_prop, ?_⟩
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI5]
  field_simp
  ring

/-- The master `I9` with a remainder of the order `1`. -/
theorem laurentI9 : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI9 ε = ((-2/3)
    * ε ^ 0 + (-10/3) * ε ^ 1 + (-(Real.pi : ℂ) ^ 2/3 - 26/3) * ε ^ 2 + (-11 * (Real.pi : ℂ) ^
    2/3 - 16 * (zeta3 : ℂ)/3 - 2) * ε ^ 3 + ε ^ 4 * r ε) / ε ^ 3 := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI9
  have := hR.continuousAt
  refine ⟨fun ε => (16 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 - 13 * (Real.pi : ℂ) ^ 4/45 - 73 *
    (Real.pi : ℂ) ^ 2/3 - 248 * (zeta3 : ℂ)/3 + 398/3) + ε ^ 1 * R ε, by fun_prop, ?_⟩
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI9]
  field_simp
  ring

/-- The master `I12` with a remainder of the order `2`. -/
theorem laurentI12 : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI12 ε = ((1) *
    ε ^ 0 + (7/2) * ε ^ 1 + (253/36) * ε ^ 2 + (2501/216) * ε ^ 3 + (59437/1296 - 64 * (Real.pi :
    ℂ) ^ 2/9) * ε ^ 4 + ε ^ 5 * r ε) / ε ^ 3 := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI12
  have := hR.continuousAt
  refine ⟨fun ε => (256 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2/3 - 2272 * (Real.pi : ℂ) ^ 2/27 -
    1792 * (zeta3 : ℂ)/9 + 2831381/7776) + ε ^ 1 * R ε, by fun_prop, ?_⟩
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI12]
  field_simp
  ring

/-- The master `I14` with a remainder of the order `1`. -/
theorem laurentI14 : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI14 ε = ((1/3)
    * ε ^ 0 + (7/6) * ε ^ 1 + (25/12) * ε ^ 2 + (8 * (zeta3 : ℂ)/3 - 5/24) * ε ^ 3 + ε ^ 4 * r ε)
    / ε ^ 3 := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI14
  have := hR.continuousAt
  refine ⟨fun ε => (-2 * (Real.pi : ℂ) ^ 4/15 + 28 * (zeta3 : ℂ)/3 - 959/48) + (-7 * (Real.pi :
    ℂ) ^ 4/15 + 50 * (zeta3 : ℂ)/3 + 48 * (zeta5 : ℂ) - 10493/96) * ε ^ 1 + ε ^ 2 * R ε, by
    fun_prop, ?_⟩
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI14]
  field_simp
  ring

/-- The master `I15` with a remainder of the order `2`. -/
theorem laurentI15 : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI15 ε = ((3/2)
    * ε ^ 0 + (23/4) * ε ^ 1 + (105/8) * ε ^ 2 + (4 * (Real.pi : ℂ) ^ 2/3 + 275/16) * ε ^ 3 + (-8
    * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 + 10 * (Real.pi : ℂ) ^ 2 + 28 * (zeta3 : ℂ) - 567/32)
    * ε ^ 4 + ε ^ 5 * r ε) / ε ^ 3 := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI15
  have := hR.continuousAt
  refine ⟨fun ε => (8 * (Real.log 2 : ℂ) ^ 4 + 16 * (Real.log 2 : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 - 60
    * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 + 192 * (Li 4 (1 / 2) : ℂ) - 62 * (Real.pi : ℂ) ^ 4/45
    + 145 * (Real.pi : ℂ) ^ 2/3 + 210 * (zeta3 : ℂ) - 14917/64) + ε ^ 1 * R ε, by fun_prop, ?_⟩
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI15]
  field_simp
  ring

/-- The master `I16` with a remainder of the order `1`. -/
theorem laurentI16 : ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ ε : ℂ in 𝓝[≠] 0, setDMasterI16 ε = ((1/2)
    * ε ^ 0 + (7/4) * ε ^ 1 + ((Real.pi : ℂ) ^ 2/3 + 25/8) * ε ^ 2 + (7 * (Real.pi : ℂ) ^ 2/6 + 4
    * (zeta3 : ℂ) - 5/16) * ε ^ 3 + ε ^ 4 * r ε) / ε ^ 3 := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI16
  have := hR.continuousAt
  refine ⟨fun ε => (16 * (Real.pi : ℂ) ^ 4/45 + 25 * (Real.pi : ℂ) ^ 2/12 + 14 * (zeta3 : ℂ) -
    959/32) + ε ^ 1 * R ε, by fun_prop, ?_⟩
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, _⟩
  rw [e1, setDLaurentI16]
  field_simp
  ring

/-- The numerator after the poles cancel. -/
def b58Poly (r5 r9 r12 r14 r15 r16 ε : ℂ) : ℂ := (-414720 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2
  - 207360 * (zeta3 : ℂ)) * ε ^ 0 + (7257600 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 - 221184 *
  (Real.pi : ℂ) ^ 4 - 3415680 * (Real.pi : ℂ) ^ 2 + 38880 * r12 - 414720 * r14 + 51840 * r15 -
  414720 * r16 - 207360 * r9 - 10195200 * (zeta3 : ℂ) + 4721225) * ε ^ 1 + (-42716160 * (Real.log
  2 : ℂ) * (Real.pi : ℂ) ^ 2 + 1990656 * (Real.pi : ℂ) ^ 4 + 34957440 * (Real.pi : ℂ) ^ 2 -
  693360 * r12 + 4250880 * r14 - 907200 * r15 + 6635520 * r16 + 2488320 * r5 + 2073600 * r9 +
  124899840 * (zeta3 : ℂ) - 448280205) * ε ^ 2 + (140382720 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^
  2 - 4866048 * (Real.pi : ℂ) ^ 4 - 151211520 * (Real.pi : ℂ) ^ 2 + 5618160 * r12 - 17366400 *
  r14 + 5339520 * r15 - 36184320 * r16 - 22394880 * r5 - 11612160 * r9 - 594743040 * (zeta3 : ℂ)
  + 2364876950) * ε ^ 3 + (-387348480 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 - 2654208 * (Real.pi
  : ℂ) ^ 4 + 396610560 * (Real.pi : ℂ) ^ 2 - 23846400 * r12 + 36132480 * r14 - 17547840 * r15 +
  84706560 * r16 + 54743040 * r5 + 53084160 * r9 + 1600680960 * (zeta3 : ℂ) - 1165563900) * ε ^ 4
  + (800409600 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 + 23003136 * (Real.pi : ℂ) ^ 4 - 702443520
  * (Real.pi : ℂ) ^ 2 + 52643520 * r12 - 40227840 * r14 + 48418560 * r15 - 85017600 * r16 +
  29859840 * r5 - 155934720 * r9 - 2670935040 * (zeta3 : ℂ) - 8689639240) * ε ^ 5 + (-875888640 *
  (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 - 21233664 * (Real.pi : ℂ) ^ 4 + 802068480 * (Real.pi : ℂ)
  ^ 2 - 56816640 * r12 + 22602240 * r14 - 100051200 * r15 + 25297920 * r16 - 258785280 * r5 +
  232243200 * r9 + 2665267200 * (zeta3 : ℂ) + 9985992000) * ε ^ 6 + (358318080 * (Real.log 2 : ℂ)
  * (Real.pi : ℂ) ^ 2 - 447897600 * (Real.pi : ℂ) ^ 2 + 23639040 * r12 - 4976640 * r14 +
  109486080 * r15 + 4976640 * r16 + 238878720 * r5 - 132710400 * r9 - 1254113280 * (zeta3 : ℂ) +
  793618560) * ε ^ 7 + (-44789760 * r15) * ε ^ 8

/-- The combination of the masters in the reduction. -/
def b58Num (ε : ℂ) : ℂ :=
  -3 * (2 * (4 - 2 * ε) - 7) * ((4 - 2 * ε) - 2) ^ 3 * (20 * (4 - 2 * ε) ^ 3 - 179 * (4 - 2 * ε)
    ^ 2 + 507 * (4 - 2 * ε) - 438) * (1 / (ε * (ε - 1)) ^ 3) + 8 * ((4 - 2 * ε) - 4) * ((4 - 2 *
    ε) - 3) * ((4 - 2 * ε) - 2) * (2 * (4 - 2 * ε) - 7) * (3 * (4 - 2 * ε) - 8) * ((4 - 2 * ε) ^
    2 - 23 * (4 - 2 * ε) + 72) * setDMasterI16 ε - 4 * ((4 - 2 * ε) - 4) * ((4 - 2 * ε) - 2) * (3
    * (4 - 2 * ε) - 8) * ((4 - 2 * ε) - 3) ^ 2 * (4 * (4 - 2 * ε) ^ 2 - 17 * (4 - 2 * ε) + 12) *
    setDMasterI14 ε - 2 * ((4 - 2 * ε) - 3) * (2 * (4 - 2 * ε) - 7) * (2 * (4 - 2 * ε) - 5) * (3
    * (4 - 2 * ε) - 8) * (19 * (4 - 2 * ε) ^ 2 - 143 * (4 - 2 * ε) + 270) * setDMasterI12 ε - 4 *
    ((4 - 2 * ε) - 3) * ((4 - 2 * ε) - 2) * (2 * (4 - 2 * ε) - 7) * (3 * (4 - 2 * ε) - 8) * (18 *
    (4 - 2 * ε) ^ 3 - 215 * (4 - 2 * ε) ^ 2 + 865 * (4 - 2 * ε) - 1170) * setDMasterI15 ε - 128 *
    ((4 - 2 * ε) - 4) * (2 * (4 - 2 * ε) - 7) * ((4 - 2 * ε) - 3) ^ 3 * (5 * (4 - 2 * ε) ^ 2 - 40
    * (4 - 2 * ε) + 81) * setDMasterI9 ε + 384 * ((4 - 2 * ε) - 5) * (2 * (4 - 2 * ε) - 7) * (3 *
    (4 - 2 * ε) - 10) * ((4 - 2 * ε) - 4) ^ 2 * ((4 - 2 * ε) - 3) ^ 2 * setDMasterI5 ε

/-- The combination of the masters that gives the integral. -/
def b58Of (ε : ℂ) : ℂ :=
  b58Num ε / (2048 * ((4 - 2 * ε) - 4) * (2 * (4 - 2 * ε) - 9) * (2 * (4 - 2 * ε) - 7) * ((4 - 2
    * ε) - 3) ^ 2)

theorem tendsto_b58Of : Tendsto b58Of (𝓝[≠] 0)
    (𝓝 ((Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 8 + (zeta3 : ℂ) / 16)) := by
  obtain ⟨R5, hR5, h5⟩ := laurentI5
  obtain ⟨R9, hR9, h9⟩ := laurentI9
  obtain ⟨R12, hR12, h12⟩ := laurentI12
  obtain ⟨R14, hR14, h14⟩ := laurentI14
  obtain ⟨R15, hR15, h15⟩ := laurentI15
  obtain ⟨R16, hR16, h16⟩ := laurentI16
  have h1 : ContinuousAt (fun ε => b58Poly (R5 ε) (R9 ε) (R12 ε) (R14 ε) (R15 ε) (R16 ε) ε /
      (3317760 * (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1))) 0 := by
    unfold b58Poly
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h3 : b58Poly (R5 0) (R9 0) (R12 0) (R14 0) (R15 0) (R16 0) 0 /
      (3317760 * (2 * 0 - 1) ^ 2 * (4 * 0 - 1) * (4 * 0 + 1)) =
      (Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 8 + (zeta3 : ℂ) / 16 := by
    unfold b58Poly
    ring
  rw [h3] at h2
  have h4 : ∀ᶠ ε : ℂ in 𝓝 0, 2 * ε - 1 ≠ 0 ∧ 4 * ε - 1 ≠ 0 ∧ 4 * ε + 1 ≠ 0 := by
    refine (ContinuousAt.eventually_ne (by fun_prop) (by norm_num)).and
      ((ContinuousAt.eventually_ne (by fun_prop) (by norm_num)).and
        (ContinuousAt.eventually_ne (by fun_prop) (by norm_num)))
  refine h2.congr' ?_
  filter_upwards [h5, h9, h12, h14, h15, h16, eventually_den,
    h4.filter_mono nhdsWithin_le_nhds] with ε e5 e9 e12 e14 e15 e16 ⟨e2, e3, _⟩ ⟨e4, e6, e7⟩
  have e8 : ε * b58Poly (R5 ε) (R9 ε) (R12 ε) (R14 ε) (R15 ε) (R16 ε) ε = -(810 * b58Num ε) := by
    rw [b58Num, e5, e9, e12, e14, e15, e16, b58Poly]
    field_simp
    ring
  have e10 : 2048 * ((4 - 2 * ε) - 4) * (2 * (4 - 2 * ε) - 9) * (2 * (4 - 2 * ε) - 7) * ((4 - 2 *
      ε) - 3) ^ 2 =
      -4096 * ε * ((2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1)) := by ring
  have e11 : (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ e4) e6) e7
  rw [b58Of, e10, show (3317760 : ℂ) * (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1) =
    3317760 * ((2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1)) by ring]
  generalize (2 * ε - 1) ^ 2 * (4 * ε - 1) * (4 * ε + 1) = D at e11 ⊢
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) e11)
    (mul_ne_zero (mul_ne_zero (by norm_num) e2) e11)]
  linear_combination -4096 * D * e8

/-- **The limit of the integral.** -/
theorem tendsto_b58 {T₀ : ℝ} (h0 : 0 < T₀) :
    Tendsto (fun p : ℝ × ℝ => labelVal prob p.1 p.2 440093013878) (toFour ×ˢ 𝓝 T₀)
      (𝓝 (Real.pi ^ 2 * Real.log 2 / 8 + zeta3 / 16)) := by
  refine tendsto_of_eq (f := fun d T => labelVal prob d T 440093013878)
    (Y := fun d => (tadG d : ℂ) ^ 3 * b58Of (epsOf d)) ?_ ?_ h0
  · filter_upwards [toFour_dims, tendsto_epsOf.eventually eventually_den,
      eventually_dims shell_I5, eventually_dims shell_I9, eventually_dims shell_I12,
      eventually_dims shell_I14, eventually_dims shell_I15, eventually_dims shell_I16]
      with d h2 ⟨h3, h4, _⟩ k5 k9 k12 k14 k15 k16 T hT
    have hd := irr_of_dims h2
    have h0 : 0 < d := by linarith [h2.1]
    have h8 := StartRed.B58.reduction hd h2.1 h2.2.1 hT
    have h6 : ((tadG d / ((2 - d / 2) * (1 - d / 2)) : ℝ) : ℂ) =
        tadG d / (epsOf d * (epsOf d - 1)) := by
      simp only [epsOf]
      push_cast
      congr 1
      ring
    rw [k5, k9, k12, k14, k15, k16, value_I18 hd h0 hT, value_u1 hd hT, value_one hd hT, h6,
      gamma_epsOf] at h8
    have h9 : (d : ℂ) = 4 - 2 * epsOf d := by simp only [epsOf]; ring
    have h10 : 2048 * ((d : ℂ) - 4) * (2 * (d : ℂ) - 9) * (2 * (d : ℂ) - 7) * ((d : ℂ) - 3) ^ 2 ≠
        0 := by
      have a1 : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd 4)
      have a2 : 2 * (d : ℂ) - 9 ≠ 0 := fun h => hd (9 / 2) (by
        push_cast; linear_combination h / 2)
      have a3 : 2 * (d : ℂ) - 7 ≠ 0 := fun h => hd (7 / 2) (by
        push_cast; linear_combination h / 2)
      have a4 : (d : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd 3)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a1) a2) a3)
        (pow_ne_zero _ a4)
    rw [labelVal, value_b58 hd h0 hT]
    congr 1
    refine mul_left_cancel₀ h10 ?_
    have h11 (q g n : ℂ) (hq : q ≠ 0) : q * (g * (n / q)) = g * n := by field_simp
    rw [h8, b58Of, ← h9, h11 _ _ _ h10, b58Num, ← h9]
    generalize epsOf d * (epsOf d - 1) = D
    ring
  · have h := (tadG_tendsto'.pow 3).mul (tendsto_b58Of.comp tendsto_epsOf)
    rw [one_pow, one_mul] at h
    push_cast
    exact h

end

end QED.FourLoop.SetThree.Num

end
