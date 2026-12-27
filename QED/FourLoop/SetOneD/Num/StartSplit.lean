/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartMassLimit
import QED.FourLoop.Quadrature.EtaCert
import QED.Polylog.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# The weighted integral of the loop with one mass insertion

`split_integral`: the integral of `(1 - y) insertOne 4 (y² / (1 - y))` over `0 < y < 1` is
`32 / 3 - 13 π² / 12`.

At `s = y² / (1 - y)` the denominator `1 + x (1 - x) s` is a product of two linear factors, so
`insertOne 4` is elementary (`insertOne_photonVar`). The weighted function has a primitive with the
dilogarithm (`splitPrim_deriv`).

`splitPart`: the proposition `SplitPart` for the finite part `shiftFinite` of the
two-loop mass constant, with an error of at most `10 ^ (-80)`.
-/

public section

open MeasureTheory Set Filter Topology QED.Polylog
open QED.FourLoop.QuenchedLoop.Copies QED.TwoLoop.UnitVPLink

namespace QED.FourLoop.QuenchedLoop.Num

/-- The integral over the Feynman parameter. -/
private theorem integral_inv {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    ∫ x in (0 : ℝ)..1, (1 + x * (1 - x) * photonVar y)⁻¹ =
      -(2 * (1 - y) * Real.log (1 - y) / (y * (2 - y))) := by
  have hy : (0 : ℝ) < 1 - y := by linarith
  have hy2 : (0 : ℝ) < 2 - y := by linarith
  have hp {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < 1 - y * x ∧ 0 < 1 - y * (1 - x) := by
    rw [uIcc_of_le zero_le_one] at hx
    constructor <;> nlinarith [hx.1, hx.2]
  have hc {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < 1 + x * (1 - x) * photonVar y := by
    rw [uIcc_of_le zero_le_one] at hx
    have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) (photonVar_pos ⟨h0, h1⟩).le
    linarith
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : HasDerivAt
      (fun x => (1 - y) / (y * (2 - y)) *
        (Real.log (1 - y * (1 - x)) - Real.log (1 - y * x)))
      (1 + x * (1 - x) * photonVar y)⁻¹ x := by
    obtain ⟨p1, p2⟩ := hp hx
    have e1 : HasDerivAt (fun x : ℝ => 1 - y * x) (-y) x := by
      simpa using ((hasDerivAt_id x).const_mul y).const_sub 1
    have e2 : HasDerivAt (fun x : ℝ => 1 - y * (1 - x)) y x := by
      simpa using (((hasDerivAt_id x).const_sub 1).const_mul y).const_sub 1
    refine (((e2.log p2.ne').sub (e1.log p1.ne')).const_mul _).congr_deriv ?_
    have e3 : 1 + x * (1 - x) * photonVar y = (1 - y * x) * (1 - y * (1 - x)) / (1 - y) := by
      rw [photonVar]
      field_simp
      ring
    rw [e3]
    field_simp
    ring
  have hi : ContinuousOn (fun x => (1 + x * (1 - x) * photonVar y)⁻¹) (uIcc (0 : ℝ) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx => (hc hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  simp only [sub_zero, mul_one, sub_self, mul_zero, Real.log_one, zero_sub]
  field_simp
  ring

/-- **The loop with one mass insertion** at the photon variable is elementary. -/
theorem insertOne_photonVar {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (1 - y) * insertOne 4 (photonVar y) =
      4 * ((1 - y) ^ 2 / y ^ 2 - (1 - y) / 6) +
        8 * (1 - y) ^ 3 / (y ^ 3 * (2 - y)) * Real.log (1 - y) := by
  obtain ⟨h0, h1⟩ := hy
  have hs := photonVar_pos ⟨h0, h1⟩
  have hp {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < 1 + x * (1 - x) * photonVar y := by
    rw [uIcc_of_le zero_le_one] at hx
    have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) hs.le
    linarith
  have hi : IntervalIntegrable (fun x => (1 + x * (1 - x) * photonVar y)⁻¹) volume 0 1 :=
    (ContinuousOn.inv₀ (by fun_prop) fun x hx => (hp hx).ne').intervalIntegrable
  have e : ∫ x in (0 : ℝ)..1, x * (1 - x) *
      ((1 + x * (1 - x) * photonVar y) ^ ((4 : ℝ) / 2 - 3) - 1) =
        ∫ x in (0 : ℝ)..1, ((photonVar y)⁻¹ - (photonVar y)⁻¹ *
          (1 + x * (1 - x) * photonVar y)⁻¹ - x * (1 - x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have h := (hp hx).ne'
    rw [show (4 : ℝ) / 2 - 3 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    ring
  have h6 : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
    simp only [mul_sub, mul_one, ← pow_two]
    rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow]
    norm_num
  rw [insertOne, e, intervalIntegral.integral_sub (by
      exact (intervalIntegrable_const).sub (hi.const_mul _))
      (by exact (Continuous.intervalIntegrable (by fun_prop) _ _)),
    intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv h0 h1, h6]
  have hy : (1 - y : ℝ) ≠ 0 := by linarith
  have hy2 : (2 - y : ℝ) ≠ 0 := by linarith
  rw [photonVar]
  simp only [sub_zero, smul_eq_mul, one_mul]
  field_simp
  ring

/-- A primitive of the weighted loop. -/
private noncomputable def splitPrim (y : ℝ) : ℝ :=
  2 * (1 - y) * (4 * y - 1) / y ^ 2 * Real.log (1 - y) + (y ^ 3 + 10 * y ^ 2 - 6) / (3 * y) -
    7 * Li₂ y + Real.log (1 - y) * Real.log (2 - y) + Li₂ (y - 1)

private theorem splitPrim_deriv {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt splitPrim ((1 - y) * insertOne 4 (photonVar y)) y := by
  rw [insertOne_photonVar hy]
  obtain ⟨h0, h1⟩ := hy
  have hy : (1 - y : ℝ) ≠ 0 := by linarith
  have hy' : (y - 1 : ℝ) ≠ 0 := by linarith
  have hy2 : (2 - y : ℝ) ≠ 0 := by linarith
  have l1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - y)) y := by
    simpa using ((hasDerivAt_id y).const_sub 1).log hy
  have l2 : HasDerivAt (fun y : ℝ => Real.log (2 - y)) (-1 / (2 - y)) y := by
    simpa using ((hasDerivAt_id y).const_sub 2).log hy2
  have d1 := hasDerivAt_Li₂ (x := y) (abs_lt.2 ⟨by linarith, h1⟩) h0.ne'
  have d2 : HasDerivAt (fun y => Li₂ (y - 1)) (-Real.log (1 - (y - 1)) / (y - 1) * 1) y :=
    HasDerivAt.comp (h₂ := Li₂) (h := fun y => y - 1) y
      (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith, by linarith⟩) hy')
      ((hasDerivAt_id' y).sub_const 1)
  have i := hasDerivAt_id y
  have a : HasDerivAt (fun y : ℝ => 2 * (1 - y) * (4 * y - 1) / y ^ 2)
      (((2 * (-1)) * (4 * y - 1) + 2 * (1 - y) * 4) / y ^ 2 -
        2 * (1 - y) * (4 * y - 1) * (2 * y) / (y ^ 2) ^ 2) y := by
    have n := (((i.const_sub 1).const_mul 2).mul ((i.const_mul 4).sub_const 1)).div
      (hasDerivAt_pow 2 y) (pow_ne_zero 2 h0.ne')
    refine n.congr_deriv ?_
    simp only [id, Pi.mul_apply]
    push_cast
    field_simp
  have b : HasDerivAt (fun y : ℝ => (y ^ 3 + 10 * y ^ 2 - 6) / (3 * y))
      ((3 * y ^ 2 + 20 * y) / (3 * y) - (y ^ 3 + 10 * y ^ 2 - 6) * 3 / (3 * y) ^ 2) y := by
    have n := (((hasDerivAt_pow 3 y).add ((hasDerivAt_pow 2 y).const_mul 10)).sub_const 6).div
      (i.const_mul 3) (by simpa using h0.ne')
    refine n.congr_deriv ?_
    simp only [id, Pi.add_apply]
    push_cast
    field_simp
    ring
  refine ((((a.mul l1).add b).sub (d1.const_mul 7)).add (l1.mul l2)).add d2 |>.congr_deriv ?_
  rw [show 1 - (y - 1) = 2 - y by ring]
  field_simp
  ring

private theorem li_continuousAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ContinuousAt Li₂ x :=
  continuousOn_Li₂.continuousAt (Icc_mem_nhds hx.1 hx.2)

private theorem Li₂_zero' : Li₂ 0 = 0 := by simp [Li₂]

/-- The remainder of second order of the logarithm. -/
private theorem log_rest : Tendsto (fun y : ℝ => (y + y ^ 2 / 2 + Real.log (1 - y)) / y ^ 2)
    (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun y : ℝ => y / (1 - y)) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
  obtain ⟨h0, h1⟩ := hy
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rwa [abs_of_pos h0]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_of_pos h0] at h
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < y ^ 2),
    div_le_iff₀ (by positivity)]
  have h2 : 0 < 1 - y := by linarith
  calc _ ≤ y ^ 3 / (1 - y) := h
    _ = y / (1 - y) * y ^ 2 := by field_simp

private theorem splitPrim_zero :
    Tendsto splitPrim (𝓝[>] 0) (𝓝 (-9 - Real.pi ^ 2 / 12)) := by
  have c1 : ContinuousAt (fun y : ℝ => 2 * (1 - y) * (4 * y - 1)) 0 := by fun_prop
  have c2 : ContinuousAt (fun y : ℝ => -9 + y * (3 + 4 * y + y / 3 + 10 / 3) - 7 * Li₂ y +
      Real.log (1 - y) * Real.log (2 - y)) 0 := by
    have := li_continuousAt (x := 0) (by norm_num)
    fun_prop (disch := norm_num)
  have c3 : Tendsto (fun y : ℝ => Li₂ (y - 1)) (𝓝[>] 0) (𝓝 (Li₂ (-1))) := by
    refine (continuousOn_Li₂ (-1) (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : ContinuousAt (fun y : ℝ => y - 1) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
      constructor <;> linarith [hy.1, hy.2]
  have h := (((c1.tendsto.mono_left nhdsWithin_le_nhds).mul log_rest).add
    (c2.tendsto.mono_left nhdsWithin_le_nhds)).add c3
  have e : 2 * (1 - 0) * (4 * 0 - 1) * 0 + (-9 + 0 * (3 + 4 * 0 + 0 / 3 + 10 / 3) - 7 * Li₂ 0 +
      Real.log (1 - 0) * Real.log (2 - 0)) + Li₂ (-1) = -9 - Real.pi ^ 2 / 12 := by
    rw [Li₂_zero', Li₂_neg_one, sub_zero, Real.log_one]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [splitPrim]
  field_simp
  ring

private theorem splitPrim_one :
    Tendsto splitPrim (𝓝[<] 1) (𝓝 (5 / 3 - 7 * Real.pi ^ 2 / 6)) := by
  have hL : Continuous fun y : ℝ => (1 - y) * Real.log (1 - y) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have m : 𝓝[<] (1 : ℝ) ≤ 𝓝 1 := nhdsWithin_le_nhds
  have c1 : ContinuousAt (fun y : ℝ => 2 * (4 * y - 1) / y ^ 2) 1 := by
    fun_prop (disch := norm_num)
  have c2 : ContinuousAt (fun y : ℝ => (y ^ 3 + 10 * y ^ 2 - 6) / (3 * y)) 1 := by
    fun_prop (disch := norm_num)
  have c3 : Tendsto Li₂ (𝓝[<] 1) (𝓝 (Li₂ 1)) :=
    (continuousOn_Li₂ 1 (by norm_num)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self)
  have c4 : ContinuousAt (fun y : ℝ => Li₂ (y - 1)) 1 :=
    ContinuousAt.comp (g := Li₂) (by simpa using li_continuousAt (x := 0) (by norm_num))
      (by fun_prop)
  have c5 : Tendsto (fun y : ℝ => Real.log (1 - y) * Real.log (2 - y)) (𝓝[<] 1) (𝓝 0) := by
    have h0 := (hL.tendsto 1).mono_left m
    rw [sub_self, zero_mul] at h0
    refine squeeze_zero_norm' ?_ (by simpa using h0.abs)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
    have h1 : 0 ≤ Real.log (2 - y) := Real.log_nonneg (by linarith)
    have h2 : Real.log (2 - y) ≤ 1 - y := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 - y by linarith)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, abs_of_pos (sub_pos.2 hy), mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h := ((((((hL.tendsto 1).mono_left m).mul (c1.tendsto.mono_left m)).add
    (c2.tendsto.mono_left m)).sub (c3.const_mul 7)).add c5).add (c4.tendsto.mono_left m)
  have e : (1 - 1) * Real.log (1 - 1) * (2 * (4 * 1 - 1) / 1 ^ 2) +
      (1 ^ 3 + 10 * 1 ^ 2 - 6) / (3 * 1) - 7 * Li₂ 1 + 0 + Li₂ (1 - 1) =
        5 / 3 - 7 * Real.pi ^ 2 / 6 := by
    rw [sub_self, Li₂_zero', Li₂_one]
    ring
  rw [e] at h
  refine h.congr fun y => ?_
  rw [splitPrim]
  ring

/-- **The weighted integral of the loop with one mass insertion.** The growth of `insertOne 4` is
the only hypothesis; it gives the integrability. -/
theorem split_integral (h : Growth (insertOne 4)) :
    ∫ y in Ioo (0 : ℝ) 1, (1 - y) * insertOne 4 (photonVar y) =
      32 / 3 - 13 / 12 * Real.pi ^ 2 := by
  have hi : IntervalIntegrable (fun y => (1 - y) * insertOne 4 (photonVar y)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (weighted_integrable h)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun y hy => splitPrim_deriv hy) hi splitPrim_zero splitPrim_one]
  ring

/-- The decimals of the part that is split off. -/
@[expose] noncomputable def splitValue : ℝ :=
  -0.0251364345394261017943367255842686433390365571713195225582600418347245520691312477466266

/-- The product of two numbers that are known up to small errors. -/
private theorem near_mul {a b a₀ b₀ C δ : ℝ} (ha : |a - a₀| ≤ δ) (hb : |b - b₀| ≤ δ)
    (hb' : |b| ≤ C) (ha' : |a₀| ≤ C) : |a * b - a₀ * b₀| ≤ 2 * C * δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans ha
  have h1 : 0 ≤ C := (abs_nonneg _).trans hb'
  calc |a * b - a₀ * b₀| = |(a - a₀) * b + a₀ * (b - b₀)| := by ring_nf
    _ ≤ |a - a₀| * |b| + |a₀| * |b - b₀| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ δ * C + C * δ := by gcongr
    _ = 2 * C * δ := by ring

/-- **The decimals of the constants of the split part**, up to `10 ^ (-80)`. -/
theorem split_near :
    |shiftFinite * (32 / 3 - 13 / 12 * Real.pi ^ 2) - splitValue| ≤ 1 / 10 ^ 80 := by
  have hp : |Real.pi ^ 2 -
      9.8696044010893586188344909998761511353136994072407906264133493762200448224192052430017734|
        ≤ 1 / 10 ^ 87 := by
    have h := QFT.MomentBounds.piSq
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2]
  have hl : |Real.log 2 -
      0.6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633|
        ≤ 1 / 10 ^ 87 := by
    have h := QFT.MomentBounds.logTwo
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2]
  have hz : |zeta3 -
      1.2020569031595942853997381615114499907649862923404988817922715553418382057863130901864559|
        ≤ 1 / 10 ^ 87 := by
    have h := QFT.MomentBounds.z3
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2]
  have hq := near_mul (C := 10) hp hl
    (by rw [abs_le]; constructor <;> linarith only [(abs_le.1 hl).1, (abs_le.1 hl).2])
    (by norm_num [abs_le])
  have h1 : |shiftFinite -
      0.9894376792184379899881575183821633127906187400758355255636905776834159581156479072750790|
        ≤ 1 / 10 ^ 85 := by
    rw [shiftFinite, riemannZeta_three_re]
    rw [abs_le] at hp hl hz hq ⊢
    constructor <;>
      linarith only [hp.1, hp.2, hz.1, hz.2, hq.1, hq.2]
  have h2 : |32 / 3 - 13 / 12 * Real.pi ^ 2 -
      (-0.02540476784680517040403191653249706325650769117752317861446182423838189095413901325192)|
        ≤ 1 / 10 ^ 85 := by
    rw [abs_le] at hp ⊢
    constructor <;> linarith only [hp.1, hp.2]
  have h := near_mul (C := 1) h1 h2
    (by rw [abs_le] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2])
    (by norm_num [abs_le])
  rw [splitValue]
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

/-- **The part that is split off**, with its closed form and its decimals. The hypothesis is the
closed form of the loops with mass insertions at `d = 4`; it gives the integrability. -/
theorem splitPart (h4 : InsertionsAtFour) : SplitPart shiftFinite splitValue (1 / 10 ^ 80) := by
  have hn : Growth (nonePart 1) := noneStatement 1 (Or.inl rfl)
  rw [SplitPart, split_integral (hn.congr fun s hs => (h4 s hs).1)]
  exact split_near

end QED.FourLoop.QuenchedLoop.Num

end
