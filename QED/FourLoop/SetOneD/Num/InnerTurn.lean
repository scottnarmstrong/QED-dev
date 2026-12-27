/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableNone
public import QED.FourLoop.SetOneD.Num.Statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral over the total parameter of a loop without photon in the dimension `d`

* `turnDens`: the density in the total parameter `T` and the fraction `x` of the lines that carry
  the external momentum, with the coefficients `TurnCoeff`;
* `turn_integral`: its integral over `T` is `loopGamma d` times `turnValue`;
* `two_lines`: the integral over two lines with such a density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

noncomputable section

/-- The density in the total parameter `T` and the fraction `x`. -/
def turnDens (d : ℝ) (c : TurnCoeff) (z T x : ℝ) : ℝ :=
  let a := turnRate z x
  let e := Real.exp (-(T * a))
  Real.exp (-T) * (T ^ (1 - d / 2) * ((e - 1 + T * a) * (c.p x * T ^ 2 + c.p' x * T + c.p'' x) +
    (e - 1) * (c.r x * T ^ 2 + c.r' x * T) + e * (c.u x * T ^ 2)))

/-- The integral of the density over `T`, divided by `loopGamma d`. -/
def turnValue (d : ℝ) (c : TurnCoeff) (z x : ℝ) : ℝ :=
  let a := turnRate z x
  let b := 1 + a
  c.p x * ((3 - d / 2) * (b ^ (d / 2 - 4) - 1 + (4 - d / 2) * a)) +
    c.p' x * (b ^ (d / 2 - 3) - 1 + (3 - d / 2) * a) +
    c.p'' x * ((b ^ (d / 2 - 2) - 1) / (2 - d / 2) + a) +
    c.r x * ((3 - d / 2) * (b ^ (d / 2 - 4) - 1)) + c.r' x * (b ^ (d / 2 - 3) - 1) +
    c.u x * ((3 - d / 2) * b ^ (d / 2 - 4))

theorem gamma_moment {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    HasInt (fun T : ℝ => T ^ (q - 1) * Real.exp (-(b * T))) (Real.Gamma q * b ^ (-q)) := by
  constructor
  · have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1) (b := b)
      (by linarith) one_pos hb
    refine h1.congr_fun (fun T _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  · rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq hb, one_div, Real.inv_rpow hb.le,
      Real.rpow_neg hb.le, mul_comm]

theorem power_shift {T : ℝ} (hT : 0 < T) (d : ℝ) : T ^ (2 - d / 2 - 1) = T ^ (1 - d / 2) ∧
    T ^ (3 - d / 2 - 1) = T ^ (1 - d / 2) * T ∧ T ^ (4 - d / 2 - 1) = T ^ (1 - d / 2) * T ^ 2 ∧
      T ^ (5 - d / 2 - 1) = T ^ (1 - d / 2) * T ^ 3 := by
  refine ⟨by congr 1; ring, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add_one hT.ne']
    congr 1
    ring
  · rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT]
    congr 1
    push_cast
    ring
  · rw [← Real.rpow_natCast T 3, ← Real.rpow_add hT]
    congr 1
    push_cast
    ring

theorem gamma_steps {d : ℝ} (h4 : d < 4) : Real.Gamma (2 - d / 2) = loopGamma d / (2 - d / 2) ∧
    Real.Gamma (4 - d / 2) = (3 - d / 2) * loopGamma d ∧
      Real.Gamma (5 - d / 2) = (4 - d / 2) * ((3 - d / 2) * loopGamma d) := by
  have h2 : 2 - d / 2 ≠ 0 := by linarith
  have e2 := Real.Gamma_add_one h2
  have e3 := Real.Gamma_add_one (s := 3 - d / 2) (by linarith)
  have e4 := Real.Gamma_add_one (s := 4 - d / 2) (by linarith)
  rw [show 2 - d / 2 + 1 = 3 - d / 2 by ring] at e2
  rw [show 3 - d / 2 + 1 = 4 - d / 2 by ring] at e3
  rw [show 4 - d / 2 + 1 = 5 - d / 2 by ring] at e4
  refine ⟨?_, e3, ?_⟩
  · rw [loopGamma, e2, mul_div_cancel_left₀ _ h2]
  · rw [e4, e3]
    rfl

/-- **The integral over the total parameter.** -/
theorem turn_integral {d : ℝ} (h4 : d < 4) (c : TurnCoeff) {z x : ℝ} (hz : 0 ≤ z)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasInt (fun T => turnDens d c z T x) (loopGamma d * turnValue d c z x) := by
  have ha := turnRate_nonneg hz hx
  set a := turnRate z x with ea
  have hb : 0 < 1 + a := by linarith
  have b2 := gamma_moment (q := 2 - d / 2) (by linarith) hb
  have b3 := gamma_moment (q := 3 - d / 2) (by linarith) hb
  have b4 := gamma_moment (q := 4 - d / 2) (by linarith) hb
  have o2 := gamma_moment (q := 2 - d / 2) (by linarith) one_pos
  have o3 := gamma_moment (q := 3 - d / 2) (by linarith) one_pos
  have o4 := gamma_moment (q := 4 - d / 2) (by linarith) one_pos
  have o5 := gamma_moment (q := 5 - d / 2) (by linarith) one_pos
  have h := ((((HasInt.smul (c.p x + c.r x + c.u x) b4).add
    (HasInt.smul (c.p' x + c.r' x) b3)).add (HasInt.smul (c.p'' x) b2)).add
      (HasInt.smul (-c.p'' x) o2)).add
        (((HasInt.smul (c.p'' x * a - c.p' x - c.r' x) o3).add
          (HasInt.smul (c.p' x * a - c.p x - c.r x) o4)).add (HasInt.smul (c.p x * a) o5))
  obtain ⟨g2, g4, g5⟩ := gamma_steps h4
  refine h.congr (fun T hT => ?_) ?_
  · have e1 : Real.exp (-((1 + a) * T)) = Real.exp (-T) * Real.exp (-(T * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    obtain ⟨p2, p3, p4, p5⟩ := power_shift hT d
    simp only [turnDens, ← ea, e1, one_mul, p2, p3, p4, p5]
    ring
  · have h2 : 2 - d / 2 ≠ 0 := by linarith
    simp only [Real.one_rpow, mul_one, turnValue, ← ea, g2, g4, g5, neg_sub]
    rw [show Real.Gamma (3 - d / 2) = loopGamma d from rfl]
    generalize (1 + a) ^ (d / 2 - 4) = X
    generalize (1 + a) ^ (d / 2 - 3) = Y
    generalize (1 + a) ^ (d / 2 - 2) = Z
    generalize 2 - d / 2 = v at h2
    field_simp
    ring

/-- **The density is integrable** in `T` and `x`. -/
theorem turn_integrable {d : ℝ} (h4 : d < 4) {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun q : ℝ × ℝ => turnDens d c z q.1 q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have bd {f : ℝ → ℝ} (hf : Continuous f) : ∃ M, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨|M|, abs_nonneg M, fun x hx => (hM x hx).trans (le_abs_self M)⟩
  obtain ⟨P, P0, hP⟩ := bd hc.p
  obtain ⟨P', P0', hP'⟩ := bd hc.p'
  obtain ⟨Q, Q0, hQ⟩ := bd hc.p''
  obtain ⟨R, R0, hR⟩ := bd hc.r
  obtain ⟨R', R0', hR'⟩ := bd hc.r'
  obtain ⟨U, U0, hU⟩ := bd hc.u
  set M := z * (P + P' + Q) + (R + R') + U with hM
  have o2 := (gamma_moment (q := 2 - d / 2) (by linarith) one_pos).1
  have o3 := (gamma_moment (q := 3 - d / 2) (by linarith) one_pos).1
  have o4 := (gamma_moment (q := 4 - d / 2) (by linarith) one_pos).1
  have o5 := (gamma_moment (q := 5 - d / 2) (by linarith) one_pos).1
  have hF : IntegrableOn (fun T : ℝ => M * (Real.exp (-T) * (T ^ (1 - d / 2) * (1 + T) ^ 3)))
      (Ioi 0) := by
    have h := (((o2.add (o3.const_mul 3)).add (o4.const_mul 3)).add o5).const_mul M
    refine IntegrableOn.congr_fun h (fun T hT => ?_) measurableSet_Ioi
    obtain ⟨p2, p3, p4, p5⟩ := power_shift (T := T) hT d
    simp only [Pi.add_apply, p2, p3, p4, p5, one_mul]
    ring
  have hG : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := by simp
  refine (Integrable.mul_prod hF hG).mono' ?_ ?_
  · have h1 := hc.p.measurable
    have h2 := hc.p'.measurable
    have h3 := hc.p''.measurable
    have h4 := hc.r.measurable
    have h5 := hc.r'.measurable
    have h6 := hc.u.measurable
    obtain ⟨p, p', p'', r, r', u⟩ := c
    refine Measurable.aestronglyMeasurable ?_
    simp only [turnDens, turnRate]
    simp only at h1 h2 h3 h4 h5 h6
    fun_prop
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    obtain ⟨T, x⟩ := q
    have hT : 0 < T := hq.1
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
    have ha := turnRate_nonneg hz hx
    have ha' : turnRate z x ≤ z := by
      have : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
      exact mul_le_of_le_one_right hz this
    obtain ⟨e1, e2, e3⟩ := exp_bounds (mul_nonneg hT.le ha)
    have e1' := e1.trans (mul_le_mul_of_nonneg_left ha' hT.le)
    have t1 : T ≤ 1 + T := by linarith
    have t2 : 1 ≤ 1 + T := by linarith
    have s2 : 1 ≤ (1 + T) ^ 2 := one_le_pow₀ t2
    have s2' : T ≤ (1 + T) ^ 2 := by nlinarith
    have s2'' : T ^ 2 ≤ (1 + T) ^ 2 := by nlinarith
    have s3 : (1 + T) ^ 2 ≤ (1 + T) ^ 3 := pow_le_pow_right₀ t2 (by norm_num)
    have k1 : |(Real.exp (-(T * turnRate z x)) - 1 + T * turnRate z x) *
        (c.p x * T ^ 2 + c.p' x * T + c.p'' x)| ≤ z * (P + P' + Q) * (1 + T) ^ 3 := by
      have k : |c.p x * T ^ 2 + c.p' x * T + c.p'' x| ≤ (P + P' + Q) * (1 + T) ^ 2 := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hT, abs_of_pos (pow_pos hT 2)]
        calc _ ≤ P * (1 + T) ^ 2 + P' * (1 + T) ^ 2 + Q * (1 + T) ^ 2 := by
              refine add_le_add (add_le_add (mul_le_mul (hP x hx) s2'' (by positivity) P0)
                (mul_le_mul (hP' x hx) s2' hT.le P0')) ((hQ x hx).trans ?_)
              exact le_mul_of_one_le_right Q0 s2
          _ = _ := by ring
      rw [abs_mul]
      calc _ ≤ (1 + T) * z * ((P + P' + Q) * (1 + T) ^ 2) :=
            mul_le_mul (e1'.trans (mul_le_mul_of_nonneg_right t1 hz)) k (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    have k2 : |(Real.exp (-(T * turnRate z x)) - 1) * (c.r x * T ^ 2 + c.r' x * T)| ≤
        (R + R') * (1 + T) ^ 3 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) e2).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul, abs_mul, abs_of_pos hT, abs_of_pos (pow_pos hT 2), add_mul]
      exact add_le_add (mul_le_mul (hR x hx) (s2''.trans s3) (by positivity) R0)
        (mul_le_mul (hR' x hx) (s2'.trans s3) hT.le R0')
    have k3 : |Real.exp (-(T * turnRate z x)) * (c.u x * T ^ 2)| ≤ U * (1 + T) ^ 3 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) e3).trans ?_
      rw [abs_mul, abs_of_pos (pow_pos hT 2)]
      exact mul_le_mul (hU x hx) (s2''.trans s3) (by positivity) U0
    have k := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)
    simp only [turnDens, mul_one, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hT _)]
    have w : 0 ≤ Real.exp (-T) * T ^ (1 - d / 2) := by positivity
    calc _ = Real.exp (-T) * T ^ (1 - d / 2) * _ := (mul_assoc _ _ _).symm
      _ ≤ Real.exp (-T) * T ^ (1 - d / 2) * _ := mul_le_mul_of_nonneg_left k w
      _ = _ := by
        rw [hM]
        ring

/-- **The integral over `T` and `x`.** -/
theorem turn_double {d : ℝ} (h4 : d < 4) {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 ≤ z) :
    ∫ q, turnDens d c z q.1 q.2 ∂(volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) 1)) =
        loopGamma d * ∫ x in (0 : ℝ)..1, turnValue d c z x := by
  rw [integral_prod_symm _ (turn_integrable h4 hc hz), ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  exact (turn_integral h4 c hz ⟨hx.1.le, hx.2.le⟩).2

/-- **Two lines**: the integral over the parameters of the line with and of the line without the
external momentum. -/
theorem two_lines {d : ℝ} (h4 : d < 4) {f : (Fin 2 → ℝ) → ℝ} {c : TurnCoeff} (hc : c.Cont) {z : ℝ}
    (hz : 0 ≤ z)
    (h : ∀ T, 0 < T → ∀ x ∈ Ioo (0 : ℝ) 1, T * f ![T * x, T * (1 - x)] = turnDens d c z T x) :
    IntegrableOn f (posT 2) ∧
      ∫ β in posT 2, f β = loopGamma d * ∫ x in (0 : ℝ)..1, turnValue d c z x := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hd : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivWithinAt turnMap (turnDeriv q) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) q :=
    fun q _ => (turnMap_deriv q).hasFDerivWithinAt
  set g : ℝ × ℝ → ℝ := fun p => f ![p.1, p.2] with hg
  have hpt : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      |(turnDeriv q).det| • g (turnMap q) = turnDens d c z q.1 q.2 := fun q hq => by
    have hT : 0 < q.1 := hq.1
    rw [turnDeriv_det, abs_neg, abs_of_pos hT, smul_eq_mul]
    exact h _ hT _ hq.2
  have hi := turn_integrable h4 hc hz
  have he := turn_double h4 hc hz
  rw [Measure.prod_restrict] at hi he
  have i1 : IntegrableOn g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [← turnMap_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd
      turnMap_inj]
    exact IntegrableOn.congr_fun hi (fun q hq => (hpt q hq).symm) hS
  have i2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p =
      loopGamma d * ∫ x in (0 : ℝ)..1, turnValue d c z x := by
    rw [← turnMap_image, integral_image_eq_integral_abs_det_fderiv_smul volume hS hd turnMap_inj,
      setIntegral_congr_fun hS hpt]
    exact he
  have mp := volume_preserving_finTwoArrow ℝ
  have e1 : posT 2 = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext β
    exact Fin.forall_fin_two
  have e2 : f = g ∘ MeasurableEquiv.finTwoArrow := by
    funext β
    simp only [hg, Function.comp]
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · rw [e1, e2]
    exact (mp.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding).2 i1
  · rw [← i2, e1]
    conv_lhs => rw [e2]
    exact mp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding g _

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
