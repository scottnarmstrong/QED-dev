/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueWard
public import QED.FourLoop.SetTwo.SpectraZero

/-!
# The inner bubble of the dressed polarization

The inner electron loop, integrated over its own momentum, and its two contact terms add up to the
renormalized one-loop vacuum polarization. Its tensor is then contracted with the two photon lines.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil (localCT)
open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Panel (low)
open QED.ChainPilot.Marked.Coil.Panel.Photon (vp alpha scalar any_energy)
open QED.ChainPilot.Marked.Coil.Tube (oneLoop turn strip in_strip totalAt data dominates major_int
  one_eq)

variable {P : Params} {D : Ct}

/-! ### The inner loop as a tube integral -/

theorem bend_turn (l : Vec) : bend 0 l = turn 0 l := by
  rw [bend_eq, turn]
  simp

theorem bend_mk (q : Vec) : bend 0 q = mk (zeta * q 0) (Fin.tail q) := by
  rw [bend_eq]
  simp

theorem sum_fields (F : Fields → ℂ) : ∑ f, F f = ∑ i : Fin 3, F (.inl i) := by
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0 × Fin 3), Finset.sum_empty, add_zero]

/-- The inner loop is the vacuum polarization integrand, up to its normalization. -/
theorem innerLoop_eq (P : Params) (α β : Idx) (q l : Vec) :
    -((((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * innerLoop P α β q l) =
      data P 0 (Fin.tail q) (α,β) (zeta * q 0) l := by
  have h (f : Fin 3) : innerAt P q l α β (.inl f) =
      (I * P.e) ^ 2 * (1/I) ^ 2 * Matrix.trace (epC (P.mass f) 0 (turn 0 l +
        mk (zeta * q 0) (Fin.tail q)) * gamma α * epC (P.mass f) 0 (turn 0 l) * gamma β) := by
    have hq : bend 0 (q + l) = turn 0 l + mk (zeta * q 0) (Fin.tail q) := by
      rw [add_comm, bend_add, bend_turn l, bend_mk]
    have hm : (flavors P).mass (.inl f) = P.mass f := rfl
    simp only [innerAt, lineAt, gaugeV, prop, hq, bend_turn l, hm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc (gamma α * _), Matrix.trace_mul_comm (gamma α * _ * gamma β),
      ← mul_assoc, ← mul_assoc]
    simp only [mul_assoc]
    ring
  have hc (f : Fin 3) : (flavors P).coeff (.inl f) = P.loopCoeff f := rfl
  rw [data, vpC, vpConst, innerLoop, sum_fields]
  simp only [h, hc]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  change _ = -1 * (I * (P.e : ℂ)) ^ 2 * (1/I) ^ 2 * (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ *
    ((P.loopCoeff f : ℂ) * Matrix.trace (epC (P.mass f) 0 _ * gamma α * epC (P.mass f) 0 _ *
      gamma β))
  ring

theorem energy_strip (hp : Regulated P) (q : Vec) : zeta * (q 0 : ℂ) ∈ strip P.m := by
  have h := in_strip (m := P.m) (s := 0) (t := q 0) (by simpa using half_pos hp.hm)
  simpa using h

theorem innerLoop_int (hp : Regulated P) (α β : Idx) (q : Vec) :
    Integrable (innerLoop P α β q) := by
  have hz := energy_strip hp q
  have hi := Tube.integrable hp le_rfl (Fin.tail q) (α,β) hz
  have hc : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  refine (hi.const_mul (-(((2 * Real.pi) ^ 4 : ℝ) : ℂ))).congr (Eventually.of_forall fun l => ?_)
  change -(((2 * Real.pi) ^ 4 : ℝ) : ℂ) * data P 0 (Fin.tail q) (α,β) (zeta * q 0) l = _
  rw [← innerLoop_eq, neg_mul_neg, mul_inv_cancel_left₀ hc]

/-- **The inner loop with its contacts is the renormalized vacuum polarization.** -/
theorem inner_value (hp : Physical P) (hd : lower P D) (α β : Idx) (q : Vec) :
    photonV P D (bend 0 q) α β + photonV P D (bend 0 (-q)) β α -
        zeta * ((((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * ∫ l, innerLoop P α β q l) =
      vp P (bend 0 q) (α,β) := by
  have hg : Minkowski.metric β α = Minkowski.metric α β := by
    fin_cases α <;> fin_cases β <;> rfl
  have h1 : photonV P D (bend 0 q) α β = localCT P D 0 (-(bend 0 q)) (α,β) := by
    simp only [photonV, localCT, dotC, Pi.neg_apply, zero_add, mul_one, neg_mul, mul_neg,
      neg_neg]
  have h2 : photonV P D (bend 0 (-q)) β α = localCT P D 0 (-(bend 0 q)) (α,β) := by
    simp only [bend_neg, photonV, localCT, hg, zero_add, mul_one]
    ring
  have h3 : -(zeta * ((((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * ∫ l, innerLoop P α β q l)) =
      totalAt P 0 (Fin.tail q) (α,β) (zeta * q 0) := by
    rw [totalAt, ← mul_neg, ← neg_mul, ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun l => ?_))
    rw [← innerLoop_eq]
    exact neg_mul _ _
  have hv := any_energy hp hd (α,β) (energy_strip hp.toRegulated q) (Fin.tail q)
  rw [← bend_mk] at hv
  rw [← hv, low, Fin.sum_univ_three]
  change _ = oneLoop P D .bubble _ (α,β) + localCT P D 0 _ (α,β) + localCT P D 0 _ (α,β)
  rw [h1, h2, sub_eq_add_neg, h3]
  conv_rhs => rw [bend_mk, one_eq, ← bend_mk]
  ring

/-! ### Contraction with the photon lines -/

/-- The difference of the two photon denominators, squared, times the vacuum polarization. -/
def photonFactor (P : Params) (q : Vec) : ℂ :=
  scalar P (bend 0 q) * ((denC P.mγ 0 (bend 0 q))⁻¹ - (denC P.Λ 0 (bend 0 q))⁻¹) ^ 2

theorem metric_contract (q : CVec) (z : ℂ) (α β : Idx) :
    (∑ α', ∑ β', (Minkowski.metric α α' : ℂ) * (Minkowski.metric β' β : ℂ) *
      (z * (Minkowski.metric α' β' : ℂ) - q α' * q β')) =
        z * (Minkowski.metric α β : ℂ) - lowered q α * lowered q β := by
  fin_cases α <;> fin_cases β <;>
    simp [lowered, Fin.sum_univ_four, Minkowski.metric]
  ring

theorem photon_contract (P : Params) (q : Vec) (α β : Idx) :
    (∑ α', ∑ β', (bridge P 0 (bend 0 q) α α' * bridge P 0 (bend 0 q) β' β) *
      vp P (bend 0 q) (α',β')) =
        -(I * alpha P * photonFactor P q *
          (dotC (bend 0 q) (bend 0 q) * (Minkowski.metric α β : ℂ) -
            lowered (bend 0 q) α * lowered (bend 0 q) β)) := by
  rw [← metric_contract, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β' _ => ?_
  have hi : (1/I : ℂ) * (1/I) = -1 := by
    rw [one_div, ← mul_inv, I_mul_I]; norm_num
  simp only [bridge, phC, vp, Tube.tensor, photonFactor]
  linear_combination ((Minkowski.metric α α' : ℂ) * (Minkowski.metric β' β : ℂ) *
    ((denC P.mγ 0 (bend 0 q))⁻¹ - (denC P.Λ 0 (bend 0 q))⁻¹) ^ 2 * (I * alpha P *
      scalar P (bend 0 q) * (dotC (bend 0 q) (bend 0 q) * (Minkowski.metric α' β' : ℂ) -
        bend 0 q α' * bend 0 q β'))) * hi

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
