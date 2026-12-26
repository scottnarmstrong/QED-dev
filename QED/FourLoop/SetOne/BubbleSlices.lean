/-
Adapted from QED/ChainProof/HCLimitNested.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.BubbleWeight
public import QED.ChainProof.HCLimitNested

/-!
# Moving one spatial bubble integral across the photon energy

For every bubble at fixed spatial momentum we only need a crude fourth
power bound in the photon energy. For the one being moved we use the
uniform spatial estimate. After spatial integration it too has fourth
power growth. This lets us repeat the exchange.
-/

@[expose] public section
open Complex MeasureTheory QED.WickModel QED.WickModel.VacuumPolarizationLimit
open QED.ChainProof.HCLimit QED.ChainProof.RepsIntBB
open QED.TwoLoop.NestedVPFubiniBound
namespace QED.ChainPilot.Energy
noncomputable section

abbrev Pair := Fin 4 × Fin 4

structure Regular (P : Params) : Prop where
  hm : 0 < P.m
  hm₁ : P.m < P.M₁
  hm₂ : P.m < P.M₂
  pv₁ : 1 + P.c₁ + P.c₂ = 0
  pv₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0
  he : 0 < P.ε

variable {P : Params} (hp : Regular P) (w : Spatial) (a : Pair)

def slice (P : Params) (w : Spatial) (a : Pair) (t : ℝ) (v : Spatial) : ℂ :=
  ∫ x : ℝ, vacuumPolarizationIntegrand P P.ε (Fin.cons t w) (Fin.cons x v) a.1 a.2

def full (P : Params) (w : Spatial) (a : Pair) (t : ℝ) : ℂ := piEps P (Fin.cons t w) a

theorem full_eq (P : Params) (t : ℝ) : full P w a t = ∫ v, slice P w a t v := rfl

include hp

theorem slice_meas : StronglyMeasurable (fun p : ℝ × Spatial => slice P w a p.1 p.2) := by
  have con : Continuous fun p : ℝ × Spatial => (Fin.cons p.1 w : Vec) :=
    continuous_cons_fst continuous_fst continuous_const
  have hc := (con.prodMk continuous_snd).measurable
  simpa only [Function.comp_def, slice] using
    (stronglyMeasurable_vpTime P hp.he a.1 a.2).comp_measurable hc

theorem slice_decays (v : Spatial) : DecaysLike (fun t => slice P w a t v) (-4) := by
  obtain ⟨C,hC,h⟩ := exists_norm_vpIntegrand_cons_le P hp.he v w a.1 a.2
  apply DecaysLike.mono (n := -1) _ (by decide)
  refine DecaysLike.of_linear (C := C * ∫ x, axis x) fun t => ?_
  have hi : Integrable axis := integrable_inv_one_add_abs_pow (by decide)
  unfold slice
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul (C * (1 + |t|))) ?_) ?_
  swap
  · rw [integral_const_mul]
    exact le_of_eq (by ring)
  refine ae_of_all _ fun x => (h x t).trans ?_
  have h0 := inv_one_add_abs_add_le x t
  calc
    _ ≤ C * ((1 + |t|) * (1 + |x|)⁻¹ * (1 + |x|)⁻¹) := by gcongr
    _ = _ := by simp only [axis, ← inv_pow]; ring

theorem full_meas : StronglyMeasurable (full P w a) := by
  have con : Continuous fun t : ℝ => (Fin.cons t w : Vec) :=
    continuous_cons_fst continuous_id continuous_const
  exact (stronglyMeasurable_vpPi P hp.he a.1 a.2).comp_measurable con.measurable

theorem full_decays : DecaysLike (full P w a) (-4) := by
  obtain ⟨C,hC,h⟩ := exists_norm_vpPi_le hp.hm hp.hm₁ hp.hm₂ hp.pv₁ hp.pv₂ hp.he a.1 a.2
  refine ⟨C * (1+‖w‖)^4, fun t => (h (Fin.cons t w)).trans ?_⟩
  rw [neg_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
  calc
    _ ≤ C * ((1+|t|)*(1+‖w‖))^4 := by gcongr; exact one_add_norm_cons_le t w
    _ = _ := by ring

theorem mixed_int (O : ℝ → ℂ) (hO : StronglyMeasurable O) (dO : DecaysLike O 10) :
    Integrable fun p : ℝ × Spatial => O p.1 * slice P w a p.1 p.2 := by
  obtain ⟨D,d⟩ := dO
  have hD := DecaysLike.const_nonneg d
  obtain ⟨C,hC,h⟩ := exists_norm_spatialG_le_poly hp.hm hp.hm₁ hp.hm₂ hp.pv₁ hp.pv₂ hp.he a.1 a.2
  have it := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2) (by simp; norm_num)
  have iv := integrable_one_add_norm (E:=Spatial) (μ:=volume) (r:=7/2) (by simp [Spatial]; norm_num)
  refine ((it.mul_prod iv).const_mul (D * (C * (1+‖w‖)^(17/2:ℝ)))).mono'
    (((hO.comp_measurable measurable_fst).mul (slice_meas hp w a)).aestronglyMeasurable)
    (ae_of_all _ ?_)
  rintro ⟨t,v⟩
  simp only [Real.norm_eq_abs, norm_mul, slice, integral_vacuumPolarizationIntegrand_time hp.he]
  have hz := h (Fin.cons t w) v
  have h1 := (one_add_abs_pos t)
  have heq : (1+|t|)^(-(3/2:ℝ)) = (1+|t|)^(-(10:ℤ)) * (1+|t|)^(17/2:ℝ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add h1]
    norm_num
  rw [heq]
  refine (mul_le_mul (d t) hz (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ D * (1+|t|)^(-(10:ℤ)) *
        (C * ((1+|t|)^(17/2:ℝ)*(1+‖w‖)^(17/2:ℝ))*(1+‖v‖)^(-(7/2:ℝ))) := by
      gcongr
      exact rpow_cons_le t w (by norm_num)
    _ = _ := by ring

end
end QED.ChainPilot.Energy
end
