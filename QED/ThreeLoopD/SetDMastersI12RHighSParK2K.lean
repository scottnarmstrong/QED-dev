/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2I
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (d), master `I₁₂`: removal of the inverse hyperbolic tangent from the `K₂` kernel

The kernel `QED.ThreeLoopD.i12HSQK2k` in
`QED/ThreeLoopD/SetDMastersI12RHighSParK2I.lean` is the product of `artanh σ` with
the derivative of a quadratic log expression. Integrating by parts leaves that expression
against the rational kernel `1 / (1 - σ²)`. The boundary product vanishes at both ends.
-/

public section

open Real Set Filter Topology MeasureTheory

namespace QED.ThreeLoopD

open QED.Polylog.ParamHPL

/-- A primitive of the factor multiplying `artanh σ` in the weight-three kernel. -/
@[expose] noncomputable def i12HSQK2P (ξ σ : ℝ) : ℝ :=
  24 * i12HSQK2lam ξ σ * (log (1 - σ ^ 2) + log 2 - 3 * log (ξ ^ 2 - 1) / 2) -
    18 * i12HSQK2lam ξ σ ^ 2

private theorem i12HSQK2P_mul_deriv {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => i12HSQKA s * i12HSQK2P ξ s)
      (i12HSQK2k ξ σ + i12HSQK2P ξ σ / (1 - σ ^ 2)) σ := by
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have dLam := (((hasDerivAt_pow 2 σ).const_sub (ξ ^ 2)).log hu.ne').sub_const (log (ξ ^ 2 - 1))
  have dt := ((hasDerivAt_pow 2 σ).const_sub 1).log ht.ne'
  have dP := ((dLam.const_mul 24).mul
    ((dt.add_const (log 2)).sub_const (3 * log (ξ ^ 2 - 1) / 2))).sub
      ((dLam.pow 2).const_mul 18)
  have dA := hasDerivAt_i12HSQKA (show -1 < σ by linarith [hσ.1]) hσ.2
  refine (dA.mul dP).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  unfold i12HSQK2k i12HSQK2P i12HSQK2lam
  ring

private theorem abs_i12HSQK2P_div_le {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    |i12HSQK2P ξ σ / (1 - σ ^ 2)| ≤
      ((84 + 18 / (ξ ^ 2 - 1)) / (ξ ^ 2 - 1)) *
        (|log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|) := by
  obtain ⟨hS, hqlog, hlog2, htlog, -, -, -, hLam0, hLam, -⟩ := i12HSQK2_facts hξ hσ
  set S := |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|
  set q := ξ ^ 2 - 1
  set t := 1 - σ ^ 2
  have hq : 0 < q := by dsimp [q]; nlinarith
  have ht : 0 < t := by dsimp [t]; nlinarith [hσ.1, hσ.2]
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith
  have ha : |log t + log 2 - 3 * log q / 2| ≤ 7 / 2 * S := by
    have e := (abs_add_le (log t + log 2) (-(3 * log q / 2))).trans
      (add_le_add_left (abs_add_le (log t) (log 2)) _)
    rw [abs_neg, abs_of_nonneg i12HSQK_log_two_nonneg, abs_div, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at e
    rw [sub_eq_add_neg]
    linarith
  have hb : i12HSQK2lam ξ σ ≤ 1 / q * S := by
    calc
      _ ≤ t / q := hLam
      _ ≤ 1 / q := div_le_div_of_nonneg_right ht1 hq.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hS
  have hc : i12HSQK2lam ξ σ / t ≤ 1 / q := by
    rw [div_le_iff₀ ht, div_mul_eq_mul_div, one_mul]
    exact hLam
  change |(24 * i12HSQK2lam ξ σ * (log t + log 2 - 3 * log q / 2) -
    18 * i12HSQK2lam ξ σ ^ 2) / t| ≤ (84 + 18 / q) / q * S
  rw [show (24 * i12HSQK2lam ξ σ * (log t + log 2 - 3 * log q / 2) -
      18 * i12HSQK2lam ξ σ ^ 2) / t =
      i12HSQK2lam ξ σ / t * (24 * (log t + log 2 - 3 * log q / 2) -
        18 * i12HSQK2lam ξ σ) by ring, abs_mul,
    abs_of_nonneg (div_nonneg hLam0 ht.le)]
  calc
    _ ≤ (1 / q) * (24 * (7 / 2 * S) + 18 * (1 / q * S)) := by
      apply mul_le_mul hc _ (abs_nonneg _) (by positivity)
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 18), abs_of_nonneg hLam0]
      gcongr
    _ = _ := by ring

private theorem integrableOn_i12HSQK2P_div {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (fun σ => i12HSQK2P ξ σ / (1 - σ ^ 2)) (Ioo (0 : ℝ) 1) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  refine integrableOn_Ioo_of_abs_le_logs (i12HSQK2_S_nonneg ξ)
    (show 0 ≤ (84 + 18 / (ξ ^ 2 - 1)) / (ξ ^ 2 - 1) by positivity) 1
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun σ hσ => by simpa only [pow_one] using abs_i12HSQK2P_div_le hξ hσ)
  have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have hu : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  unfold i12HSQK2P i12HSQK2lam
  fun_prop (disch := assumption)

private theorem tendsto_i12HSQK2P_mul_zero {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (fun σ => i12HSQKA σ * i12HSQK2P ξ σ) (𝓝[>] 0) (𝓝 0) := by
  have hu : ξ ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by nlinarith
  have ht : 1 - (0 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hc : ContinuousAt (i12HSQK2P ξ) 0 := by
    unfold i12HSQK2P i12HSQK2lam
    fun_prop (disch := assumption)
  have hA := continuousAt_i12HSQKA (σ := 0) (by norm_num) (by norm_num)
  change Tendsto (i12HSQKA * i12HSQK2P ξ) (𝓝[>] 0) (𝓝 0)
  simpa only [Pi.mul_apply, i12HSQKA_zero, zero_mul] using
    (hA.mul hc).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem tendsto_i12HSQK2P_mul_one {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (fun σ => i12HSQKA σ * i12HSQK2P ξ σ) (𝓝[<] 1) (𝓝 0) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  set D := (84 + 18 / (ξ ^ 2 - 1)) / (ξ ^ 2 - 1)
  have hD : 0 ≤ D := by positivity
  have hb := tendsto_one_sub_mul_of_abs_le_logs (i12HSQK2_S_nonneg ξ)
    (show 0 ≤ 2 * D by positivity) 2
    (f := fun σ => (1 + σ) * (i12HSQKA σ * (i12HSQK2P ξ σ / (1 - σ ^ 2)))) (by
      intro σ hσ
      obtain ⟨hS, _, _, _, _, _, hA, _, _, _⟩ := i12HSQK2_facts hξ hσ
      set S := |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|
      have hS0 : 0 ≤ S := zero_le_one.trans hS
      have hPS : |i12HSQK2P ξ σ / (1 - σ ^ 2)| ≤ D * S := abs_i12HSQK2P_div_le hξ hσ
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hσ.1] : 0 ≤ 1 + σ)]
      calc
        _ ≤ 2 * (S * (D * S)) := by
          gcongr
          · linarith [hσ.2]
        _ = _ := by ring)
  refine hb.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
  have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  field_simp
  ring

/-- The weight-three integral in the reduction of `K₂` as a quadratic logarithmic
integral with the rational kernel `1 / (1 - σ²)`. -/
theorem integral_i12HSQK2k_eq {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2k ξ σ) =
      -(∫ σ in Ioo (0 : ℝ) 1, i12HSQK2P ξ σ / (1 - σ ^ 2)) := by
  have hP := integrableOn_i12HSQK2P_div hξ
  have h := setIntegral_Ioo_eq_add_of_eq_add_deriv
    (f := i12HSQK2k ξ) (k := fun σ => -(i12HSQK2P ξ σ / (1 - σ ^ 2))) zero_lt_one
    (fun σ _ => by ring) hP.neg (fun _ hσ => i12HSQK2P_mul_deriv hξ hσ)
    ((integrableOn_i12HSQK2k hξ).add hP)
    (tendsto_i12HSQK2P_mul_zero hξ) (tendsto_i12HSQK2P_mul_one hξ)
  simpa only [integral_neg, sub_self, add_zero] using h

end QED.ThreeLoopD
