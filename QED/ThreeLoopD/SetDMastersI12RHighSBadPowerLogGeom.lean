/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPowerLogOps
import Mathlib.Algebra.Field.GeomSum

/-!
# Set (d), master I₁₂: endpoint expansion under an affine kernel

A regular affine denominator has a geometric expansion. Truncating
the product with a known power-log expansion and integrating yields
the next approximation to an HPL at either endpoint.
-/

public section

open Set Real Filter Asymptotics
open scoped Topology

namespace QED.ThreeLoopD

private noncomputable def i12HSBadGeomPoly (n : ℕ) (a b t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, a * b ^ j * t ^ j

private theorem i12HSBadGeomPoly_remainder (n : ℕ) (a b : ℝ) :
    (fun t => a / (1 - b * t) - i12HSBadGeomPoly n a b t)
      =O[𝓝[>] 0] (fun t => t ^ (n : ℝ)) := by
  let c : ℝ → ℝ := fun t => a * b ^ n / (1 - b * t)
  have hc : ContinuousAt c 0 := by unfold c; fun_prop (disch := norm_num)
  have hC : c =O[𝓝[>] 0] (fun t : ℝ => t ^ (0 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).isBigO_one ℝ
  have hn : (fun t : ℝ => t ^ n) =O[𝓝[>] 0] (fun t : ℝ => t ^ (n : ℝ)) := by
    simp only [Real.rpow_natCast]
    exact isBigO_refl _ _
  have H := i12HSBad_isBigO_mul_rpow hn hC
  rw [add_zero] at H
  apply H.congr' ?_ Filter.EventuallyEq.rfl
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, b * t ≠ 1 := by
    have H : ContinuousAt (fun t : ℝ => b * t) 0 := by fun_prop
    exact (H.eventually (isOpen_ne.mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h0] with t ht
  have hne : 1 - b * t ≠ 0 := fun h => ht (by linarith)
  have he : i12HSBadGeomPoly n a b t = a * ∑ j ∈ Finset.range n, (b * t) ^ j := by
    unfold i12HSBadGeomPoly
    simp only [Finset.mul_sum, mul_pow, mul_assoc]
  rw [he, geom_sum_eq ht]
  have hh : b * t - 1 = -(1 - b * t) := by ring
  unfold c
  rw [hh, div_neg]
  field_simp [hne]
  rw [mul_pow]
  ring

private theorem i12HSBadGeomPoly_bounded (n : ℕ) (a b : ℝ) :
    i12HSBadGeomPoly n a b =O[𝓝[>] 0] (fun t : ℝ => t ^ (0 : ℝ)) := by
  have hc : ContinuousAt (i12HSBadGeomPoly n a b) 0 := by
    unfold i12HSBadGeomPoly
    fun_prop
  simpa only [Real.rpow_zero] using
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).isBigO_one ℝ

/-- Integrating through a regular affine kernel gives a power-log expansion at the next order. -/
theorem i12HSBadPowerLogGeom_approx {f g : ℝ → ℝ} (n : ℕ) (a b c : ℝ)
    (ms : List I12HSBadPowerLogTerm) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (a / (1 - b * t) * g t) t)
    (hg : g =O[𝓝[>] 0] fun t => t ^ (δ - 1))
    (hm : (fun t => g t - i12HSBadPowerLogEval ms t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ - 1)))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    (fun t => f t - i12HSBadPowerLogEval
      (i12HSBadPowerLogConstant c :: i12HSBadPowerLogGeomInt n a b ms) t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
  let P := i12HSBadPowerLogGeom n a b ms
  let L := i12HSBadPowerLogLow n P
  let H := i12HSBadPowerLogHigh n P
  let A := i12HSBadPowerLogGeomInt n a b ms
  let Q := i12HSBadGeomPoly n a b
  let K := fun t : ℝ => a / (1 - b * t)
  have h1 := i12HSBad_isBigO_mul_rpow (i12HSBadGeomPoly_remainder n a b) hg
  rw [show (n : ℝ) + (δ - 1) = n + δ - 1 by ring] at h1
  have h2 := i12HSBad_isBigO_mul_rpow (i12HSBadGeomPoly_bounded n a b) hm
  rw [zero_add] at h2
  have h3 := i12HSBadPowerLogEval_isBigO H (a := (n : ℝ)) (δ := 1 - δ)
    (fun m hh => by
      have hh' : n ≤ m.power := of_decide_eq_true (List.mem_filter.mp hh).2
      exact_mod_cast hh') (by linarith)
  rw [show (n : ℝ) - (1 - δ) = n + δ - 1 by ring] at h3
  have hr : (fun t => K t * g t - i12HSBadPowerLogEval L t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ - 1)) := by
    refine ((h1.add h2).add h3).congr_left fun t => ?_
    have he := i12HSBadPowerLogEval_partition n P t
    rw [show P = i12HSBadPowerLogGeom n a b ms from rfl, i12HSBadPowerLogEval_geom] at he
    change Q t * i12HSBadPowerLogEval ms t =
      i12HSBadPowerLogEval L t + i12HSBadPowerLogEval H t at he
    change (K t - Q t) * g t + Q t * (g t - i12HSBadPowerLogEval ms t) +
      i12HSBadPowerLogEval H t = _
    linear_combination -he
  have hA := tendsto_i12HSBadPowerLogGeomInt n a b ms
  have H0 : Tendsto (fun t => f t - (c + i12HSBadPowerLogEval A t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero, sub_self] using hf.sub (hA.const_add c)
  have Hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u => f u - (c + i12HSBadPowerLogEval A u))
        (K t * g t - i12HSBadPowerLogEval L t) t :=
    (hd t ht).sub ((hasDerivAt_i12HSBadPowerLogGeomInt n a b ms ht.1).const_add c)
  refine (i12HSBad_isBigO_of_derivative (by positivity) Hd hr H0).congr_left fun t => ?_
  rw [i12HSBadPowerLogEval_constant_cons]

end QED.ThreeLoopD
