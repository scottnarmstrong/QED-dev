/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H7
public import QED.ThreeLoopE.SetEI1IdPf
public import QED.ThreeLoopE.SetEI1IdRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditions of the identity of side B hold almost everywhere

At `(h, D, k) = c (p (1 + q), q - p, 1 + p)` the three polynomials of `I1IdGen` are, up to positive
factors, `p ^ 2 - q`, `p ^ 2 - p - q` and `q (1 + p) - (p ^ 2 - p)`. Each vanishes for one `q` at
fixed `p`.

`i1Id_ae`: for almost every `(p, q)`, the parameters satisfy `I1IdGen` and `I1IdDom`, and almost
every `u` satisfies `I1BGen` and is not a root of the kernels.
-/

public section

open MeasureTheory QED.Polylog

namespace QED.ThreeLoopE

/-- Almost every `(p, q)` is outside the three curves of `I1IdGen`. -/
theorem i1Id_ae_pq : ∀ᵐ x ∂i1fDlog2, x.2 ≠ x.1 ^ 2 ∧ x.2 ≠ x.1 ^ 2 - x.1 ∧
    x.2 * (1 + x.1) ≠ x.1 ^ 2 - x.1 := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.2 ≠ x.1 ^ 2 ∧ x.2 ≠ x.1 ^ 2 - x.1 ∧
      x.2 * (1 + x.1) ≠ x.1 ^ 2 - x.1} := by
    refine (measurableSet_eq_fun ?_ ?_).compl.inter
      ((measurableSet_eq_fun ?_ ?_).compl.inter (measurableSet_eq_fun ?_ ?_).compl) <;> fun_prop
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [ae_dlog_pos] with p hp
  filter_upwards [i1B_ae_ne (p ^ 2), i1B_ae_ne (p ^ 2 - p), i1B_ae_ne ((p ^ 2 - p) / (1 + p))]
    with q h1 h2 h3
  exact ⟨h1, h2, fun h => h3 ((eq_div_iff (by positivity)).2 h)⟩

/-- **The conditions hold almost everywhere.** -/
theorem i1Id_ae : ∀ᵐ x ∂i1fDlog2, ∃ h D k, i1BTri x.1 x.2 = (h, D, k) ∧ I1IdGen h D k ∧
    I1IdDom h D k √(k * (D + k)) ∧
    ∀ᵐ u ∂dlogMeasure, I1BGen h D k u ∧ u ∉ i1IdL h D k √(k * (D + k)) := by
  filter_upwards [i1B_ae_pq, i1Id_ae_pq] with x ⟨hp, hq, h1, h2⟩ ⟨g1, g2, g3⟩
  obtain ⟨p, q⟩ := x
  obtain ⟨c, hc, e⟩ := i1BTri_eq hp hq h1
  obtain ⟨h, D, k, e', -, -, hg⟩ := i1B_ae_gen hp hq h1 h2
  refine ⟨h, D, k, e', ?_⟩
  rw [e, Prod.mk.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl, rfl⟩ := e'
  simp only at hp hq h1 h2 g1 g2 g3
  have hf : c ^ 3 * ((1 + p) * (1 + q) ^ 2) ≠ 0 := by positivity
  have hG : 0 < c * (q - p) + c * (1 + p) := by
    rw [show c * (q - p) + c * (1 + p) = c * (1 + q) by ring]; positivity
  have hH : 0 < c * (p * (1 + q)) + c * (q - p) := by
    rw [show c * (p * (1 + q)) + c * (q - p) = c * (q * (1 + p)) by ring]; positivity
  have hk : 0 < c * (1 + p) := by positivity
  have hkG := mul_pos hk hG
  refine ⟨⟨fun h0 => g1 ?_, fun h0 => g2 ?_, fun h0 => g3 ?_⟩, ⟨by positivity, hk, hG, hH,
    mul_ne_zero hc.ne' (sub_ne_zero.2 h1.symm), fun h0 => h2 ?_, Real.sqrt_pos.2 hkG,
    Real.sq_sqrt hkG.le⟩, ?_⟩
  · have := (mul_eq_zero.1 (show c ^ 3 * ((1 + p) * (1 + q) ^ 2) * (p ^ 2 - q) = 0 by
      rw [← h0]; ring)).resolve_left hf
    linarith
  · have := (mul_eq_zero.1 (show c ^ 3 * ((1 + p) * (1 + q) ^ 2) * (p ^ 2 - p - q) = 0 by
      rw [← h0]; ring)).resolve_left hf
    linarith
  · have := (mul_eq_zero.1 (show c ^ 3 * ((1 + p) * (1 + q) ^ 2) *
      (q * (1 + p) - (p ^ 2 - p)) = 0 by rw [← h0]; ring)).resolve_left hf
    linarith
  · exact (mul_eq_zero.1 (show c ^ 3 * ((1 + q) * (1 + p)) * (q ^ 2 + (1 + p) * q - p ^ 2) = 0 by
      rw [← h0]; ring)).resolve_left (by positivity)
  · have hZ : ∀ᵐ u ∂dlogMeasure, ∀ r ∈ i1IdZ (c * (p * (1 + q))) (c * (q - p)) (c * (1 + p))
        √(c * (1 + p) * (c * (q - p) + c * (1 + p))), u ≠ r :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun r _ => i1B_ae_ne r
    filter_upwards [hg, hZ] with u hu hu'
    exact ⟨hu, fun hm => hu' u (i1IdL_mem_iff.1 hm) rfl⟩

/-! ### The charts -/

/-- The parameters in the chart `q < p`, with `s = q`. -/
theorem i1BTri_gt {p q : ℝ} (hq : 0 < q) (h : q < p) :
    let g := i1WB2Par ((1 + p) / (1 + q))
    0 < g ∧ i1BTri p q = (q * (1 + g) ^ 2 + 2 * g + 1, -(2 * g + 1), (1 + g) ^ 2) ∧
      √((1 + g) ^ 2 * (-(2 * g + 1) + (1 + g) ^ 2)) = (1 + g) * g := by
  intro g
  have hg : 0 < g := (i1BPar_sq ((one_lt_div (by positivity)).2 (by linarith))).1
  refine ⟨hg, by rw [i1BTri, ite_eq_left h], ?_⟩
  rw [show (1 + g) ^ 2 * (-(2 * g + 1) + (1 + g) ^ 2) = ((1 + g) * g) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The parameters in the chart `p < q`, with `s = p (1 + q) / (1 + p)`. -/
theorem i1BTri_lt {p q : ℝ} (hp : 0 < p) (h : p < q) :
    let g := i1WB2Par ((1 + q) / (1 + p))
    0 < g ∧ i1BTri p q = (p * ((1 + q) / (1 + p)) * g ^ 2, 2 * g + 1, g ^ 2) ∧
      √(g ^ 2 * (2 * g + 1 + g ^ 2)) = (1 + g) * g := by
  intro g
  have hg : 0 < g := (i1BPar_sq ((one_lt_div (by positivity)).2 (by linarith))).1
  refine ⟨hg, by rw [i1BTri, ite_eq_right h.not_gt], ?_⟩
  rw [show g ^ 2 * (2 * g + 1 + g ^ 2) = ((1 + g) * g) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end QED.ThreeLoopE
