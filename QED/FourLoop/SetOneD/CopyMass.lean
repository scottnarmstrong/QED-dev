/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
public import QED.FourLoop.SetOneD.ElectronMassRatio
import QED.ChainProof.SetECrossDeduce
import QED.FourLoop.SetOneD.ElectronMassTwoProof
import QED.FourLoop.SetOneD.ElectronRays

/-!
# The mass counterterms in the bounds for the copies

Three of the bounds in `Remainders` for the function `massRatio` of the ratio of the photon
parameters:

* `massTwoRest_measurable`: the remainder of the second mass counterterm is measurable;
* `restShiftTwo_integrable`: it is integrable over the two photon parameters, the field
  `second`;
* `twoOn_majorant`: the same remainder for the flavours of mass `1 ≤ M`;
* `restShift_integrable`: the first mass counterterm without its singular part is integrable, the
  field `first`;
* `ratio_edge`: `(massRatio r - 9 / 32) / r` is integrable, the field `edge`.

`singular_eq`, `restShift_eq`, `restShiftTwo_eq` identify the functions in `CopyForm` with those for
which the bounds are proved.
-/

@[expose] public section

open MeasureTheory Set QED.FourLoop.Nested QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Copies

theorem singular_eq (a : ℝ) : singular a = massLead a := by
  rw [singular, massLead, mul_div_mul_comm]

theorem restShift_eq : restShift = massRest := by
  funext a
  rw [restShift, massRest, singular_eq]

theorem restShiftTwo_eq (t : ℝ × ℝ) : restShiftTwo massRatio t = massTwoRest t.1 t.2 := by
  rw [restShiftTwo, massTwoRest, restShift_eq, singularTwo, massTwoPole, singular_eq, singular_eq,
    mul_div_assoc]

/-- The field `first` of `Remainders`. -/
theorem restShift_integrable : IntegrableOn restShift (Ioi 0) :=
  restShift_eq ▸ massRest_integrable_self

/-- The field `edge` of `Remainders` for `massRatio`. -/
theorem ratio_edge : IntegrableOn (fun r => (massRatio r - 9 / 32) / r) (Ioi 0) := by
  refine ((logMajor_integrable (δ := 1 / 2) (by norm_num)).const_mul 5).mono'
    ((massRatio_measurable.sub_const _).div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h0 : 0 < r := hr
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h0, half_eq, div_eq_mul_inv, mul_comm r⁻¹, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (massRatio_bound h0) (inv_pos.mpr h0).le

/-! ### The second mass counterterm -/

/-- The integral of a table over the electron parameters is measurable in the photon parameters. -/
theorem table_measurable (S : ThreeLoopE.ThmR.Data) (q : ℕ) : StronglyMeasurable fun t : ℝ × ℝ =>
    ∫ y in DimReg.DilVal.orth (Fin q), S.dens 4 (Fin.append ![t.1, t.2] y) := by
  have h : Measurable fun p : (ℝ × ℝ) × (Fin q → ℝ) =>
      S.dens 4 (Fin.append ![p.1.1, p.1.2] p.2) := by
    refine (ChainProof.SetECrossMaj.measurable_dens S 4).comp (Measurable.of_eval fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      fin_cases j
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  exact h.stronglyMeasurable.integral_prod_right

/-- **The remainder of the second mass counterterm is measurable** for positive photon
parameters. -/
theorem massTwoRest_measurable :
    Measurable (quadrant.indicator fun t => massTwoRest t.1 t.2) := by
  have h : Measurable fun t : ℝ × ℝ => massTables t.1 t.2 :=
    ((table_measurable _ 3).add (table_measurable _ 2)).measurable
  have h1 : Measurable fun t : ℝ × ℝ =>
      ((massTables t.1 t.2 + massTables t.2 t.1) / 128).re :=
    Complex.measurable_re.comp ((h.add (h.comp measurable_swap)).div_const 128)
  convert h1.indicator quadrant_measurable using 1
  refine indicator_congr fun t ht => ?_
  rw [← massTwoStatement t.1 t.2 ht.1 ht.2, Complex.ofReal_re]

/-- The field `second` of `Remainders` for `massRatio`. -/
theorem restShiftTwo_integrable : IntegrableOn (restShiftTwo massRatio) quadrant := by
  obtain ⟨K, -, hK⟩ := massTwoRest_bound
  have hi := logMajor_integrable (δ := 1 / 36) (by norm_num)
  have hg : IntegrableOn (fun t : ℝ × ℝ => K * (logMajor (1 / 36) t.1 * logMajor (1 / 36) t.2))
      quadrant := by
    rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Integrable.mul_prod hi hi).const_mul K
  refine hg.mono' ?_ ?_
  · refine massTwoRest_measurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
    rw [indicator_of_mem ht, restShiftTwo_eq]
  · filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
    rw [Real.norm_eq_abs, restShiftTwo_eq, ← mul_assoc]
    exact hK t.1 t.2 ht.1 ht.2

/-- **The remainder of the second mass counterterm for a flavour of mass `1 ≤ M`** is measurable
and has an integrable majorant. -/
theorem twoOn_majorant {M : ℝ} (hM : 1 ≤ M) : Measurable (twoOn M) ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ a b : ℝ, 0 < a → 0 < b →
      |twoOn M (a, b)| ≤ C * (logMajor (1 / 36) a * logMajor (1 / 36) b) := by
  obtain ⟨K, h0, hK⟩ := massTwoRest_bound
  exact ⟨twoOn_measurable massTwoRest_measurable M, K + 19 * M ^ 4, by positivity,
    fun a b ha hb => twoOn_bound (by norm_num) hM hK ha hb⟩

end QED.FourLoop.QuenchedLoop.Copies

end
