/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardTriangleDeriv
public import QED.ChainProof.SetDWardOuterEnergy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Spatial differentiation under the anchored triangle energy integral -/

public section

open MeasureTheory Complex Filter
open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.OneLoop (electronPropagator)
open QED.ChainProof.RepsIntBB

/-- The three energy row forms of a triangle in either orientation. -/
@[expose] def sdTriangleEnergies (o : Bool) (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![t 2, t 2 - t (if o then 1 else 0), t 2 - t 0 - t 1]

private theorem sd_triangle_energyWeights (o : Bool) (t : Fin 3 → ℝ) :
    (sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2) *
        (sdEnergyWeight (sdTriangleEnergies o t 0) *
          sdEnergyWeight (sdTriangleEnergies o t 1) *
          sdEnergyWeight (sdTriangleEnergies o t 2)) ≤
      sdTriangleEnergyMajorant t := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 := sd_energyWeight_nonneg (t 2)
  have h1 := sd_energyWeight_nonneg (t 2 - t (if o then 1 else 0))
  have h2 := sd_energyWeight_le_one (t 2 - t 0 - t 1)
  have hm := mul_le_of_le_one_right (mul_nonneg h0 h1) h2
  cases o <;>
    simp [sdTriangleEnergies] at hm h1 ⊢
  · exact hm.trans (by nlinarith [sq_nonneg (sdEnergyWeight (t 2) - sdEnergyWeight (t 2 - t 0))])
  · exact hm.trans (by nlinarith [sq_nonneg (sdEnergyWeight (t 2) - sdEnergyWeight (t 2 - t 1))])

private theorem sd_norm_triangleWord_le (A B C X Y Z : SetDSpinMatrix) :
    ‖sdTriangleWord A B C X Y Z‖ ≤ 4 * (‖C‖ * ‖Z‖ * ‖B‖ * ‖Y‖ * ‖A‖ * ‖X‖) := by
  unfold sdTriangleWord
  refine (norm_trace_le _).trans ?_
  calc
    4 * (‖C * Z * B * Y * A * X‖) ≤ 4 * (‖C * Z * B * Y * A‖ * ‖X‖) := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ 4 * (‖C * Z * B * Y‖ * ‖A‖ * ‖X‖) := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ 4 * (‖C * Z * B‖ * ‖Y‖ * ‖A‖ * ‖X‖) := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ 4 * (‖C * Z‖ * ‖B‖ * ‖Y‖ * ‖A‖ * ‖X‖) := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ 4 * (‖C‖ * ‖Z‖ * ‖B‖ * ‖Y‖ * ‖A‖ * ‖X‖) := by
      gcongr
      exact norm_mul_le _ _

private theorem sd_norm_triangleWord_factors (A B C : SetDSpinMatrix) (S : Fin 3 → SetDSpinMatrix)
    (K : ℝ) (w : Fin 3 → ℝ) (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i)
    (hS : ∀ i, ‖S i‖ ≤ K * w i) :
    ‖sdTriangleWord A B C (S 0) (S 1) (S 2)‖ ≤
      (4 * ‖A‖ * ‖B‖ * ‖C‖ * K ^ 3) * (w 0 * w 1 * w 2) := by
  have hw₀ := hw 0
  have hw₁ := hw 1
  have hw₂ := hw 2
  calc
    _ ≤ 4 * (‖C‖ * (K * w 2) * ‖B‖ * (K * w 1) * ‖A‖ * (K * w 0)) := by
      refine (sd_norm_triangleWord_le _ _ _ _ _ _).trans ?_
      gcongr <;> exact hS _
    _ = _ := by ring

private theorem sd_norm_triangleTangent_factors (A B C : SetDSpinMatrix)
    (S D : Fin 3 → SetDSpinMatrix) (K : ℝ) (w : Fin 3 → ℝ)
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hS : ∀ i, ‖S i‖ ≤ K * w i)
    (hD : ∀ i, ‖D i‖ ≤ K * w i) :
    ‖sdTriangleWord A B C (D 0) (S 1) (S 2) +
        sdTriangleWord A B C (S 0) (D 1) (S 2) +
        sdTriangleWord A B C (S 0) (S 1) (D 2)‖ ≤
      (3 * (4 * ‖A‖ * ‖B‖ * ‖C‖ * K ^ 3)) * (w 0 * w 1 * w 2) := by
  let U₀ : Fin 3 → SetDSpinMatrix := ![D 0, S 1, S 2]
  let U₁ : Fin 3 → SetDSpinMatrix := ![S 0, D 1, S 2]
  let U₂ : Fin 3 → SetDSpinMatrix := ![S 0, S 1, D 2]
  have h0 (j : Fin 3) : ‖U₀ j‖ ≤ K * w j := by
    fin_cases j
    · exact hD 0
    · exact hS 1
    · exact hS 2
  have h1 (j : Fin 3) : ‖U₁ j‖ ≤ K * w j := by
    fin_cases j
    · exact hS 0
    · exact hD 1
    · exact hS 2
  have h2 (j : Fin 3) : ‖U₂ j‖ ≤ K * w j := by
    fin_cases j
    · exact hS 0
    · exact hS 1
    · exact hD 2
  let R := 4 * ‖A‖ * ‖B‖ * ‖C‖ * K ^ 3
  let Y := w 0 * w 1 * w 2
  have hA := sd_norm_triangleWord_factors A B C U₀ K w hK hw h0
  have hB := sd_norm_triangleWord_factors A B C U₁ K w hK hw h1
  have hC := sd_norm_triangleWord_factors A B C U₂ K w hK hw h2
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)).trans ?_
  change R * Y + R * Y + R * Y ≤ 3 * R * Y
  linarith

private theorem sd_continuous_triangleWord_comp {Z : Type*} [TopologicalSpace Z]
    (A B C : SetDSpinMatrix) {X Y W : Z → SetDSpinMatrix}
    (hX : Continuous X) (hY : Continuous Y) (hW : Continuous W) :
    Continuous (fun t => sdTriangleWord A B C (X t) (Y t) (W t)) :=
  (((((hW.const_mul C).mul_const B).mul hY).mul_const A).mul hX).matrix_trace

/-- With the energy row form fixed, the common spatial displacement of the triangle. -/
@[expose] def sdDisplacedTriangleMomentum (o : Bool) (a : ℝ)
    (s : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : Fin 3 → ℝ) (x : ℝ) (j : Fin 3) :
    Fin 4 → ℝ :=
  Fin.cons (sdTriangleEnergies o t j + a) (s j + x • v)

private theorem sd_displacedTriangle_eq_affine (o : Bool) (a : ℝ) (s : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (t : Fin 3 → ℝ) (x : ℝ) (j : Fin 3) :
    sdDisplacedTriangleMomentum o a s v t x j =
      Fin.cons (sdTriangleEnergies o t j + a) (s j) + x • Fin.cons 0 v := by
  funext k
  refine Fin.cases ?_ (fun _ => ?_) k <;> simp [sdDisplacedTriangleMomentum]

/-- At fixed spatial coordinates, the triangle and its differentiated integrand are integrable
in the three energies. Spatial differentiation commutes with this energy integration. -/
theorem sd_hasDerivAt_triangle_energyIntegral (M ε : ℝ) (hε : 0 < ε)
    (A B C : SetDSpinMatrix) (o : Bool) (a : ℝ)
    (s : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (x₀ : ℝ)
    (E : (Fin 3 → ℝ) → ℂ) (hE : Continuous E)
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (hbound : ∀ t,
      ‖E t‖ ≤ K₀ * (sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2)) :
    let k (x : ℝ) (t : Fin 3 → ℝ) := sdDisplacedTriangleMomentum o a s v t x
    let F (x : ℝ) (t : Fin 3 → ℝ) := E t * sdTriangleWord A B C
      (electronPropagator M ε (k x t 0)) (electronPropagator M ε (k x t 1))
      (electronPropagator M ε (k x t 2))
    let J (x : ℝ) (t : Fin 3 → ℝ) := E t *
      sdTriangleTangent M ε A B C (k x t) (Fin.cons 0 v)
    Integrable (F x₀) ∧ Integrable (J x₀) ∧
      HasDerivAt (fun x => ∫ t, F x t) (∫ t, J x₀ t) x₀ := by
  dsimp only
  let k (x : ℝ) (t : Fin 3 → ℝ) := sdDisplacedTriangleMomentum o a s v t x
  let S x t j := electronPropagator M ε (k x t j)
  let T x t j := sdPropDerivative M ε (k x t j) (Fin.cons 0 v)
  let F x t := E t * sdTriangleWord A B C (S x t 0) (S x t 1) (S x t 2)
  let J x t := E t * sdTriangleTangent M ε A B C (k x t) (Fin.cons 0 v)
  change Integrable (F x₀) ∧ Integrable (J x₀) ∧
    HasDerivAt (fun x => ∫ t, F x t) (∫ t, J x₀ t) x₀
  let B₀ := ∑ j : Fin 3, ‖s j‖
  let B₁ := B₀ + (|x₀| + 1) * ‖v‖
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hsp (x : ℝ) (hx : x ∈ Metric.ball x₀ 1) (j : Fin 3) : ‖s j + x • v‖ ≤ B₁ := by
    have hdist : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hxv : |x| ≤ |x₀| + 1 := by
      have hh := abs_add_le (x - x₀) x₀
      rw [sub_add_cancel] at hh
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (s j))
      (Finset.mem_univ j)) (mul_le_mul_of_nonneg_right hxv (norm_nonneg _))
  obtain ⟨K₁, hK₁, hS⟩ := sd_prop_energy_bound M ε a B₁ hε hB₁
  obtain ⟨K₂, hK₂, hT⟩ := sd_spatialPropDerivative_energy_bound M ε a B₁ hε hB₁ (Fin.cons 0 v) rfl
  let K := max K₁ K₂
  have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
  let R := 4 * ‖A‖ * ‖B‖ * ‖C‖ * K ^ 3
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let W (t : Fin 3 → ℝ) (j : Fin 3) := sdEnergyWeight (sdTriangleEnergies o t j)
  have hW (t) (j) : 0 ≤ W t j := sd_energyWeight_nonneg _
  have hs (x t) (hx : x ∈ Metric.ball x₀ 1) (j : Fin 3) : ‖S x t j‖ ≤ K * W t j :=
    (hS _ _ (hsp x hx j)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW t j))
  have ht (x t) (hx : x ∈ Metric.ball x₀ 1) (j : Fin 3) : ‖T x t j‖ ≤ K * W t j :=
    (hT _ _ (hsp x hx j)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW t j))
  have hF (x t) (hx : x ∈ Metric.ball x₀ 1) : ‖F x t‖ ≤
      (K₀ * R) * sdTriangleEnergyMajorant t := by
    change ‖E t * sdTriangleWord A B C (S x t 0) (S x t 1) (S x t 2)‖ ≤ _
    rw [norm_mul]
    have hn := sd_norm_triangleWord_factors A B C (S x t) K (W t) hK (hW t) (hs x t hx)
    refine (mul_le_mul (hbound t) hn (norm_nonneg _) (by positivity)).trans ?_
    rw [show K₀ * (sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2) *
        (R * (W t 0 * W t 1 * W t 2)) =
      (K₀ * R) * ((sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2) *
        (W t 0 * W t 1 * W t 2)) by ring]
    exact mul_le_mul_of_nonneg_left (sd_triangle_energyWeights o t) (by positivity)
  have hJ (x t) (hx : x ∈ Metric.ball x₀ 1) : ‖J x t‖ ≤
      (K₀ * (3 * R)) * sdTriangleEnergyMajorant t := by
    let Y := W t 0 * W t 1 * W t 2
    have hn : ‖sdTriangleTangent M ε A B C (k x t) (Fin.cons 0 v)‖ ≤ 3 * R * Y :=
      sd_norm_triangleTangent_factors A B C (S x t) (T x t) K (W t) hK (hW t)
        (hs x t hx) (ht x t hx)
    change ‖E t * sdTriangleTangent M ε A B C (k x t) (Fin.cons 0 v)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (hbound t) hn (norm_nonneg _) (by positivity)).trans ?_
    rw [show K₀ * (sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2) * (3 * R * Y) =
        (K₀ * (3 * R)) * ((sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2) * Y) by ring]
    exact mul_le_mul_of_nonneg_left (sd_triangle_energyWeights o t) (by positivity)
  have hcont (x : ℝ) (i : Fin 3) : Continuous (fun t => k x t i) := by
    unfold k sdDisplacedTriangleMomentum
    fin_cases i <;> simp [sdTriangleEnergies] <;> fun_prop
  have hCS (x : ℝ) (i : Fin 3) : Continuous (fun t => S x t i) :=
    (sd_continuous_propagator M ε hε).comp (hcont x i)
  have hCT (x : ℝ) (i : Fin 3) : Continuous (fun t => T x t i) :=
    (sd_continuous_propDerivative M ε hε _).comp (hcont x i)
  have hCF (x : ℝ) : Continuous (F x) :=
    hE.mul (sd_continuous_triangleWord_comp A B C (hCS x 0) (hCS x 1) (hCS x 2))
  have hCJ (x : ℝ) : Continuous (J x) :=
    hE.mul (((sd_continuous_triangleWord_comp A B C (hCT x 0) (hCS x 1) (hCS x 2)).add
      (sd_continuous_triangleWord_comp A B C (hCS x 0) (hCT x 1) (hCS x 2))).add
      (sd_continuous_triangleWord_comp A B C (hCS x 0) (hCS x 1) (hCT x 2)))
  have hIF : Integrable (F x₀) :=
    (sd_integrable_triangleEnergyMajorant.const_mul (K₀ * R)).mono' (hCF x₀).aestronglyMeasurable
      (Eventually.of_forall fun t => hF x₀ t (Metric.mem_ball_self (by norm_num)))
  have hDiff (t : Fin 3 → ℝ) (x : ℝ) : HasDerivAt (fun z => F z t) (J x t) x := by
    have h := sd_hasDerivAt_triangleTangent M ε hε A B C
      (fun i => Fin.cons (sdTriangleEnergies o t i + a) (s i)) (Fin.cons 0 v) x
    have he (y : ℝ) : k y t = fun i =>
        Fin.cons (sdTriangleEnergies o t i + a) (s i) + y • Fin.cons 0 v := by
      exact funext (sd_displacedTriangle_eq_affine o a s v t y)
    simp only [F, J, S, he]
    exact h.const_mul (E t)
  exact ⟨hIF, hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun x => (hCF x).aestronglyMeasurable) hIF (hCJ x₀).aestronglyMeasurable
    (Eventually.of_forall fun t x hx => hJ x t hx)
    (sd_integrable_triangleEnergyMajorant.const_mul (K₀ * (3 * R)))
    (Eventually.of_forall fun t x _ => hDiff t x)⟩

end QED.ChainProof.SetDNest

end
