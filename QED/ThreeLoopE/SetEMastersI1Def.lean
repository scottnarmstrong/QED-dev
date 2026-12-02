/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersLaurent
public import QED.Integration.FeynmanParameterGeneral
public import QED.ThreeLoopD.SetDMastersI3FAnalytic

/-!
# Set (e) master I₁

In the pinned Laporta–Remiddi (1996) source (`sources/manifest.json`, eq. (9) and the
list before eq. (14)), I₁ has all eight denominators and numerator `p·k₂`.
At zero regulator its value is `5ζ₅ - π²ζ₃/2` (eq. (12)).

Use Schwinger parameters `y 0, …, y 7` on `D₁, …, D₈` and the conventions of
`QED.DimReg.LR96Family`. Write `Σ yᵢ Dᵢ = kᵀ A k - 2 (Bp)·k + C`. The two
Symanzik polynomials are `U = det A` and `F = U C - p² Bᵀ adj(A) B` at `p² = -1`.
Completing the square changes the numerator to `p² (adj(A) B)₂ / U = -Q/U` after
the odd Gaussian term integrates to zero. With eight denominators and three loops,
the Gaussian and radial factors give

`I₁ = π^(3ε) Γ(2 + 3ε) ∫_Δ (-Q) U^(-1+4ε) F^(-2-3ε)`.

The projective integral uses Lebesgue measure in the first seven coordinates, with
the eighth given by the unit-sum constraint.
-/

@[expose] public section

open MeasureTheory Set Complex Filter Topology Real QED.Polylog QED.ThreeLoopD
open QED.Integration.Feynman (simplexSet simplexPoint)

namespace QED.ThreeLoopE

/-- The first Symanzik polynomial of the triple cross, `y i` on `D_(i+1)`. -/
def i1U (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 * y 7 + y 0 * y 2 * y 4 +
    y 0 * y 2 * y 6 + y 0 * y 2 * y 7 + y 0 * y 3 * y 4 + y 0 * y 3 * y 6 + y 0 * y 3 * y 7
    + y 0 * y 4 * y 6 + y 0 * y 6 * y 7 + y 1 * y 2 * y 3 + y 1 * y 2 * y 5 + y 1 * y 2 * y
    6 + y 1 * y 3 * y 4 + y 1 * y 3 * y 5 + y 1 * y 3 * y 6 + y 1 * y 3 * y 7 + y 1 * y 4 *
    y 5 + y 1 * y 4 * y 6 + y 1 * y 5 * y 7 + y 1 * y 6 * y 7 + y 2 * y 3 * y 4 + y 2 * y 3
    * y 6 + y 2 * y 3 * y 7 + y 2 * y 4 * y 5 + y 2 * y 4 * y 6 + y 2 * y 5 * y 6 + y 2 * y
    5 * y 7 + y 2 * y 6 * y 7 + y 3 * y 4 * y 5 + y 3 * y 5 * y 6 + y 3 * y 5 * y 7 + y 4 *
    y 5 * y 6 + y 5 * y 6 * y 7

/-- The second Symanzik polynomial on shell (`p² = -1`). -/
def i1F (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 1 * y 2 ^ 2 + y 0 * y 1 * y 3 ^ 2 + y 0 * y 1 * y 4 ^ 2 + y 0 * y 2 * y 1 ^ 2 + y
    0 * y 2 * y 4 ^ 2 + y 0 * y 3 * y 1 ^ 2 + y 0 * y 3 * y 4 ^ 2 + y 0 * y 4 * y 1 ^ 2 + y
    0 * y 4 * y 2 ^ 2 + y 0 * y 4 * y 3 ^ 2 + y 0 * y 6 * y 2 ^ 2 + y 0 * y 6 * y 3 ^ 2 + y
    0 * y 6 * y 4 ^ 2 + y 0 * y 7 * y 1 ^ 2 + y 0 * y 7 * y 2 ^ 2 + y 0 * y 7 * y 3 ^ 2 + y
    1 * y 2 * y 0 ^ 2 + y 1 * y 2 * y 3 ^ 2 + y 1 * y 3 * y 0 ^ 2 + y 1 * y 3 * y 2 ^ 2 + y
    1 * y 3 * y 4 ^ 2 + y 1 * y 4 * y 0 ^ 2 + y 1 * y 4 * y 3 ^ 2 + y 1 * y 5 * y 2 ^ 2 + y
    1 * y 5 * y 3 ^ 2 + y 1 * y 5 * y 4 ^ 2 + y 1 * y 6 * y 2 ^ 2 + y 1 * y 6 * y 3 ^ 2 + y
    1 * y 6 * y 4 ^ 2 + y 1 * y 7 * y 0 ^ 2 + y 1 * y 7 * y 3 ^ 2 + y 2 * y 3 * y 1 ^ 2 + y
    2 * y 3 * y 4 ^ 2 + y 2 * y 4 * y 0 ^ 2 + y 2 * y 4 * y 3 ^ 2 + y 2 * y 5 * y 1 ^ 2 + y
    2 * y 5 * y 4 ^ 2 + y 2 * y 6 * y 0 ^ 2 + y 2 * y 6 * y 1 ^ 2 + y 2 * y 6 * y 3 ^ 2 + y
    2 * y 6 * y 4 ^ 2 + y 2 * y 7 * y 0 ^ 2 + y 2 * y 7 * y 3 ^ 2 + y 3 * y 4 * y 0 ^ 2 + y
    3 * y 4 * y 1 ^ 2 + y 3 * y 4 * y 2 ^ 2 + y 3 * y 5 * y 1 ^ 2 + y 3 * y 5 * y 4 ^ 2 + y
    3 * y 6 * y 0 ^ 2 + y 3 * y 6 * y 1 ^ 2 + y 3 * y 6 * y 2 ^ 2 + y 3 * y 7 * y 0 ^ 2 + y
    3 * y 7 * y 1 ^ 2 + y 3 * y 7 * y 2 ^ 2 + y 4 * y 5 * y 1 ^ 2 + y 4 * y 5 * y 2 ^ 2 + y
    4 * y 5 * y 3 ^ 2 + y 4 * y 6 * y 0 ^ 2 + y 4 * y 6 * y 1 ^ 2 + y 4 * y 6 * y 2 ^ 2 + y
    5 * y 6 * y 2 ^ 2 + y 5 * y 6 * y 3 ^ 2 + y 5 * y 6 * y 4 ^ 2 + y 5 * y 7 * y 1 ^ 2 + y
    5 * y 7 * y 2 ^ 2 + y 5 * y 7 * y 3 ^ 2 + y 6 * y 7 * y 0 ^ 2 + y 6 * y 7 * y 1 ^ 2 + y
    6 * y 7 * y 2 ^ 2 + 2 * y 0 * y 1 * y 2 * y 3 + 2 * y 0 * y 1 * y 2 * y 4 + 2 * y 0 * y
    1 * y 2 * y 6 + 2 * y 0 * y 1 * y 2 * y 7 + 2 * y 0 * y 1 * y 3 * y 6 + 2 * y 0 * y 1 *
    y 3 * y 7 + 2 * y 0 * y 1 * y 4 * y 6 + 2 * y 0 * y 1 * y 6 * y 7 + 2 * y 0 * y 2 * y 3
    * y 4 + 2 * y 0 * y 2 * y 3 * y 6 + 2 * y 0 * y 2 * y 3 * y 7 + 2 * y 0 * y 2 * y 4 * y
    6 + 2 * y 0 * y 2 * y 6 * y 7 + 2 * y 0 * y 3 * y 4 * y 6 + 2 * y 1 * y 2 * y 3 * y 4 +
    2 * y 1 * y 2 * y 3 * y 5 + 2 * y 1 * y 2 * y 3 * y 6 + 2 * y 1 * y 2 * y 3 * y 7 + 2 *
    y 1 * y 2 * y 4 * y 5 + 2 * y 1 * y 2 * y 4 * y 6 + 2 * y 1 * y 2 * y 5 * y 7 + 2 * y 1
    * y 2 * y 6 * y 7 + 2 * y 1 * y 3 * y 4 * y 5 + 2 * y 1 * y 3 * y 4 * y 6 + 2 * y 1 * y
    3 * y 5 * y 7 + 2 * y 2 * y 3 * y 4 * y 5 + 2 * y 2 * y 3 * y 4 * y 6 + 2 * y 2 * y 3 *
    y 5 * y 6 + 2 * y 2 * y 3 * y 5 * y 7 + 2 * y 2 * y 4 * y 5 * y 6 + 2 * y 3 * y 4 * y 5
    * y 6 + 4 * y 0 * y 1 * y 3 * y 4

/-- The numerator polynomial: `(adj(A) B)₂`, so that `p·k₂ ↦ p² Q/U = -Q/U` on shell. -/
def i1Q (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 3 * y 7 + y 1 * y 2 * y 3 + y 1 * y 2 * y 5 + y 1 * y 3 * y 5 + y 1 * y 3 * y 7 +
    y 1 * y 4 * y 5 + y 1 * y 5 * y 7 + y 2 * y 3 * y 7 + y 2 * y 5 * y 7 + y 3 * y 5 * y 7
    - y 0 * y 2 * y 4

/-- The projective integral of `I₁`: `∫_Δ (-Q) U^(-1+4ε) F^(-2-3ε)` over the 7-simplex. -/
noncomputable def i1PInt (ε : ℂ) : ℂ :=
  ∫ x in simplexSet 7, -((i1Q (simplexPoint x) : ℝ) : ℂ) *
    (i1U (simplexPoint x) : ℂ) ^ (-1 + 4 * ε) *
    (i1F (simplexPoint x) : ℂ) ^ (-2 - 3 * ε)

/-- `I₁` in the LR96 normalization. -/
noncomputable def lr96I1 (ε : ℂ) : ℂ :=
  QED.DimReg.lr96LoopFactor (4 - 2 * ε) ^ 3 * (Gamma (2 + 3 * ε) * i1PInt ε)

/-- The set (e) master `I₁ C⁻¹`. -/
noncomputable def setEMasterI1 (ε : ℂ) : ℂ := lr96I1 ε / lr96C ε

/-- Analyticity of the projective integral and its value at `0` give the input. -/
theorem hasTruncLaurent_setEMasterI1_of (hA : AnalyticAt ℂ i1PInt 0)
    (h0 : i1PInt 0 = setELaurentI1 0) : HasTruncLaurent setEMasterI1 setELaurentI1 1 := by
  set g : ℂ → ℂ := fun ε => Gamma (2 + 3 * ε) / Gamma (1 + ε) ^ 3 * i1PInt ε with hg
  have hG : AnalyticAt ℂ (fun ε : ℂ => Gamma (2 + 3 * ε) / Gamma (1 + ε) ^ 3) 0 := by
    refine DifferentiableOn.analyticAt (s := Metric.ball 0 (1 / 4)) (fun ε hε => ?_)
      (Metric.ball_mem_nhds 0 (by norm_num))
    have hε' : ‖ε‖ < 1 / 4 := by simpa using hε
    have hr := abs_le.mp ((abs_re_le_norm ε).trans hε'.le)
    have h1 : 0 < (2 + 3 * ε).re := by simp; linarith
    have h2 : 0 < (1 + ε).re := by simp; linarith
    have hG1 : DifferentiableAt ℂ (fun ε : ℂ => Gamma (2 + 3 * ε)) ε :=
      (differentiableAt_Gamma_of_re_pos h1).comp ε (by fun_prop)
    have hG2 : DifferentiableAt ℂ (fun ε : ℂ => Gamma (1 + ε)) ε :=
      (differentiableAt_Gamma_of_re_pos h2).comp ε (by fun_prop)
    exact (hG1.div (hG2.pow 3) (pow_ne_zero _ (Gamma_ne_zero_of_re_pos h2))).differentiableWithinAt
  have hgA : AnalyticAt ℂ g 0 := hG.mul hA
  obtain ⟨p, hp⟩ := hgA
  refine ⟨dslope g 0, hp.has_fpower_series_dslope_fslope.analyticAt, ?_⟩
  have hsmall : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 / 4 :=
    nhdsWithin_le_nhds ((continuous_norm.tendsto (0 : ℂ)).eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 4 by norm_num)))
  filter_upwards [hsmall] with ε hε
  have hr := abs_le.mp ((abs_re_le_norm ε).trans hε.le)
  have h2 : 0 < (1 + ε).re := by simp; linarith
  have hΓ : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero_of_re_pos h2
  have hπ : (π : ℂ) ^ ε ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
  have hgε : setEMasterI1 ε = g ε := by
    simp only [setEMasterI1, lr96I1, lr96C, QED.DimReg.lr96LoopFactor_four_sub, hg]
    field_simp
  have hg0 : g 0 = setELaurentI1 ε := by
    have hΓ2 : Gamma (2 : ℂ) = 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
        mul_one]
    simp only [hg, mul_zero, add_zero, hΓ2, Complex.Gamma_one, one_pow, div_one, one_mul, h0]
    rfl
  have hd := sub_smul_dslope g 0 ε
  rw [sub_zero, smul_eq_mul] at hd
  rw [hgε, pow_one, ← hg0]
  linear_combination -hd

end QED.ThreeLoopE
