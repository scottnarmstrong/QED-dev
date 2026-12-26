/-
Released under Apache 2.0.
-/
module

public import QED.DimReg.OnShellFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative on-shell bounds, linear algebra

The ratio F/U is the maximum of a concave quadratic functional. Restricting
to one coordinate gives a lower bound that detects each soft scale.
-/

@[expose] public section

open Matrix MvPolynomial QED.DimReg

namespace QED.OpenPilot

variable {L N : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}

noncomputable def score (A : Matrix (Fin L) (Fin L) ℝ) (b y : Fin L → ℝ) :=
  2 * (b ⬝ᵥ y) - y ⬝ᵥ (A *ᵥ y)

theorem solve (hA : A.PosDef) (b : Fin L → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]

theorem maximum (hA : A.PosDef) (b y : Fin L → ℝ) :
    score A b y ≤ b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  let u := A⁻¹ *ᵥ b
  have he : A *ᵥ u = b := solve hA b
  have hs : u ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ b := by
    have h := dotProduct_transpose_mulVec A u y
    rwa [hA.isHermitian.isSymm.eq,he] at h
  have hh : 0 ≤ (u-y) ⬝ᵥ (A *ᵥ (u-y)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (u-y)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs, he,
    dotProduct_comm u b,dotProduct_comm y b] at hh
  change 2 * (b ⬝ᵥ y) - y ⬝ᵥ (A *ᵥ y) ≤ b ⬝ᵥ u
  linarith

theorem attained (hA : A.PosDef) (b : Fin L → ℝ) :
    score A b (A⁻¹ *ᵥ b) = b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  rw [score,solve hA,dotProduct_comm _ b]
  ring

theorem coordinate (hA : A.PosDef) (b : Fin L → ℝ) (j : Fin L) :
    (b j)^2 / A j j ≤ b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  refine le_trans ?_ (maximum hA b (Pi.single j (b j / A j j)))
  have h : 0 < A j j := hA.diag_pos
  rw [score,dotProduct_single,single_dotProduct]
  have he : (A *ᵥ Pi.single j (b j / A j j)) j = A j j * (b j / A j j) :=
    dotProduct_single _ _ _
  rw [he]
  field_simp
  linarith

/-- Directly for the two Symanzik polynomials used by QED-dev. -/
theorem ratio_formula (g : OnShellGraph N L)
    (hs : ∀ j : Fin L, ∃ i : Fin N, g.v i = Pi.single j 1)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    eval x g.symF / eval x g.symU =
      g.evalβ x ⬝ᵥ ((g.evalA x)⁻¹ *ᵥ g.evalβ x) := by
  have hdet := (g.posDef_evalA hs hx).det_pos
  have hadj : (g.evalA x).adjugate = (g.evalA x).det • (g.evalA x)⁻¹ := by
    rw [inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdet.ne', one_smul]
  rw [g.eval_symF,g.eval_symU,hadj,smul_mulVec,dotProduct_smul,smul_eq_mul]
  field_simp

/-- Clipped gain of one massive propagator. -/
noncomputable def gain (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 2*t - t^2 else 1

theorem gain_lower (x : ℝ) : 2*x - x^2 ≤ gain x := by
  unfold gain
  split_ifs <;> nlinarith [sq_nonneg (x-1)]

theorem gain_add (x y : ℝ) : gain (x + y) ≤ gain x + gain y := by
  unfold gain
  split_ifs <;> nlinarith [sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (x+y-1)]

theorem gain_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    gain (∑ j ∈ s, f j) ≤ ∑ j ∈ s, gain (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gain]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (gain_add _ _).trans (add_le_add le_rfl ih)

theorem gain_cap {b a : ℝ} (hba : b ≤ a) (ha : 0 < a) (y : ℝ) :
    b * gain y - (a - b) * y^2 ≤ b^2 / a := by
  rw [le_div_iff₀ ha]
  unfold gain
  split_ifs with hn h1
  · have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg y)) ha.le
    nlinarith
  · nlinarith [sq_nonneg (b-a*y)]
  · have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hba)
      (show 0 ≤ y^2 - 1 by nlinarith)) ha.le
    nlinarith [sq_nonneg (a-b)]

end QED.OpenPilot

end
