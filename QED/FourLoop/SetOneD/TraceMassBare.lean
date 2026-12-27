/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassForm
public import QED.FourLoop.SetOneD.ElectronMean
public import QED.FourLoop.SetOneD.ElectronSchwinger
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gaussian integrals of the words without photons

Without photons there is one loop momentum. In the format of nine lines the matrix of the quadratic
form is diagonal, so everything depends on the sum of the parameters and on the fraction `share` of
the lines that carry the external momentum. `bare_gauss` is the Gaussian mean of a product of
scalar products of lines, as an integral over the one loop momentum.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)
open scoped Matrix

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Gaussian integrals over one momentum -/

theorem gauss_vec {b : ℝ} (hb : 0 < b) : Integrable (fun v : Vec => Real.exp (-(b * dotE v v))) ∧
    ∫ v : Vec, Real.exp (-(b * dotE v v)) = (Real.pi / b) ^ 2 := by
  have e : (fun v : Vec => Real.exp (-(b * dotE v v))) = fun v => ∏ i, Real.exp (-b * v i ^ 2) := by
    funext v
    rw [← Real.exp_sum, dotE_self, ← Finset.mul_sum, neg_mul]
  rw [e]
  constructor
  · exact Integrable.fintype_prod (f := fun _ a => Real.exp (-b * a ^ 2))
      fun _ => integrable_exp_neg_mul_sq hb
  · rw [integral_fintype_prod_volume_eq_prod fun (_ : Fin 4) a => Real.exp (-b * a ^ 2)]
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]

/-- The photons that do not occur are integrated out. -/
theorem bridge_none (G : Vec → ℝ) : ∫ ℓ : Fin 3 → Vec, G (ℓ 0) *
    Real.exp (-(dotE (ℓ 1) (ℓ 1) + dotE (ℓ 2) (ℓ 2))) = Real.pi ^ 4 * ∫ x, G x := by
  rw [← joined_preserving.integral_comp joined_embedding]
  have e (z : Vec × (Fin 2 → Vec)) : G (joined z 0) *
      Real.exp (-(dotE (joined z 1) (joined z 1) + dotE (joined z 2) (joined z 2))) =
      G z.1 * ∏ i, Real.exp (-(1 * dotE (z.2 i) (z.2 i))) := by
    rw [Fin.prod_univ_two, ← Real.exp_add]
    simp only [joined, Matrix.cons_val]
    ring_nf
  simp only [e]
  rw [Measure.volume_eq_prod, integral_prod_mul G fun q : Fin 2 → Vec =>
    ∏ i, Real.exp (-(1 * dotE (q i) (q i))),
    integral_fintype_prod_volume_eq_prod fun (_ : Fin 2) v => Real.exp (-(1 * dotE v v))]
  simp only [(gauss_vec one_pos).2, Fin.prod_univ_two]
  ring

/-! ### The matrix of the lines -/

variable {m : ℕ} (l : List (Letter 0)) (α : Fin m → ℝ)

theorem row_bare (i : Fin 9) : massRow l i =
    if (i : ℕ) < 6 then ![1, 0, 0] else if (i : ℕ) = 6 then ![0, 1, 0] else
      if (i : ℕ) = 7 then ![0, 0, 1] else 0 := by
  have h (k : List (Letter 0)) (j : Fin 2) : openAt (k.map wide) j = 0 := by
    have : (k.map wide).count (.light j) = 0 := by
      refine List.count_eq_zero.mpr fun hj => ?_
      obtain ⟨b, -, hb⟩ := List.mem_map.mp hj
      cases b with
      | light i => exact i.elim0
      | leg => simp [wide] at hb
      | mass => simp [wide] at hb
    simp [openAt, this]
  simp only [massRow, lineRow, ← List.map_take, h]

/-- `1` for the lines that carry the external momentum, otherwise `0`. -/
def carry (i : Fin 9) : ℝ := massExt l i

theorem carry_cases (i : Fin 9) : carry l i = 0 ∨ carry l i = 1 := by
  unfold carry massExt lineExt
  split_ifs <;> simp

theorem carry_photon : carry l 6 = 0 ∧ carry l 7 = 0 := by
  constructor <;> simp [carry, massExt, lineExt]

/-- A sum over the nine lines. -/
theorem sum_bare (hm : m ≤ 6) (g : Fin 9 → ℝ) : ∑ i, massParam ![] α i * g i =
    ∑ i, α i * g (Fin.castLE (hm.trans (by norm_num)) i) + g 6 + g 7 := by
  interval_cases m <;> simp [Fin.sum_univ_succ, massParam, lineParam] <;> ring_nf

/-- The sum of the parameters. -/
def total : ℝ := ∑ i, α i

/-- The sum of the parameters of the lines that carry the external momentum. -/
def carried (hm : m ≤ 6) : ℝ := ∑ i, α i * carry l (Fin.castLE (hm.trans (by norm_num)) i)

theorem gMat_bare (hm : m ≤ 6) :
    gMat (massRow l) (massParam ![] α) = Matrix.diagonal ![total α, 1, 1] := by
  ext a b
  have h (i : Fin m) : (Fin.castLE (hm.trans (by norm_num)) i : Fin 9).val < 6 :=
    i.2.trans_le hm
  simp only [gMat, Matrix.of_apply]
  rw [sum_bare α hm fun i => (massRow l i a : ℝ) * massRow l i b]
  simp only [row_bare, h, ite_true]
  fin_cases a <;> fin_cases b <;> simp [total]

theorem gVec_bare (hm : m ≤ 6) :
    gVec (massRow l) (massExt l) (massParam ![] α) = ![carried l α hm, 0, 0] := by
  funext a
  have h (i : Fin m) : (Fin.castLE (hm.trans (by norm_num)) i : Fin 9).val < 6 :=
    i.2.trans_le hm
  obtain ⟨h6, h7⟩ := carry_photon l
  simp only [gVec]
  rw [sum_bare α hm fun i => (massExt l i : ℝ) * massRow l i a]
  change ∑ i, α i * (carry l _ * _) + carry l 6 * _ + carry l 7 * _ = _
  rw [h6, h7]
  simp only [row_bare, h, ite_true]
  fin_cases a <;> simp [carried]

theorem gU_bare (hm : m ≤ 6) : gU (massRow l) (massParam ![] α) = total α := by
  rw [gU, gMat_bare l α hm, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

theorem adj_bare (hm : m ≤ 6) : (gMat (massRow l) (massParam ![] α)).adjugate =
    Matrix.diagonal ![1, total α, total α] := by
  rw [gMat_bare l α hm, Matrix.adjugate_fin_three]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

theorem cov_bare (hm : m ≤ 6) {i j : Fin 9} (hi : (i : ℕ) < 6) (hj : (j : ℕ) < 6) :
    cov (massRow l) (massParam ![] α) i j = (total α)⁻¹ * (1 / 2) := by
  simp only [cov, gC, adj_bare l α hm, gU_bare l α hm, row_bare, hi, hj, ite_true,
    Fin.sum_univ_three]
  simp [mul_comm]

theorem mean_bare (hm : m ≤ 6) {i : Fin 9} (hi : (i : ℕ) < 6) :
    mean (massRow l) (massExt l) (massParam ![] α) i = carry l i - carried l α hm / total α := by
  simp only [mean, gS, adj_bare l α hm, gU_bare l α hm, gVec_bare l α hm, row_bare, hi, ite_true,
    Fin.sum_univ_three, Matrix.mulVec_diagonal]
  simp [carry]

theorem rate_bare (hm : m ≤ 6) :
    massRate l ![] α = carried l α hm - carried l α hm ^ 2 / total α := by
  have h : ∑ i, massParam ![] α i * (massExt l i : ℝ) ^ 2 = carried l α hm := by
    rw [sum_bare α hm fun i => (massExt l i : ℝ) ^ 2]
    change ∑ i, α i * carry l _ ^ 2 + carry l 6 ^ 2 + carry l 7 ^ 2 = _
    rw [(carry_photon l).1, (carry_photon l).2, carried]
    have (i : Fin 9) : carry l i ^ 2 = carry l i := by
      rcases carry_cases l i with h | h <;> rw [h] <;> norm_num
    simp [this]
  simp only [massRate, rad, h, gF, adj_bare l α hm, gU_bare l α hm, gVec_bare l α hm]
  simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal, sq]

theorem posDef_bare (hm : m ≤ 6) (hs : 0 < total α) :
    (gMat (massRow l) (massParam ![] α)).PosDef := by
  rw [gMat_bare l α hm]
  refine Matrix.PosDef.diagonal fun i => ?_
  fin_cases i <;> simp [hs]

/-! ### The Gaussian integral over the one loop momentum -/

/-- The momenta of the lines of a word without photons. -/
def bareMom (κ : ℝ) (x : Vec) : Fin 9 → Vec := massMom l κ (x, ![])

theorem bareMom_apply (κ : ℝ) (x : Vec) {i : Fin 9} (hi : (i : ℕ) < 6) (μ : Fin 4) :
    bareMom l κ x i μ = x μ + carry l i * (κ * axis μ) := by
  rw [bareMom, massMom, lineMom_apply, row_bare]
  simp only [hi, ite_true, Fin.sum_univ_three]
  simp [placed, carry]

/-- The electron lines do not depend on the photons that do not occur. -/
theorem lineMom_bare (κ : ℝ) (ℓ : Fin 3 → Vec) {i : Fin 9} (hi : (i : ℕ) < 6) :
    lineMom (massRow l) (massExt l) κ ℓ i = bareMom l κ (ℓ 0) i := by
  funext μ
  rw [bareMom_apply l κ _ hi, lineMom_apply, row_bare]
  simp only [hi, ite_true, Fin.sum_univ_three]
  simp [carry]

theorem lineMom_unused (κ : ℝ) (ℓ : Fin 3 → Vec) :
    lineMom (massRow l) (massExt l) κ ℓ 6 = ℓ 1 ∧ lineMom (massRow l) (massExt l) κ ℓ 7 = ℓ 2 := by
  constructor <;> funext μ <;> rw [lineMom_apply, row_bare] <;>
    simp [Fin.sum_univ_three, massExt, lineExt]

/-- The exponent of the word at the loop momentum `x`. -/
def bareAction (hm : m ≤ 6) (κ : ℝ) (x : Vec) : ℝ :=
  ∑ i, α i * dotE (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))
    (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))

/-- **The Gaussian mean of a product of scalar products of the lines of a word without photons.** -/
theorem bare_gauss (hm : m ≤ 6) (hs : 0 < total α) (κ : ℝ) {P : List (Fin 9 × Fin 9)}
    (h3 : P.length ≤ 3) (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    ∫ x, pairProduct (bareMom l κ x) P * Real.exp (-bareAction l α hm κ x) =
      Real.pi ^ 2 * ((total α)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * massRate l ![] α)) *
        pairMean (cov (massRow l) (massParam ![] α))
          (mean (massRow l) (massExt l) (massParam ![] α)) (κ ^ 2) P) := by
  have h := (gaussStatement (massRow l) (massExt l) _ (posDef_bare l α hm hs) κ P h3).2
  have e (ℓ : Fin 3 → Vec) : pairProduct (lineMom (massRow l) (massExt l) κ ℓ) P *
      Real.exp (-∑ i, massParam ![] α i * dotE (lineMom (massRow l) (massExt l) κ ℓ i)
        (lineMom (massRow l) (massExt l) κ ℓ i)) =
      (pairProduct (bareMom l κ (ℓ 0)) P * Real.exp (-bareAction l α hm κ (ℓ 0))) *
        Real.exp (-(dotE (ℓ 1) (ℓ 1) + dotE (ℓ 2) (ℓ 2))) := by
    have h1 : pairProduct (lineMom (massRow l) (massExt l) κ ℓ) P =
        pairProduct (bareMom l κ (ℓ 0)) P := by
      unfold pairProduct
      refine congrArg _ (List.map_congr_left fun p hp => ?_)
      rw [lineMom_bare l κ ℓ (hP p hp).1, lineMom_bare l κ ℓ (hP p hp).2]
    have h2 (i : Fin m) : lineMom (massRow l) (massExt l) κ ℓ
        (Fin.castLE (hm.trans (by norm_num)) i) =
          bareMom l κ (ℓ 0) (Fin.castLE (hm.trans (by norm_num)) i) :=
      lineMom_bare l κ ℓ (i.2.trans_le hm)
    rw [sum_bare α hm fun i => dotE (lineMom (massRow l) (massExt l) κ ℓ i)
      (lineMom (massRow l) (massExt l) κ ℓ i), (lineMom_unused l κ ℓ).1, (lineMom_unused l κ ℓ).2,
      h1, mul_assoc, ← Real.exp_add]
    simp only [h2, bareAction]
    congr 2
    ring
  simp only [e] at h
  rw [bridge_none fun x => pairProduct (bareMom l κ x) P * Real.exp (-bareAction l α hm κ x),
    gU_bare l α hm] at h
  have hp : Real.pi ^ 4 ≠ 0 := by positivity
  refine mul_left_cancel₀ hp (h.trans ?_)
  rw [massRate]
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
