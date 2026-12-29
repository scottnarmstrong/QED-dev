/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Constant
public import QED.FourLoop.GroupV.OtherFive.EndLimits
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The product of four tadpoles

* `isLim_tadpole`: **the limit of the label for `d → 4` is `1 / 16`** at each external square.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk
open QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

noncomputable section

/-- The packed label for lines 4, 5, 7 and 9 of family zero. -/
private abbrev tadpoleKey : ℕ := 28823244582250086

/-- The label certificate allows a raise of one quarter and has no numerator. -/
private def tadpoleCert : Lab := ⟨4, 1, none, [], []⟩

/-- The selected lines of the packed label, in order. -/
private abbrev tadpoleLines : Fin 4 ↪ Fin (probAll.sec 0).N :=
  lineEmb (probAll.sec 0) tadpoleKey

/-- The powers read from the packed digits. -/
private abbrev tadpolePowers (i : Fin 4) : ℕ := dgt tadpoleKey (tadpoleLines i) - 6

/-- The family and the rank table satisfy the hypotheses of the label limit. -/
private theorem tadpole_family :
    Fam 4 (hosts ++ endHosts) 0 14 1 (rankTable (hostOf 0)) tadpoleKey := by
  refine ⟨shellAll 0, b_probAll 0, ?_, by decide +kernel, by decide +kernel, rankTable_ok 0⟩
  intro d z hd hz
  rcases hz.lt_or_eq with hz | rfl
  · exact fineAll hd hz 0
  · exact fineAll_one hd 0

/-- The finite check accepts the four-line label. -/
private theorem tadpole_checked :
    labOk (probAll.sec 0) 4 (rankTable (hostOf 0)) tadpoleKey tadpoleCert = true := by
  decide +kernel

/-- The matrix with a loop momentum vector in each row. -/
private def tadpoleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => probAll.vecs 0 (tadpoleLines i) j.castSucc

/-- The loop momentum vectors form a lower triangular matrix with unit diagonal. -/
private theorem tadpole_matrix_det : tadpoleMatrix.det = 1 := by
  rw [det_of_isLowerTriangular tadpoleMatrix ?_]
  · have h : ∀ i : Fin 4, ((probAll.sec 0).var (tadpoleLines i)).u.getD i 0 = 1 := by
      decide +kernel
    exact prod_eq_one fun i _ => by
      change (((probAll.sec 0).var (tadpoleLines i)).u.getD i 0 : ℝ) = 1
      rw [h, Int.cast_one]
  · have h : ∀ i j : Fin 4, i < j → ((probAll.sec 0).var (tadpoleLines i)).u.getD j 0 = 0 := by
      decide +kernel
    intro i j hij
    change (((probAll.sec 0).var (tadpoleLines i)).u.getD j 0 : ℝ) = 0
    rw [h i j hij, Int.cast_zero]

/-- The determinant of the weighted Gram matrix of a basis of determinant one. -/
private theorem loop_det_eq_prod {n : ℕ} (u : Fin n → Fin (n + 1) → ℝ) (x : Fin n → ℝ)
    (h : (Matrix.of fun i (j : Fin n) => u i j.castSucc).det = 1) :
    (loopBlock (lineQ u x)).det = ∏ i, x i := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => u i j.castSucc
  have hQ : loopBlock (lineQ u x) = Aᵀ * diagonal x * A := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    simp only [loopBlock, submatrix_apply, lineQ, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Matrix.mul_diagonal, transpose_apply, A, of_apply]
    exact sum_congr rfl fun l _ => by ring
  rw [hQ, det_mul, det_mul, det_transpose, show A.det = 1 from h, det_diagonal, one_mul, mul_one]

/-- The selected loop vectors have determinant one, so the determinant is the parameter product. -/
private theorem tadpole_loop_det (x : Fin 4 → ℝ) :
    (loopBlock (lineQ (probAll.vecs 0 ∘ tadpoleLines) x)).det = ∏ i, x i :=
  loop_det_eq_prod _ x tadpole_matrix_det

/-- Each selected line has unit mass. -/
private theorem tadpole_mass (x : Fin 4 → ℝ) :
    mass (probAll.vecs 0 ∘ tadpoleLines) x = ∑ i, x i := by
  have h : ∀ i : Fin 4, ((probAll.sec 0).var (tadpoleLines i)).u.getD 4 0 = 1 := by
    decide +kernel
  change (∑ i : Fin 4, (((probAll.sec 0).var (tadpoleLines i)).u.getD 4 0 : ℝ) ^ 2 * x i) = _
  simp only [h, Int.cast_one, one_pow, one_mul]

/-- The determinant cancels the quadratic powers, leaving a factor of one half per line. -/
private theorem tadpole_weight (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    wgt (probAll.vecs 0 ∘ tadpoleLines) tadpolePowers x = ∏ _ : Fin 4, (1 / 2 : ℝ) := by
  have hp : ∀ i : Fin 4, tadpolePowers i = 3 := by decide +kernel
  rw [wgt, tadpole_loop_det, ← Real.finsetProd_rpow _ _ (fun i _ => (hx i).le),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [hp, show (3 : ℕ) - 1 = 2 from rfl, show Nat.factorial 2 = 2 from rfl,
    Nat.cast_ofNat, Real.rpow_neg (hx i).le, Real.rpow_two]
  field_simp [(hx i).ne']

/-- The density on the positive orthant is the product of four exponential densities. -/
private theorem tadpole_density (t : ℝ) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    labDens probAll 0 tadpoleLines tadpolePowers none 4 (1 - t) x =
      ∏ i, (1 / 2 : ℝ) * Real.exp (-x i) := by
  let u := probAll.vecs 0 ∘ tadpoleLines
  have hs : shiftOk (probAll.sec 0) 4 tadpoleKey [-1, 0, -1, 0] = true := by
    decide +kernel
  have hdet : (loopBlock (lineQ u x)).det ≠ 0 := by
    change (loopBlock (lineQ (probAll.vecs 0 ∘ tadpoleLines) x)).det ≠ 0
    rw [tadpole_loop_det]
    exact (prod_pos fun i _ => hx i).ne'
  have hQ := schur_eq_zero_of_shift u x (fun j => (([-1, 0, -1, 0] : List ℤ).getD j 0 : ℝ))
    (selected_shift (P := probAll) hs) hdet
  have hd := checked_density tadpole_family tadpole_checked tadpoleLines tadpolePowers t x hx
  change labDens probAll 0 tadpoleLines tadpolePowers none 4 (1 - t) x =
    wgt u tadpolePowers x * Real.exp (-(mass u x - schur (lineQ u x)) -
      t * schur (lineQ u x)) at hd
  rw [hd, hQ, sub_zero, mul_zero, sub_zero]
  change wgt (probAll.vecs 0 ∘ tadpoleLines) tadpolePowers x *
    Real.exp (-mass (probAll.vecs 0 ∘ tadpoleLines) x) = _
  rw [tadpole_mass, tadpole_weight x hx, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]

/-- Each one-dimensional integral is one half, so their product is one sixteenth. -/
private theorem tadpole_integral (t : ℝ) :
    (∫ x in orth (Fin 4), labDens probAll 0 tadpoleLines tadpolePowers none 4 (1 - t) x) =
      1 / 16 := by
  have hμ : (volume : Measure (Fin 4 → ℝ)).restrict (orth (Fin 4)) =
      Measure.pi fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Ioi 0) := by
    rw [orth, volume_pi, Measure.restrict_pi_pi]
  rw [setIntegral_congr_fun measurableSet_orth (fun x hx => tadpole_density t x (mem_orth.mp hx)),
    hμ, integral_fintype_prod_eq_pow (ι := Fin 4) (fun r : ℝ => (1 / 2 : ℝ) * Real.exp (-r))]
  have hsingle : (∫ r : ℝ in Set.Ioi 0, (1 / 2 : ℝ) * Real.exp (-r)) = 1 / 2 := by
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [hsingle, Fintype.card_fin]
  norm_num

/-- **The product of four tadpoles**, each with a line of power three, is `1 / 16`. -/
theorem isLim_tadpole {t : ℝ} (ht : 0 ≤ t) :
    IsLim probAll 14 28823244582250086 (fun _ => 1 / 16) t := by
  have hlim := checked_limit 4 (hosts ++ endHosts) 0 14 1 (rankTable (hostOf 0)) tadpoleKey
    tadpoleCert tadpole_family tadpole_checked rfl t ht
  change IsLim probAll 14 tadpoleKey
    (fun s => ∫ x in orth (Fin 4), labDens probAll 0 tadpoleLines tadpolePowers none 4 (1 - s) x)
    t at hlim
  unfold IsLim at hlim
  dsimp only at hlim
  rwa [tadpole_integral] at hlim

end

end QED.FourLoop.GroupV.OtherFive

end
