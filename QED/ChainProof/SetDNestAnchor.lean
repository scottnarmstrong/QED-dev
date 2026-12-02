/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestWick
public import QED.ChainProof.SetDWardLoop

/-! # The common routing reanchored at the dependent photon -/

public section

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.ChainProof.SetDLink QED.ChainProof.SetANest
open QED.TwoLoop.Routing
open QED.OneLoop (electronPropagator)


/-- Position of the external photon within the three gaps after the dependent photon. -/
@[expose] def sdGap (i : Fin 6) : Fin 3 := (![2, 1, 2, 0, 1, 0] : Fin 6 → Fin 3) i

/-- The order of the independent photons after the dependent photon, in the fermion-flow
direction. -/
@[expose] def sdIndependentOrder (i : Fin 6) : Fin 2 → Fin 3 :=
  (![![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → Fin 3) i

/-- A single gap term of the anchored cyclic sum. -/
@[expose] noncomputable def sdAnchoredBox (M ε : ℝ) (A B C G : SetDSpinMatrix) (L a b q : Fin 4 → ℝ)
    (j : Fin 3) : ℂ :=
  let S := electronPropagator M ε
  let x := L
  let y := L - a
  let z := L - a - b
  (![sdTriangleWord A B C (S (q + x) * G * S x) (S (q + y)) (S (q + z)),
    sdTriangleWord A B C (S x) (S (q + y) * G * S y) (S (q + z)),
    sdTriangleWord A B C (S x) (S y) (S (q + z) * G * S z)] : Fin 3 → ℂ) j

theorem sd_sum_anchoredBox (M ε : ℝ) (A B C G : SetDSpinMatrix) (L a b q : Fin 4 → ℝ) :
    ∑ j : Fin 3, sdAnchoredBox M ε A B C G L a b q j =
      sdAnchoredBoxes M ε A B C G L a b q := by
  rw [Fin.sum_univ_three]
  rfl

/-- In the original orderings, the line after the external vertex is shifted by the incoming
external momentum minus the independent photons passed since the new origin. -/
@[expose] def sdAnchorShift (i : Fin 6) (q : Fin 4 → ℝ) (k : Fin 3 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := k (sdIndependentOrder i 0)
  let b := k (sdIndependentOrder i 1)
  ![q, q - a, q - a - b] (sdGap i)

private theorem sd_anchor_mat (i : Fin 6) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdAnchorShift i q (sdAbsorbed q ℓ) =
      (![q - ℓ 1 - ℓ 0, q - ℓ 0, q - ℓ 0 - ℓ 1, q, q - ℓ 1, q] : Fin 6 → _) i := by
  fin_cases i <;> rfl

private theorem sdTraceRotate2 (a b c d e f g h : SetDSpinMatrix) :
    (a * b * c * d * e * f * g * h).trace = (c * d * e * f * g * h * a * b).trace := by
  calc
    _ = ((a * b) * (c * d * e * f * g * h)).trace := by simp only [Matrix.mul_assoc]
    _ = ((c * d * e * f * g * h) * (a * b)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem sdTraceRotate4 (a b c d e f g h : SetDSpinMatrix) :
    (a * b * c * d * e * f * g * h).trace = (e * f * g * h * a * b * c * d).trace := by
  calc
    _ = ((a * b * c * d) * (e * f * g * h)).trace := by simp only [Matrix.mul_assoc]
    _ = ((e * f * g * h) * (a * b * c * d)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem sdTraceRotate6 (a b c d e f g h : SetDSpinMatrix) :
    (a * b * c * d * e * f * g * h).trace = (g * h * a * b * c * d * e * f).trace := by
  calc
    _ = ((a * b * c * d * e * f) * (g * h)).trace := by simp only [Matrix.mul_assoc]
    _ = ((g * h) * (a * b * c * d * e * f)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The routed loop trace is the corresponding gap insertion with the new origin on the line
leaving the dependent photon. -/
theorem sd_trace_anchored (M ε : ℝ) (i : Fin 6) (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (l : Fin 7 → Fin 4) :
    sdTrace M ε i (sdMom i p q ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i q (sdAbsorbed q ℓ)]) l =
      sdAnchoredBox M ε (Dirac.gamma (l (partnersSD i (sdIndependentOrder i 0))))
        (Dirac.gamma (l (partnersSD i (sdIndependentOrder i 1)))) (Dirac.gamma (l (partnersSD i 2)))
        (Dirac.gamma (l 3)) (ℓ 2) (sdAbsorbed q ℓ (sdIndependentOrder i 0))
        (sdAbsorbed q ℓ (sdIndependentOrder i 1)) q (sdGap i) := by
  rw [sd_anchor_mat]
  fin_cases i <;>
    simp [sdTrace, sdMom, sdAbsorbed, sdOrder, sdGap, sdIndependentOrder,
      sdAnchoredBox, sdTriangleWord, sdFermion, fvSD, Line.label, partnersSD] <;> abel_nf
  all_goals simp only [← Matrix.mul_assoc]
  · exact sdTraceRotate6 _ _ _ _ _ _ _ _
  · exact sdTraceRotate4 _ _ _ _ _ _ _ _
  · exact sdTraceRotate6 _ _ _ _ _ _ _ _
  · exact sdTraceRotate2 _ _ _ _ _ _ _ _
  · exact sdTraceRotate4 _ _ _ _ _ _ _ _
  · exact sdTraceRotate2 _ _ _ _ _ _ _ _

/-- The factor on the open line is independent of the closed-loop integration variable. -/
theorem sd_open_inner_eq (P : Params) (m : ℝ) (i : Fin 6)
    (p q k₀ k₁ L₁ L₂ : Fin 4 → ℝ) (l : Fin 7 → Fin 4) (α β : Fin 4) :
    sdOpen P m i (sdMom i p q ![k₀, k₁, L₁]) l α β =
      sdOpen P m i (sdMom i p q ![k₀, k₁, L₂]) l α β := by
  simp [sdOpen, Fin.prod_univ_three, sdMom, sdAbsorbed, sdPhoton, sdFermion,
    Line.label, Wick.photonKey, psSD, fvSD]

private def sdAnchorMatrix (i : Fin 6) : Matrix (Fin 3) (Fin 3) ℤ :=
  let u := (![(-1, -1), (-1, 0), (-1, -1), (0, 0), (0, -1), (0, 0)] :
      Fin 6 → ℤ × ℤ) i
  !![1, 0, 0; 0, 1, 0; u.1, u.2, 1]

private theorem sdAnchorMatrix_unit (i : Fin 6) : IsUnit (sdAnchorMatrix i).det := by
  rw [Matrix.det_fin_three]
  fin_cases i <;> simp [sdAnchorMatrix]

private theorem sd_anchor_affine (i : Fin 6) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i q (sdAbsorbed q ℓ)] =
      (fun s => ∑ r, sdAnchorMatrix i s r • ℓ r) + ![0, 0, q] := by
  rw [sd_anchor_mat]
  funext s
  fin_cases i <;> fin_cases s <;> simp [sdAnchorMatrix, Fin.sum_univ_three] <;> abel

/-- Joint energy-first translation of the closed-loop momentum to the dependent-photon origin. -/
theorem sd_joint_reanchor (i : Fin 6) (q : Fin 4 → ℝ) (f : (Fin 3 → Fin 4 → ℝ) → ℂ) :
    QED.TwoLoop.jointEnergyFirstIntegral 3
        (fun ℓ => f ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i q (sdAbsorbed q ℓ)]) =
      QED.TwoLoop.jointEnergyFirstIntegral 3 f := by
  simp only [sd_anchor_affine]
  exact QED.TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add
    3 f (sdAnchorMatrix i) (sdAnchorMatrix_unit i) ![0, 0, q]

/-- Joint integrability in the dependent-photon routing. -/
theorem sd_joint_reanchor_integrable (i : Fin 6) (q : Fin 4 → ℝ) (f : (Fin 3 → Fin 4 → ℝ) → ℂ)
    (hF : QED.TwoLoop.jointEnergyFirstIntegrable 3 f) :
    QED.TwoLoop.jointEnergyFirstIntegrable 3
      (fun ℓ => f ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i q (sdAbsorbed q ℓ)]) := by
  simp only [sd_anchor_affine]
  exact QED.TwoLoop.NestedVP.jointEnergyFirstIntegrable_comp_matrix_add
    3 f (sdAnchorMatrix i) (sdAnchorMatrix_unit i) ![0, 0, q] hF

end QED.ChainProof.SetDNest

end
