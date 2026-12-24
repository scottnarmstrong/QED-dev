/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomReduce
public import QED.ChainProof.SetDModelSymanzikEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Symanzik polynomials in the reduced variables

The two Symanzik polynomials of the set (d) family are evaluated at real parameters. The first is
the product of the closed-loop parameter and the reduced determinant, and their quotient is the
sum of the exponents of the reduced kernel. Both are invariant under the exchange of the first two
loops.
-/

public section

open Complex
open QED.Algebra.IBPCert QED.DimReg.Symanzik
open QED.DimReg.ThreeLoop (symU3 symFE3 symAdj3 symCE cof3)
open QED.ThreeLoopD.SetDCert (lbl)

namespace QED.ChainProof.SetDModel

/-- Evaluation of a sparse polynomial at real parameters. -/
@[expose] noncomputable def domSymanzik (z : Fin 9 → ℝ) (l : LinComb) : ℂ :=
  LinComb.eval (sdModelSchwingerMonomial (fun i => (z i : ℂ))) (0 : ℂ) l

private def labelsOK (l : LinComb) : Bool :=
  l.all fun t => decide (t.1.length = 9) && t.1.all fun k => decide (0 ≤ k)

private theorem labelsOK_sound {l : LinComb} (h : labelsOK l = true) :
    ∀ t ∈ l, t.1.length = 9 ∧ ∀ k ∈ t.1, 0 ≤ k := by
  intro t ht
  have hh := List.all_eq_true.mp h t ht
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1, fun k hk =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 k hk)⟩

variable (z : Fin 9 → ℝ)

private theorem E_mul {a b : LinComb} (ha : labelsOK a = true) (hb : labelsOK b = true) :
    domSymanzik z (lcMul a b) = domSymanzik z a * domSymanzik z b :=
  sdModel_eval_schwinger_mul _ _ (labelsOK_sound ha) (labelsOK_sound hb)

private theorem E_add (a b : LinComb) :
    domSymanzik z (LinComb.add a b) = domSymanzik z a + domSymanzik z b :=
  LinComb.eval_add _ _ a b

private theorem E_smul (n : ℤ) (a : LinComb) :
    domSymanzik z (LinComb.smul [n] a) = (n : ℂ) * domSymanzik z a := by
  simp [domSymanzik, LinComb.eval_smul, Poly.eval_cons]

private theorem E_sub (a b : LinComb) :
    domSymanzik z (lcSub a b) = domSymanzik z a - domSymanzik z b := by
  simp [lcSub, E_add, E_smul, sub_eq_add_neg]

private theorem E_lin (w : ℕ → ℤ) (v : Fin 9 → ℤ) (h : ∀ i : Fin 9, w i = v i) :
    domSymanzik z (linForm 9 w) = ∑ i, (v i : ℂ) * z i := by
  rw [domSymanzik, sdModel_eval_schwinger_linear]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

private theorem sum_nine (f : Fin 9 → ℂ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private theorem entries :
    domSymanzik z (symA lbl 0 0) = z 0 + z 2 + z 3 + z 4 + z 6 + z 7 ∧
    domSymanzik z (symA lbl 0 1) = z 2 + z 4 + z 7 ∧ domSymanzik z (symA lbl 0 2) = z 6 + z 7 ∧
    domSymanzik z (symA lbl 1 1) = z 1 + z 2 + z 4 + z 7 ∧ domSymanzik z (symA lbl 1 2) = z 7 ∧
    domSymanzik z (symA lbl 2 2) = z 5 + z 6 + z 7 + z 8 ∧
    domSymanzik z (symB lbl 0) = -z 3 - z 4 ∧ domSymanzik z (symB lbl 1) = -z 4 ∧
    domSymanzik z (symB lbl 2) = z 8 ∧ domSymanzik z (symCE lbl) = z 5 + z 6 + z 7 - z 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (E_lin z _ ![1, 0, 1, 1, 1, 0, 1, 1, 0] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z _ ![0, 0, 1, 0, 1, 0, 0, 1, 0] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z _ ![0, 0, 0, 0, 0, 0, 1, 1, 0] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z _ ![0, 1, 1, 0, 1, 0, 0, 1, 0] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z _ ![0, 0, 0, 0, 0, 0, 0, 1, 0] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z _ ![0, 0, 0, 0, 0, 1, 1, 1, 1] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z (fun a => quadAt lbl a 0 3) ![0, 0, 0, -1, -1, 0, 0, 0, 0]
      (by decide +kernel)).trans ?_
    rw [sum_nine]; simp; ring
  · refine (E_lin z (fun a => quadAt lbl a 1 3) ![0, 0, 0, 0, -1, 0, 0, 0, 0]
      (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z (fun a => quadAt lbl a 2 3) ![0, 0, 0, 0, 0, 0, 0, 0, 1]
      (by decide +kernel)).trans ?_
    rw [sum_nine]; simp
  · refine (E_lin z _ ![0, 0, 0, 0, 0, 1, 1, 1, -1] (by decide +kernel)).trans ?_
    rw [sum_nine]; simp; ring

/-- The first Symanzik polynomial. -/
private noncomputable def polyU (z : Fin 9 → ℂ) : ℂ :=
  let a := z 0 + z 2 + z 3 + z 4 + z 6 + z 7
  let b := z 2 + z 4 + z 7
  let c := z 6 + z 7
  let d := z 1 + z 2 + z 4 + z 7
  let e := z 7
  let f := z 5 + z 6 + z 7 + z 8
  a * (d * f - e * e) + b * (c * e - b * f) + c * (b * e - c * d)

/-- The adjugate form. -/
private noncomputable def polyJ (z : Fin 9 → ℂ) : ℂ :=
  let a := z 0 + z 2 + z 3 + z 4 + z 6 + z 7
  let b := z 2 + z 4 + z 7
  let c := z 6 + z 7
  let d := z 1 + z 2 + z 4 + z 7
  let e := z 7
  let f := z 5 + z 6 + z 7 + z 8
  let x := z 3 + z 4
  let y := z 4
  let w := z 8
  (d * f - e * e) * x ^ 2 + (a * f - c * c) * y ^ 2 + (a * d - b * b) * w ^ 2 +
    2 * ((c * e - b * f) * x * y - (b * e - c * d) * x * w - (b * c - a * e) * y * w)

private theorem U_eq : domSymanzik z (symU3 lbl) = polyU fun i => z i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := entries z
  simp (disch := decide +kernel) only [symU3, E_add, E_mul, cof3, E_sub, h0, h1, h2, h3, h4, h5]
  rfl

private theorem J_eq : domSymanzik z (symAdj3 lbl) = polyJ fun i => z i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := entries z
  simp (disch := decide +kernel) only [symAdj3, E_add, E_mul, E_smul, cof3, E_sub, h0, h1, h2,
    h3, h4, h5, h6, h7, h8, Int.cast_ofNat]
  simp only [polyJ]
  ring

private theorem F_eq : domSymanzik z (symFE3 lbl) =
    polyU (fun i => z i) * (z 5 + z 6 + z 7 - z 8) + polyJ fun i => z i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h9⟩ := entries z
  simp (disch := decide +kernel) only [symFE3, E_add, E_mul, E_smul, U_eq, h9, J_eq,
    show -gramP lbl = 1 by decide +kernel, Int.cast_one, one_mul]

/-- The exchange of the first two loops. -/
@[expose] def domMirror : Fin 9 → Fin 9 := ![2, 1, 0, 4, 3, 5, 7, 6, 8]

theorem domMirror_involutive : ∀ i, domMirror (domMirror i) = i := by decide

private theorem mirror_U : polyU (fun i => ((z ∘ domMirror) i : ℂ)) = polyU fun i => z i := by
  change polyU ![z 2, z 1, z 0, z 4, z 3, z 5, z 7, z 6, z 8] = _
  simp [polyU]
  ring

private theorem mirror_J : polyJ (fun i => ((z ∘ domMirror) i : ℂ)) = polyJ fun i => z i := by
  change polyJ ![z 2, z 1, z 0, z 4, z 3, z 5, z 7, z 6, z 8] = _
  simp [polyJ]
  ring

/-- The Symanzik polynomials are invariant under the exchange. -/
theorem domSymanzik_mirror :
    domSymanzik (z ∘ domMirror) (symU3 lbl) = domSymanzik z (symU3 lbl) ∧
      domSymanzik (z ∘ domMirror) (symFE3 lbl) = domSymanzik z (symFE3 lbl) := by
  refine ⟨by rw [U_eq, U_eq, mirror_U], ?_⟩
  rw [F_eq, F_eq, mirror_U, mirror_J]
  change _ * ((z 5 : ℂ) + z 7 + z 6 - z 8) + _ = _
  ring

variable {z}

private theorem U_factor (hσ : domSigma z ≠ 0) :
    domSymanzik z (symU3 lbl) = domSigma z * domDet (domPoint z) := by
  have h0 : ((z 5 + z 6 + z 7 + z 8 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ
  rw [U_eq, domDet]
  change _ = ((z 5 + z 6 + z 7 + z 8 : ℝ) : ℂ) *
    (((z 0 + z 3 + z 6 + z 7 + z 2 + z 4 - (z 6 + z 7) * (z 6 + z 7) / (z 5 + z 6 + z 7 + z 8) : ℝ)
      : ℂ) * ((z 1 + z 2 + z 4 + z 7 - z 7 * z 7 / (z 5 + z 6 + z 7 + z 8) : ℝ) : ℂ) -
      ((2 * (z 2 + z 4 + z 7) - 2 * ((z 6 + z 7) * z 7 / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) ^ 2 / 4)
  push_cast at h0 ⊢
  simp only [polyU]
  field_simp
  ring

private theorem J_factor (hσ : domSigma z ≠ 0) (hd : domDet (domPoint z) ≠ 0) :
    polyJ (fun i => z i) = domSigma z * domDet (domPoint z) *
      ((z 8 * z 8 / domSigma z : ℝ) + domEnergy (domPoint z)) := by
  have h0 : ((z 5 + z 6 + z 7 + z 8 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ
  have h1 : (domSigma z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ
  have h2 : domSigma z * domDet (domPoint z) *
      ((z 8 * z 8 / domSigma z : ℝ) + domEnergy (domPoint z)) =
      z 8 * z 8 * domDet (domPoint z) + domSigma z *
        (domPoint z 3 ^ 2 * domPoint z 1 - domPoint z 3 * domPoint z 4 * domPoint z 2 +
          domPoint z 4 ^ 2 * domPoint z 0) / 4 := by
    rw [domEnergy]
    push_cast
    field_simp
  rw [h2, domDet]
  change _ = _ * (((z 0 + z 3 + z 6 + z 7 + z 2 + z 4 -
      (z 6 + z 7) * (z 6 + z 7) / (z 5 + z 6 + z 7 + z 8) : ℝ) : ℂ) *
      ((z 1 + z 2 + z 4 + z 7 - z 7 * z 7 / (z 5 + z 6 + z 7 + z 8) : ℝ) : ℂ) -
      ((2 * (z 2 + z 4 + z 7) - 2 * ((z 6 + z 7) * z 7 / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) ^ 2 /
        4) +
    ((z 5 + z 6 + z 7 + z 8 : ℝ) : ℂ) *
    (((-2 * (z 3 + z 4) - 2 * (z 8 * (z 6 + z 7) / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) ^ 2 *
      ((z 1 + z 2 + z 4 + z 7 - z 7 * z 7 / (z 5 + z 6 + z 7 + z 8) : ℝ) : ℂ) -
      ((-2 * (z 3 + z 4) - 2 * (z 8 * (z 6 + z 7) / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) *
      ((-2 * z 4 - 2 * (z 8 * z 7 / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) *
      ((2 * (z 2 + z 4 + z 7) - 2 * ((z 6 + z 7) * z 7 / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) +
      ((-2 * z 4 - 2 * (z 8 * z 7 / (z 5 + z 6 + z 7 + z 8)) : ℝ) : ℂ) ^ 2 *
      ((z 0 + z 3 + z 6 + z 7 + z 2 + z 4 -
        (z 6 + z 7) * (z 6 + z 7) / (z 5 + z 6 + z 7 + z 8) : ℝ) : ℂ)) / 4
  push_cast at h0 ⊢
  simp only [polyJ]
  field_simp
  ring

/-- The Schwinger kernel is the reduced kernel. -/
theorem domSymanzik_kernel (H d₀ : ℂ) (hz : z ∈ domOpen) :
    domSymanzik z (symU3 lbl) ^ (-H) *
      exp (-domSymanzik z (symFE3 lbl) / domSymanzik z (symU3 lbl)) = domPhi H d₀ 1 z := by
  have hσ := hz.1.ne'
  have hd : domDet (domPoint z) ≠ 0 := slitPlane_ne_zero (domPoint_mem hz)
  have h1 : (domSigma z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ
  have hone : domAct (domCoef (domCoord z) H d₀) 1 = 1 := by simp [domAct]
  have hF : domSymanzik z (symFE3 lbl) / (domSigma z * domDet (domPoint z)) =
      domConst z + domEnergy (domPoint z) := by
    rw [F_eq, J_factor hσ hd, ← U_eq, U_factor hσ, ← mul_add, mul_div_cancel_left₀ _
      (mul_ne_zero h1 hd), domConst]
    push_cast
    ring
  rw [neg_div, U_factor hσ, hF, domPhi, hone, Module.End.one_apply,
    domTwo_apply H (domPoint_mem hz), domDet_point, mul_cpow_ofReal_nonneg hz.1.le hz.2.le,
    neg_add, exp_add]
  ring

end QED.ChainProof.SetDModel
