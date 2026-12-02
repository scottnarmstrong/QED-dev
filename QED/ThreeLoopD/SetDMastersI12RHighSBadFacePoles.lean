/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePoleLimits
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplAlgebra
import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals

/-!
# Set (d), master I₁₂: exact evaluation and limits for face pole terms

The simple poles reduce by shuffle to polynomials in three weight-one
HPLs, with the finite logarithms shifted at the right endpoint.
-/

public section

open Set Real Filter
open scoped Topology

namespace QED.ThreeLoopD

open QED.Polylog QED.Polylog.HPL Letter

/-- A logarithmic monomial over the distance to the endpoint. -/
structure I12HSBadFacePoleTerm where
  coeff : ℚ
  logTwoPower : ℕ
  firstPower : ℕ
  secondPower : ℕ
  logPower : ℕ

@[expose] def i12HSBadFacePoleZeroTerms : List I12HSBadHplTerm :=
  [⟨1, 0, 0, 0, 0, 0, 0, [zero]⟩]

@[expose] def i12HSBadFacePoleOneTerms : List I12HSBadHplTerm :=
  [⟨1, 0, 0, 0, 0, 0, 0, [one]⟩]

@[expose] def i12HSBadFacePoleNegOneTerms : List I12HSBadHplTerm :=
  [⟨1, 0, 0, 0, 0, 0, 0, [negOne]⟩]

@[expose] def i12HSBadFacePoleShiftedTerms : List I12HSBadHplTerm :=
  [⟨1, 0, 0, 0, 0, 0, 0, [negOne]⟩, ⟨-1, 1, 0, 0, 0, 0, 0, []⟩]

/-- Shuffle expansion of a monomial at the indicated endpoint. -/
@[expose] def I12HSBadFacePoleTerm.terms (m : I12HSBadFacePoleTerm) (right : Bool) :
    List I12HSBadHplTerm :=
  let p := if right then i12HSBadFacePoleZeroTerms else i12HSBadFacePoleNegOneTerms
  let q := if right then i12HSBadFacePoleShiftedTerms else i12HSBadFacePoleOneTerms
  let r := if right then i12HSBadFacePoleOneTerms else i12HSBadFacePoleZeroTerms
  i12HSBadHplProduct
    [⟨m.coeff, m.logTwoPower, 0, 0, if right then 0 else -1, if right then -1 else 0, 0, []⟩]
    (i12HSBadHplProduct (i12HSBadHplPower r m.logPower)
      (i12HSBadHplProduct (i12HSBadHplPower p m.firstPower)
        (i12HSBadHplPower q m.secondPower)))

/-- The left pole as an elementary logarithmic monomial. -/
@[expose] noncomputable def I12HSBadFacePoleTerm.left (m : I12HSBadFacePoleTerm)
    (x : ℝ) : ℝ :=
  (m.coeff : ℝ) * log 2 ^ m.logTwoPower *
    (log x ^ m.logPower * (log (1 + x) ^ m.firstPower *
      (-log (1 - x)) ^ m.secondPower / x))

/-- The right pole as an elementary logarithmic monomial. -/
@[expose] noncomputable def I12HSBadFacePoleTerm.right (m : I12HSBadFacePoleTerm)
    (x : ℝ) : ℝ :=
  (m.coeff : ℝ) * log 2 ^ m.logTwoPower *
    ((-log (1 - x)) ^ m.logPower * (log x ^ m.firstPower *
      (log (1 + x) - log 2) ^ m.secondPower / (1 - x)))

/-- Polynomial contribution of the right pole. -/
@[expose] noncomputable def I12HSBadFacePoleTerm.linear (m : I12HSBadFacePoleTerm)
    (x : ℝ) : ℝ :=
  (m.coeff : ℝ) * log 2 ^ m.logTwoPower * ((-log (1 - x)) ^ m.logPower *
    i12HSBadFacePoleLinear 1 (1 / 2) m.firstPower m.secondPower)

private theorem I12HSBadFacePoleTerm.terms_left (m : I12HSBadFacePoleTerm)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (m.terms false) x = m.left x := by
  simp only [terms, Bool.false_eq_true, ite_false, i12HSBadHplEval_product _ _ hx,
    i12HSBadHplEval_power _ _ hx, i12HSBadHplEval_single]
  simp [left, i12HSBadFacePoleZeroTerms, i12HSBadFacePoleNegOneTerms, i12HSBadFacePoleOneTerms,
    i12HSBadHplEval, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant, hpl_zero,
    hpl_one hx, hpl_negOne hx, div_eq_mul_inv]
  ring

private theorem I12HSBadFacePoleTerm.terms_right (m : I12HSBadFacePoleTerm)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (m.terms true) x = m.right x := by
  simp only [terms, ite_true, i12HSBadHplEval_product _ _ hx,
    i12HSBadHplEval_power _ _ hx, i12HSBadHplEval_single]
  simp [right, i12HSBadFacePoleZeroTerms, i12HSBadFacePoleShiftedTerms, i12HSBadFacePoleOneTerms,
    i12HSBadHplEval, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
    hpl_zero, hpl_one hx, hpl_negOne hx, div_eq_mul_inv]
  ring

/-- Evaluation of a finite sum of left pole monomials. -/
theorem i12HSBad_face_poles_left_eval (ms : List I12HSBadFacePoleTerm)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (ms.flatMap (·.terms false)) x = (ms.map (·.left x)).sum := by
  induction ms with
  | nil => simp [i12HSBadHplEval]
  | cons m ms ih =>
    rw [List.flatMap_cons, i12HSBadHplEval_append, m.terms_left hx, ih]
    rfl

/-- Evaluation of a finite sum of right pole monomials. -/
theorem i12HSBad_face_poles_right_eval (ms : List I12HSBadFacePoleTerm)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (ms.flatMap (·.terms true)) x = (ms.map (·.right x)).sum := by
  induction ms with
  | nil => simp [i12HSBadHplEval]
  | cons m ms ih =>
    rw [List.flatMap_cons, i12HSBadHplEval_append, m.terms_right hx, ih]
    rfl

/-- The total left pole tends to zero when its monomials vanish to order two. -/
theorem i12HSBad_face_poles_left_limit (ms : List I12HSBadFacePoleTerm)
    (h : ∀ m ∈ ms, 2 ≤ m.firstPower + m.secondPower) :
    Tendsto (fun x => (ms.map (·.left x)).sum) (𝓝[>] 0) (𝓝 0) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have H := (i12HSBad_face_left_pole_monomial _ _ m.logPower (h m List.mem_cons_self)).const_mul
      ((m.coeff : ℝ) * log 2 ^ m.logTwoPower)
    have H' := H.add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
    simpa only [mul_zero, add_zero, List.map_cons, List.sum_cons,
      I12HSBadFacePoleTerm.left] using H'

private theorem I12HSBadFacePoleTerm.right_error (m : I12HSBadFacePoleTerm)
    (h : 0 < m.firstPower + m.secondPower) :
    Tendsto (fun x => m.right x - m.linear x) (𝓝[<] 1) (𝓝 0) := by
  have H := i12HSBad_face_right_pole_monomial
    (c := 1) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    m.firstPower m.secondPower m.logPower h
  have H' := (H.comp tendsto_one_sub_nhdsLT_one).const_mul
    ((m.coeff : ℝ) * log 2 ^ m.logTwoPower)
  rw [mul_zero] at H'
  apply H'.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hlog : log (1 + x) - log 2 = log (1 - (1 / 2) * (1 - x)) := by
    rw [← log_div (by linarith [hx.1]) (by norm_num)]
    congr 1
    ring
  simp only [Function.comp_apply, one_mul, sub_sub_cancel, I12HSBadFacePoleTerm.right,
    I12HSBadFacePoleTerm.linear, hlog, mul_sub]

/-- The total right pole differs from its linear endpoint polynomial by a vanishing term. -/
theorem i12HSBad_face_poles_right_error (ms : List I12HSBadFacePoleTerm)
    (h : ∀ m ∈ ms, 0 < m.firstPower + m.secondPower) :
    Tendsto (fun x => (ms.map (·.right x)).sum - (ms.map (·.linear x)).sum) (𝓝[<] 1) (𝓝 0) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have H := (m.right_error (h m List.mem_cons_self)).add
      (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [add_zero] at H
    exact H.congr fun x => by
      simp only [List.map_cons, List.sum_cons]
      ring

end QED.ThreeLoopD
