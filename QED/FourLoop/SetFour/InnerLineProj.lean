/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLine
public import QED.TotalProof.LblWordDirac
public import QED.ChainProof.SetECtNumLinkJet

/-!
# Group IV(d): the Pauli projection of the open line

`seCovPauliValue_line`: the soft Pauli functional of the open line with its derivative in the
momentum transfer at zero is `lineProj`.

The derivative of a propagator is an insertion at zero momentum (`hasDerivAt_electronAt`). The
transfer enters the line with `q / 2` on the left of the external vertex and with `-q / 2` on its
right, so the derivative of the line is half the difference of the two orders of the insertions
(`deriv_lineVertex`). The projection then reduces to three traces (`seCovPauliValue_insertion`).
-/

public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)
open QED.TotalProof.Lbl.Word (numE_sandwich)
open QED.ThreeLoopE.SetETrace (seCovPauliValue)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)
open QED.ChainProof.SetECtNumLink (axis)
open QED.Dirac (gamma gammaLower gammaLower_eq)

namespace QED.FourLoop.InnerLight

/-! ### The propagator -/

private theorem den_rest (z : Fin 4 → ℂ) :
    sqC (restE 1 - z) + 1 = sqC z + 2 * I * z 0 := by
  simp only [sqC, Fin.sum_univ_four, Pi.sub_apply, restE]
  simp
  linear_combination I_sq

theorem electronAt_zero (z : Fin 4 → ℂ) : electronAt z 0 = electron z := by
  simp only [electronAt, electron, add_zero, den_rest]

private theorem numE_add (v w : Fin 4 → ℂ) : numE 1 (v + w) = numE 1 v - slashE w := by
  simp only [numE, slashE, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

private theorem slashE_axis (c : ℂ) (t : ℝ) (a : Fin 4) :
    slashE (c • castE (t • Pi.single a 1)) = ((t : ℂ) * c) • gammaE a := by
  simp only [slashE]
  rw [Finset.sum_eq_single a]
  · simp [castE, mul_comm]
  · intro b _ hb
    simp [castE, hb]
  · simp

private theorem sqC_axis (v : Fin 4 → ℂ) (c : ℂ) (t : ℝ) (a : Fin 4) :
    sqC (v + c • castE (t • Pi.single a 1)) =
      sqC v + 2 * c * v a * (t : ℂ) + c ^ 2 * (t : ℂ) ^ 2 := by
  have h (μ : Fin 4) : (v + c • castE (t • Pi.single a 1)) μ ^ 2 = v μ ^ 2 +
      if μ = a then 2 * c * v a * (t : ℂ) + c ^ 2 * (t : ℂ) ^ 2 else 0 := by
    by_cases hμ : μ = a
    · subst hμ
      simp [castE]
      ring
    · simp [castE, hμ]
  simp only [sqC, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

open scoped Matrix.Norms.Operator in
/-- The derivative of a propagator in the momentum is an insertion at zero momentum. -/
theorem hasDerivAt_electronAt {z : Fin 4 → ℂ} (hz : sqC z + 2 * I * z 0 ≠ 0) (c : ℂ)
    (a : Fin 4) :
    HasDerivAt (fun t : ℝ => electronAt z (c • castE (t • Pi.single a 1)))
      (-(c • (electron z * gammaE a * electron z))) 0 := by
  set v := restE 1 - z with hv
  set d := sqC z + 2 * I * z 0 with hd
  have hvd : sqC v + 1 = d := den_rest z
  have hfun : (fun t : ℝ => electronAt z (c • castE (t • Pi.single a 1))) = fun t : ℝ =>
      (d + 2 * c * v a * (t : ℂ) + c ^ 2 * (t : ℂ) ^ 2)⁻¹ •
        (numE 1 v - ((t : ℂ) * c) • gammaE a) := by
    funext t
    rw [electronAt, ← hv, numE_add, slashE_axis, sqC_axis, ← hvd]
    congr 2
    ring
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hD : HasDerivAt (fun t : ℝ => d + 2 * c * v a * (t : ℂ) + c ^ 2 * (t : ℂ) ^ 2)
      (2 * c * v a) 0 := by
    have := ((ht.const_mul (2 * c * v a)).const_add d).add ((ht.pow 2).const_mul (c ^ 2))
    convert this using 1
    simp
  have hN : HasDerivAt (fun t : ℝ => numE 1 v - ((t : ℂ) * c) • gammaE a)
      (-(c • gammaE a)) 0 := by
    have := ((ht.mul_const c).smul_const (gammaE a)).const_sub (numE 1 v)
    exact this.congr_deriv (by simp)
  have h0 : d + 2 * c * v a * ((0 : ℝ) : ℂ) + c ^ 2 * ((0 : ℝ) : ℂ) ^ 2 = d := by simp
  have h := (hD.fun_inv (by rw [h0]; exact hz)).fun_smul hN
  rw [hfun]
  refine HasDerivAt.congr_deriv h ?_
  have hs : ∑ μ, v μ ^ 2 = d - 1 := by rw [← hvd]; simp [sqC]
  rw [h0, electron, ← hd, ← hv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    numE_sandwich, hs]
  simp only [ofReal_zero, zero_mul, zero_smul, sub_zero, smul_add, smul_neg, smul_smul]
  have e1 : c * (d⁻¹ * (d⁻¹ * (1 + (d - 1)))) = d⁻¹ * c := by field_simp; ring
  have e2 : c * (d⁻¹ * (d⁻¹ * (2 * v a))) = 2 * c * v a / d ^ 2 := by field_simp
  rw [e1, e2]
  module

/-! ### The line -/

/-- The line with the insertion `A`. -/
private noncomputable def insOne (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (A : Spin) : Spin :=
  ∑ j, lineWord ν (Function.update S j (S j * A * S j))

/-- The line with the insertion `A` to the left of the insertion `B`. -/
private noncomputable def insTwo (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (A B : Spin) : Spin :=
  ∑ j, lineWord ν (Function.update S j (S j * A * S j * B * S j)) +
    ∑ i, ∑ j ∈ Finset.Ioi i, lineWord ν
      (Function.update (Function.update S i (S i * A * S i)) j (S j * B * S j))

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_lineWord (ν : Fin 4 → Fin 4) {X : ℝ → Fin 3 → Spin}
    {X' : Fin 3 → Spin} (h : ∀ j, HasDerivAt (fun t => X t j) (X' j) 0) :
    HasDerivAt (fun t => lineWord ν (X t))
      (∑ j, lineWord ν (Function.update (X 0) j (X' j))) 0 := by
  have h1 := (((((((h 0).const_mul (gammaE (ν 0))).mul_const (gammaE (ν 1))).mul (h 1)).mul_const
    (gammaE (ν 2))).mul (h 2)).mul_const (gammaE (ν 3)))
  refine HasDerivAt.congr_deriv h1 ?_
  simp [Fin.sum_univ_three, lineWord, Matrix.add_mul]

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_lineVertex {z : Fin 3 → Fin 4 → ℂ}
    (hz : ∀ j, sqC (z j) + 2 * I * z j 0 ≠ 0) (ν : Fin 4 → Fin 4) (a : Fin 3) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => lineVertex z ν (castE (t • axis a)) μ)
      ((1 / 2 : ℂ) • (insTwo (fun j => electron (z j)) ν (gamma μ) (gammaE a.succ) -
        insTwo (fun j => electron (z j)) ν (gammaE a.succ) (gamma μ))) 0 := by
  set S := fun j => electron (z j) with hS
  have hp (i : Fin 3) (c : ℂ) : HasDerivAt
      (fun t : ℝ => electronAt (z i) (c • castE (t • axis a)))
      (-(c • (S i * gammaE a.succ * S i))) 0 := hasDerivAt_electronAt (hz i) c a.succ
  have h0 (i : Fin 3) (c : ℂ) : electronAt (z i) (c • castE ((0 : ℝ) • axis a)) = S i := by
    have : c • castE ((0 : ℝ) • axis a) = 0 := by funext μ; simp [castE]
    rw [this, electronAt_zero]
  have hj (j : Fin 3) := hasDerivAt_lineWord ν
    (X := fun t i => if i < j then electronAt (z i) ((1 / 2 : ℂ) • castE (t • axis a))
      else if j < i then electronAt (z i) (-(1 / 2 : ℂ) • castE (t • axis a))
      else electronAt (z j) ((1 / 2 : ℂ) • castE (t • axis a)) * gamma μ *
        electronAt (z j) (-(1 / 2 : ℂ) • castE (t • axis a)))
    (X' := fun i => if i < j then -((1 / 2 : ℂ) • (S i * gammaE a.succ * S i))
      else if j < i then -(-(1 / 2 : ℂ) • (S i * gammaE a.succ * S i))
      else -((1 / 2 : ℂ) • (S j * gammaE a.succ * S j)) * gamma μ * S j +
        S j * gamma μ * -(-(1 / 2 : ℂ) • (S j * gammaE a.succ * S j)))
    (fun i => by
      by_cases h1 : i < j
      · simpa only [ite_eq_left h1] using hp i _
      by_cases h2 : j < i
      · simpa only [ite_eq_right h1, ite_eq_left h2] using hp i _
      · simp only [ite_eq_right h1, ite_eq_right h2]
        have := ((hp j (1 / 2)).mul_const (gamma μ)).mul (hp j (-(1 / 2)))
        simp only [h0] at this
        exact this)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hj j
  refine h.congr_deriv ?_
  simp only [h0]
  have i0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have i1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have i2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp only [insTwo, Fin.sum_univ_three, i0, i1, i2, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide), lineWord]
  generalize S 0 = A
  generalize S 1 = B
  generalize S 2 = C
  simp [Function.update, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  module

open scoped Matrix.Norms.Operator in
/-- The derivative of the line in the momentum transfer: half the difference of the two orders of
the external vertex and the insertion. -/
private theorem deriv_lineVertex {z : Fin 3 → Fin 4 → ℂ}
    (hz : ∀ j, sqC (z j) + 2 * I * z j 0 ≠ 0) (ν : Fin 4 → Fin 4) (a : Fin 3) (μ : Fin 4) :
    (Matrix.of fun i j => deriv (fun t : ℝ => lineVertex z ν (castE (t • axis a)) μ i j) 0) =
      (1 / 2 : ℂ) • (insTwo (fun j => electron (z j)) ν (gamma μ) (gammaE a.succ) -
        insTwo (fun j => electron (z j)) ν (gammaE a.succ) (gamma μ)) := by
  ext i j
  have hE := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
    (x := lineVertex z ν (castE ((0 : ℝ) • axis a)) μ)
  exact (hE.comp_hasDerivAt (0 : ℝ) (hasDerivAt_lineVertex hz ν a μ)).deriv

/-! ### The projection -/

private theorem swap_mul {x y : Spin} (h : x * y = -(y * x)) (M : Spin) :
    x * (y * M) = -(y * (x * M)) := by
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc]

private theorem gamma_swap {μ ν : Fin 4} (h : μ ≠ ν) :
    gamma μ * gamma ν = -(gamma ν * gamma μ) := by
  have := QED.Dirac.gamma_anticomm μ ν
  rw [show Minkowski.metric μ ν = 0 by simp [Minkowski.metric, h]] at this
  exact eq_neg_of_add_eq_zero_left (by simpa using this)

private theorem gamma_zero_sq : gamma 0 * gamma 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_succ_sq (a : Fin 3) : gamma a.succ * gamma a.succ = -1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gammaLower_succ (a : Fin 3) : gammaLower a.succ = gamma a.succ := by
  rw [gammaLower_eq]; fin_cases a <;> rfl

private theorem gammaLower_zero : gammaLower 0 = -gamma 0 := by
  rw [gammaLower_eq]; rfl

private theorem weight_deriv (a : Fin 3) (μ : Fin 4) :
    -(sdRestSpinSum * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) *
      sdRestSpinSum) = if μ = 0 ∨ μ = a.succ then 0 else
        (-4 : ℂ) • ((1 + gamma 0) * gammaE μ * gammaE a.succ) := by
  have ha := gamma_swap (Fin.succ_ne_zero a).symm
  have h00 := gamma_zero_sq
  rw [sdRestSpinSum]
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [gammaLower_zero, ite_eq_left (Or.inl rfl)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, ha, swap_mul ha, h00]
    abel
  · rw [gammaLower_succ]
    by_cases hk : k = a
    · subst hk
      simp
    · have hk' : k.succ ≠ a.succ := fun e => hk (Fin.succ_injective _ e)
      have hka := gamma_swap hk'
      have h0k := gamma_swap (Fin.succ_ne_zero k).symm
      rw [ite_eq_right (by simp [Fin.succ_ne_zero, hk'])]
      simp only [gammaE, Fin.succ_ne_zero, ite_false, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc, ha, swap_mul ha, h0k, hka, swap_mul hka,
        h00]
      module

private theorem weight_value (a : Fin 3) (μ : Fin 4) :
    sdRestSpinSum * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) * gamma a.succ -
      gamma a.succ * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) *
        sdRestSpinSum = if μ = 0 then (4 : ℂ) • (1 + gamma 0) else if μ = a.succ then 0 else
          (-4 : ℂ) • gamma μ := by
  have ha := gamma_swap (Fin.succ_ne_zero a).symm
  have haa := gamma_succ_sq a
  have haa' (M : Spin) : gamma a.succ * (gamma a.succ * M) = -M := by
    rw [← Matrix.mul_assoc, haa, Matrix.neg_mul, Matrix.one_mul]
  have h00 := gamma_zero_sq
  rw [sdRestSpinSum]
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [gammaLower_zero, ite_eq_left rfl]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, ha, swap_mul ha, h00,
      haa, haa']
    module
  · rw [gammaLower_succ, ite_eq_right (Fin.succ_ne_zero k)]
    by_cases hk : k = a
    · subst hk
      simp
    · have hk' : k.succ ≠ a.succ := fun e => hk (Fin.succ_injective _ e)
      have hka := gamma_swap hk'
      have h0k := gamma_swap (Fin.succ_ne_zero k).symm
      rw [ite_eq_right hk']
      simp only [Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc, ha, swap_mul ha, h0k, hka, swap_mul hka,
        haa']
      module

private theorem weight_dirac (μ : Fin 4) :
    sdRestSpinSum * -gammaLower μ * sdRestSpinSum =
      if μ = 0 then (2 : ℂ) • (1 + gamma 0) else 0 := by
  rw [gammaLower_eq, sdRestSpinSum]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring

/-- The soft Pauli functional when the derivative is half the difference of the two orders of the
insertions. -/
theorem seCovPauliValue_insertion (V : Fin 4 → Spin) (W : Fin 3 → Fin 4 → Spin)
    (U : Fin 4 → Fin 4 → Spin)
    (hW : ∀ a k : Fin 3, W a k.succ = (1 / 2 : ℂ) • (U k.succ a.succ - U a.succ k.succ)) :
    seCovPauliValue V W = -(1 / 4) * trace ((1 + gamma 0) * V 0) -
      (1 / 12) * ∑ k : Fin 3, trace (gamma k.succ * V k.succ) -
      (1 / 12) * ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
        trace ((1 + gamma 0) * gammaE k.succ * gammaE l.succ * U k.succ l.succ) := by
  have hanti (k l : Fin 3) (h : k ≠ l) (M : Spin) :
      trace ((1 + gamma 0) * gammaE l.succ * gammaE k.succ * M) =
        -trace ((1 + gamma 0) * gammaE k.succ * gammaE l.succ * M) := by
    have h1 := QED.TotalProof.Lbl.Word.gammaE_anticomm l.succ k.succ
    rw [ite_eq_right (fun e => h (Fin.succ_injective _ e).symm), zero_smul] at h1
    rw [Matrix.mul_assoc (1 + gamma 0), eq_neg_of_add_eq_zero_left h1, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.trace_neg, ← Matrix.mul_assoc]
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp only [seCovPauliValue, weight_deriv, weight_value, weight_dirac]
  simp only [Fin.sum_univ_succ (n := 3), Fin.sum_univ_three, hW, e0, e1, e2,
    Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide),
    Finset.sum_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
  simp only [Fin.succ_ne_zero, Fin.succ_inj, ite_true, ite_false, true_or, false_or,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    Matrix.zero_mul, Matrix.trace_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
  rw [hanti 0 1 (by decide), hanti 0 1 (by decide), hanti 0 2 (by decide), hanti 0 2 (by decide),
    hanti 1 2 (by decide), hanti 1 2 (by decide)]
  ring

private theorem insOne_smul (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (c : ℂ) (A : Spin) :
    insOne S ν (c • A) = c • insOne S ν A := by
  simp [insOne, Fin.sum_univ_three, lineWord, Function.update]

private theorem lineVertex_zero (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (μ : Fin 4) :
    lineVertex z ν 0 μ = insOne (fun j => electron (z j)) ν (gamma μ) := by
  refine Finset.sum_congr rfl fun j _ => congrArg (lineWord ν) (funext fun i => ?_)
  simp only [smul_zero, electronAt_zero, Function.update_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- **The projection of the open line** with its derivative in the momentum transfer is
`lineProj`. -/
theorem seCovPauliValue_line {z : Fin 3 → Fin 4 → ℂ}
    (hz : ∀ j, sqC (z j) + 2 * I * z j 0 ≠ 0) (ν : Fin 4 → Fin 4) :
    seCovPauliValue (lineVertex z ν 0) (fun a μ => Matrix.of fun i j =>
      deriv (fun t : ℝ => lineVertex z ν (castE (t • axis a)) μ i j) 0) = lineProj z ν := by
  have hg (k : Fin 3) : gamma k.succ = gammaE k.succ := by simp [gammaE, Fin.succ_ne_zero]
  have h0 : gamma 0 = I • gammaE 0 := by simp [gammaE, smul_smul]
  simp only [deriv_lineVertex hz]
  rw [seCovPauliValue_insertion _ _
    (fun μ κ => insTwo (fun j => electron (z j)) ν (gammaE μ) (gammaE κ))
    (fun a k => by rw [hg])]
  have hV : lineVertex z ν 0 0 = I • insOne (fun j => electron (z j)) ν (gammaE 0) := by
    rw [lineVertex_zero, ← insOne_smul, ← h0]
  rw [hV, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [lineVertex_zero, hg]
  change _ = trace ((1 + gamma 0) * insOne (fun j => electron (z j)) ν (gammaE 0)) * (-I / 4) -
    (1 / 12) * ∑ k : Fin 3, trace (gammaE k.succ *
      insOne (fun j => electron (z j)) ν (gammaE k.succ)) -
    (1 / 12) * ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, trace ((1 + gamma 0) * gammaE k.succ *
      gammaE l.succ * insTwo (fun j => electron (z j)) ν (gammaE k.succ) (gammaE l.succ))
  ring

end QED.FourLoop.InnerLight

end
