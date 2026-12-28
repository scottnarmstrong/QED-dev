/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineMatrix
public import QED.FourLoop.SetFour.InnerShiftOne
import QED.FourLoop.SetFourA.Num.BoundHolo

/-!
# Group IV(d): the odd products integrate to zero

The odd part of the open line has the electron propagators at external momentum zero and the
external momentum once. At real momenta it changes its sign with the momenta, and the
light-by-light tensor does not. At fixed photon regulators the path can be moved to the real axis.

* `flip5`: conjugation with the chirality matrix, which reverses every vector;
* `box_neg`: the light-by-light tensor is even in the photon momenta;
* `restInt_shift`: the change of the path for propagators at external momentum zero;
* `restInt_zero`: **the integral of the odd products vanishes** on the path with a part `τ` of the
  shift, and converges absolutely.
-/

public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl
open QED.FourLoop.InnerLight

namespace QED.FourLoop.LoopD

/-! ### Conjugation with the chirality matrix -/

/-- The chirality matrix. -/
@[expose] def chi : Spin := !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem chi_sq : chi * chi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chi, Matrix.mul_apply, Fin.sum_univ_four]

/-- Conjugation with the chirality matrix. -/
@[expose] def flip5 (A : Spin) : Spin := chi * A * chi

theorem flip5_mul (A B : Spin) : flip5 (A * B) = flip5 A * flip5 B := by
  have h : flip5 A * flip5 B = chi * A * (chi * chi) * B * chi := by
    simp only [flip5, mul_assoc]
  rw [h, chi_sq, mul_one, flip5]
  simp only [mul_assoc]

theorem flip5_smul (c : ℂ) (A : Spin) : flip5 (c • A) = c • flip5 A := by
  simp only [flip5, mul_smul_comm, smul_mul_assoc]

theorem flip5_one : flip5 1 = 1 := by rw [flip5, mul_one, chi_sq]

theorem trace_flip5 (A : Spin) : trace (flip5 A) = trace A := by
  rw [flip5, trace_mul_comm, ← mul_assoc, chi_sq, one_mul]

theorem flip5_gammaE (μ : Fin 4) : flip5 (gammaE μ) = -gammaE μ := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [flip5, chi, gammaE, Dirac.gamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem flip5_slashE (v : Fin 4 → ℂ) : flip5 (slashE v) = -slashE v := by
  have h : flip5 (slashE v) = ∑ μ, v μ • flip5 (gammaE μ) := by
    simp only [flip5, slashE, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [h]
  simp only [flip5_gammaE, smul_neg, Finset.sum_neg_distrib, slashE]

theorem flip5_numE (M : ℝ) (v : Fin 4 → ℂ) : flip5 (numE M v) = numE M (-v) := by
  have h1 : slashE (-v) = -slashE v := by
    simp only [slashE, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have h2 : flip5 (numE M v) = flip5 ((M : ℂ) • 1) - flip5 (slashE v) := by
    simp only [flip5, numE, mul_sub, sub_mul]
  rw [h2, flip5_smul, flip5_one, flip5_slashE, numE, h1]

/-! ### The tensor -/

/-- The word of the loop with reversed propagators. -/
private theorem ringWord_flip {H S S' : Fin 4 → Spin} (hH : ∀ j, flip5 (H j) = -H j)
    (hS : ∀ j, flip5 (S j) = S' j) : ringWord H S' = ringWord H S := by
  rw [ringWord, ringWord, ← trace_flip5 (H 0 * S 0 * H 1 * S 1 * H 2 * S 2 * H 3 * S 3)]
  simp only [flip5_mul, hH, hS, neg_mul, mul_neg, neg_neg]

/-- The same with two contracted propagators. -/
private theorem ringWord_flip_two {H S S' : Fin 4 → Spin} (hH : ∀ j, flip5 (H j) = -H j)
    (hS : ∀ j, flip5 (S j) = S' j) (i j : Fin 4) (hij : i ≠ j) (ν : Fin 4) :
    ringWord H (Function.update (Function.update S' i (gammaE ν)) j (gammaE ν)) =
      ringWord H (Function.update (Function.update S i (gammaE ν)) j (gammaE ν)) := by
  have h : ringWord H (Function.update (Function.update S' i (gammaE ν)) j (gammaE ν)) =
      ringWord H (Function.update (Function.update S' i (-gammaE ν)) j (-gammaE ν)) := by
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | simp [ringWord]
  rw [h]
  refine ringWord_flip hH fun n => ?_
  simp only [Function.update_apply]
  split_ifs
  · exact flip5_gammaE ν
  · exact flip5_gammaE ν
  · exact hS n

/-- **The light-by-light tensor is even** in the photon momenta. -/
theorem box_neg (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : box (-k) ν = box k ν := by
  have h (o : Fin 4 → Fin 4) (x : Fin 4 → ℝ) : ringTerm o (-k) ν x = ringTerm o k ν x := by
    have m1 (j : Fin 4) : ringMom o (-k) j = -ringMom o k j := by
      simp only [ringMom, Pi.neg_apply, Finset.sum_neg_distrib]
    have m2 : ringMean o (-k) x = -ringMean o k x := by
      simp only [ringMean, m1, smul_neg, Finset.sum_neg_distrib]
    have s (v : Fin 4 → ℂ) : sqC (-v) = sqC v := by simp only [sqC, Pi.neg_apply, neg_sq]
    have hD : ringDen o (-k) x = ringDen o k x := by simp only [ringDen, m1, m2, s]
    have hH (j : Fin 4) : flip5 (gammaE (ν (o j))) = -gammaE (ν (o j)) := flip5_gammaE _
    have hS (j : Fin 4) : flip5 (numE 1 (ringMom o k j - ringMean o k x)) =
        numE 1 (ringMom o (-k) j - ringMean o (-k) x) := by
      rw [flip5_numE, m1, m2]
      congr 1
      abel
    have w := ringWord_flip (H := fun j => gammaE (ν (o j))) hH hS
    have w2 : ringWord₂ (fun j => gammaE (ν (o j)))
        (fun j => numE 1 (ringMom o (-k) j - ringMean o (-k) x)) =
        ringWord₂ (fun j => gammaE (ν (o j)))
          fun j => numE 1 (ringMom o k j - ringMean o k x) := by
      unfold ringWord₂
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun ρ _ =>
          ringWord_flip_two hH hS i j (Finset.mem_Ioi.1 hj).ne ρ
    simp only [ringTerm, hD, w, w2]
  simp only [box, h]

/-! ### The propagators at external momentum zero -/

/-- The integrand with the propagators at external momentum zero and at most one insertion. -/
@[expose] noncomputable def restInt (μ Λ : ℝ) (G A : Spin) (i : Option (Fin 3))
    (z : Fin 3 → Fin 4 → ℂ) : ℂ := lineInt μ Λ G (inserted (fun j => rest (z j)) A i) z

theorem rest_neg (z : Fin 4 → ℂ) : rest (-z) = flip5 (rest z) := by
  rw [rest, rest, flip5_smul, flip5_numE]
  congr 3
  simp only [sqC, Pi.neg_apply, neg_sq]

/-- **The odd products change their sign** with the momenta. -/
theorem restInt_neg (μ Λ : ℝ) {G A : Spin} {i : Option (Fin 3)}
    (h : (i = none ∧ flip5 G = -G) ∨ (i ≠ none ∧ flip5 G = G ∧ flip5 A = -A))
    (z : Fin 3 → Fin 4 → ℂ) : restInt μ Λ G A i (-z) = -restInt μ Λ G A i z := by
  have hp : photon (-z) = -photon z := by
    funext j
    fin_cases j <;> simp [photon] <;> abel
  have hs (j : Fin 4) : sqC (photon (-z) j) = sqC (photon z j) := by
    rw [hp]
    simp only [sqC, Pi.neg_apply, neg_sq]
  have ht (ν : Fin 4 → Fin 4) :
      trace (G * lineWord ν (inserted (fun j => rest ((-z) j)) A i)) =
        -trace (G * lineWord ν (inserted (fun j => rest (z j)) A i)) := by
    rw [← trace_flip5 (G * lineWord ν (inserted (fun j => rest (z j)) A i))]
    simp only [Pi.neg_apply, rest_neg]
    rcases h with ⟨rfl, hG⟩ | ⟨hi, hG, hA⟩
    · simp only [inserted, lineWord, flip5_mul, flip5_gammaE, hG, neg_mul, mul_neg, neg_neg,
        trace_neg]
    · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hi
      fin_cases i <;>
        simp [inserted, lineWord, flip5_mul, flip5_gammaE, hG, hA]
  simp only [restInt, lineInt, hs, ht]
  simp only [hp, box_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-! ### Bounds -/

section Norms

open scoped Matrix.Norms.Operator

/-- The real part of the denominator on a path. -/
private theorem rest_den {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) : ‖a j‖ ^ 2 + 3 / 4 ≤ (sqC (constPath κ a j) + 1).re := by
  have e : (sqC (constPath κ a j) + 1).re = ∑ μ, a j μ ^ 2 - κ j ^ 2 + 1 := by
    simp only [sqC, constPath, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, add_re,
      one_re, re_sum]
    simp [sq]
    ring
  rw [e]
  nlinarith [sum_sq_ge (a j)]

private theorem rest_norm {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) : ‖rest (constPath κ a j)‖ ≤ 12 * (1 + ‖a j‖)⁻¹ := by
  have hx := norm_nonneg (a j)
  have hv : ‖-constPath κ a j‖ ≤ 1 / 2 + ‖a j‖ := by
    rw [norm_neg]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => Fin.cases ?_ (fun l => ?_) μ
    · have e : constPath κ a j 0 = ((a j 0 : ℝ) : ℂ) - I * ((κ j : ℝ) : ℂ) := by simp [constPath]
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg h0]
      linarith [norm_le_pi_norm (a j) 0]
    · have e : constPath κ a j l.succ = ((a j l.succ : ℝ) : ℂ) := by simp [constPath]
      rw [e, norm_real]
      linarith [norm_le_pi_norm (a j) l.succ]
  have hd := (rest_den a h0 h1).trans (re_le_norm _)
  set D := ‖sqC (constPath κ a j) + 1‖
  have hD : 0 < D := by nlinarith
  rw [rest, norm_smul, norm_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc,
    inv_mul_le_iff₀ hD]
  refine (mul_le_mul_of_nonneg_right ((numE_norm_le _).trans
    (show _ ≤ 4 * (1 + ‖a j‖) by linarith)) (by positivity)).trans ?_
  nlinarith [sq_nonneg (‖a j‖ - 1)]

/-- **The bound**, uniform in the admissible shifts. -/
private theorem restInt_bound {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin)
    (i : Option (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ),
      Adm μ κ a → ‖restInt μ Λ G A i (constPath κ a)‖ ≤ C * InnerLight.plain a := by
  obtain ⟨C, hC, h⟩ := lineInt_bound hμ hΛ
  refine ⟨C * ‖G‖ * (144 * (1 + ‖A‖)) ^ 3, by positivity, fun κ a hA => ?_⟩
  have el (j : Fin 3) := rest_norm a (hA.nonneg j) (hA.le_half j)
  have hb (j : Fin 3) : ‖inserted (fun j => rest (constPath κ a j)) A i j‖ ≤
      144 * (1 + ‖A‖) * (1 + ‖a j‖)⁻¹ := by
    have y0 : 0 < (1 + ‖a j‖)⁻¹ := by positivity
    have y1 : (1 + ‖a j‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (a j)])
    have hA0 := norm_nonneg A
    have one : ‖rest (constPath κ a j)‖ ≤ 144 * (1 + ‖A‖) * (1 + ‖a j‖)⁻¹ := by
      refine (el j).trans (mul_le_mul_of_nonneg_right (by linarith) y0.le)
    match i with
    | none => exact one
    | some i =>
      rw [inserted, Function.update_apply]
      split_ifs with hj
      · subst hj
        have e12 : ‖rest (constPath κ a j)‖ ≤ 12 := (el j).trans (by linarith)
        calc _ ≤ ‖rest (constPath κ a j)‖ * ‖A‖ * ‖rest (constPath κ a j)‖ :=
              norm_mul_le_of_le (norm_mul_le _ _) le_rfl
          _ ≤ 12 * ‖A‖ * (12 * (1 + ‖a j‖)⁻¹) := by gcongr; exact el j
          _ = 144 * ‖A‖ * (1 + ‖a j‖)⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) y0.le
      · exact one
  refine (h κ a hA G _ _ hb).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem restInt_differentiable {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin)
    (i : Option (Fin 3)) {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a) :
    DifferentiableAt ℂ (restInt μ Λ G A i) (constPath κ a) := by
  have hP : Differentiable ℂ photon := by
    refine differentiable_pi.2 fun j => differentiable_pi.2 fun ρ => ?_
    fin_cases j <;> simp [photon] <;> fun_prop
  have hph := differentiableAt_photonReg hμ hΛ h
  have hS (j : Fin 3) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ => rest (z j))
      (constPath κ a) := by
    have hd : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ => sqC (z j) + 1)
        (constPath κ a) := by
      unfold sqC
      fun_prop
    unfold rest
    refine (hd.fun_inv fun e => ?_).fun_smul ?_
    · have := rest_den a (h.nonneg j) (h.le_half j)
      rw [e, zero_re] at this
      nlinarith [sq_nonneg ‖a j‖]
    · unfold numE slashE
      simp only [Pi.neg_apply]
      fun_prop
  have hX (j : Fin 3) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
      inserted (fun j => rest (z j)) A i j) (constPath κ a) := by
    match i with
    | none => exact hS j
    | some i =>
      simp only [inserted, Function.update_apply]
      split_ifs
      · exact ((hS i).mul_const A).mul (hS i)
      · exact hS j
  have hT (ν : Fin 4 → Fin 4) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
      trace (G * lineWord ν (inserted (fun j => rest (z j)) A i))) (constPath κ a) := by
    have h1 : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
        G * lineWord ν (inserted (fun j => rest (z j)) A i)) (constPath κ a) := by
      exact ((((((hX 0).const_mul (gammaE (ν 0))).mul_const (gammaE (ν 1))).mul
        (hX 1)).mul_const (gammaE (ν 2))).mul (hX 2) |>.mul_const (gammaE (ν 3))).const_mul G
    exact (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 4) ℂ ℂ)).differentiableAt.comp _ h1
  unfold restInt lineInt
  simp only [Fin.prod_univ_four]
  refine DifferentiableAt.fun_mul (((hph 0).fun_mul (hph 1)).fun_mul (hph 2) |>.fun_mul (hph 3))
    (DifferentiableAt.fun_sum fun ν _ => (hT ν).fun_mul ?_)
  exact DifferentiableAt.comp (constPath κ a) (g := fun k => box k ν) (f := photon)
    (differentiableAt_box h.wide ν) (hP _)

end Norms

private theorem measurable_restInt (μ Λ : ℝ) (G A : Spin) (i : Option (Fin 3)) :
    Measurable (restInt μ Λ G A i) := by
  have h : ∀ α β, Measurable fun z => rest z α β := by
    intro α β
    unfold rest sqC numE slashE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, Pi.neg_apply]
    fun_prop
  exact measurable_lineInt μ Λ G (measurable_inserted
    (fun j α β => (h α β).comp (measurable_pi_apply j)) A i) measurable_id

/-- **The change of the path** for propagators at external momentum zero. -/
theorem restInt_shift {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin) (i : Option (Fin 3))
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Integrable (fun a => restInt μ Λ G A i (constPath (partShift τ a) a)) ∧
      ∫ a, restInt μ Λ G A i (constPath (partShift τ a) a) =
        ∫ a : Fin 3 → Fin 4 → ℝ, restInt μ Λ G A i fun j => castE (a j) := by
  obtain ⟨C, hC, hb⟩ := restInt_bound hμ hΛ G A i
  have hf := measurable_restInt μ Λ G A i
  have int {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
      Integrable fun a => restInt μ Λ G A i (constPath (partShift ρ a) a) :=
    (integrable_plain.const_mul C).mono' (hf.comp (measurable_part ρ)).aestronglyMeasurable
      (.of_forall fun a => hb _ a (adm_part μ h0 h1 a))
  refine ⟨int h0 h1, ?_⟩
  have h := integral_shift hf (fun _ _ => ⟨C, hC, fun κ a hA _ => hb κ a hA⟩)
    (fun κ a hA _ => restInt_differentiable hμ hΛ G A i hA) ⟨h0, h1⟩ ⟨le_rfl, zero_le_one⟩
    (int h0 h1) (int le_rfl zero_le_one)
  simpa only [partShift_zero] using h

/-- **The integral of an odd product vanishes** on the path. -/
theorem restInt_zero {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) {G A : Spin} {i : Option (Fin 3)}
    (h : (i = none ∧ flip5 G = -G) ∨ (i ≠ none ∧ flip5 G = G ∧ flip5 A = -A)) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∫ a, restInt μ Λ G A i (constPath (partShift τ a) a) = 0 := by
  rw [(restInt_shift hμ hΛ G A i h0 h1).2]
  have e := integral_neg_eq_self (fun a : Fin 3 → Fin 4 → ℝ =>
    restInt μ Λ G A i fun j => castE (a j)) volume
  have e1 (a : Fin 3 → Fin 4 → ℝ) : (fun j => castE ((-a) j)) = -fun j => castE (a j) := by
    funext j μ
    simp [castE]
  simp only [e1, restInt_neg μ Λ h, integral_neg] at e
  linear_combination (-1 / 2 : ℂ) * e

end QED.FourLoop.LoopD

end
