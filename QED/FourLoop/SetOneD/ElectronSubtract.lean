/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronExpand
public import QED.FourLoop.SetOneD.ElectronValue
public import QED.FourLoop.SetOneD.ElectronVanish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtracted loops with two photons

`subtractedStatement`: at fixed positive photon parameters the loops with two photons minus their
term of second order in the external momentum are one absolutely convergent integral over the
parameters of the six electron lines.

The integrability of the coefficients (`coeff_integrable`) follows from that of the Gaussian
integrals at several masses and momenta (`row_integrable`), because the rate in the squared external
momentum lies between zero and the sum of the electron parameters (`rate_bounds`).
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.Integration.LoopWick (euclQuad)
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Matrix

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Scaling of the parameters -/

section Scaling

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) {c : ℝ}

theorem gMat_smul (c : ℝ) : gMat L (c • β) = c • gMat L β := by
  ext a b
  simp only [gMat, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

theorem gVec_smul (c : ℝ) : gVec L e (c • β) = c • gVec L e β := by
  ext a
  simp only [gVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem gU_smul (c : ℝ) : gU L (c • β) = c ^ 3 * gU L β := by
  rw [gU, gMat_smul, Matrix.det_smul, Fintype.card_fin, gU]

theorem gAdj_smul (c : ℝ) : (gMat L (c • β)).adjugate = c ^ 2 • (gMat L β).adjugate := by
  rw [gMat_smul, Matrix.adjugate_smul, Fintype.card_fin]

theorem cov_smul (hc : c ≠ 0) (i j : Fin 9) : cov L (c • β) i j = c⁻¹ * cov L β i j := by
  simp only [cov, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [gC, gC, gAdj_smul, gU_smul, Matrix.smul_apply, smul_eq_mul,
    show 2 * (c ^ 3 * gU L β) = c ^ 2 * (c * (2 * gU L β)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

theorem mean_smul (hc : c ≠ 0) (i : Fin 9) : mean L e (c • β) i = mean L e β i := by
  have h (a : Fin 3) : gS L e (c • β) a = gS L e β a := by
    rw [gS, gS, gAdj_smul, gVec_smul, gU_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_succ,
      mul_div_mul_left _ _ (pow_ne_zero 3 hc)]
  simp only [mean, h]

theorem rad_smul (hc : c ≠ 0) : rad L e (c • β) = c * rad L e β := by
  have h : gF L e (c • β) / gU L (c • β) = c * (gF L e β / gU L β) := by
    rw [gF, gF, gAdj_smul, gVec_smul, gU_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show ∀ x : ℝ, c ^ 2 * (c * (c * x)) = c ^ 3 * (c * x) by intro x; ring,
      mul_div_mul_left _ _ (pow_ne_zero 3 hc), mul_div_assoc]
  rw [rad, rad, h, mul_sub, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem pairMean_smul (C : Fin 9 → Fin 9 → ℝ) (m : Fin 9 → ℝ) (hc : c ≠ 0) (z : ℝ)
    (P : List (Fin 9 × Fin 9)) : pairMean (fun i j => c⁻¹ * C i j) m z P =
      c⁻¹ ^ P.length * pairMean C m (c * z) P := by
  have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  have one (p) : meanOne (fun i j => c⁻¹ * C i j) m z p = c⁻¹ * meanOne C m (c * z) p := by
    simp only [meanOne]
    linear_combination -(z * (m p.1 * m p.2)) * h1
  have two (p q) : linkTwo (fun i j => c⁻¹ * C i j) m z p q =
      c⁻¹ ^ 2 * linkTwo C m (c * z) p q := by
    simp only [linkTwo]
    linear_combination -(c⁻¹ * z * (C p.1 q.1 * (m p.2 * m q.2) + C p.1 q.2 * (m p.2 * m q.1) +
      C p.2 q.1 * (m p.1 * m q.2) + C p.2 q.2 * (m p.1 * m q.1))) * h1
  have cir (p q s) : circle (fun i j => c⁻¹ * C i j) p q s = c⁻¹ ^ 3 * circle C p q s := by
    simp only [circle]
    ring
  have cha (p q s) : chain (fun i j => c⁻¹ * C i j) m p q s = c⁻¹ ^ 2 * chain C m p q s := by
    simp only [chain]
    ring
  match P with
  | [] => simp [pairMean]
  | [p] => simp [pairMean, one]
  | [p, q] =>
    simp only [pairMean, one, two, List.length_cons, List.length_nil]
    ring
  | [p, q, s] =>
    simp only [pairMean, one, two, cir, cha, List.length_cons, List.length_nil]
    linear_combination -(c⁻¹ ^ 2 * z * (chain C m p q s + chain C m q p s + chain C m p s q)) * h1
  | _ :: _ :: _ :: _ :: _ => simp [pairMean]

theorem lineParam_smul (c : ℝ) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) :
    lineParam (fun j => c * t j) (c • α) = c • lineParam t α := by
  funext i
  fin_cases i <;> simp [lineParam]

end Scaling

/-! ### The rate -/

variable {X : Params} {l : List (Letter 2)} {t : Fin 2 → ℝ} {α : Fin 6 → ℝ}

theorem lineParam_nonneg (ht : ∀ i, 0 < t i) (hα : α ∈ posT 6) (i : Fin 9) :
    0 ≤ lineParam t α i := by
  have hα' : ∀ i, 0 < α i := hα
  fin_cases i
  · exact (hα' 0).le
  · exact (hα' 1).le
  · exact (hα' 2).le
  · exact (hα' 3).le
  · exact (hα' 4).le
  · exact (hα' 5).le
  · exact (ht 0).le
  · exact (ht 1).le
  · exact le_rfl

/-- **The rate lies between zero and the sum of the electron parameters.** -/
theorem rate_bounds (l : List (Letter 2)) (ht : ∀ i, 0 < t i) (hα : α ∈ posT 6) :
    0 ≤ wordRate l t α ∧ wordRate l t α ≤ ∑ i, α i := by
  have hA := posDef_word l ht hα
  have hU : gU (lineRow l) (lineParam t α) ≠ 0 := hA.det_pos.ne'
  have hβ := lineParam_nonneg ht hα
  have hq (ℓ : Fin 3 → Vec) : 0 ≤ euclQuad (gMat (lineRow l) (lineParam t α)) ℓ := by
    obtain ⟨c, hc, h⟩ := quad_coercive (lineRow l) hA
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (h ℓ)
  constructor
  · have h := action_eq (lineRow l) (lineExt l) 1 hU
      (-centre (lineRow l) (lineExt l) (lineParam t α) 1)
    have h0 : euclQuad (gMat (lineRow l) (lineParam t α)) 0 = 0 := by simp [euclQuad]
    rw [neg_add_cancel, h0, zero_add, one_pow, one_mul] at h
    rw [wordRate, ← h]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) ((sq_nonneg _).trans (norm_sq_le _))
  · have h := action_eq (lineRow l) (lineExt l) 1 hU 0
    rw [one_pow, one_mul] at h
    have h1 : action (lineRow l) (lineExt l) (lineParam t α) 1 0 =
        ∑ i, lineParam t α i * (lineExt l i : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [dotE, lineMom_apply, axis, Fin.sum_univ_four, sq]
    have h2 : ∑ i, lineParam t α i * (lineExt l i : ℝ) ^ 2 ≤ ∑ i, α i := by
      have he (i : Fin 9) : (lineExt l i : ℝ) ^ 2 ≤ if (i : ℕ) < 6 then 1 else 0 := by
        rw [lineExt]
        split_ifs <;> simp
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hβ i)).trans
        (le_of_eq ?_)
      simp [Fin.sum_univ_succ, lineParam]
    rw [wordRate]
    linarith [hq (0 + centre (lineRow l) (lineExt l) (lineParam t α) 1)]

theorem gMat_cont (l : List (Letter 2)) (t : Fin 2 → ℝ) :
    Continuous fun α => gMat (lineRow l) (lineParam t α) := by
  have h (i : Fin 9) : Continuous fun α : Fin 6 → ℝ => lineParam t α i := by
    fin_cases i <;> simp [lineParam] <;> fun_prop
  refine continuous_matrix fun a b => ?_
  simp only [gMat, Matrix.of_apply]
  exact continuous_finsetSum _ fun i _ => (h i).mul continuous_const

theorem rate_meas (l : List (Letter 2)) (t : Fin 2 → ℝ) : Measurable (wordRate l t) := by
  have h (i : Fin 9) : Continuous fun α : Fin 6 → ℝ => lineParam t α i := by
    fin_cases i <;> simp [lineParam] <;> fun_prop
  have hv : Continuous fun α => gVec (lineRow l) (lineExt l) (lineParam t α) := by
    refine continuous_pi fun a => ?_
    simp only [gVec]
    exact continuous_finsetSum _ fun i _ => (h i).mul continuous_const
  have hF : Continuous fun α => gF (lineRow l) (lineExt l) (lineParam t α) :=
    hv.dotProduct ((gMat_cont l t).matrix_adjugate.matrix_mulVec hv)
  have hU : Continuous fun α => gU (lineRow l) (lineParam t α) := (gMat_cont l t).matrix_det
  unfold wordRate rad
  exact (continuous_finsetSum _ fun i _ => (h i).mul continuous_const).measurable.sub
    (hF.measurable.div hU.measurable)

/-! ### Integrability -/

/-- The integrand of the product `P` for the word `l` at the squared electron mass `c` and the
squared external momentum `z`. -/
def rowDensity (l : List (Letter 2)) (t : Fin 2 → ℝ) (P : List (Fin 9 × Fin 9)) (c z : ℝ)
    (α : Fin 6 → ℝ) : ℝ :=
  let β := lineParam t α
  (gU (lineRow l) β)⁻¹ ^ 2 * Real.exp (-(c * ∑ i, α i + z * wordRate l t α)) *
    pairMean (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β) z P

/-- The products in the trace table. -/
def Admissible (P : List (Fin 9 × Fin 9)) : Prop :=
  P.length ≤ 3 ∧ (P.flatMap fun p => [p.1, p.2]).Nodup ∧ ∀ p ∈ P, p.1 < 6 ∧ p.2 < 6

theorem row_integrable_one (hl : l ∈ loopWords 2 0) (ht : ∀ i, 0 < t i)
    {P : List (Fin 9 × Fin 9)} (hP : Admissible P) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (rowDensity l t P 1 z) (posT 6) := by
  obtain ⟨h3, hn, h6⟩ := hP
  obtain ⟨_, h, _⟩ := schwingerStatement l hl t ht √z
    (fun ℓ => pairProduct (lineMom (lineRow l) (lineExt l) √z ℓ) P)
    (pairProduct_cont _ _ _ P) ⟨1, fun ℓ => by
      rw [one_mul]
      exact pairProduct_le _ hn h6⟩
  have h1 : IntegrableOn (fun α => Real.pi ^ 6 * rowDensity l t P 1 z α) (posT 6) := by
    refine IntegrableOn.congr_fun h (fun α hα => ?_) (measurableSet_posT 6)
    rw [(gaussStatement (lineRow l) (lineExt l) _ (posDef_word l ht hα) √z P h3).2, Real.sq_sqrt hz,
      rowDensity]
    simp only [one_mul, neg_add, Real.exp_add, wordRate]
    ring
  refine (h1.const_mul (Real.pi ^ 6)⁻¹).congr (ae_of_all _ fun α => ?_)
  simp only
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- **Absolute convergence of a single product** at every positive squared mass `c` and every
squared external momentum `z ≥ 0`. -/
theorem row_integrable (hl : l ∈ loopWords 2 0) (ht : ∀ i, 0 < t i)
    {P : List (Fin 9 × Fin 9)} (hP : Admissible P) {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) :
    IntegrableOn (rowDensity l t P c z) (posT 6) := by
  have hc0 := hc.ne'
  have h := row_integrable_one hl (t := fun j => c * t j) (fun i => mul_pos hc (ht i)) hP
    (z := z / c) (by positivity)
  rw [← integrable_indicator_iff (measurableSet_posT 6)] at h ⊢
  refine ((h.comp_smul hc0).const_mul (c ^ 6 * c ^ P.length)).congr (ae_of_all _ fun α => ?_)
  have hp : c • α ∈ posT 6 ↔ α ∈ posT 6 :=
    forall_congr' fun i => by simp [mul_pos_iff_of_pos_left hc]
  by_cases hα : α ∈ posT 6
  · simp only
    rw [indicator_of_mem (hp.mpr hα), indicator_of_mem hα]
    simp only [rowDensity, wordRate, lineParam_smul]
    rw [gU_smul, rad_smul _ _ _ hc0]
    have e1 : cov (lineRow l) (c • lineParam t α) =
        fun i j => c⁻¹ * cov (lineRow l) (lineParam t α) i j :=
      funext fun i => funext fun j => cov_smul _ _ hc0 i j
    have e2 : mean (lineRow l) (lineExt l) (c • lineParam t α) =
        mean (lineRow l) (lineExt l) (lineParam t α) := funext fun i => mean_smul _ _ _ hc0 i
    rw [e1, e2, pairMean_smul _ _ hc0, mul_div_cancel₀ _ hc0]
    have e3 : 1 * ∑ i, (c • α) i + z / c * (c * rad (lineRow l) (lineExt l) (lineParam t α)) =
        c * ∑ i, α i + z * rad (lineRow l) (lineExt l) (lineParam t α) := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      field_simp
    rw [e3, mul_inv, inv_pow, inv_pow]
    field_simp
  · simp only
    rw [indicator_of_notMem (hp.not.mpr hα), indicator_of_notMem hα, mul_zero]

/-- `pairCoeff` are the coefficients of `pairMean`. -/
theorem pairMean_coeff (c : Fin 9 → Fin 9 → ℝ) (m : Fin 9 → ℝ) (z : ℝ)
    (P : List (Fin 9 × Fin 9)) : pairMean c m z P = ∑ k, pairCoeff c m P k * z ^ (k : ℕ) := by
  match P with
  | [] => simp [pairMean, pairCoeff, Fin.sum_univ_four]
  | [p] =>
    simp [pairMean, pairCoeff, Fin.sum_univ_four, meanOne]
    ring
  | [p, q] =>
    simp [pairMean, pairCoeff, Fin.sum_univ_four, meanOne, linkTwo, linkFree, linkMean]
    ring
  | [p, q, s] =>
    simp [pairMean, pairCoeff, Fin.sum_univ_four, meanOne, linkTwo, linkFree, linkMean]
    ring
  | _ :: _ :: _ :: _ :: _ => simp [pairMean, pairCoeff]

/-- The factor of the density that depends neither on the product nor on the external momentum. -/
def wordWeight (l : List (Letter 2)) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) : ℝ :=
  (gU (lineRow l) (lineParam t α))⁻¹ ^ 2 * Real.exp (-∑ i, α i)

/-- The factor `exp (-z * wordRate)` may be left out for small `z`, and the rate may be put in
front. -/
theorem rate_integrable (hl : l ∈ loopWords 2 0) (ht : ∀ i, 0 < t i)
    {P : List (Fin 9 × Fin 9)} (hP : Admissible P) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 4)
    {j : ℕ} (hj : j ≤ 1) : IntegrableOn (fun α => wordRate l t α ^ j * (wordWeight l t α *
      pairMean (cov (lineRow l) (lineParam t α)) (mean (lineRow l) (lineExt l) (lineParam t α))
        z P)) (posT 6) := by
  have h := row_integrable hl ht hP (c := 1 / 4) (by norm_num) hz
  let g : (Fin 6 → ℝ) → ℝ := fun α =>
    wordRate l t α ^ j * Real.exp (-(3 / 4 * ∑ i, α i) + z * wordRate l t α)
  have hg : Measurable g := by
    have := rate_meas l t
    fun_prop
  have e : (fun α => wordRate l t α ^ j * (wordWeight l t α *
      pairMean (cov (lineRow l) (lineParam t α)) (mean (lineRow l) (lineExt l) (lineParam t α))
        z P)) = fun α => g α * rowDensity l t P (1 / 4) z α := by
    funext α
    have : Real.exp (-∑ i, α i) = Real.exp (-(3 / 4 * ∑ i, α i) + z * wordRate l t α) *
        Real.exp (-(1 / 4 * ∑ i, α i + z * wordRate l t α)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [g, wordWeight, rowDensity, this]
    ring
  rw [e]
  refine (h.norm.const_mul 2).mono' (hg.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_posT 6)] with α hα
  obtain ⟨r0, r1⟩ := rate_bounds l ht hα
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  set R := ∑ i, α i with hR
  have h1 : wordRate l t α ^ j ≤ 1 + R := by
    interval_cases j
    · rw [pow_zero]; linarith
    · rw [pow_one]; linarith
  have h2 : Real.exp (-(3 / 4 * R) + z * wordRate l t α) ≤ Real.exp (-(R / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : 1 + R ≤ 2 * Real.exp (R / 2) := by linarith [Real.add_one_le_exp (R / 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg r0 j) (Real.exp_pos _).le)]
  calc _ ≤ (2 * Real.exp (R / 2)) * Real.exp (-(R / 2)) :=
        mul_le_mul (h1.trans h3) h2 (Real.exp_pos _).le (by positivity)
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The coefficients of a product are integrable**, also with the rate in front. The coefficients
are combinations of the values at `z = 0, 1 / 12, 1 / 6, 1 / 4`. -/
theorem pairCoeff_integrable (hl : l ∈ loopWords 2 0) (ht : ∀ i, 0 < t i)
    {P : List (Fin 9 × Fin 9)} (hP : Admissible P) {j : ℕ} (hj : j ≤ 1) (k : Fin 4) :
    IntegrableOn (fun α => wordRate l t α ^ j * (wordWeight l t α *
      pairCoeff (cov (lineRow l) (lineParam t α)) (mean (lineRow l) (lineExt l) (lineParam t α))
        P k)) (posT 6) := by
  have h0 := rate_integrable hl ht hP (z := 0) le_rfl (by norm_num) hj
  have h1 := rate_integrable hl ht hP (z := 1 / 12) (by norm_num) (by norm_num) hj
  have h2 := rate_integrable hl ht hP (z := 1 / 6) (by norm_num) (by norm_num) hj
  have h3 := rate_integrable hl ht hP (z := 1 / 4) (by norm_num) (by norm_num) hj
  have key (a b c d : ℝ) := (((h0.const_mul a).add (h1.const_mul b)).add (h2.const_mul c)).add
    (h3.const_mul d)
  fin_cases k
  · refine (key 1 0 0 0).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
  · refine (key (-22) 36 (-18) 4).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
    ring
  · refine (key 144 (-360) 288 (-72)).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
    ring
  · refine (key (-288) 864 (-864) 288).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
    ring

/-- **The coefficients of a word are integrable**, also with the rate in front. -/
theorem coeff_integrable (hl : l ∈ loopWords 2 0) (ht : ∀ i, 0 < t i) {j : ℕ} (hj : j ≤ 1)
    (k : Fin 4) :
    IntegrableOn (fun α => wordRate l t α ^ j * wordCoeff l t α k) (posT 6) := by
  have h (T : List (ℤ × List (Fin 9 × Fin 9))) (hT : ∀ r ∈ T, r ∈ traceTable l) :
      IntegrableOn (fun α => (T.map fun r => (r.1 : ℝ) * (wordRate l t α ^ j *
        (wordWeight l t α * pairCoeff (cov (lineRow l) (lineParam t α))
          (mean (lineRow l) (lineExt l) (lineParam t α)) r.2 k))).sum) (posT 6) := by
    induction T with
    | nil => simp
    | cons r T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((pairCoeff_integrable hl ht ((traceTable_spec l hl).2 r (hT r List.mem_cons_self)) hj
        k).const_mul _).add (ih fun s hs => hT s (List.mem_cons_of_mem r hs))
  refine (h _ fun _ hr => hr).congr (ae_of_all _ fun α => ?_)
  simp only [wordCoeff, tableSum, wordWeight]
  rw [← mul_assoc, ← List.sum_map_mul_left]
  congr 2
  funext r
  ring

theorem wordDensity_curve (l : List (Letter 2)) (t : Fin 2 → ℝ) (κ : ℝ) (α : Fin 6 → ℝ) :
    wordDensity l t κ α = expCurve (wordRate l t α) (wordCoeff l t α) (κ ^ 2) := by
  have h (F : Fin 4 → List (Fin 9 × Fin 9) → ℝ) (z : ℝ) :
      tableSum l (fun P => ∑ k, F k P * z ^ (k : ℕ)) = ∑ k, tableSum l (F k) * z ^ (k : ℕ) := by
    unfold tableSum
    induction traceTable l with
    | nil => simp
    | cons r T ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih, Finset.mul_sum]
      simp only [mul_assoc]
  simp only [wordDensity, expCurve, wordCoeff]
  have e : pairMean (cov (lineRow l) (lineParam t α))
      (mean (lineRow l) (lineExt l) (lineParam t α)) (κ ^ 2) = fun P => ∑ k,
        (fun k P => pairCoeff (cov (lineRow l) (lineParam t α))
          (mean (lineRow l) (lineExt l) (lineParam t α)) P k) k P * (κ ^ 2) ^ (k : ℕ) :=
    funext fun P => pairMean_coeff _ _ _ _
  rw [e, h, sub_eq_add_neg, Real.exp_add]
  simp only [mul_assoc, ← Finset.mul_sum, wordRate]
  ring

/-! ### The sum over the flavours and the words -/

/-- Rates and coefficients in units of a mass `M`. -/
theorem curve_units {M : ℝ} (hM : M ≠ 0) (C r : ℝ) (q : Fin 4 → ℝ) (κ : ℝ) :
    expCurve (r / M ^ 2) (fun k => C * (q k / (M ^ 2) ^ (k : ℕ))) (κ ^ 2) =
        C * expCurve r q ((κ / M) ^ 2) ∧
      expSlope (r / M ^ 2) (fun k => C * (q k / (M ^ 2) ^ (k : ℕ))) =
        C / M ^ 2 * expSlope r q := by
  constructor
  · rw [expCurve, expCurve, show κ ^ 2 * (r / M ^ 2) = (κ / M) ^ 2 * r by rw [div_pow]; ring]
    simp only [Fin.sum_univ_four, div_pow]
    simp
    field_simp
  · simp only [expSlope]
    simp
    field_simp

theorem rest_units {M : ℝ} (hM : M ≠ 0) (C r : ℝ) (q : Fin 4 → ℝ) (κ : ℝ) :
    expRest (r / M ^ 2) (fun k => C * (q k / (M ^ 2) ^ (k : ℕ))) (κ ^ 2) =
      C * expRest r q ((κ / M) ^ 2) := by
  obtain ⟨h1, h2⟩ := curve_units hM C r q κ
  rw [expRest_eq, expRest_eq, h1, h2]
  simp
  field_simp

/-- **The loops with two photons have an expansion.** -/
theorem twoPhotonExpansion : TwoPhotonExpansion := by
  intro X hX t ht
  have hM (f : Fields) : 0 < relMass X f := lt_of_lt_of_le one_pos (relMass_ge hX f)
  have ht' (f : Fields) (i : Fin 2) : 0 < relMass X f ^ 2 * t i :=
    mul_pos (pow_pos (hM f) 2) (ht i)
  refine ⟨fun i => ?_, fun i => ?_, fun i k => ?_, fun i k => ?_, fun κ hκ => ?_, ?_⟩
  · exact ((rate_meas _ _).div_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_posT 6)] with α hα
    exact div_nonneg (rate_bounds _ (ht' i.1) hα).1 (sq_nonneg _)
  · have h := coeff_integrable i.2.2 (ht' i.1) (j := 0) (by norm_num) k
    simp only [pow_zero, one_mul] at h
    exact (h.div_const _).const_mul _
  · have h := coeff_integrable i.2.2 (ht' i.1) (j := 1) le_rfl k
    refine (h.const_mul ((relMass X i.1 ^ 2)⁻¹ * ((flavors X).coeff i.1 * relMass X i.1 ^ 6 / 96) *
      ((relMass X i.1 ^ 2) ^ (k : ℕ))⁻¹)).congr (ae_of_all _ fun α => ?_)
    simp only [twoRate, twoCoeff, pow_one, div_eq_mul_inv]
    ring
  · rw [(loopTensor_two X hX t ht κ hκ).2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [twoRate, twoCoeff, (curve_units (hM f).ne' _ _ _ κ).1, integral_const_mul,
      ← wordDensity_curve]
    rw [← Finset.mul_sum, wordSum, Finset.sum_coe_sort (loopWords 2 0) fun l =>
      ∫ α in posT 6, wordDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α]
    ring
  · have h := tensor_cont hX 2 (n := 2) (r := 0) (by simp) ht
    have e : loopTensorAt 2 X 2 0 t = loopTensor X 2 0 t :=
      funext fun κ => loopTensorAt_two _ _ _ _ _
    rwa [e] at h

theorem twoSlope_eq (hX : Regulated X) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) : twoSlope X t α =
    ∑ i, expSlope (twoRate X t i α) (fun k => twoCoeff X t i k α) := by
  rw [Fintype.sum_prod_type, twoSlope]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hM : relMass X f ≠ 0 := (lt_of_lt_of_le one_pos (relMass_ge hX f)).ne'
  simp only [twoRate, twoCoeff, (curve_units hM _ _ _ 0).2]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (loopWords 2 0) fun l =>
    expSlope (wordRate l (fun j => relMass X f ^ 2 * t j) α)
      fun k => wordCoeff l (fun j => relMass X f ^ 2 * t j) α k]
  simp only [wordSlope]
  field_simp

theorem twoRest_eq (hX : Regulated X) (t : Fin 2 → ℝ) (κ : ℝ) (α : Fin 6 → ℝ) : twoRest X t κ α =
    ∑ i, expRest (twoRate X t i α) (fun k => twoCoeff X t i k α) (κ ^ 2) := by
  rw [Fintype.sum_prod_type, twoRest]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hM : relMass X f ≠ 0 := (lt_of_lt_of_le one_pos (relMass_ge hX f)).ne'
  simp only [twoRate, twoCoeff, rest_units hM]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (loopWords 2 0) fun l =>
    expRest (wordRate l (fun j => relMass X f ^ 2 * t j) α)
      (fun k => wordCoeff l (fun j => relMass X f ^ 2 * t j) α k) ((κ / relMass X f) ^ 2)]
  simp only [wordRest]
  ring

/-- **The subtracted loops with two photons as one integral over the parameters of the electron
lines.** -/
theorem subtractedStatement : SubtractedStatement := by
  intro X hX t ht
  have h := twoPhotonExpansion X hX t ht
  obtain ⟨_, _, h2, h3⟩ := expansionStatement _ _ _ _ _ _ h
  have h0 : loopTensor X 2 0 t 0 = 0 := vanishStatement X hX 2 0 (by simp) t ht
  have iS (i) := slope_integrable (h.coeff i) (h.slope i)
  have eS : twoSlope X t = fun α =>
      ∑ i, expSlope (twoRate X t i α) (fun k => twoCoeff X t i k α) := funext (twoSlope_eq hX t)
  refine ⟨?_, ?_, fun κ => ?_⟩
  · rw [eS]
    exact integrable_finsetSum _ fun i _ => iS i
  · rw [h2, eS, integral_finsetSum _ fun i _ => iS i]
  · obtain ⟨i3, e3⟩ := h3 κ
    have eR : twoRest X t κ = fun α =>
        ∑ i, expRest (twoRate X t i α) (fun k => twoCoeff X t i k α) (κ ^ 2) :=
      funext (twoRest_eq hX t κ)
    rw [h0, sub_zero] at e3
    refine ⟨?_, ?_⟩
    · rw [eR]
      exact integrable_finsetSum _ fun i _ => i3 i
    · rw [e3, eR, integral_finsetSum _ fun i _ => i3 i]

end

end QED.FourLoop.QuenchedLoop.Electron
end
