/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassOne
public import QED.FourLoop.SetOneD.ElectronRays
public import QED.ThreeLoopE.SetEThmRY2a
public import QED.ThreeLoopE.SetEThmRY2b
import QED.ChainProof.SetECrossDeduce

/-!
# The remainder of the two-loop mass term

The two-loop mass counterterm `massTwo` of the electron, symmetric in the two photon parameters,
grows faster than an integrable majorant when a photon parameter is small. `massTwoRest` is what
remains after the subtraction of explicit terms.

* The one-loop mass term is `-(massLead + massRest)`, see `ElectronMassOne.lean`.
* `massTwoPole`: the subtraction in both photons. It is an elementary function.
* `MassTwoStatement`: the remainder is `1 / 128` times the electron integrals of the two dominated
  two-loop densities `Y2a`, `Y2b` of the self-energy, summed over the two orders of the photons.
  It is a statement, proved as `massTwoStatement` in
  `ElectronMassTwoProof.lean`.
* `integrableOn_tables`: these electron integrals converge.
* `massTwoRest_le`: `MassTwoStatement` gives the majorant of the remainder in the two photon
  parameters, uniformly in their ratio.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE
open QED.DimReg.DilVal (orth measurableSet_orth mem_orth)
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)

namespace QED.FourLoop.QuenchedLoop.Electron

/-! ### The subtractions -/

/-- The function of the ratio of the photon parameters in `massTwoPole`. -/
noncomputable def massRatio (r : ℝ) : ℝ :=
  1 / 2 - 11 * (r + r⁻¹) / 16 - (11 * r ^ 2 / 16 + r / 8) * Real.log r +
    (11 * r ^ 2 / 16 + r / 8 + 1 / (8 * r) + 11 / (16 * r ^ 2)) * Real.log (1 + r)

/-- The part of the two-loop mass term that is subtracted in both photons together. -/
noncomputable def massTwoPole (a b : ℝ) : ℝ := massRatio (a / b) * Real.exp (-(a + b)) / (a * b)

/-- **The remainder of the two-loop mass term**, symmetric in the two photons. -/
noncomputable def massTwoRest (a b : ℝ) : ℝ :=
  (massTwo a b + massTwo b a) / 2 - massTwoPole a b -
    (massRest a * massLead b + massRest b * massLead a) / 2

/-! ### The statement -/

/-- The electron integrals of the two dominated densities of the self-energy at `d = 4`, with the
photon parameters `a`, `b` in this order. -/
noncomputable def massTables (a b : ℝ) : ℂ :=
  (∫ y in orth (Fin 3), ThmR.Y2a.data.dens 4 (Fin.append ![a, b] y)) +
    ∫ y in orth (Fin 2), ThmR.Y2b.data.dens 4 (Fin.append ![a, b] y)

/-- **The remainder is an integral of dominated densities**, as a statement. It is proved as
`massTwoStatement` in ElectronMassTwoProof.lean. -/
def MassTwoStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    ((massTwoRest a b : ℝ) : ℂ) = (massTables a b + massTables b a) / 128

/-! ### The majorant -/

private theorem pMaj₁_eq (δ : ℝ) {x : ℝ} (hx : 0 < x) : pMaj₁ δ x = logMajor δ x := by
  have h : min x x⁻¹ = Real.exp (-|Real.log x|) := by
    rcases le_total 1 x with h1 | h1
    · rw [min_eq_right ((inv_le_one_of_one_le₀ h1).trans h1), abs_of_nonneg (Real.log_nonneg h1),
        Real.exp_neg, Real.exp_log hx]
    · rw [min_eq_left (h1.trans ((one_le_inv₀ hx).2 h1)), abs_of_nonpos (Real.log_nonpos hx.le h1),
        neg_neg, Real.exp_log hx]
  rw [pMaj₁, logMajor, h, ← Real.exp_mul, div_eq_mul_inv, mul_comm]
  congr 2
  ring

private theorem pMaj₁_mono {δ ε x : ℝ} (h : δ ≤ ε) (hx : 0 < x) : pMaj₁ ε x ≤ pMaj₁ δ x := by
  unfold pMaj₁
  gcongr

private theorem append_pos {q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {y : Fin q → ℝ}
    (hy : y ∈ orth (Fin q)) (i : Fin (2 + q)) : 0 < (Fin.append ![a, b] y : Fin (2 + q) → ℝ) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    fin_cases j <;> assumption
  · rw [Fin.append_right]
    exact mem_orth.1 hy j

private theorem table_le (S : ThmR.Data) {q : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (h36 : 1 / 36 ≤ δ)
    (h : ∀ α : Fin (2 + q) → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj δ α) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin q → ℝ => S.dens 4 (Fin.append ![a, b] y)) (orth (Fin q)) ∧
      ‖∫ y in orth (Fin q), S.dens 4 (Fin.append ![a, b] y)‖ ≤
        (K * ∫ y in orth (Fin q), pMaj δ y) * (logMajor (1 / 36) a * logMajor (1 / 36) b) := by
  have hi : IntegrableOn (pMaj (n := q) δ) (orth (Fin q)) := by
    rw [show orth (Fin q) = {α | ∀ i, 0 < α i} from Set.ext fun _ => mem_orth]
    exact SetEPC.integrableOn_pMaj hδ
  have hb' (y : Fin q → ℝ) (hy : y ∈ orth (Fin q)) :
      ‖S.dens 4 (Fin.append ![a, b] y)‖ ≤ K * (pMaj₁ δ a * pMaj₁ δ b) * pMaj δ y := by
    refine (h _ (append_pos ha hb hy)).trans (le_of_eq ?_)
    simp only [pMaj, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hm : Measurable fun y : Fin q → ℝ => S.dens 4 (Fin.append ![a, b] y) := by
    refine (QED.ChainProof.SetECrossMaj.measurable_dens S 4).comp (measurable_pi_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact measurable_pi_apply j
  have hg := hi.const_mul (K * (pMaj₁ δ a * pMaj₁ δ b))
  have hae : ∀ᵐ y ∂volume.restrict (orth (Fin q)), ‖S.dens 4 (Fin.append ![a, b] y)‖ ≤
      K * (pMaj₁ δ a * pMaj₁ δ b) * pMaj δ y :=
    (ae_restrict_iff' measurableSet_orth).2 (Filter.Eventually.of_forall hb')
  refine ⟨hg.mono' hm.aestronglyMeasurable hae, (norm_integral_le_of_norm_le hg hae).trans ?_⟩
  rw [integral_const_mul]
  have h0 : 0 ≤ ∫ y in orth (Fin q), pMaj δ y :=
    setIntegral_nonneg measurableSet_orth fun y hy => SetEPC.pMaj_nonneg (mem_orth.1 hy)
  have p0 {x : ℝ} (hx : 0 < x) : 0 ≤ pMaj₁ δ x := by
    unfold pMaj₁
    positivity
  rw [← pMaj₁_eq _ ha, ← pMaj₁_eq _ hb]
  calc K * (pMaj₁ δ a * pMaj₁ δ b) * ∫ y in orth (Fin q), pMaj δ y
      = K * (∫ y in orth (Fin q), pMaj δ y) * (pMaj₁ δ a * pMaj₁ δ b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (pMaj₁_mono h36 ha) (pMaj₁_mono h36 hb) (p0 hb)
        ((p0 ha).trans (pMaj₁_mono h36 ha))) (mul_nonneg hK h0)

/-- The electron integrals of `massTables` converge. -/
theorem integrableOn_tables {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.Y2a.data.dens 4 (Fin.append ![a, b] y))
        (orth (Fin 3)) ∧
      IntegrableOn (fun y : Fin 2 → ℝ => ThmR.Y2b.data.dens 4 (Fin.append ![a, b] y))
        (orth (Fin 2)) := by
  obtain ⟨K, hK, h⟩ := ThmR.Y2a.dominated
  obtain ⟨L, hL, k⟩ := ThmR.Y2b.dominated
  exact ⟨(table_le _ (by norm_num) hK (by norm_num) (h 4 (by norm_num)) ha hb).1,
    (table_le _ (by norm_num) hL le_rfl (k 4 (by norm_num)) ha hb).1⟩

/-- **The majorant of the two tables**, uniformly in the ratio of the photon parameters. -/
theorem massTables_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    ‖massTables a b‖ ≤ K * (logMajor (1 / 36) a * logMajor (1 / 36) b) := by
  obtain ⟨K, hK, h⟩ := ThmR.Y2a.dominated
  obtain ⟨L, hL, k⟩ := ThmR.Y2b.dominated
  have h0 (q : ℕ) (δ : ℝ) : 0 ≤ ∫ y in orth (Fin q), pMaj δ y :=
    setIntegral_nonneg measurableSet_orth fun y hy => SetEPC.pMaj_nonneg (mem_orth.1 hy)
  refine ⟨K * (∫ y in orth (Fin 3), pMaj (1 / 14) y) + L * ∫ y in orth (Fin 2), pMaj (1 / 36) y,
    add_nonneg (mul_nonneg hK (h0 _ _)) (mul_nonneg hL (h0 _ _)), fun a b ha hb => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (table_le _ (by norm_num) hK (by norm_num) (h 4 (by norm_num)) ha hb).2
    (table_le _ (by norm_num) hL le_rfl (k 4 (by norm_num)) ha hb).2)

/-- **The majorant of the remainder** from `MassTwoStatement`. Without hypothesis it is
`massTwoRest_bound` in ElectronMassTwoProof.lean. -/
theorem massTwoRest_le (hM : MassTwoStatement) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    |massTwoRest a b| ≤ K * logMajor (1 / 36) a * logMajor (1 / 36) b := by
  obtain ⟨K, hK, h⟩ := massTables_le
  refine ⟨K / 64, by positivity, fun a b ha hb => ?_⟩
  have h1 := h a b ha hb
  have h2 := h b a hb ha
  have h3 : |massTwoRest a b| = ‖massTables a b + massTables b a‖ / 128 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hM a b ha hb, norm_div]
    norm_num
  rw [h3]
  linarith [norm_add_le (massTables a b) (massTables b a)]

end QED.FourLoop.QuenchedLoop.Electron

end
