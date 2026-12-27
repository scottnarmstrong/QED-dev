/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
import QED.FourLoop.SetOneD.ElectronSchwinger
import QED.FourLoop.SetOneD.TraceMassNone
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops without photons grow at most like the square root of the momentum squared

* `rest_bound`: `expRest` at `s` and its derivative are at most `s √s` and `√s`, times a bound of
  the coefficients in terms of the rate;
* `rest_integral`: the same for integrals of `expRest` over parameters;
* `bareWord_bound`: the bound of the coefficients of the words without photons, by a function that
  is integrable over the parameters of the electron lines;
* `noneRest_integrable`: `expRest` of these words is integrable;
* `noneStatement`: `NoneStatement` holds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.WickModel QED.OrderNine QED.PowerCounting
open QED.Numerical.Level QED.FourLoop.QuenchedLoop.Electron
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-! ### Exponentials -/

/-- The derivative of `expRest` in `z`. -/
def restSlope (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) : ℝ :=
  r * (1 - Real.exp (-(z * r))) * q 0 +
    (Real.exp (-(z * r)) - 1 - z * r * Real.exp (-(z * r))) * q 1 +
    Real.exp (-(z * r)) * ((2 * z - z ^ 2 * r) * q 2 + (3 * z ^ 2 - z ^ 3 * r) * q 3)

theorem expRest_deriv (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) :
    HasDerivAt (expRest r q) (restSlope r q z) z := by
  have h0 : HasDerivAt (fun z : ℝ => z * r) r z := by simpa using (hasDerivAt_id z).mul_const r
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-(z * r))) (Real.exp (-(z * r)) * -r) z :=
    h0.neg.exp
  have h2 := (((h1.sub_const 1).add h0).mul_const (q 0)).add
    (((hasDerivAt_id z).mul (h1.sub_const 1)).mul_const (q 1))
  have h3 := h1.mul (((hasDerivAt_pow 2 z).mul_const (q 2)).add
    ((hasDerivAt_pow 3 z).mul_const (q 3)))
  refine (h2.add h3).congr_deriv ?_
  simp only [restSlope, id, Nat.cast_ofNat, Pi.add_apply]
  ring

theorem expRest_zero (r : ℝ) (q : Fin 4 → ℝ) : expRest r q 0 = 0 := by simp [expRest]

/-- The exponential with the square root `x` of its argument. -/
theorem exp_root {x : ℝ} (hx : 0 ≤ x) : let E := Real.exp (-(x ^ 2))
    0 ≤ E ∧ E ≤ 1 ∧ 0 ≤ E - 1 + x ^ 2 ∧ E - 1 + x ^ 2 ≤ x ^ 3 ∧ 1 - E ≤ x ∧ x * E ≤ 1 ∧
      x ^ 3 * E ≤ 1 := by
  intro E
  have p : 0 < E := Real.exp_pos _
  have h1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 1 - x ^ 2 ≤ E := by linarith [Real.add_one_le_exp (-(x ^ 2))]
  have h3 : (1 + x ^ 2 + (x ^ 2) ^ 2 / 2) * E ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg (sq_nonneg x)) p.le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have x3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have k1 : 1 - E ≤ x := by
    rcases le_total x 1 with h | h
    · nlinarith
    · linarith
  refine ⟨p.le, h1, by linarith, ?_, k1, ?_, ?_⟩
  · rcases le_total x 1 with h | h
    · have h4 : E * (1 + x ^ 2) ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (x ^ 2)) p.le]
      have h5 : (E - 1 + x ^ 2) * (1 + x ^ 2) ≤ x ^ 4 := by nlinarith
      have h6 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx h (by norm_num)
      nlinarith [mul_nonneg (by linarith : 0 ≤ E - 1 + x ^ 2) (sq_nonneg x)]
    · have : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ h (by norm_num)
      linarith
  · refine (mul_le_mul_of_nonneg_right (?_ : x ≤ 1 + x ^ 2 + (x ^ 2) ^ 2 / 2) p.le).trans h3
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2)]
  · refine (mul_le_mul_of_nonneg_right (?_ : x ^ 3 ≤ 1 + x ^ 2 + (x ^ 2) ^ 2 / 2) p.le).trans h3
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg x]

section Bound

variable {R B s : ℝ} {q : Fin 4 → ℝ}

/-- **The bound of `expRest` and of its derivative** from bounds of the coefficients. -/
theorem rest_bound (hR : 0 < R) (hs : 0 < s) (h0 : |q 0| * (R * √R) ≤ B) (h1 : |q 1| * √R ≤ B)
    (h2 : |q 2| ≤ B * √R) (h3 : q 3 = 0) :
    |expRest R q s| ≤ 3 * B * (s * √s) ∧ |restSlope R q s| ≤ 6 * B * √s := by
  set u := √s with hu
  set v := √R with hv
  have up : 0 < u := Real.sqrt_pos.mpr hs
  have vp : 0 < v := Real.sqrt_pos.mpr hR
  have es : s = u ^ 2 := (Real.sq_sqrt hs.le).symm
  have eR : R = v ^ 2 := (Real.sq_sqrt hR.le).symm
  have hB : 0 ≤ B := (by positivity : (0 : ℝ) ≤ |q 1| * v).trans h1
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := exp_root (mul_pos up vp).le
  have ea : s * R = (u * v) ^ 2 := by rw [es, eR]; ring
  set E := Real.exp (-(u * v) ^ 2) with hE
  have a0 : |(E - 1 + s * R) * q 0| ≤ B * (s * u) := by
    rw [ea, abs_mul, abs_of_nonneg e2]
    calc _ ≤ (u * v) ^ 3 * |q 0| := by gcongr
      _ = |q 0| * (R * v) * (s * u) := by rw [es, eR]; ring
      _ ≤ _ := by gcongr
  have a1 : |s * (E - 1) * q 1| ≤ B * (s * u) := by
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonpos (by linarith : E - 1 ≤ 0)]
    calc _ ≤ s * (u * v) * |q 1| := by gcongr; linarith
      _ = |q 1| * v * (s * u) := by ring
      _ ≤ _ := by gcongr
  have a2 : |E * (s ^ 2 * q 2)| ≤ B * (s * u) := by
    rw [abs_mul, abs_mul, abs_of_nonneg e0, abs_of_nonneg (sq_nonneg s)]
    calc _ ≤ E * (s ^ 2 * (B * v)) := by gcongr
      _ = B * (s * u) * (u * v * E) := by rw [es]; ring
      _ ≤ B * (s * u) * 1 := by gcongr
      _ = _ := mul_one _
  have b0 : |R * (1 - E) * q 0| ≤ B * u := by
    rw [abs_mul, abs_mul, abs_of_pos hR, abs_of_nonneg (by linarith : 0 ≤ 1 - E)]
    calc _ ≤ R * (u * v) * |q 0| := by gcongr
      _ = |q 0| * (R * v) * u := by ring
      _ ≤ _ := by gcongr
  have b1 : |(E - 1 - s * R * E) * q 1| ≤ 2 * B * u := by
    have h4 : |E - 1 - s * R * E| ≤ 2 * (u * v) := by
      have h5 : s * R * E = u * v * (u * v * E) := by rw [ea]; ring
      have h6 : u * v * (u * v * E) ≤ u * v * 1 := by gcongr
      have h7 : 0 ≤ u * v * (u * v * E) := by positivity
      rw [h5, abs_le]
      constructor <;> linarith
    rw [abs_mul]
    calc _ ≤ 2 * (u * v) * |q 1| := by gcongr
      _ = 2 * (|q 1| * v) * u := by ring
      _ ≤ _ := by gcongr
  have b2 : |E * ((2 * s - s ^ 2 * R) * q 2)| ≤ 3 * B * u := by
    have h4 : |E * (2 * s - s ^ 2 * R)| * v ≤ 3 * u := by
      have h5 : E * (2 * s - s ^ 2 * R) * v = u * (2 * (u * v * E) - (u * v) ^ 3 * E) := by
        rw [es, eR]; ring
      have h6 : 0 ≤ u * v * E := by positivity
      have h7 : 0 ≤ (u * v) ^ 3 * E := by positivity
      have h8 : |E * (2 * s - s ^ 2 * R) * v| = |E * (2 * s - s ^ 2 * R)| * v := by
        rw [abs_mul, abs_of_pos vp]
      rw [← h8, h5, abs_mul, abs_of_pos up, mul_comm 3]
      gcongr
      rw [abs_le]
      constructor <;> linarith
    rw [← mul_assoc, abs_mul]
    calc _ ≤ |E * (2 * s - s ^ 2 * R)| * (B * v) := by gcongr
      _ = B * (|E * (2 * s - s ^ 2 * R)| * v) := by ring
      _ ≤ B * (3 * u) := by gcongr
      _ = _ := by ring
  have hx : Real.exp (-(s * R)) = E := by rw [ea]
  constructor
  · simp only [expRest, hx, h3, mul_zero, add_zero]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith
  · simp only [restSlope, hx, h3, mul_zero, add_zero]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith

end Bound

/-! ### Integrals of `expRest` -/

section Integral

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {R B : A → ℝ} {q : Fin 4 → A → ℝ}

theorem rest_measurable (hR : Measurable R) (hq : ∀ k, Measurable (q k)) (s : ℝ) :
    Measurable (fun α => expRest (R α) (fun k => q k α) s) ∧
      Measurable fun α => restSlope (R α) (fun k => q k α) s := by
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  constructor
  · unfold expRest
    fun_prop
  · unfold restSlope
    fun_prop

/-- **Integrals of `expRest`** over parameters: they converge, they may be differentiated under
the integral sign, and the bounds of `rest_bound` hold with the integral of `B`. -/
theorem rest_integral (hR : Measurable R) (hq : ∀ k, Measurable (q k)) (hB : Integrable B μ)
    (h : ∀ᵐ α ∂μ, 0 < R α ∧ |q 0 α| * (R α * √(R α)) ≤ B α ∧ |q 1 α| * √(R α) ≤ B α ∧
      |q 2 α| ≤ B α * √(R α) ∧ q 3 α = 0) {s : ℝ} (hs : 0 < s) :
    let J := fun s => ∫ α, expRest (R α) (fun k => q k α) s ∂μ
    let D := ∫ α, restSlope (R α) (fun k => q k α) s ∂μ
    Integrable (fun α => expRest (R α) (fun k => q k α) s) μ ∧ HasDerivAt J D s ∧
      |J s| ≤ 3 * (∫ α, B α ∂μ) * (s * √s) ∧ |D| ≤ 6 * (∫ α, B α ∂μ) * √s := by
  intro J D
  have hae : ∀ᵐ α ∂μ, ∀ z, 0 < z → |expRest (R α) (fun k => q k α) z| ≤ 3 * B α * (z * √z) ∧
      |restSlope (R α) (fun k => q k α) z| ≤ 6 * B α * √z := by
    filter_upwards [h] with α ⟨h, h0, h1, h2, h3⟩ z hz
    exact rest_bound h hz h0 h1 h2 h3
  have hi1 : Integrable (fun α => 3 * B α * (s * √s)) μ := (hB.const_mul 3).mul_const _
  have hi2 : Integrable (fun α => 6 * B α * √s) μ := (hB.const_mul 6).mul_const _
  have hJ : Integrable (fun α => expRest (R α) (fun k => q k α) s) μ :=
    hi1.mono' (rest_measurable hR hq s).1.aestronglyMeasurable
      (hae.mono fun α hα => (hα s hs).1)
  refine ⟨hJ, ?_, ?_, ?_⟩
  · have hi3 : Integrable (fun α => 6 * B α * √(2 * s)) μ := (hB.const_mul 6).mul_const _
    have hB0 : ∀ᵐ α ∂μ, 0 ≤ B α := h.mono fun α hα => (by positivity : (0 : ℝ) ≤
      |q 1 α| * √(R α)).trans hα.2.2.1
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith : s / 2 < s)
      (by linarith : s < 2 * s)) (Eventually.of_forall fun z =>
        (rest_measurable hR hq z).1.aestronglyMeasurable) hJ
      (rest_measurable hR hq s).2.aestronglyMeasurable ?_ hi3
      (Eventually.of_forall fun α z _ => expRest_deriv _ _ z)).2
    filter_upwards [hae, hB0] with α hα hb z hz
    have hz0 : 0 < z := by linarith [hz.1]
    refine ((hα z hz0).2).trans ?_
    gcongr
    exact hz.2.le
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi1 (hae.mono fun α hα => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]
      exact (hα s hs).1
    rw [integral_mul_const, integral_const_mul]
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi2 (hae.mono fun α hα => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]
      exact (hα s hs).2
    rw [integral_mul_const, integral_const_mul]

end Integral

/-! ### The words without photons -/

theorem ends_single : ∀ l ∈ loopWords 0 1, massExt l 0 = 1 ∧ massExt l 2 = 0 := by
  decide +kernel

theorem ends_double : ∀ l ∈ loopWords 0 2, massExt l 0 = 1 ∧ massExt l 3 = 0 := by
  decide +kernel

/-- The function that bounds the words without photons. -/
def noneMajor (r : ℕ) (α : Fin (r + 2) → ℝ) : ℝ :=
  2 * ∏ i, ((1 + (α i)⁻¹) ^ (7 / 8 : ℝ) * Real.exp (-(α i / 2)))

theorem noneMajor_integrable (r : ℕ) : IntegrableOn (noneMajor r) (posT (r + 2)) := by
  rw [IntegrableOn, posT_measure]
  exact (Integrable.fintype_prod
    (f := fun _ a => (1 + a⁻¹) ^ (7 / 8 : ℝ) * Real.exp (-(a / 2)))
    fun _ => line_majorant (by norm_num) (by norm_num)).const_mul 2

variable {r : ℕ} (l : List (Letter 0))

/-- The first line of a word carries the external momentum and the last one does not. -/
theorem carry_ends (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) (hm : r + 2 ≤ 9) :
    carry l (Fin.castLE hm 0) = 1 ∧ carry l (Fin.castLE hm (Fin.last (r + 1))) = 0 := by
  rcases hr with rfl | rfl
  · obtain ⟨h0, h1⟩ := ends_single l hl
    exact ⟨by rw [carry]; exact_mod_cast h0, by rw [carry]; exact_mod_cast h1⟩
  · obtain ⟨h0, h1⟩ := ends_double l hl
    exact ⟨by rw [carry]; exact_mod_cast h0, by rw [carry]; exact_mod_cast h1⟩

/-- The rate from below by the parameters of the first and the last line. -/
theorem bareRate_ge (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) {α : Fin (r + 2) → ℝ}
    (hα : α ∈ posT (r + 2)) :
    α 0 * α (Fin.last (r + 1)) / total α ≤ massRate l ![] α := by
  have hm : r + 2 ≤ 6 := by omega
  have hα' : ∀ i, 0 < α i := hα
  have hs := total_pos hα
  obtain ⟨c0, c1⟩ := carry_ends l hr hl (hm.trans (by norm_num))
  have k (i : Fin 9) : 0 ≤ carry l i ∧ carry l i ≤ 1 := by
    rcases carry_cases l i with h | h <;> rw [h] <;> norm_num
  have h1 : α 0 ≤ Electron.carried l α hm := by
    have h := Finset.single_le_sum (f := fun i : Fin (r + 2) =>
      α i * carry l (Fin.castLE (hm.trans (by norm_num)) i))
      (fun i _ => mul_nonneg (hα' i).le (k _).1) (Finset.mem_univ 0)
    simp only [c0, mul_one] at h
    exact h
  have h2 : α (Fin.last (r + 1)) ≤ total α - Electron.carried l α hm := by
    have h := Finset.single_le_sum (f := fun i : Fin (r + 2) =>
      α i * (1 - carry l (Fin.castLE (hm.trans (by norm_num)) i)))
      (fun i _ => mul_nonneg (hα' i).le (sub_nonneg.mpr (k _).2))
      (Finset.mem_univ (Fin.last (r + 1)))
    simp only [c1, sub_zero, mul_one, mul_sub, Finset.sum_sub_distrib] at h
    exact h
  rw [rate_bare l α hm, div_le_iff₀ hs]
  have e : (Electron.carried l α hm - Electron.carried l α hm ^ 2 / total α) * total α =
      Electron.carried l α hm * (total α - Electron.carried l α hm) := by field_simp
  rw [e]
  exact mul_le_mul h1 h2 (hα' _).le ((hα' 0).le.trans h1)

/-- **The common bound of the rows** of a word without photons. -/
theorem noneMajor_ge (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) {α : Fin (r + 2) → ℝ}
    (hα : α ∈ posT (r + 2)) {p : ℕ} (hp : p ≤ r) :
    0 < massRate l ![] α ∧
      (total α)⁻¹ ^ p * (√(massRate l ![] α))⁻¹ * Real.exp (-total α) ≤ noneMajor r α := by
  have hα' : ∀ i, 0 < α i := hα
  have hs := total_pos hα
  have hR := bareRate_ge l hr hl hα
  have hq : 0 < α 0 * α (Fin.last (r + 1)) / total α :=
    div_pos (mul_pos (hα' _) (hα' _)) hs
  refine ⟨hq.trans_le hR, ?_⟩
  set T := total α with hT
  set i := T⁻¹ with hi
  have i0 : 0 < i := inv_pos.mpr hs
  have x1 : (√(massRate l ![] α))⁻¹ ≤ √T * ((√(α 0))⁻¹ * (√(α (Fin.last (r + 1))))⁻¹) := by
    refine (inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hR)).trans (le_of_eq ?_)
    rw [Real.sqrt_div (mul_pos (hα' _) (hα' _)).le, Real.sqrt_mul (hα' _).le, inv_div,
      div_eq_mul_inv, mul_inv]
  have one (j : Fin (r + 2)) : 1 ≤ 1 + (α j)⁻¹ := by linarith [inv_pos.mpr (hα' j)]
  have x2 : (√(α 0))⁻¹ * (√(α (Fin.last (r + 1))))⁻¹ ≤ ∏ j, (1 + (α j)⁻¹) ^ (1 / 2 : ℝ) := by
    have h (j : Fin (r + 2)) : (√(α j))⁻¹ ≤ (1 + (α j)⁻¹) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_inv, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (inv_pos.mpr (hα' j)).le (by linarith) (by norm_num)
    have h1 : (1 : ℝ) ≤ ∏ j : Fin r, (1 + (α j.castSucc.succ)⁻¹) ^ (1 / 2 : ℝ) := by
      exact Finset.one_le_prod₀ fun j _ => Real.one_le_rpow (one _) (by norm_num)
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, Fin.succ_last]
    refine mul_le_mul (h 0) ?_ (by positivity)
      (Real.rpow_nonneg (zero_le_one.trans (one 0)) _)
    exact (h _).trans (le_mul_of_one_le_left (by have := hα' (Fin.last (r + 1)); positivity) h1)
  have x3 : i ^ p * √T ≤ (1 + T) * ∏ j, (1 + (α j)⁻¹) ^ (3 / 8 : ℝ) := by
    have h1 : i ^ p * √T ≤ (1 + T) * (1 + i) ^ ((3 / 8 : ℝ) * ((r + 2 : ℕ) : ℝ)) := by
      have big : (1 : ℝ) ≤ 1 + i := by linarith
      rcases Nat.eq_zero_or_pos p with rfl | h0
      · have h2 : √T ≤ 1 + T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have h3 : 1 ≤ (1 + i) ^ ((3 / 8 : ℝ) * ((r + 2 : ℕ) : ℝ)) :=
          Real.one_le_rpow big (by positivity)
        rw [pow_zero, one_mul]
        exact h2.trans (le_mul_of_one_le_right (by linarith) h3)
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h0
        have h2 : i ^ (n + 1) * √T = i ^ n * √i := by
          have h4 : i * √T = √i := by
            rw [hi, Real.sqrt_inv]
            nth_rw 1 [← Real.mul_self_sqrt hs.le]
            have := (Real.sqrt_pos.mpr hs).ne'
            field_simp
          rw [pow_succ, mul_assoc, h4]
        have h3 : i ^ n * √i ≤ (1 + i) ^ ((n : ℝ) + 1 / 2) := by
          rw [Real.rpow_add (by linarith), Real.rpow_natCast, Real.sqrt_eq_rpow]
          gcongr <;> linarith
        have h5 : (n : ℝ) + 1 / 2 ≤ 3 / 8 * ((r + 2 : ℕ) : ℝ) := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hp
          have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
          push_cast at this ⊢
          linarith
        rw [h2]
        refine (h3.trans (Real.rpow_le_rpow_of_exponent_le big h5)).trans ?_
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h2 : (1 + i) ^ ((3 / 8 : ℝ) * ((r + 2 : ℕ) : ℝ)) =
        ∏ _j : Fin (r + 2), (1 + i) ^ (3 / 8 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_mul (by linarith),
        Real.rpow_natCast]
    rw [h2]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
    have h3 : α j ≤ T := Finset.single_le_sum (fun j _ => (hα' j).le) (Finset.mem_univ j)
    linarith [inv_anti₀ (hα' j) h3]
  have x4 : (1 + T) * Real.exp (-T) ≤ 2 * ∏ j, Real.exp (-(α j / 2)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
    change _ ≤ 2 * Real.exp (-(T / 2))
    have h1 : Real.exp (-(T / 2)) = Real.exp (T / 2) * Real.exp (-T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (T / 2)])
      (Real.exp_pos _).le
  have p0 (c : ℝ) : 0 ≤ ∏ j, (1 + (α j)⁻¹) ^ c :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (zero_le_one.trans (one j)) _
  calc _ ≤ i ^ p * (√T * ∏ j, (1 + (α j)⁻¹) ^ (1 / 2 : ℝ)) * Real.exp (-T) := by
        gcongr
        exact x1.trans (mul_le_mul_of_nonneg_left x2 (Real.sqrt_nonneg _))
    _ = i ^ p * √T * ((∏ j, (1 + (α j)⁻¹) ^ (1 / 2 : ℝ)) * Real.exp (-T)) := by ring
    _ ≤ (1 + T) * (∏ j, (1 + (α j)⁻¹) ^ (3 / 8 : ℝ)) *
        ((∏ j, (1 + (α j)⁻¹) ^ (1 / 2 : ℝ)) * Real.exp (-T)) :=
      mul_le_mul_of_nonneg_right x3 (mul_nonneg (p0 _) (Real.exp_pos _).le)
    _ = (1 + T) * Real.exp (-T) *
        ∏ j, ((1 + (α j)⁻¹) ^ (3 / 8 : ℝ) * (1 + (α j)⁻¹) ^ (1 / 2 : ℝ)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = (1 + T) * Real.exp (-T) * ∏ j, (1 + (α j)⁻¹) ^ (7 / 8 : ℝ) := by
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_add (zero_lt_one.trans_le (one j))]
      norm_num
    _ ≤ 2 * (∏ j, Real.exp (-(α j / 2))) * ∏ j, (1 + (α j)⁻¹) ^ (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right x4 (p0 _)
    _ = _ := by
      rw [noneMajor, Finset.prod_mul_distrib]
      ring

/-- A bound of all rows of the table bounds the combination. -/
theorem massSum_abs {F : List (Fin 9 × Fin 9) → ℝ} {B : ℝ} (h : ∀ q ∈ massTable l, |F q.2| ≤ B) :
    |massSum l F| ≤ ((massTable l).map fun q => |(q.1 : ℝ)|).sum * B := by
  unfold massSum
  revert h
  induction massTable l with
  | nil => simp
  | cons q T ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun q' hq => h q' (List.mem_cons_of_mem _ hq)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h q List.mem_cons_self) (abs_nonneg _)

/-- The coefficients of one row, in the sum `T` of the parameters. -/
theorem bareRow_le (hm : r + 2 ≤ 6) {α : Fin (r + 2) → ℝ} (hα : α ∈ posT (r + 2))
    {P : List (Fin 9 × Fin 9)} (hP : BareRow r P) (k : Fin 4) :
    let c := pairCoeff (cov (massRow l) (massParam ![] α))
      (mean (massRow l) (massExt l) (massParam ![] α)) P k
    |c| ≤ 24 * ((total α)⁻¹ ^ P.length * total α ^ (k : ℕ)) ∧ (P.length < k → c = 0) := by
  intro c
  have hs := total_pos hα
  obtain ⟨σ0, σ1⟩ := share_bounds l hm hα hs
  have hmu (i : Fin 9) : |bareMean l hm α i| ≤ 1 := by
    rw [bareMean, abs_le]
    rcases carry_cases l i with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨b1, b2⟩ := pairCoeff_le (c := fun _ _ => 1 / 2) (m := bareMean l hm α) hP.1
    (fun _ _ => by norm_num [abs_le]) (fun i i' => by
      rw [abs_mul]
      exact (mul_le_mul (hmu i) (hmu i') (abs_nonneg _) zero_le_one).trans (one_mul 1).le) k
  have e : c = (total α)⁻¹ ^ P.length * total α ^ (k : ℕ) *
      pairCoeff (fun _ _ => 1 / 2) (bareMean l hm α) P k := by
    simp only [c]
    rw [coeff_bare l hm α hP, pairCoeff_smul (c := fun _ _ => 1 / 2) hP.1 hs.ne' k]
  constructor
  · rw [e, abs_mul, abs_of_pos (by positivity), mul_comm 24]
    gcongr
  · intro h
    rw [e, b2 h, mul_zero]

/-- **The bound of the coefficients of a word without photons**, in the form of `rest_bound`. -/
theorem bareWord_bound (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) :
    ∃ S, ∀ α ∈ posT (r + 2), let R := massRate l ![] α
      0 < R ∧ |massCoeff l ![] α 0| * (R * √R) ≤ S * noneMajor r α ∧
        |massCoeff l ![] α 1| * √R ≤ S * noneMajor r α ∧
        |massCoeff l ![] α 2| ≤ S * noneMajor r α * √R ∧ massCoeff l ![] α 3 = 0 := by
  have hm : r + 2 ≤ 6 := by omega
  set S := ((massTable l).map fun q => |(q.1 : ℝ)|).sum with hS
  refine ⟨S * 24, fun α hα => ?_⟩
  intro R
  have hs := total_pos hα
  have hR0 : 0 < R := (noneMajor_ge l hr hl hα (Nat.zero_le r)).1
  have hR1 : R ≤ total α := (bareRate_bounds l hm hα).2
  have hv : 0 < √R := Real.sqrt_pos.mpr hR0
  set T := total α with hT
  have hi : 0 < T⁻¹ := inv_pos.mpr hs
  have iT : T⁻¹ * T = 1 := inv_mul_cancel₀ hs.ne'
  have iR : T⁻¹ * R ≤ 1 := iT ▸ mul_le_mul_of_nonneg_left hR1 hi.le
  have iR0 : 0 ≤ T⁻¹ * R := by positivity
  have rowk (k : Fin 4) (w : ℝ) (hw : 0 ≤ w)
      (h : T⁻¹ ^ 2 * (T ^ (k : ℕ) * w) ≤ (√R)⁻¹) :
      |massCoeff l ![] α k| * w ≤ S * 24 * noneMajor r α := by
    have e : massCoeff l ![] α k * w = massSum l fun P => w * (T⁻¹ ^ 2 * Real.exp (-T) *
        pairCoeff (cov (massRow l) (massParam ![] α))
          (mean (massRow l) (massExt l) (massParam ![] α)) P k) := by
      rw [← massSum_mul, ← massSum_mul, mul_comm]
      simp only [massCoeff, gU_bare l α hm]
      rfl
    rw [← abs_of_nonneg hw, ← abs_mul, e, mul_assoc S]
    refine massSum_abs l fun q hq => ?_
    have hP := bare_rows hr hl q hq
    have h1 := (bareRow_le l hm hα hP k).1
    have h2 := (noneMajor_ge l hr hl hα hP.2.1).2
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_pos (by positivity)]
    calc _ ≤ w * (T⁻¹ ^ 2 * Real.exp (-T) * (24 * (T⁻¹ ^ q.2.length * T ^ (k : ℕ)))) := by gcongr
      _ = 24 * (T⁻¹ ^ q.2.length * (T⁻¹ ^ 2 * (T ^ (k : ℕ) * w)) * Real.exp (-T)) := by ring
      _ ≤ 24 * (T⁻¹ ^ q.2.length * (√R)⁻¹ * Real.exp (-T)) := by gcongr
      _ ≤ _ := by gcongr
  have vv : √R * √R = R := Real.mul_self_sqrt hR0.le
  refine ⟨hR0, rowk 0 _ (by positivity) ?_, rowk 1 _ hv.le ?_, ?_, ?_⟩
  · rw [← one_div (√R), le_div_iff₀ hv]
    calc _ = (T⁻¹ * R) * (T⁻¹ * (√R * √R)) := by simp only [Fin.val_zero]; ring
      _ = (T⁻¹ * R) * (T⁻¹ * R) := by rw [vv]
      _ ≤ 1 := (mul_le_of_le_one_left iR0 iR).trans iR
  · rw [← one_div (√R), le_div_iff₀ hv]
    calc _ = (T⁻¹ * T) * (T⁻¹ * (√R * √R)) := by simp only [Fin.val_one]; ring
      _ ≤ 1 := by rw [vv, iT, one_mul]; exact iR
  · have h := rowk 2 (√R)⁻¹ (by positivity) (le_of_eq (by
      calc _ = (T⁻¹ * T) ^ 2 * (√R)⁻¹ := by simp only [Fin.val_two]; ring
        _ = _ := by rw [iT, one_pow, one_mul]))
    rwa [← div_eq_mul_inv, div_le_iff₀ hv] at h
  · rw [massCoeff, massSum_congr (G := fun _ => 0) fun q hq => ?_]
    · simp [massSum]
    · have hP := bare_rows hr hl q hq
      exact (bareRow_le l hm hα hP 3).2 (hP.1.trans_lt (by decide))

theorem bareCoeff_meas (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) (k : Fin 4) :
    Measurable fun α : Fin (r + 2) → ℝ => massCoeff l ![] α k := by
  have hm : r + 2 ≤ 6 := by omega
  have ht := total_meas (m := r + 2)
  have hrow (q) (hq : q ∈ massTable l) : Measurable fun α : Fin (r + 2) → ℝ =>
      pairCoeff (cov (massRow l) (massParam ![] α))
        (mean (massRow l) (massExt l) (massParam ![] α)) q.2 k := by
    have hP := bare_rows hr hl q hq
    simp only [coeff_bare l hm _ hP]
    refine pairCoeff_meas hP.1 (fun _ _ => by fun_prop) (fun i => ?_) k
    have := carried_meas l hm
    unfold bareMean
    fun_prop
  have hsum : Measurable fun α : Fin (r + 2) → ℝ => massSum l fun P =>
      pairCoeff (cov (massRow l) (massParam ![] α))
        (mean (massRow l) (massExt l) (massParam ![] α)) P k := by
    unfold massSum
    revert hrow
    induction massTable l with
    | nil => simp
    | cons q L ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      exact ((h q List.mem_cons_self).const_mul _).add
        (ih fun q' hq => h q' (List.mem_cons_of_mem _ hq))
  simp only [massCoeff, gU_bare l _ hm]
  exact Measurable.mul (by fun_prop) hsum

/-- What `rest_integral` gives for a word without photons. -/
theorem noneWord (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) : ∃ C, ∀ s, 0 < s →
    let I := fun s (α : Fin (r + 2) → ℝ) => expRest (massRate l ![] α) (massCoeff l ![] α) s
    IntegrableOn (I s) (posT (r + 2)) ∧ ∃ D, HasDerivAt (fun s => ∫ α in posT (r + 2), I s α) D s ∧
      |∫ α in posT (r + 2), I s α| ≤ C * (s * √s) ∧ |D| ≤ 2 * C * √s := by
  obtain ⟨S, hS⟩ := bareWord_bound l hr hl
  have hB := (noneMajor_integrable r).const_mul S
  refine ⟨3 * ∫ α in posT (r + 2), S * noneMajor r α, fun s hs => ?_⟩
  intro I
  obtain ⟨h1, h2, h3, h4⟩ := rest_integral (q := fun k α => massCoeff l ![] α k)
    (bareRate_meas l (by omega)) (bareCoeff_meas l hr hl) hB
    ((ae_restrict_mem (measurableSet_posT _)).mono fun α hα => hS α hα) hs
  exact ⟨h1, _, h2, h3, h4.trans (le_of_eq (by ring))⟩

/-- **`expRest` of a word without photons is integrable** over the parameters of the electron
lines. The coefficient of order zero alone need not be. -/
theorem noneRest_integrable : ∀ r : ℕ, r = 1 ∨ r = 2 → ∀ l ∈ loopWords 0 r, ∀ s : ℝ, 0 ≤ s →
    IntegrableOn (fun α => expRest (massRate l ![] α) (massCoeff l ![] α) s) (posT (r + 2)) := by
  intro r hr l hl s hs
  rcases hs.eq_or_lt with rfl | hs
  · simp only [expRest_zero]
    exact integrableOn_zero
  · obtain ⟨C, hC⟩ := noneWord l hr hl
    exact (hC s hs).1

/-- **The loops without photons grow at most like the square root of `s`**, with the derivative. -/
theorem noneStatement : NoneStatement := by
  intro r hr
  choose! C hC using fun l => noneWord (r := r) l hr
  let J := fun (l : List (Letter 0)) (s : ℝ) =>
    ∫ α in posT (r + 2), expRest (massRate l ![] α) (massCoeff l ![] α) s
  let c : ℝ := (-1) ^ r / 3
  have e {s : ℝ} (hs : 0 < s) : nonePart r s = c * (∑ l ∈ loopWords 0 r, J l s) / s := by
    rw [nonePart, integral_const_mul, integral_finsetSum _ fun l hl => (hC l hl s hs).1]
  have hc : |c| ≤ 1 := by
    rcases hr with rfl | rfl <;> norm_num [c, abs_le]
  set K := ∑ l ∈ loopWords 0 r, C l with hK
  refine ⟨3 * K, fun s hs => ?_⟩
  have hu : 0 < √s := Real.sqrt_pos.mpr hs
  have hD (l : List (Letter 0)) : ∃ D, l ∈ loopWords 0 r → HasDerivAt (J l) D s ∧
      |J l s| ≤ C l * (s * √s) ∧ |D| ≤ 2 * C l * √s := by
    by_cases hl : l ∈ loopWords 0 r
    · obtain ⟨D, h⟩ := (hC l hl s hs).2
      exact ⟨D, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose D hD using hD
  have j1 : |c * ∑ l ∈ loopWords 0 r, J l s| ≤ K * (s * √s) := by
    rw [abs_mul, hK, Finset.sum_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => (hD l hl).2.1)
  have j2 : |c * ∑ l ∈ loopWords 0 r, D l| ≤ 2 * K * √s := by
    rw [abs_mul, hK, Finset.mul_sum, Finset.sum_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => (hD l hl).2.2)
  have hd : HasDerivAt (nonePart r) ((c * (∑ l ∈ loopWords 0 r, D l) * s -
      c * (∑ l ∈ loopWords 0 r, J l s) * 1) / s ^ 2) s := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      ((eventually_gt_nhds hs).mono fun z hz => e hz)
    exact ((HasDerivAt.fun_sum fun l hl => (hD l hl).1).const_mul c).div (hasDerivAt_id s) hs.ne'
  have K0 : 0 ≤ K * √s := by
    have h := (abs_nonneg _).trans j2
    linarith
  have b1 : |nonePart r s| ≤ K * √s := by
    rw [e hs, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact j1.trans (le_of_eq (by ring))
  refine ⟨hd.differentiableAt, by linarith, ?_⟩
  have h1 : s * deriv (nonePart r) s = c * (∑ l ∈ loopWords 0 r, D l) - nonePart r s := by
    rw [hd.deriv, e hs]
    field_simp
  rw [h1]
  refine (abs_sub _ _).trans ?_
  linarith

end

end QED.FourLoop.QuenchedLoop.Copies

end
