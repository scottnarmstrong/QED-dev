/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeConst

/-!
# The denominators on the shifted contour

`exists_contour_bound`: on the contour `k⁰ = b + i k⁴` of `ShiftThree`, the massive denominators of
each of the ten families, and the photon denominators with a photon mass, have positive real part
and satisfy `‖D‖ ≤ C Re D`, with one constant for all loop momenta. A line with energy offset `σ`
and rotated energy `r` has `Re D = r² + |p|² + M² - σ²` and `|Im D| = 2 |σ r|`, and `ShiftThree`
gives `σ² < M²`: a massive line has momentum `p - ∑_A k` with `A` nonempty. Nothing is claimed for
the massless denominators that occur only in numerators.
-/

public section

open Complex
open QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.ChainProof.SetECtProj (shiftPt)

namespace QED.ChainProof.SetEThree

/-- The bound for one denominator with offset `σ` and mass square `w > σ²`. -/
private theorem fub_den_bound {σ w : ℝ} (h : σ ^ 2 < w) : ∃ C : ℝ, 0 < C ∧
    ∀ (r Y : ℝ) (z : ℂ), 0 ≤ Y → z = -(I * r + σ) ^ 2 + Y + w → 0 < z.re ∧ ‖z‖ ≤ C * z.re := by
  have hg : 0 < w - σ ^ 2 := sub_pos.2 h
  refine ⟨1 + |σ| * (1 + (w - σ ^ 2)⁻¹), by positivity, fun r Y z hY hz => ?_⟩
  have hre : z.re = r ^ 2 + Y + (w - σ ^ 2) := by
    rw [hz]; simp [pow_two]; ring
  have him : z.im = -(2 * (σ * r)) := by
    rw [hz]; simp [pow_two]; ring
  have hpos : 0 < z.re := by rw [hre]; positivity
  refine ⟨hpos, (norm_le_abs_re_add_abs_im z).trans ?_⟩
  have h1 : 1 ≤ (w - σ ^ 2)⁻¹ * z.re := by
    rw [inv_mul_eq_div, one_le_div hg, hre]
    linarith [sq_nonneg r]
  have h2 : r ^ 2 ≤ z.re := by rw [hre]; linarith
  have h3 : 2 * |r| ≤ (1 + (w - σ ^ 2)⁻¹) * z.re := by
    nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  have h4 : |z.im| ≤ |σ| * ((1 + (w - σ ^ 2)⁻¹) * z.re) := by
    rw [him, abs_neg, abs_mul, abs_mul, abs_two, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  rw [abs_of_pos hpos]
  linarith

/-- A denominator on the contour, by its energy offset and its rotated momentum. -/
private theorem fub_den_eq (f : Fin 10) (b : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    seTraceDen f (shiftPt I b ℓ 0) (shiftPt I b ℓ 1) (shiftPt I b ℓ 2) i =
      -(I * (∑ a, (lineCo f i a : ℝ) * ℓ a 0 : ℝ) +
          (∑ a, (lineCo f i a : ℝ) * b a + extCo f i : ℝ)) ^ 2 +
        (∑ j : Fin 3, (∑ a, (lineCo f i a : ℝ) * ℓ a j.succ) ^ 2 : ℝ) +
          ((seTraceMassSq f i : ℝ) : ℂ) := by
  have h : ∀ μ, seTraceMomentum f (shiftPt I b ℓ 0) (shiftPt I b ℓ 1) (shiftPt I b ℓ 2) i μ =
      ∑ a, (lineCo f i a : ℂ) * shiftPt I b ℓ a μ +
        extCo f i * QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum μ := fun μ => by
    simp only [seTraceMomentum, Fin.sum_univ_four, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  simp only [seTraceDen, SetECtProj.ProjLines.dotV_self, h]
  simp only [shiftPt, Fin.cons_zero, Fin.cons_succ, QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_three]
  simp
  ring

/-- The rows of the massive lines: `p - ∑_A k` with `A` nonempty. -/
private theorem fub_rows : ∀ f i, seTraceMassSq f i = 1 → extCo f i = 1 ∧
    (∀ a, lineCo f i a = 0 ∨ lineCo f i a = -1) ∧ ∃ a, lineCo f i a = -1 := by decide

private theorem fub_offset {f : Fin 10} {i : Fin 9} (hi : seTraceMassSq f i = 1) {lam : ℝ}
    {b : Fin 3 → ℝ} (hb : ShiftThree lam b) :
    (∑ a, (lineCo f i a : ℝ) * b a + extCo f i) ^ 2 < 1 := by
  obtain ⟨he, h, a, ha⟩ := fub_rows f i hi
  obtain ⟨hb1, hb2⟩ := hb
  have h0 := (hb1 0).1
  have h1 := (hb1 1).1
  have h2 := (hb1 2).1
  rw [Fin.sum_univ_three] at hb2
  have hneg : ∀ c, (lineCo f i c : ℝ) * b c ≤ 0 ∧ -b c ≤ (lineCo f i c : ℝ) * b c := fun c => by
    have := (hb1 c).1
    rcases h c with h | h <;> rw [h] <;> constructor <;> push_cast <;> linarith
  have hlt : ∑ c, (lineCo f i c : ℝ) * b c < 0 :=
    Finset.sum_neg' (fun c _ => (hneg c).1) ⟨a, Finset.mem_univ a, by
      rw [ha]; push_cast; linarith [(hb1 a).1]⟩
  have hgt : -2 < ∑ c, (lineCo f i c : ℝ) * b c := by
    rw [Fin.sum_univ_three]
    linarith [(hneg 0).2, (hneg 1).2, (hneg 2).2]
  rw [he, sq_lt_one_iff_abs_lt_one, abs_lt]
  push_cast
  constructor <;> linarith

/-- **The denominators on the contour have positive real part and are bounded by it.** -/
theorem exists_contour_bound (f : Fin 10) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam < Lam)
    {b : Fin 3 → ℝ} (hb : ShiftThree lam b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : Fin 3 → Fin 4 → ℝ,
      let D := seTraceDen f (shiftPt I b ℓ 0) (shiftPt I b ℓ 1) (shiftPt I b ℓ 2)
      (∀ i, seTraceMassSq f i = 1 → 0 < (D i).re ∧ ‖D i‖ ≤ C * (D i).re) ∧
      ∀ c : Fin 3, ∀ s : ℝ, s = lam ∨ s = Lam →
        0 < (D (c.castLE (by decide)) + (s : ℂ) ^ 2).re ∧
        ‖D (c.castLE (by decide)) + (s : ℂ) ^ 2‖ ≤
          C * (D (c.castLE (by decide)) + (s : ℂ) ^ 2).re := by
  have h1 : ∀ i, ∃ C : ℝ, 0 < C ∧ (seTraceMassSq f i = 1 → ∀ ℓ : Fin 3 → Fin 4 → ℝ,
      let z := seTraceDen f (shiftPt I b ℓ 0) (shiftPt I b ℓ 1) (shiftPt I b ℓ 2) i
      0 < z.re ∧ ‖z‖ ≤ C * z.re) := fun i => by
    by_cases hi : seTraceMassSq f i = 1
    · obtain ⟨C, hC, h⟩ := fub_den_bound (fub_offset hi hb)
      refine ⟨C, hC, fun _ ℓ => h (∑ a, (lineCo f i a : ℝ) * ℓ a 0)
        (∑ j : Fin 3, (∑ a, (lineCo f i a : ℝ) * ℓ a j.succ) ^ 2) _
        (Finset.sum_nonneg fun j _ => sq_nonneg _) ((fub_den_eq f b ℓ i).trans ?_)⟩
      rw [hi, Int.cast_one]
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  have h2 : ∀ s : ℝ, lam ≤ s → ∀ c : Fin 3, ∃ C : ℝ, 0 < C ∧ ∀ ℓ : Fin 3 → Fin 4 → ℝ,
      let z := seTraceDen f (shiftPt I b ℓ 0) (shiftPt I b ℓ 1) (shiftPt I b ℓ 2)
        (c.castLE (by decide)) + (s : ℂ) ^ 2
      0 < z.re ∧ ‖z‖ ≤ C * z.re := fun s hs c => by
    have hσ : b c ^ 2 < s ^ 2 := pow_lt_pow_left₀ ((hb.1 c).2.trans_le hs) (hb.1 c).1.le two_ne_zero
    obtain ⟨C, hC, h⟩ := fub_den_bound hσ
    refine ⟨C, hC, fun ℓ => h (ℓ c 0) (∑ j : Fin 3, ℓ c j.succ ^ 2) _
      (Finset.sum_nonneg fun j _ => sq_nonneg _) ?_⟩
    have he : extCo f (c.castLE (by decide)) = 0 := by
      have := (coeffs_photon f c 3).1
      rw [extCo, this]
      exact ite_eq_right (Fin.castSucc_lt_last c).ne'
    rw [fub_den_eq, (coeffs_photon f c 0).2, he]
    simp [lineCo_photon]
  choose C₁ hC₁ h₁ using h1
  choose C₂ hC₂ h₂ using h2 lam le_rfl
  choose C₃ hC₃ h₃ using h2 Lam hLam.le
  have s1 : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ => (hC₁ i).le
  have s2 : 0 ≤ ∑ i, C₂ i := Finset.sum_nonneg fun i _ => (hC₂ i).le
  have s3 : 0 ≤ ∑ i, C₃ i := Finset.sum_nonneg fun i _ => (hC₃ i).le
  have t1 := fun i => Finset.single_le_sum (fun j _ => (hC₁ j).le) (Finset.mem_univ i)
  have t2 := fun i => Finset.single_le_sum (fun j _ => (hC₂ j).le) (Finset.mem_univ i)
  have t3 := fun i => Finset.single_le_sum (fun j _ => (hC₃ j).le) (Finset.mem_univ i)
  have mono : ∀ {C C' : ℝ} {z : ℂ}, C ≤ C' → 0 < z.re ∧ ‖z‖ ≤ C * z.re →
      0 < z.re ∧ ‖z‖ ≤ C' * z.re :=
    fun hC h => ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hC h.1.le)⟩
  refine ⟨1 + ∑ i, C₁ i + ∑ i, C₂ i + ∑ i, C₃ i, by linarith, fun ℓ => ⟨fun i hi =>
    mono (by linarith [t1 i]) (h₁ i hi ℓ), fun c s hs => ?_⟩⟩
  rcases hs with rfl | rfl
  · exact mono (by linarith [t2 c]) (h₂ c ℓ)
  · exact mono (by linarith [t3 c]) (h₃ c ℓ)

end QED.ChainProof.SetEThree

end
