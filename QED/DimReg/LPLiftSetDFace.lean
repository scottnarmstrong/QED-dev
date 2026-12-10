/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LPLiftSchwingerFace
public import QED.DimReg.LPLiftSetDPoly
public import QED.DimReg.ThreeLoopFace8Conv
import QED.DimReg.ThreeLoopFace8Thm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FinCases

/-!
# The set (d) Schwinger boundary on the eight-dimensional line

The sector convergence bound allows bounded shifts in exponents and dimension,
including those required by each signed Schwinger derivative. The two radial
inequalities grow with slopes one and four on the overlap strip.
-/

public section

open Complex Filter Set MeasureTheory MvPolynomial
open QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt)

namespace QED.DimReg.LPLift

/-- All Schwinger jet moments needed on a fixed bounded last-exponent strip converge
for large real line parameter. -/
theorem eventually_setD_schwingerJet_integrable (n : Fin 9 → ℤ) (d₀ : ℂ) (J : ℕ) (M : ℝ) :
    ∀ᶠ l in atRe, ∀ j ≤ J, ∀ s : ℂ, 0 < s.re → s.re < M →
      IntegrableOn (fun x => lastMellinWeight s x *
        weightedSchwingerJet setDProjectiveFamily (lineNu w8 (lbl8 n []) l)
          (lineD h8 d₀ l) j x) (posOrthant 9) := by
  obtain ⟨B, hJet⟩ := exists_schwingerJet_lp_shifts setDProjectiveFamily 8 J
  let R : ℝ := |M| + B + 4 * J + 1
  filter_upwards [eventually_lpConvergent8 (lbl8 n []) d₀ R] with l hL j hj s hs hsM
  let ν := lineNu w8 (lbl8 n []) l
  let d := lineD h8 d₀ l
  have hh : ∀ α : Fin 9 →₀ ℕ, (∀ a, α a ≤ B) →
      LPConvergent setDProjectiveFamily.lpPoly (shiftExp (Fin.snoc ν s) α) (d + 4 * j) := by
    intro α hα
    rw [show setDProjectiveFamily.lpPoly = fun x => lpPoly.eval x from
      funext setDProjectiveFamily_lpPoly]
    refine hL _ _ ⟨?_, ?_, ?_, ?_⟩
    · intro a
      simp only [shiftExp, Fin.snoc_castSucc, add_re, natCast_re, ν, add_sub_cancel_left,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have ha : (α (Fin.castSucc a) : ℝ) ≤ B := by exact_mod_cast hα (Fin.castSucc a)
      dsimp [R]
      linarith [abs_nonneg M, Nat.cast_nonneg (α := ℝ) J]
    · simp only [shiftExp, snoc_nine_eight, add_re, natCast_re]
      positivity
    · simp only [shiftExp, snoc_nine_eight, add_re, natCast_re]
      have hB : (α 8 : ℝ) ≤ B := by exact_mod_cast hα 8
      dsimp [R]
      linarith [le_abs_self M, Nat.cast_nonneg (α := ℝ) J]
    · simp only [d, add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero, add_sub_cancel_left]
      rw [abs_of_nonneg (by positivity)]
      have hJ : (j : ℝ) ≤ J := by exact_mod_cast hj
      dsimp [R]
      linarith [abs_nonneg M, Nat.cast_nonneg (α := ℝ) B]
  have hi8 : (Fin.last 8 : Fin 9) = 8 := rfl
  simpa only [lastMellinWeight_schwingerJet, hi8] using
    hJet (Fin.snoc ν s) d j hj (fun _ hx => setDProjectiveFamily_U_pos hx)
      (fun _ hx => (setDProjectiveFamily_F_pos hx).le) hh

private theorem sum_lineNu_setD (n : Fin 8 → ℤ) (l : ℂ) :
    (∑ i, lineNu w8 n l i) = (∑ i : Fin 8, (n i : ℂ)) + 16 * l := by
  have hw (i : Fin 8) : w8 i = 2 := by fin_cases i <;> rfl
  simp only [lineNu, hw, Nat.cast_ofNat, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The two radial convergence inequalities on the positive-real-part overlap. -/
theorem eventually_setD_radial_strip (n : Fin 9 → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, ∀ s : ℂ, 0 < s.re → s.re < 1 →
      let a := setDProjectiveFamily.projA
        (Fin.snoc (lineNu w8 (lbl8 n []) l) s) (lineD h8 d₀ l)
      0 < a.re ∧ 0 < (lineD h8 d₀ l / 2 - a).re := by
  let q : ℂ := ∑ i : Fin 8, (lbl8 n [] i : ℂ)
  filter_upwards [eventually_re_gt (|q.re| + 2 * |d₀.re| + 2)] with l hl s hs hs'
  have ha : setDProjectiveFamily.projA (Fin.snoc (lineNu w8 (lbl8 n []) l) s)
      (lineD h8 d₀ l) = q + l + s - 3 * d₀ / 2 := by
    rw [FeynmanFamily.projA, setDProjectiveFamily_loops, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sum_lineNu_setD, ← show
      q = ∑ i : Fin 8, (lbl8 n [] i : ℂ) from rfl, lineD, h8]
    push_cast
    ring
  change 0 < (setDProjectiveFamily.projA _ _).re ∧
    0 < (lineD h8 d₀ l / 2 - setDProjectiveFamily.projA _ _).re
  rw [ha]
  norm_num [lineD, h8, add_re, sub_re, mul_re, div_ofNat_re]
  constructor <;> linarith [neg_abs_le q.re, le_abs_self q.re, neg_abs_le d₀.re,
    le_abs_self d₀.re, abs_nonneg q.re, abs_nonneg d₀.re]

/-- At large real line parameter the sector-defined face value is the Gamma-normalized
integral of the signed Schwinger derivative on the same face. -/
theorem eventually_Iline8_eq_schwinger_face (n : Fin 9 → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, Iline8 n d₀ l =
      (∏ i : Fin 8, (Gamma (lineNu w8 (lbl8 n []) l i))⁻¹) *
        ∫ w in posOrthant 8, weightedSchwingerJet setDProjectiveFamily
          (lineNu w8 (lbl8 n []) l) (lineD h8 d₀ l) (ord8 n) (Fin.snoc w 0) := by
  let k := ord8 n
  filter_upwards [eventually_setD_schwingerJet_integrable n d₀ (k + 1) (1 + k + 1),
    eventually_setD_radial_strip n d₀, eventually_norm_mul_contLast8 n d₀,
    eventually_differentiableOn_contLast8 n d₀ (M := 1) (by norm_num),
    eventually_lpIntegral_eq_contLast8 n d₀ 1] with l hJet hRad hNorm hHolo hLP
  let ν := lineNu w8 (lbl8 n []) l
  let d := lineD h8 d₀ l
  let C (s : ℂ) := pfLast8 (lbl8 n []) d₀ l s * contLast8 n d₀ l s
  have hC : AnalyticOnNhd ℂ C {s | -(k : ℝ) - 1 / 2 < s.re ∧ s.re < 1} := by
    apply DifferentiableOn.analyticOnNhd
    · exact (differentiable_pfLast8 _ _ _).differentiableOn.mul hHolo
    · exact (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)
  have he (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
      C s = setDProjectiveFamily.integral (Fin.snoc ν s) d := by
    simp only [C]
    rw [← hLP s hs hs'.le, ← mul_assoc, ← normLP_snoc8,
      FeynmanFamily.integral, FeynmanFamily.prefactor, setDProjectiveFamily_loops,
      show setDProjectiveFamily.lpPoly = fun x => lpPoly.eval x from
        funext setDProjectiveFamily_lpPoly]
    congr 1
    simp only [normLP, Nat.cast_ofNat, div_eq_mul_inv, mul_inv,
      Finset.prod_inv_distrib]
    rw [show (3 + 1 : ℂ) * d * 2⁻¹ = 2 * d by ring]
    ring
  have h := schwinger_face_eq_lp_cont setDProjectiveFamily ν d k (M := 1) (by norm_num)
    setDProjectiveFamily_homogeneous (fun _ hw _ ht => setDProjectiveFamily_U_pos_snoc hw ht)
    (fun _ hx => setDProjectiveFamily_F_pos hx) hJet (fun s hs hs' => (hRad s hs hs').1)
    (fun s hs hs' => (hRad s hs hs').2) hC he
  exact hNorm.symm.trans h

end QED.DimReg.LPLift
