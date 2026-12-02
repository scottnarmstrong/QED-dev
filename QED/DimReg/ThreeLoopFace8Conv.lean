/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Bounds
public import QED.DimReg.ThreeLoopFace8Val

/-!
# Convergence on the lines of the eight-variable face

The sector conditions tend to strict positivity as the real part of the line
parameter grows. The real convergence bound in
`QED/DimReg/ThreeLoopFace8Bounds.lean` handles a positive, bounded last exponent.
-/

@[expose] public section

open Complex Filter Set MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt)

namespace QED.DimReg.ThreeLoop

theorem F8_h : F8.h = h8 := rfl
theorem F8_w : F8.w = w8 := rfl
theorem F8_Lp : F8.Lp = 4 := rfl

theorem F8_G : (fun x : Fin 8 → ℝ => F8.S.G.eval x) = fun x => g8.eval x := rfl

/-- The first eight exponents and dimension are near the line. The last exponent
has positive and bounded real part. -/
def NearLast8 (n : Fin 8 → ℤ) (d₀ : ℂ) (R : ℝ) (l : ℂ) (ν : Fin 9 → ℂ) (e : ℂ) : Prop :=
  (∀ i : Fin 8, |(ν (Fin.castSucc i)).re - (lineNu w8 n l i).re| ≤ R) ∧
    0 < (ν 8).re ∧ (ν 8).re ≤ R ∧ |e.re - (lineD h8 d₀ l).re| ≤ R

private theorem re_shiftLast8 (μ : Fin 8 → ℂ) (a : ℂ) (i : Fin 8) :
    (shiftLast8 μ a i).re = shiftLast8 (fun j => (μ j).re) a.re i := by
  unfold shiftLast8
  split_ifs <;> simp

/-- Full convergence holds uniformly at bounded real distance from the lines
of the eight-variable face, for a positive last exponent. -/
theorem eventually_lpConvergent8 (n : Fin 8 → ℤ) (d₀ : ℂ) (R : ℝ) :
    ∀ᶠ l in atRe, ∀ (ν : Fin 9 → ℂ) (e : ℂ), NearLast8 n d₀ R l ν e →
      LPConvergent (fun x => lpPoly.eval x) ν e := by
  filter_upwards [eventually_reGt_near F8 n d₀ (3 * R),
    eventually_re_gt (|d₀.re| + |R| + 2)] with l hl hre ν e hn
  obtain ⟨hν, hu, hR, he⟩ := hn
  have hR0 : 0 ≤ R := hu.le.trans hR
  have hleaf := hl (shiftLast8 (Fin.init ν) (ν 8)) (e - 2 * ν 8) (fun i => by
    rw [F8_w, re_shiftLast8]
    have hi := abs_le.mp (hν i)
    simp only [shiftLast8, Fin.init]
    rw [abs_le]
    constructor <;> split_ifs <;> linarith [hi.1, hi.2]) (by
    simp only [F8_h, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    rw [abs_le] at he ⊢
    constructor <;> linarith [he.1, he.2])
  have hc := F8.S.lpConvergent_of_re (ν := fun _ => shiftLast8 (Fin.init ν) (ν 8))
    (d := fun _ => e - 2 * ν 8) (differentiable_const _) hleaf
  have hmg : Measurable fun x : Fin 8 → ℝ => g8.eval x := (continuous_npolyEval g8).measurable
  rw [F8_G, lpConvergent_iff_re hmg (fun _ hx => g8_pos hx)] at hc
  rw [lpConvergent_iff_re measurable_lpPoly (fun _ hx => G_pos hx)]
  refine integrableOn_conv8 (μ := fun i => (ν i).re) hu ?_ ?_
  · have hd : (lineD h8 d₀ l).re = d₀.re + 10 * l.re := by norm_num [lineD, h8]
    rw [hd, abs_le] at he
    linarith [he.1, neg_abs_le d₀.re, le_abs_self R, abs_nonneg d₀.re, abs_nonneg R]
  · refine hc.congr_fun (fun x _ => ?_) (measurableSet_posOrthant 8)
    simp only [re_shiftLast8, Fin.init]
    congr 2
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    ring

/-- All derivative integrands for the last-coordinate Mellin steps are integrable
on the shifted lines for large real parameter. -/
theorem eventually_integrableOn_faceDeriv8 (n : Fin 8 → ℤ) (d₀ : ℂ) (A : List ZPoly) (M : ℝ) :
    ∀ᶠ l in atRe, ∀ a : ℂ, 0 < a.re → a.re ≤ M →
      IntegrableOn (fun x => wt9 (Fin.snoc (lineNu w8 n l) a) x *
        faceDeriv A (lineD h8 d₀ l) x) (posOrthant 9) := by
  filter_upwards [eventually_lpConvergent8 n d₀ (M + degA A + 2 * A.length)] with l hl a
    ha hM
  refine integrableOn_faceDeriv_of _ _ _ fun j hj t ht => hl _ _ ⟨fun i => ?_, ?_, ?_, ?_⟩
  all_goals have hdeg := getD_le_degA hj ht
  all_goals simp only [natShift, Fin.snoc_castSucc, snoc_nine_eight, add_re, natCast_re]
  · have hi : (t.1.getD i 0 : ℝ) ≤ degA A := by exact_mod_cast hdeg i
    rw [show (t.1.getD (Fin.castSucc i : Fin 9) 0 : ℝ) = t.1.getD i 0 from rfl,
      add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [ha.le.trans hM]
  · positivity
  · have h8 : (t.1.getD 8 0 : ℝ) ≤ degA A := by exact_mod_cast hdeg 8
    change a.re + (t.1.getD 8 0 : ℝ) ≤ _
    linarith
  · have hj' : (j : ℝ) ≤ A.length := by exact_mod_cast hj.le
    simp only [mul_re, re_ofNat, im_ofNat, natCast_im, mul_zero, sub_zero, add_sub_cancel_left]
    rw [abs_le, natCast_re]
    constructor <;> linarith [ha.le.trans hM, Nat.cast_nonneg (α := ℝ) (degA A),
      Nat.cast_nonneg (α := ℝ) j]

end QED.DimReg.ThreeLoop
