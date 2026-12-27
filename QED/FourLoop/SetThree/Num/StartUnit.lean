/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussExist
public import QED.ThreeLoopE.SetEMastersPhysicalShared

/-!
# Values of quadratic forms as unit values

The masters on the mass shell are identified as unit values `F3cIsUnitValue`: the value of the
Lee–Pomeransky polynomial of the lines, at unit powers. `Family.isUnitValue`: the value
`GaussForm.val` of a form with three loop momenta, at unit powers of its lines, is such a value.
So every theorem that identifies a master as a unit value holds for `GaussForm.val`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopE QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe Irr eventually_re_gt)

namespace QED.DimReg.GaussForm

/-- **The integrals of a weight family converge along its direction**, for all real powers. -/
theorem _root_.QED.DimReg.LineCont.WeightFamily.eventually_integrableOn {N : ℕ}
    (W : WeightFamily N) (c : Fin N → ℝ) (s : ℝ) : ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (W.F.w i : ℝ) * l.re - 1)) * W.g x ^ (-(s + W.F.h * l.re)))
      (posOrthant N) := by
  let ν (l : ℂ) (i : Fin N) : ℂ := ((c i + W.F.w i * l.re : ℝ) : ℂ)
  let D (l : ℂ) : ℂ := ((2 * (s + W.F.h * l.re) : ℝ) : ℂ)
  have h1 : ∀ᶠ l in atRe, ∀ u ∈ W.F.U, 0 < (slack u (ν l) (D l)).re := by
    refine (eventually_all_finite W.F.U.finite_toSet).2 fun u hu => ?_
    let σ : ℝ := ∑ i : Fin N, (u.getD i 0 : ℝ) * c i + (u.getD N 0 : ℝ) * s
    filter_upwards [eventually_re_gt |σ|] with l hl
    have h2 : (1 : ℝ) ≤ rowSlope u W.F.w W.F.h := by exact_mod_cast W.F.one_le_rowSlope hu
    have h3 : (slack u (ν l) (D l)).re = σ + rowSlope u W.F.w W.F.h * l.re := by
      rw [re_slack]
      simp only [ν, D, Complex.ofReal_re, rowSlope, σ, mul_add, Finset.sum_add_distrib]
      push_cast
      rw [add_mul, Finset.sum_mul]
      simp only [mul_assoc]
      ring
    rw [h3]
    nlinarith [neg_abs_le σ, abs_nonneg σ]
  filter_upwards [h1] with l hl
  have h2 : IntegrableOn (fun x => ‖lpIntegrand W.g (ν l) (D l) x‖) (posOrthant N) :=
    (W.lpConvergent (W.F.lpConvergent_of_slack hl)).norm
  refine h2.congr_fun (fun x hx => ?_) (measurableSet_posOrthant N)
  simp only
  rw [norm_lpIntegrand _ _ _ hx (W.g_pos hx)]
  simp only [ν, D, Complex.ofReal_re]
  congr 2
  ring

variable {K N : ℕ} {E : GaussForm 3 K} {g : Fin N ↪ Fin K} {d s : ℝ}

/-- **The value at unit powers** is the unit value of the polynomial of the lines. -/
theorem Family.isUnitValue (A : E.Family g s) (hl : E.Lines g s) (hd : Irr d) (h0 : 0 < d)
    {P : (Fin N → ℝ) → ℝ} (hP : ∀ x, A.W.g x = P x) {n : Fin K → ℤ} (hn : ∀ i, n (g i) = 1)
    (hn' : ∀ b ∉ range g, n b = 0) (m : List ℤ) {ε : ℂ} (hε : 4 - 2 * ε = d) :
    F3cIsUnitValue P (fun _ _ => (-1) ^ m.sum * E.val g d s n) m ε := by
  obtain rfl : A.W.g = P := funext hP
  have h1 : (fun i => n (g i)) = fun _ => 1 := funext hn
  refine ⟨A.W.F.w, A.W.F.h, A.W.Jline (fun _ => 1) d 0, A.W.F.one_le_h,
    A.W.eventually_integrableOn, ⟨A.W.Jline (fun _ => 1) d, A.W.meromorphicOn_Jline _ _,
      A.W.continuousAt_Jline_pos (fun _ => le_rfl) hd, rfl, ?_⟩, ?_⟩
  · rw [hε]
    exact (A.W.eventually_Jline_eq (fun _ => 1) d).mono fun l h => h.2.symm
  · have h2 : ((-1 : ℂ) ^ m.sum) * (-1) ^ m.sum = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [← mul_assoc, h2, one_mul, A.val_eq hl hd h0 (fun i => (hn i).ge) hn', h1, hε]
    simp only [hn, Int.cast_one, Complex.Gamma_one, inv_one, Finset.prod_const_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast [← Complex.Gamma_ofReal]
    congr 3
    ring

end QED.DimReg.GaussForm

end
