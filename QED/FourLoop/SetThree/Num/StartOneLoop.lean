/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussTadpoleMass
public import QED.FourLoop.SetThree.Num.StartProducts

/-!
# The tadpoles of `oneLoop`

The values of one line, the electron or the massive photon, to the powers 1 and 3, in terms of
`tadG d = Γ (3 - d / 2)`.
-/

@[expose] public section

open Matrix Set
open QED.DimReg QED.DimReg.GaussForm QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-- The Gaussian integral of a form with one line `(k + b p) ^ 2 + m`. -/
theorem gauss_line {E : GaussForm 1 1} {b : ℝ} (hB : E.B 0 = !![1, b; b, b ^ 2]) (d s : ℝ)
    (y : Fin 1 → ℝ) : E.gauss d s y = massExp (E.m 0) (-d / 2) y := by
  have h0 : E.Q y = y 0 • !![1, b; b, b ^ 2] := by simp [GaussForm.Q, hB]
  have h1 : (loopBlock (E.Q y)).det = y 0 := by
    rw [det_fin_one, h0]
    simp [loopBlock]
  have h2 : schur (E.Q y) = 0 := by
    have h3 : Fin.last 1 = 1 := rfl
    have h4 : (loopBlock (E.Q y))⁻¹ = !![(y 0)⁻¹] := by
      rw [h0, inv_def, adjugate_fin_one, det_fin_one]
      ext i j
      fin_cases i
      fin_cases j
      simp [loopBlock]
    rw [schur, h4, h0, h3]
    simp only [mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply]
    by_cases hy : y 0 = 0
    · simp [hy]
    · simp
      field_simp
      ring
  rw [gauss, h1, h2, massExp]
  simp [mul_comm]

/-- The value of a label of `oneLoop` with one line. -/
theorem value_line {k κ : ℕ} (hk : k < 3) (hκ : κ / 16 ^ 9 = k) {b : ℝ} (hd : Irr d) (ht : 0 < t)
    {S : Sec} (hS : oneLoop.sec k = S) (hN : S.N = 1) (hM : S.M = 0)
    (hB : ∀ i j : Fin 2, ((S.var 0).mat i j : ℝ) / 2 = !![1, b; b, b ^ 2] i j)
    {m : ℝ} (hm : ((S.var 0).a : ℝ) + (S.var 0).b * t = m) (h0 : 0 < m) {n : ℤ}
    (hn : (dgt κ 0 : ℤ) - 6 = n) (h1 : 1 ≤ n) :
    oneLoop.value d t κ =
      (((1 / m) ^ (n - d / 2) * Real.Gamma (n - d / 2) / Real.Gamma n : ℝ) : ℂ) := by
  subst hS
  have hF := (oneLoop_fine hd ht hk).1
  rw [oneLoop.value_eq hκ, Prob.val]
  generalize oneLoop.sq t = s at hF ⊢
  have h2 : idx ((oneLoop.sec k).N + (oneLoop.sec k).M) κ = fun _ => n := by
    funext i
    have : (i : ℕ) = 0 := by have := i.2; omega
    rw [idx, this, hn]
  rw [h2]
  generalize oneLoop.sec k = S at *
  obtain ⟨N, M, vs⟩ := S
  change N = 1 at hN
  change M = 0 at hM
  subst hN hM
  refine IsVal.val_eq ?_ ?_
  · intro b hb
    exact absurd ⟨0, by ext; simp [Sec.lines]⟩ hb
  · have h3 := isVal_of_gauss (E := (Sec.mk 1 0 vs).form 1 t) (s := s) (n := fun _ => n) h0 hd
      (fun y => hm ▸ gauss_line (b := b) (by ext i j; exact hB i j) d s y) hF h1
    exact h3

/-- **The gamma function of a tadpole**, `Γ (3 - d / 2)`. -/
noncomputable def tadG (d : ℝ) : ℝ := Real.Gamma (3 - d / 2)

theorem dgt_one : ((dgt 137438953479 0 : ℕ) : ℤ) - 6 = 1 := by decide +kernel

theorem dgt_three : ((dgt 137438953481 0 : ℕ) : ℤ) - 6 = 3 := by decide +kernel

theorem dgt_photon : ((dgt 68719476745 0 : ℕ) : ℤ) - 6 = 3 := by decide +kernel

theorem gamma_three : Real.Gamma ((3 : ℤ) : ℝ) = 2 := by
  have h := Real.Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at h ⊢

/-- The electron to the power 1. -/
theorem value_one (hd : Irr d) (ht : 0 < t) :
    oneLoop.value d t 137438953479 = ((tadG d / ((2 - d / 2) * (1 - d / 2)) : ℝ) : ℂ) := by
  rw [value_line (k := 2) (by norm_num) (by norm_num) (b := 1) hd ht rfl rfl rfl
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [oneLoop, Prob.sec, Sec.var, Var.mat])
    (m := 1) (by simp [oneLoop, Prob.sec, Sec.var]) one_pos dgt_one le_rfl]
  have h1 : (1 : ℝ) - d / 2 ≠ 0 := fun h => hd 2 (by
    rw [show d = 2 by linarith]; norm_num)
  have h2 : (2 : ℝ) - d / 2 ≠ 0 := fun h => hd 4 (by
    rw [show d = 4 by linarith]; norm_num)
  have h3 := Real.Gamma_add_one h1
  have h4 := Real.Gamma_add_one (s := 2 - d / 2) h2
  rw [show (1 : ℝ) - d / 2 + 1 = 2 - d / 2 by ring] at h3
  rw [show (2 : ℝ) - d / 2 + 1 = 3 - d / 2 by ring, h3] at h4
  rw [tadG, h4]
  congr 1
  simp only [Int.cast_one, div_one, Real.one_rpow, Real.Gamma_one, one_mul]
  rw [eq_div_iff (mul_ne_zero h2 h1)]
  ring

/-- The electron to the power 3. -/
theorem value_one_three (hd : Irr d) (ht : 0 < t) :
    oneLoop.value d t 137438953481 = ((tadG d / 2 : ℝ) : ℂ) := by
  rw [value_line (k := 2) (by norm_num) (by norm_num) (b := 1) hd ht rfl rfl rfl
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [oneLoop, Prob.sec, Sec.var, Var.mat])
    (m := 1) (by simp [oneLoop, Prob.sec, Sec.var]) one_pos dgt_three (by norm_num), gamma_three]
  norm_num [tadG]

/-- The massive photon to the power 3. -/
theorem value_photon (hd : Irr d) (ht : 0 < t) :
    oneLoop.value d t 68719476745 = (((1 / t) ^ (3 - d / 2) * (tadG d / 2) : ℝ) : ℂ) := by
  rw [value_line (k := 1) (by norm_num) (by norm_num) (b := 0) hd ht rfl rfl rfl
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [oneLoop, Prob.sec, Sec.var, Var.mat])
    (m := t) (by simp [oneLoop, Prob.sec, Sec.var]) ht dgt_photon (by norm_num), gamma_three]
  norm_num [tadG, mul_div_assoc]

end QED.FourLoop.SetThree.Num

end
