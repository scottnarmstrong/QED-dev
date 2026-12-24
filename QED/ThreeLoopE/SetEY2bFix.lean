/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import QED.ThreeLoopE.SetEOneFix
public import QED.ThreeLoopE.SetEThmRY2b
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The letters of the density `Y2b.data` at fixed photon parameters

`Y2b.data` is the part of the family `f2b` in four times the two-loop mass function `y₂`. It is not a
form factor, and its relation to the theory is not a statement of this file. Its terms are the bare
term `0`, the subtractions `1` (mass, photon `0`), `2` (ultraviolet, photon `0`), `3` (the sharp
two-loop letter), and the products `4`, `5`.

Here the electron parameters are integrated at fixed photon parameters `a`, `b`. The terms `1`, `2`,
`4`, `5` become products of one-loop densities, for every real `d > 2` (`trm1`, `trm2`, `trm4`,
`trm5`).
-/

public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE.ThmR QED.ThreeLoopE.OneFix

namespace QED.ThreeLoopE.Y2bFix

/-- The term `k` of the density, with the powers of the parameters. -/
@[expose] noncomputable def trm (k : ℕ) (d : ℂ) (α : Fin 4 → ℝ) : ℂ :=
  (α 2 : ℂ) * α 3 * Y2b.data.tval (Y2b.data.terms.getD k ⟨0, [], []⟩) d (ThmR.ext α)

theorem dens_eq_sum (d : ℂ) (α : Fin 4 → ℝ) : Y2b.data.dens d α = ∑ k : Fin 6, trm k d α := by
  simp only [trm, ← Finset.mul_sum, Data.dens]
  congr 1
  simp [Fin.prod_univ_succ, Y2b.data]

/-- A product density: the integral over the two electron parameters. -/
theorem integral_prod {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    {F : (Fin 2 → ℝ) → ℂ} (hF : ∀ y ∈ orth (Fin 2), F y = (g (y 0) * h (y 1) : ℝ)) :
    IntegrableOn F (orth (Fin 2)) ∧
      ∫ y in orth (Fin 2), F y = ((∫ f in Ioi 0, g f) * ∫ f in Ioi 0, h f : ℝ) := by
  have e : (volume : Measure (Fin 2 → ℝ)).restrict (orth (Fin 2)) =
      Measure.pi fun _ => volume.restrict (Ioi 0) := by
    rw [orth, volume_pi, Measure.restrict_pi_pi]
  have h1 : (fun y : Fin 2 → ℝ => ∏ i, (![g, h] i) (y i)) = fun y => g (y 0) * h (y 1) := by
    funext y; simp
  have h2 : Integrable (fun y : Fin 2 → ℝ => g (y 0) * h (y 1))
      (Measure.pi fun _ => volume.restrict (Ioi 0)) := by
    rw [← h1]
    refine Integrable.fintype_prod fun i => ?_
    fin_cases i
    exacts [hg, hh]
  have h3 := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => volume.restrict (Ioi (0 : ℝ)))
    (fun i => ![g, h] i)
  refine ⟨IntegrableOn.congr_fun (f := fun y => ((g (y 0) * h (y 1) : ℝ) : ℂ)) ?_
    (fun y hy => (hF y hy).symm) measurableSet_orth, ?_⟩
  · rw [IntegrableOn, e]; exact h2.ofReal
  · rw [setIntegral_congr_fun measurableSet_orth hF, integral_complex_ofReal, e]
    exact congrArg _ (by simpa using h3)

variable {d a b : ℝ}

/-- A term whose first Symanzik polynomial is `(a + f)(b + g)`, with the numerator `N` and the
exponent `E`. -/
theorem trm_split {k : ℕ} {f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hg : 0 < g)
    (hu : (Y2b.data.terms.getD k ⟨0, [], []⟩).u = 2) {N E : ℝ}
    (hN : ((Y2b.data.terms.getD k ⟨0, [], []⟩).num.map fun m =>
      evC m.1 (d : ℂ) * Y2b.data.evA m.2 (ThmR.ext ![a, b, f, g])).sum = N)
    (hE : ((Y2b.data.terms.getD k ⟨0, [], []⟩).ex.map fun e => ev (Y2b.data.p e.1)
      (ThmR.ext ![a, b, f, g]) / ev (Y2b.data.p e.2) (ThmR.ext ![a, b, f, g])).sum = E) :
    trm k d ![a, b, f, g] =
      (f * g * N * ((a + f) ^ (-(d / 2)) * (b + g) ^ (-(d / 2))) * exp (-E) : ℝ) := by
  have hU : ev (Y2b.data.p 2) (ThmR.ext ![a, b, f, g]) = (((a + f) * (b + g) : ℝ) : ℂ) := by
    simp [ev, evM, Data.p, Y2b.data, ThmR.ext]; ring
  rw [trm, Data.tval, hN, hE, hu, hU, ← mul_rpow (add_pos ha hf).le (add_pos hb hg).le]
  have h : (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_cpow (by positivity)]
  push_cast
  ring

/-- **The mass subtraction of photon `0`** is a product of one-loop densities. -/
theorem trm1 (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm 1 d ![a, b, y 0, y 1]) (orth (Fin 2)) ∧
      ∫ y in orth (Fin 2), trm 1 d ![a, b, y 0, y 1] = (s1Fix d a * m1Fix d b : ℝ) := by
  have h := integral_prod ((tame_s1Num d ha).integrableOn hd ha)
    ((tame_nNum d hb).integrableOn hd hb).neg
    (F := fun y => trm 1 d ![a, b, y 0, y 1]) fun y hy => ?_
  · refine ⟨h.1, h.2.trans ?_⟩
    rw [s1Fix]
    simp only [Pi.neg_apply]
    rw [integral_neg, integral_nNum hd hb, neg_neg]
  · have hy := mem_orth.1 hy
    rw [trm_split (N := -(s1Num d (a + y 0)⁻¹ (y 0 / (a + y 0)) *
      nNum d (b + y 1)⁻¹ (y 1 / (b + y 1)))) (E := y 0 ^ 2 / (a + y 0) + y 1 ^ 2 / (b + y 1))
      ha hb (hy 0) (hy 1) rfl ?_ ?_]
    · rw [neg_add, exp_add, Pi.neg_apply, oneW, oneW]
      congr 1; ring
    · simp [Y2b.data, Data.evA, Data.at, Data.p, ev, evM, evC, ThmR.ext, s1Num, nNum]
      ring
    · simp [Y2b.data, Data.p, ev, evM, ThmR.ext, add_comm]

/-- **The ultraviolet subtraction of photon `0`**: the mass factor of photon `0` and a sharp factor of
photon `1`. -/
theorem trm2 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm 2 d ![a, b, y 0, y 1]) (orth (Fin 2)) ∧
      ∫ y in orth (Fin 2), trm 2 d ![a, b, y 0, y 1] =
        (-(4 * (d - 2) / d) * m1Fix d a * (b ^ (1 - d / 2) * exp (-b)) : ℝ) := by
  have h0 : 0 < d := by linarith
  obtain ⟨i1, e1⟩ := integral_sharp hd hb (-1) 1
  have h := integral_prod ((tame_nNum d ha).integrableOn h0 ha)
    (i1.const_mul (-(d ^ 2 - 4) * exp (-b)))
    (F := fun y => trm 2 d ![a, b, y 0, y 1]) fun y hy => ?_
  · refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
    rw [integral_nNum h0 ha, integral_const_mul, e1]
    have : d - 2 ≠ 0 := by linarith
    have : d + 2 ≠ 0 := by linarith
    field_simp
    ring
  · have hy := mem_orth.1 hy
    rw [trm_split (N := -(d ^ 2 - 4) * ((b + y 1)⁻¹ * (-1 + 1 * (y 1 / (b + y 1)))) *
      nNum d (a + y 0)⁻¹ (y 0 / (a + y 0))) (E := y 0 ^ 2 / (a + y 0) + b)
      ha hb (hy 0) (hy 1) rfl ?_ ?_]
    · rw [neg_add, exp_add, oneW]
      congr 1; ring
    · simp [Y2b.data, Data.evA, Data.at, Data.p, ev, evM, evC, ThmR.ext, nNum]
      ring
    · simp [Y2b.data, Data.p, ev, evM, ThmR.ext, add_comm]

/-- **The product of the ultraviolet subtraction of photon `0` and the mass subtraction.** -/
theorem trm4 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm 4 d ![a, b, y 0, y 1]) (orth (Fin 2)) ∧
      ∫ y in orth (Fin 2), trm 4 d ![a, b, y 0, y 1] =
        (-(4 * d / (d - 2)) * (a ^ (1 - d / 2) * exp (-a)) * m1Fix d b : ℝ) := by
  have h0 : 0 < d := by linarith
  obtain ⟨i1, e1⟩ := integral_sharp hd ha 1 0
  have h := integral_prod (i1.const_mul (d ^ 2 * exp (-a)))
    ((tame_nNum d hb).integrableOn h0 hb)
    (F := fun y => trm 4 d ![a, b, y 0, y 1]) fun y hy => ?_
  · refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
    rw [integral_nNum h0 hb, integral_const_mul, e1]
    have : d - 2 ≠ 0 := by linarith
    field_simp
    ring
  · have hy := mem_orth.1 hy
    rw [trm_split (N := d ^ 2 * ((a + y 0)⁻¹ * (1 + 0 * (y 0 / (a + y 0)))) *
      nNum d (b + y 1)⁻¹ (y 1 / (b + y 1))) (E := a + y 1 ^ 2 / (b + y 1))
      ha hb (hy 0) (hy 1) rfl ?_ ?_]
    · rw [neg_add, exp_add, oneW]
      congr 1; ring
    · simp [Y2b.data, Data.evA, Data.at, Data.p, ev, evM, evC, ThmR.ext, nNum]
      ring
    · simp [Y2b.data, Data.p, ev, evM, ThmR.ext, add_comm]

/-- **The product of the two ultraviolet subtractions.** -/
theorem trm5 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm 5 d ![a, b, y 0, y 1]) (orth (Fin 2)) ∧
      ∫ y in orth (Fin 2), trm 5 d ![a, b, y 0, y 1] =
        (64 * (d - 1) / d ^ 2 * (a ^ (1 - d / 2) * exp (-a)) * (b ^ (1 - d / 2) * exp (-b)) : ℝ) := by
  have h0 : 0 < d := by linarith
  obtain ⟨i1, e1⟩ := integral_sharp hd ha 4 (d ^ 2 - 4)
  obtain ⟨i2, e2⟩ := integral_sharp hd hb (-1) 1
  have h := integral_prod (i1.const_mul (-(d ^ 2 - 4) * exp (-a))) (i2.const_mul (exp (-b)))
    (F := fun y => trm 5 d ![a, b, y 0, y 1]) fun y hy => ?_
  · refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
    rw [integral_const_mul, integral_const_mul, e1, e2]
    have : d - 2 ≠ 0 := by linarith
    have : d + 2 ≠ 0 := by linarith
    field_simp
    ring
  · have hy := mem_orth.1 hy
    rw [trm_split (N := -(d ^ 2 - 4) * ((a + y 0)⁻¹ * (4 + (d ^ 2 - 4) * (y 0 / (a + y 0)))) *
      ((b + y 1)⁻¹ * (-1 + 1 * (y 1 / (b + y 1))))) (E := a + b)
      ha hb (hy 0) (hy 1) rfl ?_ ?_]
    · rw [neg_add, exp_add]
      congr 1; ring
    · simp [Y2b.data, Data.evA, Data.at, Data.p, ev, evM, evC, ThmR.ext]
      ring
    · simp [Y2b.data, Data.p, ev, evM, ThmR.ext, add_comm]

end QED.ThreeLoopE.Y2bFix
