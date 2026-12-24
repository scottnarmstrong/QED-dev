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
`trm5`). `integrableOn_trm3`: the sharp letter converges as a whole, although most of its monomials
diverge at `d = 4`.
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

/-- A term with the first Symanzik polynomial `U`, the numerator `N` and the exponent `E`. -/
theorem trm_eq {k : ℕ} {α : Fin 4 → ℝ} {U N E : ℝ} (h0 : 0 < U)
    (hU : ev (Y2b.data.p (Y2b.data.terms.getD k ⟨0, [], []⟩).u) (ThmR.ext α) = U)
    (hN : ((Y2b.data.terms.getD k ⟨0, [], []⟩).num.map fun m =>
      evC m.1 (d : ℂ) * Y2b.data.evA m.2 (ThmR.ext α)).sum = N)
    (hE : ((Y2b.data.terms.getD k ⟨0, [], []⟩).ex.map fun e => ev (Y2b.data.p e.1)
      (ThmR.ext α) / ev (Y2b.data.p e.2) (ThmR.ext α)).sum = E) :
    trm k d α = (α 2 * α 3 * N * U ^ (-(d / 2)) * exp (-E) : ℝ) := by
  rw [trm, Data.tval, hN, hE, hU, show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h0.le]
  push_cast
  ring

/-- The case of the product `(a + f)(b + g)`. -/
theorem trm_split {k : ℕ} {f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hg : 0 < g)
    (hu : (Y2b.data.terms.getD k ⟨0, [], []⟩).u = 2) {N E : ℝ}
    (hN : ((Y2b.data.terms.getD k ⟨0, [], []⟩).num.map fun m =>
      evC m.1 (d : ℂ) * Y2b.data.evA m.2 (ThmR.ext ![a, b, f, g])).sum = N)
    (hE : ((Y2b.data.terms.getD k ⟨0, [], []⟩).ex.map fun e => ev (Y2b.data.p e.1)
      (ThmR.ext ![a, b, f, g]) / ev (Y2b.data.p e.2) (ThmR.ext ![a, b, f, g])).sum = E) :
    trm k d ![a, b, f, g] =
      (f * g * N * ((a + f) ^ (-(d / 2)) * (b + g) ^ (-(d / 2))) * exp (-E) : ℝ) := by
  rw [← mul_rpow (add_pos ha hf).le (add_pos hb hg).le]
  refine trm_eq (mul_pos (add_pos ha hf) (add_pos hb hg)) ?_ hN hE
  rw [hu]
  simp [ev, evM, Data.p, Y2b.data, ThmR.ext]; ring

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

/-! ### The sharp two-loop letter -/

/-- The numerator of the sharp letter after the division by `(b + g) U / (b + g)`: here `x = g/(b+g)`,
`r = (b + g)/U` and `y = 1 - a r`. The coefficient of `r²` vanishes at `x = 1`. -/
@[expose] def sharpNum (d b x y r : ℝ) : ℝ :=
  x * (d - 2) * (d + 2) * (d ^ 2 * y + d ^ 2 - 4 * y + 4) - y * (d - 2) ^ 2 * (d + 2) ^ 2 + 16 -
    b * r * ((d + 2) * (x - 1) * (d ^ 3 * x * y + d ^ 3 * x - d ^ 3 * y - 4 * d ^ 2 * x +
      4 * d ^ 2 - 12 * d * x * y + 12 * d * x + 12 * d * y - 12 * d + 16 * x * y - 16 * x -
      16 * y + 16))

theorem trm3_eq {f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) :
    trm 3 d ![a, b, f, g] = (f * g * ((b + g)⁻¹ * ((b + g) / ((a + f) * (b + g) + b * g)) *
      sharpNum d b (g / (b + g)) (1 - a * ((b + g) / ((a + f) * (b + g) + b * g)))
        ((b + g) / ((a + f) * (b + g) + b * g))) *
      ((a + f) * (b + g) + b * g) ^ (-(d / 2)) * exp (-(a + b)) : ℝ) := by
  have h0 : 0 < (a + f) * (b + g) + b * g := by positivity
  refine trm_eq h0 ?_ ?_ ?_
  · simp [ev, evM, Data.p, Y2b.data, ThmR.ext]; ring
  · have h1 : (b + g : ℂ) ≠ 0 := by exact_mod_cast (add_pos hb hg).ne'
    have h2 : ((a + f) * (b + g) + b * g : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hU : ev (Y2b.data.p 0) (ThmR.ext ![a, b, f, g]) = (a + f) * (b + g) + b * g := by
      simp [ev, evM, Data.p, Y2b.data, ThmR.ext]; ring
    have hV : ev (Y2b.data.p 6) (ThmR.ext ![a, b, f, g]) = b + g := by
      simp [ev, evM, Data.p, Y2b.data, ThmR.ext]; ring
    simp only [sharpNum]
    push_cast
    generalize hx : (g / (b + g) : ℂ) = x
    generalize hr : ((b + g) / ((a + f) * (b + g) + b * g) : ℂ) = r
    generalize hw : (b + g : ℂ)⁻¹ = w
    generalize hz : (fun j => ev (Y2b.data.at j).1 (ThmR.ext ![a, b, f, g]) /
      ev (Y2b.data.p (Y2b.data.at j).2) (ThmR.ext ![a, b, f, g])) = z
    have z0 : z 0 = 1 - a * r := by
      rw [← hz, ← hr]
      change _ / ev (Y2b.data.p 0) _ = _
      rw [hU]
      simp [ev, evM, Data.at, Y2b.data, ThmR.ext]
      rw [div_eq_iff h2, sub_mul, mul_assoc (a : ℂ), div_mul_cancel₀ _ h2]
      ring
    have z1 : z 1 = x := by
      rw [← hz, ← hx]
      change _ / ev (Y2b.data.p 6) _ = _
      rw [hV]
      simp [ev, evM, Data.at, Y2b.data, ThmR.ext]
    have z2 : z 2 = r := by
      rw [← hz, ← hr]
      change _ / ev (Y2b.data.p 0) _ = _
      rw [hU]
      simp [ev, evM, Data.at, Y2b.data, ThmR.ext, add_comm]
    have z3 : z 3 = w := by
      rw [← hz, ← hw]
      change _ / ev (Y2b.data.p 6) _ = _
      rw [hV]
      simp [ev, evM, Data.at, Y2b.data]
    have hb' : b * w = 1 - x := by rw [← hw, ← hx]; field_simp; ring
    have he (m : List (ℕ × ℕ)) : Y2b.data.evA m (ThmR.ext ![a, b, f, g]) =
        (m.map fun p => z p.1 ^ p.2).prod := by rw [← hz]; rfl
    simp only [he]
    simp [Y2b.data, evC, z0, z1, z2, z3]
    linear_combination (r ^ 2 * ((d + 2) * (x - 1) * (d ^ 3 * x * (1 - a * r) + d ^ 3 * x -
      d ^ 3 * (1 - a * r) - 4 * d ^ 2 * x + 4 * d ^ 2 - 12 * d * x * (1 - a * r) + 12 * d * x +
      12 * d * (1 - a * r) - 12 * d + 16 * x * (1 - a * r) - 16 * x - 16 * (1 - a * r) + 16))) * hb'
  · simp [Y2b.data, Data.p, ev, evM, ThmR.ext, add_comm]

/-- **The sharp two-loop letter converges at fixed photon parameters**, for every `d > 2`. Single
monomials of its numerator diverge logarithmically at `d = 4`. -/
theorem integrableOn_trm3 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm 3 d ![a, b, y 0, y 1]) (orth (Fin 2)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc 0 a⁻¹)).exists_bound_of_continuousOn
      (f := fun q : ℝ × ℝ × ℝ => sharpNum d b q.1 q.2.1 q.2.2)
      (by unfold sharpNum; fun_prop)
  have hG := (integral_prod (integral_sharp hd ha 1 0).1 (integral_sharp hd hb 1 0).1
    (F := fun y => _) fun _ _ => rfl).1.const_mul ((C * exp (-(a + b)) : ℝ) : ℂ)
  refine Integrable.mono hG ?_ ((ae_restrict_iff' measurableSet_orth).2 (.of_forall fun y hy => ?_))
  · refine AEStronglyMeasurable.congr (Measurable.aestronglyMeasurable ?_)
      ((ae_restrict_iff' measurableSet_orth).2 (.of_forall fun y hy =>
        (trm3_eq (d := d) ha hb (mem_orth.1 hy 0) (mem_orth.1 hy 1)).symm))
    unfold sharpNum
    fun_prop
  · have hf := mem_orth.1 hy 0
    have hg := mem_orth.1 hy 1
    rw [trm3_eq ha hb hf hg, ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real]
    generalize y 0 = f at hf
    generalize y 1 = g at hg
    have h1 : 0 < a + f := add_pos ha hf
    have h2 : 0 < b + g := add_pos hb hg
    have h3 : (a + f) * (b + g) ≤ (a + f) * (b + g) + b * g := by nlinarith
    have h4 := mul_pos h1 h2
    have h5 := h4.trans_le h3
    set r := (b + g) / ((a + f) * (b + g) + b * g)
    have r0 : 0 < r := div_pos h2 h5
    have r1 : r ≤ (a + f)⁻¹ := by
      rw [div_le_iff₀ h5, ← div_eq_inv_mul, le_div_iff₀ h1]; linarith
    have r2 : r ≤ a⁻¹ := r1.trans (inv_anti₀ ha (by linarith))
    have r3 : a * r ≤ 1 := by
      calc a * r ≤ a * a⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ ha.ne'
    have hM := hC (g / (b + g), 1 - a * r, r) ⟨⟨by positivity, (div_le_one h2).2 (by linarith)⟩,
      ⟨by linarith, by linarith [mul_pos ha r0]⟩, r0.le, r2⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hM
    have hU := rpow_le_rpow_of_nonpos h4 h3 (show -(d / 2) ≤ 0 by linarith)
    rw [mul_rpow h1.le h2.le] at hU
    simp only [norm_mul, norm_of_nonneg hf.le, norm_of_nonneg hg.le, norm_of_nonneg r0.le,
      norm_of_nonneg (inv_pos.2 h2).le, norm_of_nonneg (exp_pos _).le,
      norm_of_nonneg (rpow_nonneg h5.le _), norm_of_nonneg (rpow_nonneg h1.le _),
      norm_of_nonneg (rpow_nonneg h2.le _), norm_of_nonneg (inv_pos.2 h1).le, zero_mul, add_zero,
      mul_one]
    calc _ ≤ f * g * ((b + g)⁻¹ * (a + f)⁻¹ * C) * ((a + f) ^ (-(d / 2)) * (b + g) ^ (-(d / 2))) *
          exp (-(a + b)) := by gcongr
      _ = C * exp (-(a + b)) * (f * (a + f)⁻¹ * (a + f) ^ (-(d / 2)) *
          (g * (b + g)⁻¹ * (b + g) ^ (-(d / 2)))) := by ring
      _ ≤ _ := by gcongr; exact le_norm_self C

end QED.ThreeLoopE.Y2bFix
