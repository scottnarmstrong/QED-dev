/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkTilt

/-!
# Matrix words on the path of the full rotation

`Cell R a e X` says that every entry of the matrix-valued family `X` is in the class `Tilt R a e`.
The electron propagator at complex momenta, `epC`, has the exponent one on its line
(`Cell.propagator`), and the slash of the momentum of a line over one denominator as well
(`Cell.slash`). Products add the exponents (`Cell.mul`), and the trace is in the class `Tilt`.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV

/-- Complex four by four matrices. -/
abbrev Spin4 := Matrix (Fin 4) (Fin 4) ℂ

variable {Ω : Type*} [TopologicalSpace Ω] {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e e' : Fin m → ℕ}
  {R : Route Ω} {j : Fin m} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ} {M : ℝ}
  {G : Ω → CLoops → ℂ} {X Y : Ω → CLoops → Spin4}

/-- Every entry of the matrix-valued family is in the class `Tilt R a e`. -/
def Cell (R : Route Ω) (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) (X : Ω → CLoops → Spin4) : Prop :=
  ∀ s t, Tilt R a e fun ω w => X ω w s t

theorem Cell.const (A : Spin4) : Cell R a 0 fun _ _ => A := fun _ _ => Tilt.const _

theorem Cell.mul (h : Cell R a e X) (g : Cell R a e' Y) :
    Cell R a (e + e') fun ω w => X ω w * Y ω w := fun s t => by
  simp only [Matrix.mul_apply]
  exact Tilt.sum _ fun u _ => (h s u).mul (g u t)

theorem Cell.trace (h : Cell R a e X) : Tilt R a e fun ω w => (X ω w).trace :=
  Tilt.sum _ fun u _ => h u u

theorem Cell.smul (h : Tilt R a e G) (g : Cell R a e' X) :
    Cell R a (e + e') fun ω w => G ω w • X ω w := fun s t => h.mul (g s t)

/-! ### Affine numerators -/

theorem Tilt.affine (hq : Ray R a j r q) (hs : Safe R r q M) (z : ℂ) (u : Fin 4 → ℂ) :
    Tilt R a (Pi.single j 1) fun ω w =>
      (z + ∑ ν, u ν * lc r (q ω) w ν) * (denC M (R.ε ω) (lc r (q ω) w))⁻¹ := by
  refine Tilt.line hq hs (N := fun k => z + ∑ ν, u ν * k ν) (by fun_prop) (d := 1) (by norm_num)
    (C := ‖z‖ + ∑ ν, ‖u ν‖) (by positivity) fun k => ?_
  have hS : 0 ≤ ∑ ν, ‖u ν‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖z + ∑ ν, u ν * k ν‖ ≤ ‖z‖ + ∑ ν, ‖u ν‖ * ‖k‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun ν _ => ?_)) _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm k ν) (norm_nonneg _)
    _ ≤ _ := by
        rw [← Finset.sum_mul, pow_one]
        nlinarith [norm_nonneg z, norm_nonneg k]

theorem slashC_apply (k : Fin 4 → ℂ) (s t : Fin 4) :
    slashC k s t = 0 + ∑ ν, (∑ μ, (Minkowski.metric μ ν : ℂ) * Dirac.gamma μ s t) * k ν := by
  simp only [slashC, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, zero_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem numC_apply (M : ℝ) (k : Fin 4 → ℂ) (s t : Fin 4) :
    numC M k s t = (M : ℂ) * (1 : Spin4) s t +
      ∑ ν, (-∑ μ, (Minkowski.metric μ ν : ℂ) * Dirac.gamma μ s t) * k ν := by
  simp only [numC, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, slashC_apply, zero_add,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The electron propagator. The mass `N` of the numerator is arbitrary. -/
theorem Cell.numerator (hq : Ray R a j r q) (hs : Safe R r q M) (N : ℝ) :
    Cell R a (Pi.single j 1) fun ω w =>
      (denC M (R.ε ω) (lc r (q ω) w))⁻¹ • numC N (lc r (q ω) w) := fun s t => by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_comm (denC _ _ _)⁻¹, numC_apply]
  exact Tilt.affine hq hs _ _

theorem Cell.propagator (hq : Ray R a j r q) (hs : Safe R r q M) :
    Cell R a (Pi.single j 1) fun ω w => epC M (R.ε ω) (lc r (q ω) w) := Cell.numerator hq hs M

theorem Cell.slash (hq : Ray R a j r q) (hs : Safe R r q M) :
    Cell R a (Pi.single j 1) fun ω w =>
      (denC M (R.ε ω) (lc r (q ω) w))⁻¹ • slashC (lc r (q ω) w) := fun s t => by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_comm (denC _ _ _)⁻¹, slashC_apply]
  exact Tilt.affine hq hs _ _

/-- A line with the constant numerator one. -/
theorem Cell.one (hq : Ray R a j r q) (hs : Safe R r q M) :
    Cell R a (Pi.single j 2) fun ω w => (denC M (R.ε ω) (lc r (q ω) w))⁻¹ • (1 : Spin4) := by
  simpa only [add_zero] using Cell.smul (Tilt.inv hq hs) (Cell.const 1)

theorem Cell.mono (h : Cell R a e' X) (he : e ≤ e') : Cell R a e X := fun s t => (h s t).mono he

end QED.FourLoop.Link

end
