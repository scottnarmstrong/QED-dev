module

public import QED.FourLoop.MuonTau.Statement
public import QED.FourLoop.MuonTau.Kernel
import Mathlib.Tactic.Ring

/-! Inclusion and exclusion at the level of integrable densities. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace QED.FourLoop.MuonTau

variable {n : ℕ}

/-- The four polynomials in the summed insertions at a fixed photon parameter. -/
def Family.density (G : Family) (x p q : ℝ) : ℝ :=
  match G with
  | .Ia => (1 - x) * p ^ 3
  | .Ib => 2 * (1 - x) * p * q
  | .IIa => vertexWeight x * q
  | .IIc => vertexWeight x * p ^ 2

/-- All physical species in the theory, including the electron. -/
def Family.integrand (G : Family) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  G.density x (sumP y x) (sumQ y x)

/-- The coefficient before taking any flavour difference. -/
def Family.whole (G : Family) (y : Fin n → ℝ) : ℝ :=
  match G with
  | .Ia => integralIa y
  | .Ib => integralIb y
  | .IIa => integralIIa y
  | .IIc => integralIIc y

/-- The contribution with one specified heavy species. -/
def Family.single (G : Family) (y : ℝ) : ℝ :=
  match G with
  | .Ia => singleIa y
  | .Ib => singleIb y
  | .IIa => singleIIa y
  | .IIc => singleIIc y

/-- The contribution requiring both specified heavy species. -/
def Family.mixed (G : Family) (y z : ℝ) : ℝ :=
  match G with
  | .Ia => mixedIa y z
  | .Ib => mixedIb y z
  | .IIa => mixedIIa y z
  | .IIc => mixedIIc y z

theorem Family.whole_eq (G : Family) (y : Fin n → ℝ) :
    G.whole y = ∫ x in (0 : ℝ)..1, G.integrand y x := by
  cases G <;> rfl

theorem Family.single_eq (G : Family) (y : ℝ)
    (he : IntervalIntegrable (G.integrand ![]) volume 0 1)
    (hy : IntervalIntegrable (G.integrand ![y]) volume 0 1) :
    G.single y = G.whole ![y] - G.whole ![] := by
  rw [whole_eq, whole_eq, ← intervalIntegral.integral_sub hy he]
  cases G <;> unfold single <;> simp only [singleIa, singleIb, singleIIa, singleIIc]
  all_goals
    apply intervalIntegral.integral_congr
    intro x _
    simp [integrand, density, sumP, sumQ]
    ring

theorem Family.mixed_eq (G : Family) (y z : ℝ)
    (he : IntervalIntegrable (G.integrand ![]) volume 0 1)
    (hy : IntervalIntegrable (G.integrand ![y]) volume 0 1)
    (hz : IntervalIntegrable (G.integrand ![z]) volume 0 1)
    (hyz : IntervalIntegrable (G.integrand ![y, z]) volume 0 1) :
    G.mixed y z = G.whole ![y, z] - G.whole ![y] - G.whole ![z] + G.whole ![] := by
  simp only [whole_eq]
  rw [← intervalIntegral.integral_sub hyz hy, ← intervalIntegral.integral_sub (hyz.sub hy) hz,
    ← intervalIntegral.integral_add ((hyz.sub hy).sub hz) he]
  cases G <;> unfold mixed <;> simp only [mixedIa, mixedIb, mixedIIa, mixedIIc]
  all_goals
    apply intervalIntegral.integral_congr
    intro x _
    simp [integrand, density, sumP, sumQ, Fin.sum_univ_two]
    ring

theorem mixedIIa_zero (y z : ℝ) : mixedIIa y z = 0 := by
  simp [mixedIIa]

end QED.FourLoop.MuonTau

end

end
