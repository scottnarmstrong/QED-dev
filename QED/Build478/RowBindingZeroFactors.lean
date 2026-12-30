/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedEndpointSizes

/-! # Initial sizes using the actual vanishing constant coefficients of a change -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- Use one power of the variable when the polynomial has zero constant coefficient. -/
def zeroFactor (q : ℚ[X]) : ℕ := if q.coeff 0 = 0 then 1 else 0

/-- The quotient by the chosen power of the variable. -/
noncomputable def zeroQuotient (q : ℚ[X]) : ℚ[X] :=
  if q.coeff 0 = 0 then q.divX else q

/-- Removing the chosen power leaves a polynomial with the original product. -/
theorem zeroFactor_eq (q : ℚ[X]) : q = X ^ zeroFactor q * zeroQuotient q := by
  by_cases h : q.coeff 0 = 0
  · have he := X_mul_divX_add q
    simp only [h, map_zero, add_zero] at he
    simpa only [zeroFactor, zeroQuotient, h, ite_true, pow_one] using he.symm
  · simp [zeroFactor, zeroQuotient, h]

/-- The initial rate test uses each entry's own vanishing constant coefficient. -/
theorem matrixSize_atZero_by_coeff {N n : ℕ} {A : Fin N → Fin n → ℚ[X]}
    {G : ℝ → Fin n → ℝ} {c : Fin n → Bool} {p : Fin n → ℤ}
    (hF : ∀ i, ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |G t i - if c i then G 0 i else 0| ≤ K * t ^ ((p i : ℝ) / 16))
    {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {j : Fin N} {con : Bool} {P : ℤ}
    (h1 : ∀ i, A j i ≠ 0 → P ≤ p i + 16 * (zeroFactor (A j i) : ℤ)) (h2 : P ≤ 16)
    (h3 : ∀ i, (A j i).coeff 0 ≠ 0 → c i = con) :
    (Size.bd P 16).Holds (fun z => matrixValue A G ((((0 : ℕ) : ℝ) + R * z) / Q) j -
      if con then ∑ i, ((A j i).coeff 0 : ℝ) * G 0 i else 0) 0 :=
  matrixSize_atZero hF hR hQ (g := fun i => zeroFactor (A j i))
    (S' := fun i => zeroQuotient (A j i)) (fun i => zeroFactor_eq (A j i)) h1 h2 h3

end QED.FourLoop.GroupV.LegsGraded.Feed478
