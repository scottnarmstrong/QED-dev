/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TableSum
public import QED.FourLoop.GroupV.SetCoefficient

/-!
# The numbers of a set of diagrams, and the way from the target to the number

The target is a sum of labels with coefficients in `d - 4`; it tends to a sum of final integrals; a
row gives the value of this sum. `SetData.limit` divides by the common factor of the target.
-/

open Finset Filter Topology
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV

/-! ## The data of a set -/

/-- **The numbers of a set.** Nothing in this structure is a claim. -/
structure SetData where
  /-- the number of the set, `0` to `5` -/
  s : SetIndex
  /-- the value of the label `κ` of the hosts of this set, on the mass shell,
      in the dimension `d` -/
  val : ℝ → ℕ → ℂ
  /-- all labels of the target and of the tables -/
  K : Finset ℕ
  /-- the coefficient of the label `y` in the target is `num y / den y`, polynomials in `d - 4` -/
  num : ℕ → List ℤ
  den : ℕ → List ℤ
  /-- the common factor of the target: the table of the traces times `q d` is the target -/
  q : ℝ → ℝ
  /-- its value at `d = 4` -/
  N : ℚ
  /-- the final integrals and their coefficients at `d = 4`: the only list, for the tables, the row
  and the value -/
  I : Finset ℕ
  C : ℕ → ℚ
  /-- the functions of the path at `t = 1 - z`; the final integral `i` is the function `loc i` -/
  n : ℕ
  loc : ℕ → Fin n
  G : ℝ → Fin n → ℝ
  /-- the number -/
  v : ℚ

namespace SetData

variable (S : SetData)

/-- The coefficient of a label in the target. -/
noncomputable def targetCoefficient (y : ℕ) (d : ℝ) : ℂ :=
  Relations.ev (S.num y) ((d : ℂ) - 4) / Relations.ev (S.den y) ((d : ℂ) - 4)

/-- The table `P` of the traces is the target. -/
def IsTarget (P : ℝ → ℂ) : Prop := ∀ᶠ d in toFour, (S.q d : ℂ) * P d =
  (((4 * Real.pi) ^ (4 * (2 - d / 2)) : ℝ) : ℂ) * ∑ y ∈ S.K, S.targetCoefficient y d * S.val d y

/-- The sum of the final integrals with their coefficients, at `d = 4`. -/
noncomputable def total : ℝ := ∑ i ∈ S.I, (S.C i : ℝ) * S.G 0 (S.loc i)

/-- The target tends to the sum of the final integrals. -/
def IsReduced : Prop :=
  Tendsto (fun d => ∑ y ∈ S.K, S.targetCoefficient y d * S.val d y) toFour (𝓝 (S.total : ℂ))

/-- The row gives the number. -/
def IsNumber (ε : ℚ) : Prop := |S.total - S.N * S.v| ≤ ε

/-- **From the target to the number**: the only place where the factor `N` occurs. -/
theorem limit {P : ℝ → ℂ} {ε : ℚ} (hq : Tendsto S.q toFour (𝓝 S.N)) (hN : 0 < S.N)
    (h1 : S.IsTarget P) (h2 : S.IsReduced) (h6 : S.IsNumber ε) :
    ∃ A : ℝ, Tendsto P toFour (𝓝 (A : ℂ)) ∧ |A - S.v| ≤ ε / S.N := by
  have hN' : (0 : ℝ) < S.N := by exact_mod_cast hN
  refine ⟨S.total / S.N, ?_, ?_⟩
  · have hpow : Tendsto (fun d : ℝ => (((4 * Real.pi) ^ (4 * (2 - d / 2)) : ℝ) : ℂ)) toFour
        (𝓝 1) := by
      have h3 : Continuous fun d : ℝ => (4 * Real.pi) ^ (4 * (2 - d / 2)) :=
        continuous_const.rpow (by fun_prop) fun d => Or.inl (by positivity)
      have h4 := (Complex.continuous_ofReal.comp h3).tendsto 4
      norm_num at h4
      exact h4.mono_left toFour_nhds
    have hq' : Tendsto (fun d => (S.q d : ℂ)) toFour (𝓝 ((S.N : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hq
    have h3 : ((S.N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
    have h4 := (hpow.mul h2).div hq' h3
    rw [one_mul] at h4
    push_cast
    push_cast at h4
    refine h4.congr' ?_
    filter_upwards [h1, hq.eventually_ne hN'.ne'] with d h5 h6
    have h7 : (S.q d : ℂ) ≠ 0 := by exact_mod_cast h6
    have h8 : (((4 * Real.pi) ^ (4 * (2 - d / 2)) : ℝ) : ℂ) *
        (∑ y ∈ S.K, S.targetCoefficient y d * S.val d y) / (S.q d : ℂ) = P d := by
      rw [← h5, mul_div_cancel_left₀ _ h7]
    exact h8
  · have h3 : S.total / S.N - S.v = (S.total - S.N * S.v) / S.N := by field_simp
    rw [h3, abs_div, abs_of_pos hN']
    exact div_le_div_of_nonneg_right h6 hN'.le

end SetData

end QED.FourLoop.GroupV
