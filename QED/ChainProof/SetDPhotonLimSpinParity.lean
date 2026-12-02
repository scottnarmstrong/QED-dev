/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWardExpansion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The spin selection rule for the massless-photon power count -/

public section

open Complex MvPolynomial
open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

/-- The two Weyl blocks of a spin index. -/
@[expose] def sdWeylBlock (i : Fin 4) : Bool := decide (i.val < 2)

/-- A slash numerator is off-diagonal in the two Weyl blocks. -/
theorem sd_gamma_entry_eq_zero_of_weylBlock {r s : Fin 4}
    (h : sdWeylBlock r = sdWeylBlock s) (μ : Fin 4) : Dirac.gamma μ r s = 0 := by
  fin_cases r <;> fin_cases s <;> fin_cases μ <;>
    first | exact False.elim (Bool.noConfusion (show false = true from h))
          | exact False.elim (Bool.noConfusion (show true = false from h))
          | rfl

/-- If both indices lie in the same Weyl block, the electron numerator entry
is exactly its mass term. -/
theorem sd_electronPoly_of_same_weylBlock (m : ℝ) {r s : Fin 4}
    (h : sdWeylBlock r = sdWeylBlock s) :
    sdElectronPoly m r s = C (if r = s then (m : ℂ) else 0) := by
  simp only [sdElectronPoly, sd_gamma_entry_eq_zero_of_weylBlock h, map_zero,
    mul_zero, Finset.sum_const_zero, sub_zero]

/-- On different blocks the electron numerator has only the linear slash term. -/
theorem sd_electronPoly_of_other_weylBlock (m : ℝ) {r s : Fin 4}
    (h : sdWeylBlock r ≠ sdWeylBlock s) :
    sdElectronPoly m r s =
      -(∑ μ, C ((Minkowski.metric μ μ : ℝ) : ℂ) * X μ * C (Dirac.gamma μ r s)) := by
  have hrs : r ≠ s := fun hr => h (congrArg sdWeylBlock hr)
  unfold sdElectronPoly
  simp only [ite_eq_right hrs, map_zero, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_eq_single μ (fun ν _ hν => ?_) (fun he => (he (Finset.mem_univ _)).elim)
  simp [Minkowski.metric, hν.symm]

private theorem sd_four_slot_flip_even :
    ∀ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Bool,
      c₀ ≠ c₁ → c₂ ≠ c₃ → c₄ ≠ c₅ → c₆ ≠ c₇ →
      ((if c₁ ≠ c₂ then 1 else 0) + (if c₃ ≠ c₄ then 1 else 0) +
        (if c₅ ≠ c₆ then 1 else 0) + (if c₇ ≠ c₀ then 1 else 0) : ℕ) % 2 = 0 := by
  decide +kernel

/-- Every nonzero spin coefficient has an even number of off-block closed
propagator entries. A numerator derivative supplies one of these off-block
entries, leaving an odd number of undifferentiated slash factors. -/
theorem sd_closed_spin_flip_even (o : Bool) (g : Fin 3) (u : Fin 3 → Fin 4)
    (μ α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin)
    (h : sdParamSpinCoeff (fun i => Dirac.gamma (u i))
      (sdParamGammas o g u (Dirac.gamma μ)) α β a b ≠ 0) :
    ((∑ j : Fin 4, if sdWeylBlock ((sdParamSpinPairs a b (j.natAdd 5)).1) ≠
        sdWeylBlock ((sdParamSpinPairs a b (j.natAdd 5)).2) then 1 else 0) : ℕ) % 2 = 0 := by
  obtain ⟨b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁⟩ := b
  have hz (i : Fin 4) {r s : Fin 4} (hrs : sdWeylBlock r = sdWeylBlock s) :
      sdParamGammas o g u (Dirac.gamma μ) i r s = 0 := by
    cases o <;> fin_cases g <;> fin_cases i <;>
      exact sd_gamma_entry_eq_zero_of_weylBlock hrs _
  have h₀ : sdWeylBlock b₀ ≠ sdWeylBlock b₁ := by
    intro he
    apply h
    obtain ⟨a₄, a₃, a₂, a₁⟩ := a
    simp only [sdParamSpinCoeff, hz 0 he, mul_zero, zero_mul]
  have h₂ : sdWeylBlock b₂ ≠ sdWeylBlock b₃ := by
    intro he
    apply h
    obtain ⟨a₄, a₃, a₂, a₁⟩ := a
    simp only [sdParamSpinCoeff, hz 1 he, mul_zero, zero_mul]
  have h₄ : sdWeylBlock b₄ ≠ sdWeylBlock b₅ := by
    intro he
    apply h
    obtain ⟨a₄, a₃, a₂, a₁⟩ := a
    simp only [sdParamSpinCoeff, hz 2 he, mul_zero, zero_mul]
  have h₆ : sdWeylBlock b₆ ≠ sdWeylBlock b₇ := by
    intro he
    apply h
    obtain ⟨a₄, a₃, a₂, a₁⟩ := a
    simp only [sdParamSpinCoeff, hz 3 he, mul_zero]
  have hh := sd_four_slot_flip_even _ _ _ _ _ _ _ _ h₀ h₂ h₄ h₆
  by_cases h₅ : sdWeylBlock b₅ = sdWeylBlock b₆ <;>
    simpa [Fin.sum_univ_four, sdParamSpinPairs, Fin.natAdd, h₅] using hh

end QED.ChainProof.SetDWard

end
