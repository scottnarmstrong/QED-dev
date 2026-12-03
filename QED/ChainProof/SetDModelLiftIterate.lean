/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLift
public import QED.ChainProof.SetDModelMerged

/-!
# Successive Schwinger exponent raises

An ordered list of coordinate raises adds its coordinate multiplicities to
the initial powers. The corresponding kernel is the ordered composition
of the negative partial derivatives.
-/

public section

open MeasureTheory
open QED.DimReg (posOrthant)

namespace QED.ChainProof.SetDModel

/-- Apply the negative partial derivatives in the order listed. -/
@[expose] noncomputable def sdModelLiftKernel {N : ℕ} (steps : List (Fin N))
    (G : (Fin N → ℝ) → ℂ) : (Fin N → ℝ) → ℂ :=
  steps.foldl (fun g i => sdModelNegativePartial i g) G

/-- Add one to the appropriate exponent for each step in the lift. -/
@[expose] def sdModelLiftPowers {N : ℕ} (steps : List (Fin N)) (a : Fin N → ℕ) :
    Fin N → ℕ := fun i => a i + steps.count i

private theorem liftPowers_nil {N : ℕ} (a : Fin N → ℕ) :
    sdModelLiftPowers [] a = a := by
  funext j
  simp [sdModelLiftPowers]

private theorem liftPowers_cons {N : ℕ} (i : Fin N) (steps : List (Fin N)) (a : Fin N → ℕ) :
    sdModelLiftPowers (i :: steps) a =
      sdModelLiftPowers steps (Function.update a i (a i + 1)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [sdModelLiftPowers, Nat.add_comm, Nat.add_left_comm]
  · have hji : ¬ i = j := Ne.symm hj
    simp [sdModelLiftPowers, hj, hji]

/-- Successive integration by parts on the orthant, when all successive densities are integrable. -/
theorem sdModel_integral_orthant_lift_path {N : ℕ} (steps : List (Fin N))
    (a : Fin N → ℕ) (ha : ∀ i, 0 < a i) (G : (Fin N → ℝ) → ℂ)
    (hD : ∀ k (hk : k < steps.length), ∀ x ∈ posOrthant N,
      DifferentiableAt ℝ (fun t => sdModelLiftKernel (steps.take k) G
        (Function.update x (steps.get ⟨k, hk⟩) t)) (x (steps.get ⟨k, hk⟩)))
    (hI : ∀ k ≤ steps.length, IntegrableOn
      (fun x => sdModelWeight (sdModelLiftPowers (steps.take k) a) x *
        sdModelLiftKernel (steps.take k) G x) (posOrthant N)) :
    (∫ x in posOrthant N, sdModelWeight a x * G x) =
      ∫ x in posOrthant N, sdModelWeight (sdModelLiftPowers steps a) x *
        sdModelLiftKernel steps G x := by
  induction steps generalizing a G with
  | nil => simp [liftPowers_nil, sdModelLiftKernel]
  | cons i steps ih =>
    let b := Function.update a i (a i + 1)
    let F := sdModelNegativePartial i G
    have hb (j : Fin N) : 0 < b j := by
      by_cases hj : j = i
      · subst j
        simp [b]
      · simpa only [b, Function.update_of_ne hj] using ha j
    have h₀ : IntegrableOn (fun x => sdModelWeight a x * G x) (posOrthant N) := by
      simpa only [List.take_zero, liftPowers_nil, sdModelLiftKernel, List.foldl_nil] using
        hI 0 (Nat.zero_le _)
    have h₁ : IntegrableOn (fun x => sdModelWeight b x * F x) (posOrthant N) := by
      simpa only [List.take_succ_cons, List.take_zero, liftPowers_cons, liftPowers_nil,
        sdModelLiftKernel, List.foldl_cons, List.foldl_nil, b, F]
        using hI 1 (by simp)
    have hd₀ (x : Fin N → ℝ) (hx : x ∈ posOrthant N) :
        HasDerivAt (fun t => G (Function.update x i t))
          (deriv (fun t => G (Function.update x i t)) (x i)) (x i) := by
      have hh := hD 0 (by simp) x hx
      exact hh.hasDerivAt
    have hbase := sdModel_integral_orthant_raise i a ha G
      (fun x => deriv (fun t => G (Function.update x i t)) (x i)) hd₀ h₀ h₁
    rw [hbase]
    change (∫ x in posOrthant N, sdModelWeight b x * F x) = _
    rw [liftPowers_cons]
    change _ = ∫ x in posOrthant N, sdModelWeight (sdModelLiftPowers steps b) x *
      sdModelLiftKernel steps F x
    apply ih b hb F
    · intro k hk x hx
      have hh := hD (k + 1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk) x hx
      simpa only [List.take_succ_cons, sdModelLiftKernel, List.foldl_cons, List.get_cons_succ,
        F] using hh
    · intro k hk
      have hh := hI (k + 1) (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hk)
      simpa only [List.take_succ_cons, liftPowers_cons, sdModelLiftKernel, List.foldl_cons,
        F, b] using hh

end QED.ChainProof.SetDModel
