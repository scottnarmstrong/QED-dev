/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The reference integrand as a sum over the places of the mass insertions
-/

@[expose] public section

open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open scoped BigOperators

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The reference shift agrees with the real shift after coercion to `ℂ`. -/
private theorem incomingAt_fixed : shiftedBy (1 / 16) = Reference.shifted := by
  funext v μ
  simp only [shiftedBy, Reference.shifted, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

/-- On a word's photons, `moved` gives the reference loop momentum. -/
private theorem moved_fixed (w : List Photon) (x : Reference.PhotonMomenta w) (i : ↥w.toFinset) :
    shiftedMomenta w (1 / 16) x i = Reference.shifted (x i) := by
  rw [shiftedMomenta, dite_eq_left i.property, incomingAt_fixed]

/-- The photon products agree at the reference shift. -/
private theorem photon_eq_heat (u : PlacedWord) (t : Times) (x : Reference.PhotonMomenta u.w) :
    Reference.photonWeight t u.w x = heatWeight u t (1 / 16) x := by
  simp only [Reference.photonWeight, heatWeight, PlacedWord.photons, incomingAt_fixed]
  rfl

/-- Summing first over photon indices gives one matrix for each power assignment. -/
private theorem chain_eq_sum_matrix (u : PlacedWord) (j k : ℕ) (z : ℝ) (x :
    Reference.PhotonMomenta u.w) :
    Reference.electronLine u.w u.p j k z x =
      ∑ a ∈ u.massOrders j k, lineMatrix u z (shiftedMomenta u.w (1 / 16) x) 1 (bareLine u a) := by
  funext b μ
  simp only [Reference.electronLine, Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [lineMatrix, Pi.one_apply, one_smul, bareLine, Fin.isLt, dite_true, lineMomentum,
      transferCoeff,
    PlacedWord.photons, PlacedWord.sites, PlacedWord.cut, moved_fixed]
  rfl

/-- Both branches of the spin projection preserve addition and zero. -/
private def projectHom (q : Projection) : (Fin 3 → Fin 4 → SeCtDual) →+ ℂ where
  toFun := projection q
  map_zero' := by
    by_cases h : q = .pauli <;> simp [projection, h, seCovPauliValue]
  map_add' f g := by
    by_cases h : q = .pauli
    · simpa only [projection, ite_eq_left h, Pi.add_apply, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, one_smul, one_mul] using
        seCovPauliValue_linear 1 1 (fun μ => (f 0 μ).fst) (fun μ => (g 0 μ).fst)
          (fun b μ => (f b μ).snd) (fun b μ => (g b μ).snd)
    · simp only [projection, ite_eq_right h, Pi.add_apply, TrivSqZeroExt.fst_add,
        Matrix.mul_add, Matrix.trace_add, add_div]

/-- **The reference integrand is a sum over the places of the mass insertions**. -/
theorem referenceIntegrand_eq_sum : ReferenceIntegrandEqSum := by
  intro q u _ j k _ z t x
  calc
    referenceIntegrand q z u j k t x =
        heatWeight u t (1 / 16) x * projectHom q (Reference.electronLine u.w u.p j k z x) := by
      simp only [referenceIntegrand, Reference.integrand, photon_eq_heat, projectHom,
          AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, projection, beq_iff_eq]
    _ = ∑ a ∈ u.massOrders j k, heatWeight u t (1 / 16) x * spinFactor q u a z (1 / 16) x := by
      rw [chain_eq_sum_matrix, map_sum, Finset.mul_sum]
      rfl

end

end QED.FourLoop.GroupV.Link
