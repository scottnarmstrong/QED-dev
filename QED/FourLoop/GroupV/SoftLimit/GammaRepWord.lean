/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.GammaRep
public import QED.FourLoop.GroupV.WordWick
import QED.FourLoop.GroupV.SoftLimit.GammaRepTrace

/-!
# A word as a momentum integral in every even dimension

`integral_wordMatrix_eq_wordIntegral`: the parametric integral of a word is, in every even
dimension, the integral over the photon momenta of the trace of its propagators and vertices. This
is `integral_traceSum` for the matrices of a `GammaRep`.
-/

@[expose] public section

open QED QED.WickModel QED.DimReg MeasureTheory QED.FourLoop.GroupV.Word QED.DimReg.FormalTrace
open scoped Classical
open QED.DimReg.DilVal (orth)

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

variable {D : ℕ} [NeZero D]

/-- The momentum of a photon: a real vector with an imaginary shift of the energy. A photon that is
not in `T` has the momentum zero. -/
def shiftedMomentum (T : Finset Photon) (b : Photon → ℝ) (x : T → Fin D → ℝ) (i : Photon) :
    Fin D → ℂ := fun μ =>
  if h : i ∈ T then x ⟨i, h⟩ μ + (if μ = 0 then Complex.I * b i else 0) else 0

/-- The momentum of line `e`: the external momentum `i e₀` minus the momenta of the photons over the
line. -/
def gapMomentum (v : List (Point 4)) (ξ : Photon → Fin D → ℂ) (e : ℕ) : Fin D → ℂ := fun μ =>
  (if μ = 0 then Complex.I else 0) - ∑ i ∈ photonsOver v e, ξ i μ

/-- The direction of the energy. -/
private def energyAxis (μ : Fin D) : ℝ := if μ = 0 then 1 else 0

/-- The momenta of the photons in the notation for any external momentum. -/
private theorem shiftedMomentum_eq (T : Finset Photon) (b : Photon → ℝ) (x : T → Fin D → ℝ) :
    shiftedMomentum T b x = shiftedMomenta energyAxis b x := by
  funext i μ
  by_cases hi : i ∈ T <;> by_cases hμ : μ = 0 <;>
    simp [shiftedMomentum, shiftedMomenta, energyAxis, hi, hμ, mul_comm]

/-- The momenta of the lines in the notation for any external momentum. -/
private theorem gapMomentum_eq (v : List (Point 4)) (ξ : Photon → Fin D → ℂ) (e : ℕ) :
    gapMomentum v ξ e = momentumOnLine v energyAxis 1 ξ e := by
  funext μ
  by_cases hμ : μ = 0 <;> simp [gapMomentum, momentumOnLine, energyAxis, hμ, Finset.sum_apply]

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (R : GammaRep D 𝔄)

/-- The matrices of the factors in the notation for any external momentum. -/
private theorem factor_eq (i : ℕ → Fin D) : R.factor i = factorValue R.gamma energyAxis i := by
  have h : externalSlash R.gamma energyAxis = Complex.I • R.gamma 0 := by
    simp [externalSlash, FormalTrace.slash, energyAxis, apply_ite, ite_smul]
  funext f
  rcases f with (_ | _) | _ <;> simp [GammaRep.factor, factorValue, h, mul_smul]

/-- The matrices of the points in the notation for any external momentum. -/
private theorem vertex_eq (i : ℕ → Fin D) (pr ki : Letter ℝ) :
    R.vertex i pr ki = pointValue R.gamma energyAxis i pr ki := by
  funext p
  cases p <;> simp [GammaRep.vertex, pointValue, pointFactors, ← factor_eq, GammaRep.factor]

omit [NeZero D] in
/-- The propagators in the notation for any external momentum. -/
private theorem propagator_eq (q : Fin D → ℂ) : R.propagator q = linePropagator R.gamma q := by
  rw [GammaRep.propagator, linePropagator, GammaRep.sqNorm_eq_dotProduct]
  rfl

/-- **A word is a momentum integral in every even dimension.** The integral over the photon momenta
converges absolutely, for every imaginary shift of the energies between `0` and `1 / 16`. `K` is the
set of all indices that occur in the outer factor and at the points; each occurs twice. -/
theorem integral_wordMatrix_eq_wordIntegral (hD : Even D) {T : Finset Photon} {v : List (Point 4)}
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) {K : Finset ℕ} (hCovered : IsCovered v)
    (hEnds : HasEnds T v) (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0)
    {t : Times} (ht : t ∈ orth Photon) {b : Photon → ℝ} (hb : ∀ i ∈ T, 0 < b i ∧ b i ≤ 1 / 16) :
    let g := fun x : T → Fin D → ℝ => photonGaussian t (shiftedMomentum T b x) T *
      ∑ i : K → Fin D, R.trace ((F.map (R.factor (extendIndices i))).prod *
        wordMatrix v (fun e => R.propagator (gapMomentum v (shiftedMomentum T b x) e))
          (R.vertex (extendIndices i) pr ki))
    Integrable g ∧ ∫ x, g x = (((∏ i ∈ T, t i) * wordIntegral v D t 1 F pr ki : ℝ) : ℂ) := by
  have hu : (energyAxis : Fin D → ℝ) ⬝ᵥ energyAxis = 1 := by simp [dotProduct, energyAxis]
  have htr : HasFormalTraces R.trace R.gamma energyAxis := by
    intro l K hl
    simp only [← factor_eq]
    exact R.sum_trace_eq_wordTrace hD l K hl
  have hsum : ∀ e < lineCount v, |1 - ∑ i ∈ photonsOver v e, b i| < 1 := by
    intro e he
    have hsub : photonsOver v e ⊆ T := photonsOver_subset hEnds e
    have h0 : 0 < ∑ i ∈ photonsOver v e, b i :=
      Finset.sum_pos (fun i hi => (hb i (hsub hi)).1) (hCovered e he)
    have h1 : ∑ i ∈ photonsOver v e, b i ≤ (photonsOver v e).card * (1 / 16 : ℝ) := by
      simpa using Finset.sum_le_card_nsmul _ _ _ fun i hi => (hb i (hsub hi)).2
    have h4 : ((photonsOver v e).card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    rw [abs_lt]
    constructor <;> linarith
  simp only [shiftedMomentum_eq, gapMomentum_eq, factor_eq, vertex_eq, propagator_eq]
  exact integral_traceSum hu htr F pr ki hEnds hK hcount ht hsum

end

end QED.FourLoop.GroupV.SoftLimit

end
