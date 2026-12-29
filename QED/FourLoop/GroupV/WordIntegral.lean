/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordMatrices
public import QED.FourLoop.GroupV.WordTraces
import QED.FourLoop.GroupV.WordWick

/-!
# The momentum integral of one word in four dimensions

`integral_word`: at `d = 4` the integral over the photon momenta of a word converges absolutely, and
its value is `wordIntegral`. This is `integral_traceSum` in coordinates in which the Minkowski
product is the ordinary one: the energy is multiplied by `-i`.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set Matrix
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.GroupV.Reference (ComplexMomentum PhotonMomenta shifted photonWeight)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Multiply the time component by minus the imaginary unit. -/
private def rotate (q : ComplexMomentum) (μ : Fin 4) : ℂ :=
  (if μ = 0 then -Complex.I else 1) * q μ

/-- The Minkowski product becomes the ordinary bilinear product. -/
private theorem dotV_rotate (a b : ComplexMomentum) :
    dotV a b = rotate a ⬝ᵥ rotate b := by
  unfold dotV dotProduct
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.sum_eq_single μ]
  · by_cases hμ : μ = 0
    · simp [Minkowski.metric, rotate, hμ]
      linear_combination -(a 0 * b 0) * Complex.I_mul_I
    · simp [Minkowski.metric, rotate, hμ]
  · intro ν _ hν
    simp [Minkowski.metric, Ne.symm hν]
  · simp

/-- Express the slash in the rotated coordinates of the Wick integral. -/
private theorem slash_rotate (q : ComplexMomentum) :
    slashV q = FormalTrace.slash euclideanGamma (rotate q) := by
  rw [factorMatrix_trace.2.1 q]
  unfold FormalTrace.slash
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Fin.cases ?_ (fun b => ?_) μ
  · simp [rotate]
  · simp [rotate]

/-- The direction of the external momentum in the rotated coordinates. -/
private def restAxis (μ : Fin 4) : ℝ := if μ = 0 then -1 else 0

/-- The slashed external momentum is `-gamma 0`. -/
private theorem externalSlash_rest :
    externalSlash euclideanGamma restAxis = -gamma 0 := by
  simp [externalSlash, FormalTrace.slash, restAxis, Fin.sum_univ_succ, Fin.succ_ne_zero,
    euclideanGamma, smul_smul]

/-- The matrices of the factors in four dimensions. -/
private theorem factorMatrix_eq (i : ℕ → Fin 4) :
    factorMatrix i = factorValue euclideanGamma restAxis i := by
  funext f
  rcases f with (_ | _) | _ <;> simp [factorMatrix, factorValue, externalSlash_rest]

/-- The matrices of the points in four dimensions. -/
private theorem pointMatrix_eq (i : ℕ → Fin 4) (pr ki : Letter ℝ) :
    pointMatrix i pr ki = pointValue euclideanGamma restAxis i pr ki := by
  funext p
  cases p <;> simp [pointMatrix, pointValue, pointFactors, ← factorMatrix_eq, factorMatrix]

/-- The rotated momenta of the photons at the reference. -/
private theorem rotate_extendMomenta {w : List Photon} (x : PhotonMomenta w) (i : Photon) :
    rotate (extendMomenta x i) = shiftedMomenta restAxis (fun _ => 1 / 16) x i := by
  funext μ
  by_cases hi : i ∈ w.toFinset
  · by_cases hμ : μ = 0
    · subst μ
      simp only [rotate, extendMomenta, shiftedMomenta, dite_eq_left hi, shifted, restAxis,
          ite_true]
      push_cast
      linear_combination -(x ⟨i, hi⟩ 0 : ℂ) * Complex.I_mul_I
    · simp [rotate, extendMomenta, shiftedMomenta, hi, shifted, restAxis, hμ]
  · simp [rotate, extendMomenta, shiftedMomenta, hi]

/-- The rotated momenta of the lines at the reference. -/
private theorem rotate_lineMomentum {w : List Photon} (v : List (Point 4)) (z : ℝ)
    (x : PhotonMomenta w) (e : ℕ) : rotate (lineMomentum v z (extendMomenta x) e) =
      momentumOnLine v restAxis z (shiftedMomenta restAxis (fun _ => 1 / 16) x) e := by
  funext μ
  have h : rotate (lineMomentum v z (extendMomenta x) e) μ = rotate (Pi.single 0 (z : ℂ)) μ -
      ∑ i ∈ photonsOver v e, rotate (extendMomenta x i) μ := by
    simp [rotate, lineMomentum, Finset.sum_apply, mul_sub, Finset.mul_sum]
  rw [h]
  simp only [rotate_extendMomenta, momentumOnLine, Pi.sub_apply, Finset.sum_apply]
  congr 1
  by_cases hμ : μ = 0 <;> simp [rotate, restAxis, hμ, mul_comm]

/-- **One word at `d = 4`**: the integral over the photon momenta converges absolutely and has the
value `wordIntegral`. `K` is the set of all indices that occur in the outer factor and at the
points; each occurs twice. -/
theorem integral_word :
    ∀ (T : Finset Photon) (w : List Photon) (v : List (Point 4)) (F : List (Factor ℝ)) (pr ki :
        Letter ℝ) (K : Finset ℕ),
  T.Nonempty → w.toFinset = T → IsCovered v → HasEnds T v → K ⊆ Finset.range 6 →
  (∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0) →
  ∀ t ∈ orth Photon, ∀ z : ℝ, |z - 1| < 1/32 →
  let g := fun x : PhotonMomenta w => photonWeight t w x * ∑ i : K → Fin 4,
    let i' := fun q => if h : q ∈ K then i ⟨q, h⟩ else 0
    ((F.map (factorMatrix i')).prod * wordMatrix v (fun e =>
        propagator (lineMomentum v z (extendMomenta x) e)) (pointMatrix i' pr ki)).trace
  Integrable g ∧ ∫ x, g x = (((∏ i ∈ T, t i) * wordIntegral v 4 t z F pr ki : ℝ) : ℂ) := by
  intro T w v F pr ki K _ hT hCovered hEnds hK hcount t ht z hz
  subst T
  have hu : restAxis ⬝ᵥ restAxis = 1 := by simp [dotProduct, restAxis]
  have htr : HasFormalTraces (Matrix.traceLinearMap (Fin 4) ℂ ℂ) euclideanGamma restAxis := by
    intro l K hl
    simp only [← factorMatrix_eq, Nat.cast_ofNat]
    exact factorMatrix_trace.2.2 l K hl
  have hb : ∀ e < lineCount v, |z - ∑ i ∈ photonsOver v e, (1 / 16 : ℝ)| < 1 := by
    intro e he
    have h1 : (1 : ℝ) ≤ (photonsOver v e).card := by exact_mod_cast (hCovered e he).card_pos
    have h4 : ((photonsOver v e).card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    rw [Finset.sum_const, nsmul_eq_mul, abs_lt]
    constructor <;> linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]
  have h := integral_traceSum (tr := Matrix.traceLinearMap (Fin 4) ℂ ℂ) hu htr F pr ki hEnds hK
    hcount ht hb
  have hline (x : PhotonMomenta w) (e : ℕ) : propagator (lineMomentum v z (extendMomenta x) e) =
      linePropagator euclideanGamma
        (momentumOnLine v restAxis z (shiftedMomenta restAxis (fun _ => 1 / 16) x) e) := by
    rw [propagator, linePropagator, dotV_rotate, sdUnitNumerator, slash_rotate, rotate_lineMomentum,
      add_comm (1 : ℂ)]
  have hphoton (x : PhotonMomenta w) : photonWeight t w x =
      photonGaussian t (shiftedMomenta restAxis (fun _ => 1 / 16) x) w.toFinset := by
    rw [photonGaussian, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← rotate_extendMomenta, ← dotV_rotate, extendMomenta, dite_eq_left i.2]
    norm_num
  simp only [hline, hphoton, factorMatrix_eq, pointMatrix_eq]
  simp only [Nat.cast_ofNat] at h
  exact h

end

end QED.FourLoop.GroupV.Word

end
