/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.GammaRep
import QED.DimReg.FormalTraceMatrix
import Mathlib.Data.List.FinRange

/-!
# The formal trace is the trace of the gamma matrices

`GammaRep.sum_trace_eq_wordTrace`: in an even dimension the traces of a product of gamma matrices,
summed over the values of the paired indices, are the formal trace.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop.GroupV.Word QED.DimReg.FormalTrace
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit.GammaRep

noncomputable section

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (R : GammaRep D 𝔄)

/-- The external vector has its only possible nonzero coefficient in direction zero. -/
private def externalCoeffs (x : ℝ) : Fin D → ℂ := Pi.single 0 ((x : ℂ) * Complex.I)

/-- Slashing the external vector gives the coefficient of the zeroth generator. -/
private theorem external_slash (x : ℝ) :
    QED.DimReg.FormalTrace.slash R.gamma (externalCoeffs x) = ((x : ℂ) * Complex.I) • R.gamma 0 :=
        by
  simp [QED.DimReg.FormalTrace.slash, externalCoeffs, Pi.single_apply]

/-- The formal bilinear pairing of two external vectors contributes the imaginary-unit square. -/
private theorem external_dot (x y : ℝ) :
    dot (externalCoeffs (D := D) x) (externalCoeffs y) = ((-(x * y) : ℝ) : ℂ) := by
  unfold dot
  rw [Finset.sum_eq_single 0]
  · simp only [externalCoeffs, Pi.single_eq_same, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [mul_mul_mul_comm, Complex.I_mul_I, mul_neg_one]
  · intro μ _ hμ
    simp [externalCoeffs, hμ]
  · simp

/-- A site factor is the formal value of its corresponding letter. -/
private theorem fac_site_eq (i : ℕ → Fin D) (z : Letter ℝ) :
    R.factor i (.site z) = letterVal R.gamma externalCoeffs i z := by
  cases z with
  | vec x => exact (external_slash R x).symm
  | idx q => rfl

/-- Expanding propagators expresses the linear evaluation of the factor product via `ev`. -/
private theorem fac_trace_eq_ev (i : ℕ → Fin D) (φ : 𝔄 →ₗ[ℂ] ℂ) (l : List (Factor ℝ)) :
    φ (l.map (R.factor i)).prod =
      ev (fun m => φ (m.map (letterVal R.gamma externalCoeffs i)).prod) 1 l := by
  induction l generalizing φ with
  | nil => rw [ev_nil]; rfl
  | cons z l ih =>
    have h (a : 𝔄) : φ (a * (l.map (R.factor i)).prod) =
        ev (fun m => φ (a * (m.map (letterVal R.gamma externalCoeffs i)).prod)) 1 l :=
      ih (φ ∘ₗ LinearMap.mulLeft ℂ a)
    rw [List.map_cons, List.prod_cons]
    cases z with
    | site z =>
      rw [ev_site, fac_site_eq, h]
      simp only [List.map_cons, List.prod_cons]
    | prop x =>
      change φ ((1 - R.factor i (.site (.vec x))) * (l.map (R.factor i)).prod) = _
      rw [ev_prop, fac_site_eq, h]
      simp only [List.map_cons, List.prod_cons, sub_mul, one_mul, map_sub]

/-- **The formal trace is the trace of the matrices**, summed over the values of the indices, in an
even dimension. -/
theorem sum_trace_eq_wordTrace (hD : Even D) (l : List (Factor ℝ)) (K : Finset ℕ)
    (hK : ∀ q, countF q l = if q ∈ K then 2 else 0) :
    ∑ i : K → Fin D, R.trace ((l.map (R.factor fun q => if h : q ∈ K then i ⟨q, h⟩ else 0)).prod) =
      ((wordTrace (D : ℝ) (fun x y : ℝ => -(x * y)) 1 l : ℝ) : ℂ) := by
  change _ = Complex.ofRealHom (wordTrace (D : ℝ) (fun x y : ℝ => -(x * y)) 1 l)
  refine (Finset.sum_congr rfl fun i _ => fac_trace_eq_ev R _ R.trace l).trans ?_
  rw [map_wordTrace Complex.ofRealHom, map_one, map_natCast, wordTrace_eq_ev, ← ev_sum]
  refine ev_congr (R := ℂ) fun m hm => ?_
  have hmK (q : ℕ) : QED.DimReg.FormalTrace.count q m = if q ∈ K then 2 else 0 :=
    (hm q).trans (hK q)
  simpa only [Fintype.card_fin, Complex.ofRealHom_eq_coe, external_dot] using
    (sum_eq_letterTrace R.trace_mul_comm R.trace_one R.gamma_mul_add_mul (R.trace_slash_of_odd hD)
        externalCoeffs 0 K m hmK)

end

end QED.FourLoop.GroupV.SoftLimit.GammaRep

end
