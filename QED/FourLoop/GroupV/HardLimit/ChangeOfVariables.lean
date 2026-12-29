/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
import QED.DimReg.FormalTraceBase

/-!
# The change of variables of the hard limit, and the word without lines

* `scaledWord_eq_integral`: a word at the scale `τ` is the integral of `scaledIntegrand` over the
  lengths in the hard scale.
* `pauliRest_external_eq_zero`: the Pauli projection of `γ_μ` is zero.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open QED.DimReg.FormalTrace (letterTrace_cons letterTrace_nil con pairing joined)

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The change from the lengths to those in the hard scale: each hard line gives a factor `τ ^ 2`.
-/
private theorem integral_scaledLengths (S : Finset Photon) (v : PhotonWord) {τ : ℝ} (hτ : 0 < τ)
    (f : (Fin (lineCount v) → ℝ) → ℝ) :
    (∫ s in orth (Fin (lineCount v)), f s) =
      (∏ e : Fin (lineCount v), if IsHardLine S v e then τ ^ 2 else 1) *
        ∫ s in orth (Fin (lineCount v)), f (scaledLengths S v τ s) := by
  let μ : Fin (lineCount v) → ℤ := fun e => if IsHardLine S v e then 2 else 0
  have hpower (e : Fin (lineCount v)) :
      τ ^ μ e = (if IsHardLine S v e then τ ^ 2 else 1) := by
    by_cases he : IsHardLine S v e <;> simp [μ, he]
  have hlengths (s : Fin (lineCount v) → ℝ) :
      scaleEquiv μ hτ s = scaledLengths S v τ s := by
    funext e
    change τ ^ μ e * s e = scaledLengths S v τ s e
    rw [hpower e]
    by_cases he : IsHardLine S v e <;> simp [scaledLengths, he]
  conv_lhs => rw [← smul_map_scale μ hτ]
  rw [integral_smul_measure, integral_map_equiv,
    ENNReal.toReal_ofReal (zpow_pos hτ _).le, smul_eq_mul, ← prod_zpow_eq hτ.ne' μ]
  simp only [hlengths, hpower]

/-- **The change of variables**: a word at the scale `τ` as an integral over the lengths in the hard
scale. -/
theorem scaledWord_eq_integral (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (τ : ℝ) (hτ : τ > 0) :
    scaledWord S v d t F pr ki τ = ∫ s in orth (Fin (lineCount v)),
        scaledIntegrand S v d t F pr ki τ s := by
  unfold scaledWord wordIntegral scaledIntegrand
  simp only [integral_const_mul]
  rw [integral_scaledLengths S v hτ
    (fun s => gaussianWeight v d (rescaledTimes true S τ t) 1 s *
      traceMoment v d F pr ki (rescaledTimes true S τ t) 1 s)]
  simp only [mul_assoc]

/-- The word that is only the external vertex has no lines, and its Gaussian weight is `1`. -/
private theorem gaussianWeight_external (d z : ℝ) (t : Times)
    (s : Fin (lineCount ([.external] : PhotonWord)) → ℝ) :
    gaussianWeight ([.external] : PhotonWord) d t z s = 1 := by
  let : IsEmpty (Fin (lineCount ([.external] : PhotonWord))) := inferInstanceAs (IsEmpty (Fin 0))
  have htime : photonTime ([.external] : PhotonWord) t = 1 := by
    funext i
    simp [photonTime]
  simp [gaussianWeight, gram, htime, exponent, gramInv, source]

/-- For this word the mean of the trace is the trace of the outer factor with the vertex. -/
private theorem traceMoment_external (d z : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (s : Fin (lineCount ([.external] : PhotonWord)) → ℝ) :
    traceMoment ([.external] : PhotonWord) d F pr ki t z s = wordTrace d (fun x y : ℝ => -(x * y)) 1
      (F ++ [.site pr]) := by
  let : IsEmpty (Fin (lineCount ([.external] : PhotonWord))) := inferInstanceAs (IsEmpty (Fin 0))
  have hpairs : pairings (lineCount ([.external] : PhotonWord)) = {Equiv.refl _} := by
    change pairings 0 = {Equiv.refl (Fin 0)}
    ext σ
    simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ e => Fin.elim0 e⟩
  have hstring : wordFactors ([.external] : PhotonWord) pr ki t z s (Equiv.refl _) =
      [.site pr] := by
    simp [wordFactors, List.ofFn_succ, lineCount, pointFactors]
  unfold traceMoment
  rw [hpairs, Finset.sum_singleton, Fintype.prod_empty, one_mul, hstring]

/-- The trace of an outer factor with the letter `pr` of the external vertex. -/
private noncomputable def externalTrace (d : ℝ) (F : List (Factor ℝ)) (pr : Letter ℝ) : ℝ :=
  wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ [.site pr])

/-- The integral of this word is the trace, because there is no length to integrate. -/
private theorem wordIntegral_external (d z : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) :
    wordIntegral ([.external] : PhotonWord) d t z F pr ki = externalTrace d F pr := by
  have horth : orth (Fin 0) = univ := by
    ext s
    simp [mem_orth]
  simp only [wordIntegral, gaussianWeight_external, traceMoment_external, one_mul]
  change (-1 : ℝ) ^ 0 * (∫ _ in orth (Fin 0), externalTrace d F pr) = externalTrace d F pr
  rw [horth, Measure.restrict_univ, Measure.volume_pi_eq_dirac, integral_dirac]
  simp

/-- The four terms with a spatial index give `8 (d - 1) ^ 2`. -/
private theorem spatialSum_externalTrace (d : ℝ) :
    spatialSum (fun a =>
      (externalTrace d [restFactor, externalFactor, .site a, .site a] (.idx 0) -
        externalTrace d [restFactor, .site a, externalFactor, .site a] (.idx 0) -
        externalTrace d [.site a, externalFactor, .site a, restFactor] (.idx 0) +
            externalTrace d [.site a, .site a, externalFactor, restFactor] (.idx 0)) / 2) =
      8 * (d - 1) ^ 2 := by
  simp [spatialSum, externalTrace, restFactor, externalFactor, wordTrace,
      QED.DimReg.FormalTrace.expand,
    letterTrace_cons, letterTrace_nil, con, pairing, joined, Letter.put]
  ring

/-- The trace with `restFactor` on both sides of the vertex does not depend on the dimension. -/
private theorem externalTrace_restFactor (d : ℝ) :
    externalTrace d [restFactor, externalFactor, restFactor] (.idx 0) = -8 := by
  simp [externalTrace, restFactor, externalFactor, wordTrace, QED.DimReg.FormalTrace.expand,
    letterTrace_cons, letterTrace_nil, con, pairing, joined, Letter.put]
  ring

/-- **The Pauli projection of `γ_μ` is zero.** -/
theorem pauliRest_external_eq_zero (d : ℝ) (t : Times) :
    pauliRest ([.external] : PhotonWord) d t = 0 := by
  simp only [pauliRest, wordIntegral_external, spatialSum_externalTrace, externalTrace_restFactor]
  ring

/-- **The charge of the external vertex alone is one.** -/
theorem chargeReading_external_eq_one (d : ℝ) (t : Times) :
    chargeReading ([.external] : PhotonWord) d t = 1 := by
  norm_num [chargeReading, wordIntegral_external, externalTrace, restFactor, wordTrace,
    QED.DimReg.FormalTrace.expand, letterTrace_cons, letterTrace_nil, con, pairing, joined]

end

end QED.FourLoop.GroupV.Word

end
