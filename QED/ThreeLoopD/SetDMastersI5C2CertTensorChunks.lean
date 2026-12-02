/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertChunks

/-!
# Bounded tensor arithmetic

Both upper-endpoint regularization and differentiation are list-linear.
A certified normalized sum may therefore be computed on consecutive
pieces and reassembled.
-/

public section

namespace QED.ThreeLoopD.I5C2TensorTerm

/-- Upper-endpoint extraction and radial expansion of the scalar factors. -/
@[expose] def regularToTensor (L : List I5C2OuterTerm) : List I5C2TensorTerm :=
  ofOuter (i5C2RegularOuter L)

/-- Terms of a derivative bucket before collection. -/
@[expose] def rawDerivative (a : I5C2ScaleLetter) (L : List I5C2TensorTerm) :
    List I5C2TensorTerm :=
  termsForLetter a (L.flatMap derivativeTerms)

theorem regularToTensor_append (L M : List I5C2OuterTerm) :
    regularToTensor (L ++ M) = regularToTensor L ++ regularToTensor M := by
  simp only [regularToTensor, ofOuter, i5C2RegularOuter, List.flatMap_append]

theorem rawDerivative_append (a : I5C2ScaleLetter) (L M : List I5C2TensorTerm) :
    rawDerivative a (L ++ M) = rawDerivative a L ++ rawDerivative a M := by
  simp only [rawDerivative, termsForLetter, List.flatMap_append, List.filter_append,
    List.map_append]

theorem eval_derivativeBucket_eq_raw (ρ : ℂ) (s : ℝ)
    (a : I5C2ScaleLetter) (L : List I5C2TensorTerm) :
    eval ρ s (derivativeBucket L a) = eval ρ s (rawDerivative a L) :=
  eval_normalize ρ s _

theorem eval_eq_of_source_split {α : Type} (f : List α → List I5C2TensorTerm)
    (hf : ∀ L M, f (L ++ M) = f L ++ f M) (L : List α) (A B : List I5C2TensorTerm)
    (k : ℕ) (ρ : ℂ) (s : ℝ) (hA : eval ρ s (f (L.take k)) = eval ρ s A)
    (hB : eval ρ s (f (L.drop k)) = eval ρ s B) :
    eval ρ s (f L) = eval ρ s (A ++ B) := by
  calc
    _ = eval ρ s (f (L.take k ++ L.drop k)) :=
      congrArg (fun M => eval ρ s (f M)) (List.take_append_drop k L).symm
    _ = _ := by rw [hf, eval_append, eval_append, hA, hB]

end QED.ThreeLoopD.I5C2TensorTerm
