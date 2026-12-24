/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeConst
public import QED.ChainProof.SetEThreeLimAlloc
import QED.ChainProof.SetEThreeContourValue
import QED.ChainProof.SetEThreeCov
import QED.ChainProof.SetEThreeDiffDiag
import QED.ChainProof.SetEThreeLimAllocA
import QED.ChainProof.SetEThreeLimAllocB
import QED.ChainProof.SetEThreeLimAllocC
import QED.ChainProof.SetEThreeLimAllocD
import QED.ChainProof.SetEThreeLimMinor

/-!
# The contour part of the ten families

`contourForm_of_parts`: `ContourForm P₀ f` from three statements about each of the five diagrams of
the family: a differentiable `ε → 0` limit near the rest pair, its covariance, and its projection as
a contour value. The same energies `β` serve for the five diagrams.

`contourForm`: `ContourForm P₀ f` for all ten families, without hypotheses.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel (Params)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Integration.Feynman (simplexPoint_mem_stdSimplex)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetEEnum QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtSmooth QED.ChainProof.SetEFixed
open QED.ChainProof.SetCPauli (clsVal)
open QED.ChainProof.SetCLink (ctParamsLevel)

namespace QED.ChainProof.SetEThree

/-- Admissible energies of the contour exist for every positive photon mass. -/
theorem exists_shiftThree {lam : ℝ} (h : 0 < lam) : ∃ β, ShiftThree lam β := by
  refine ⟨fun _ => min (lam / 2) (1 / 2), fun _ => ⟨by positivity, ?_⟩, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · have := min_le_right (lam / 2) (1 / 2)
    rw [Fin.sum_univ_three]
    linarith

/-- **`ContourForm` from the statements about the five diagrams.** -/
theorem contourForm_of_parts (P₀ : Params) (f : Fin 10)
    (hS : ∀ (P : Params) (Φ : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3))
      (D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)), 0 < Φ.mass Φ.openLine → 0 < P.mγ →
      P.mγ ≤ P.Λ → ∀ j, SmoothVertex (Φ.mass Φ.openLine) (valE P Φ D (seDiag f j) 0))
    (hC : ∀ (P : Params) (Φ : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3))
      (D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)), 0 < Φ.mass Φ.openLine → 0 < P.mγ →
      P.mγ ≤ P.Λ → ∀ j, CovFamily (Φ.mass Φ.openLine) (EntryLim (valE P Φ D (seDiag f j) 0)))
    (hV : ∀ (P : Params) (Φ : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3))
      (D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)), 0 < Φ.mass Φ.openLine → 0 < P.mγ →
      P.mγ ≤ P.Λ → ∀ β, ShiftThree (P.mγ / Φ.mass Φ.openLine) β → ∀ j A,
      (∀ᶠ x in 𝓝 (restMomentum (Φ.mass Φ.openLine), restMomentum (Φ.mass Φ.openLine)),
        EntryLim (valE P Φ D (seDiag f j) 0) x.1 x.2 (A x.1 x.2)) →
      ContourValue (L := 3) β (fun ℓ => linkProj (Φ.mass Φ.openLine) (linkIntegrand
          { ctParamsLevel P Φ D 0 with ε := 0 } (seDiag f j) (rowThree f j) (extThree f j)
            fun s => Φ.mass Φ.openLine • ℓ s))
        (((Φ.mass Φ.openLine : ℂ) ^ (4 * 3))⁻¹ * linkProj (Φ.mass Φ.openLine) A)) :
    ContourForm P₀ f := by
  intro M₁ M₂ c₁ c₂ mγ Λ _ _ _ _ hmγ hmΛ hm2 D P Φ
  have hm : 0 < P₀.m := by linarith
  obtain ⟨β, hβ⟩ := exists_shiftThree (div_pos hmγ hm)
  exact ⟨β, hβ, PauliValue.exists_sum hm fun j => PauliValue.of_smooth
    (hS P Φ D hm hmγ hmΛ.le j) (hC P Φ D hm hmγ hmΛ.le j) (hV P Φ D hm hmγ hmΛ.le β hβ j)⟩

/-- The allocation of the exponents, for all fifty diagrams. -/
theorem limAlloc (f : Fin 10) : ∀ j, LimAlloc f j := by
  fin_cases f
  exacts [limAlloc_f3a, limAlloc_f3b, limAlloc_f3c, limAlloc_f3d, limAlloc_f3e, limAlloc_f3f,
    limAlloc_f3g, limAlloc_f3h, limAlloc_f3i, limAlloc_f3j]

/-- **The contour part of set (e)**, for all ten families: the `ε → 0` limits of the diagrams, their
covariance, and their Pauli projection as a contour value. -/
theorem contourForm (P₀ : Params) (f : Fin 10) : ContourForm P₀ f := by
  refine contourForm_of_parts P₀ f (fun P Φ D hm hγ hΛ j => ?_) (fun P Φ D hm hγ hΛ j => ?_)
    fun P Φ D hm hγ hΛ β hβ j A hA => ?_ <;> obtain ⟨k, b, cls, hr, hc⟩ := limAlloc f j
  · have hp : Minkowski.dot (restMomentum (Φ.mass Φ.openLine)) (restMomentum (Φ.mass Φ.openLine)) =
        -Φ.mass Φ.openLine ^ 2 := by simp [restMomentum, Minkowski.dot_eq, pow_two]
    exact smoothVertex_seDiag f j b cls hr hc
      (c := (min (Φ.mass Φ.openLine) P.mγ / 2) ^ 2) (by positivity) P Φ D 0 fun x hx hU =>
        limV_ge f j (limMinor_sq_le f j) (by positivity)
          (by linarith [min_le_left (Φ.mass Φ.openLine) P.mγ])
          (by linarith [min_le_right (Φ.mass Φ.openLine) P.mγ]) hΛ hp hp (dot_rest_sub_rest _)
          (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU
  · exact covFamily_seDiag P Φ D 0 hm hγ hΛ f j b cls hr hc (limMinor_sq_le f j)
  · exact contourValue_seDiag P Φ D hm hΛ f j b cls hr hc hβ hA

end QED.ChainProof.SetEThree

end
