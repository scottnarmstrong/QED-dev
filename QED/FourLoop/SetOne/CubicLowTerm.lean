/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCMainBKKTerm.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCMainBKKTerm
public import QED.FourLoop.SetOne.CubicLowData

/-!
# Fixed positive spectral mass in the longitudinal dispersion argument
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open Complex MeasureTheory Set Filter Topology
open QED.WickModel (Params vacuumPolarizationFeynmanMass)

open QED.ChainProof.SetCMainB
open QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration
open QED.TwoLoop.Bridge (IsLoopPoly isLoopAffine_lineMomentum)
open QED.TwoLoop.ClassIntegrable (RefinedBoundMat)
open QED.Integration.TwoLoop (lineDenom lineMomentum IntNoSubdivergenceRefined
  NoSubdivergenceRefined RefinedBound noSubdivergenceRefined_castLoopMatrix_iff
  refinedBound_lineMomentum)
section Terms

variable (i : Fin 12) (R : Params) (p p' : Fin 4 → ℝ) (t : ℝ)
variable {i R p p' t} (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ)
  (hp : Minkowski.dot p p = -R.m ^ 2) (hp' : Minkowski.dot p' p' = -R.m ^ 2)
  (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (ht : 0 < t) {w : ℝ → ℂ}
  (hw : IntegrableOn w (Ioo 0 1))
include hm hγ hγΛ hp hp' hq ht hw
theorem kkVal_kkTPos {k : ℕ} (hk : 7 ≤ k) {ι : Fin (k + 1) → Fin 10} {S : Finset (Fin 10)}
    (hok : KKOk i ι S) {F : (Fin 2 → Fin 4 → ℝ) → ℂ} (hP : IsLoopPoly 2 4 F)
    (hB : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ)) S 4 F) :
    KKVal w (kkT i R p p' t ι F) := by
  obtain ⟨hcrit, hι, hS, hσS, ⟨j₀, hj₀⟩, hcard⟩ := hok
  obtain ⟨Qq, hQ⟩ := hP.exists_loopQuartic
  set μ₀ := min (min R.mγ R.m) t with hμ₀def
  have hμ₀ : 0 < μ₀ := lt_min (lt_min hγ hm) ht
  have hcrit' : NoSubdivergenceRefined 2 (Finset.univ.filter fun a => ι a ∈ S)
      (fun a => unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ) (ι a)) := by
    rw [unitMMatrix_comp_eq]
    exact (noSubdivergenceRefined_castLoopMatrix_iff 2 _ _).mpr hcrit
  have hB' := RefinedBound.comp_filter ι hι hS (hQ ▸ hB)
  have hj₀E : j₀ ∉ Finset.univ.filter fun a => ι a ∈ S := by simp [hj₀, hσS]
  have hge : ∀ q, μ₀ ≤ dkMasses R q := fun q => ((min_le_left _ t).trans (kkT_ge hγΛ _))
  have hV := kkT_VPos hm hγ hγΛ ht hp hp' hq hj₀
  have hkx : Continuous fun x : ℝ => √(x * (1 - x)) := by fun_prop
  have hkx01 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < √(x * (1 - x)) ∧ √(x * (1 - x)) ≤ 1 := fun x hx =>
    ⟨Real.sqrt_pos.2 (QED.TwoLoop.VPHalfAtAssembly.mem_Ioo_mul_pos hx),
      (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2] : x * (1 - x) ≤ 1)).trans_eq Real.sqrt_one⟩
  have hK := kkVal_kkInt (j₀ := j₀) hk hcrit' hB' hcard hj₀E hμ₀ (unitConst_pos hm hμ₀)
    unitConst_le_sq (by rw [hj₀]; exact hge _) hV hkx hkx01
    (min_le_right _ _) hw
  refine hK.congr fun ε _ x hx ℓ => ?_
  have hKk : kkK (fun a => unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ) (ι a))
      (fun a => unitMMomenta (repBClass i) (repBSlot i) ![1, 1] p p' (ι a)) j₀ ℓ =
      Minkowski.dot (elemMom (repBClass i) (repBSlot i) p p' ℓ)
        (elemMom (repBClass i) (repBSlot i) p p' ℓ) := by
    show Minkowski.dot (lineMomentum _ _ (ι j₀) ℓ) (lineMomentum _ _ (ι j₀) ℓ) = _
    rw [hj₀, lineMomentum_unit_of_mLine _ _ p p' (mLine_mEmb _)]
  rw [kkInt_eq, hQ, hKk, Real.sq_sqrt (QED.TwoLoop.VPHalfAtAssembly.mem_Ioo_mul_pos hx).le]
  unfold kkT kkDen kkSpec vacuumPolarizationFeynmanMass
  rw [add_comm (x * (1 - x) * _) (t ^ 2)]

end Terms

end QED.ChainPilot.Cubic.Long
end
