/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCMainBKKData.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCMainBKKData

/-!
# The longitudinal unit with a smaller auxiliary spectral mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open Complex MeasureTheory Set Filter Topology
open scoped Real
open QED.WickModel (Params vacuumPolarizationFeynmanMass)

open QED.ChainProof.SetCMainB
open QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.TwoLoop.Bridge (IsLoopPoly)
open QED.Integration.TwoLoop (symanzikU symanzikV LoopQuartic NoSubdivergenceRefined
  RefinedBound lineDenom lineMomentum noSubdivergenceRefined_castLoopMatrix_iff)
open QED.Integration.Feynman (simplexSet)
section Terms

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} {k : ℕ} {ι : Fin (k + 1) → Fin 10}
  {S : Finset (Fin 10)}
theorem kkT_VPos (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ)
    (ht : 0 < t) (hp : Minkowski.dot p p = -R.m ^ 2) (hp' : Minkowski.dot p' p' = -R.m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) {j₀ : Fin (k + 1)}
    (hj₀ : ι j₀ = mEmb 2 (repBSlot i)) :
    ∀ a : ℝ, min (min R.mγ R.m) t ≤ a → ∀ z : Fin (k + 1) → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 →
      symanzikU (fun a => unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ) (ι a)) z
        ≠ 0 →
      unitConst R.m (min (min R.mγ R.m) t) ≤ symanzikV
        (fun a => unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ) (ι a))
        (fun a => unitMMomenta (repBClass i) (repBSlot i) ![1, 1] p p' (ι a))
        (Function.update (fun a => dkMasses R (ι a)) j₀ a) z := by
  have hμ₀ : 0 < min (min R.mγ R.m) t := lt_min (lt_min hγ hm) ht
  have sq : ∀ {x : ℝ}, min (min R.mγ R.m) t ≤ x → min (min R.mγ R.m) t ^ 2 ≤ x ^ 2 := fun h =>
    pow_le_pow_left₀ hμ₀.le h 2
  intro a ha z hz hz1 hU
  exact QED.Integration.TwoLoop.le_symanzikV_comp_of (σ := ι)
    (fun _ hw hw1 hUw => symanzikV_unitM_ge (repBClass_mem i) (four_le_repBSlot i) hμ₀
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (extraGe_two le_rfl) hp hp' hq hw hw1 hUw)
    (fun b => by
      by_cases hb : b = j₀
      · subst hb
        rw [Function.update_self, hj₀, unitMMasses_mEmb_photon _ _ (four_le_repBSlot i)]
        exact sq ha
      · rw [Function.update_of_ne hb]
        rcases unitMMasses_cmp R (min (min R.mγ R.m) t) (ι b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1]; exact sq ((min_le_left _ t).trans (kkT_ge hγΛ _))) hz hz1 hU

/-- **The doubled unit along `ι` at the parameter `x`**: the parametric data of a term. -/
noncomputable def kkDataTPos (hk : 7 ≤ k) (hok : KKOk i ι S) (hm : 0 < R.m) (hγ : 0 < R.mγ)
    (hγΛ : R.mγ ≤ R.Λ) (p p' : Fin 4 → ℝ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ParamData :=
  kkData (j₀ := kkJ hok) hk (kkT_crit hok) (lt_min (lt_min hγ hm) ht) (unitConst_pos hm (lt_min (lt_min hγ hm) ht))
    ((min_le_left _ t).trans (kkT_ge hγΛ _)) (kkT_VPos hm hγ hγΛ ht hp hp' hq (kkJ_spec hok)) unitConst_le_sq
    (kkScale_mem hx).1 (kkScale_mem hx).2 (min_le_right _ _)
/-- **The pointwise limit of a term is the parametric value of its numerator** on the doubled
unit. -/
theorem isParamValue_kkLimX_kkTPos (hk : 7 ≤ k) (hok : KKOk i ι S) (hm : 0 < R.m) (hγ : 0 < R.mγ)
    (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {F : (Fin 2 → Fin 4 → ℝ) → ℂ}
    (hP : IsLoopPoly 2 4 F)
    (hB : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ)) S 4 F) :
    IsParamValue (kkDataTPos hk hok hm hγ hγΛ p p' hp hp' hq ht hx) F
      (kkLimX (kkT i R p p' t ι F) x) := by
  obtain ⟨Qq, hQ⟩ := hP.exists_loopQuartic
  have hB' := RefinedBound.comp_filter ι hok.2.1 hok.2.2.1 (hQ ▸ hB)
  have h := isParamValue_kkData (j₀ := kkJ hok) (Q := Qq) hk (kkT_crit hok) hB' (lt_min (lt_min hγ hm) ht)
    (unitConst_pos hm (lt_min (lt_min hγ hm) ht)) ((min_le_left _ t).trans (kkT_ge hγΛ _)) (kkT_VPos hm hγ hγΛ ht hp hp' hq (kkJ_spec hok))
    unitConst_le_sq (kkScale_mem hx).1 (kkScale_mem hx).2 (min_le_right _ _)
  rw [hQ] at h
  have e : kkLimX (kkT i R p p' t ι F) x = limUnder (𝓝[>] (0 : ℝ)) fun ε =>
      QED.TwoLoop.jointEnergyFirstIntegral 2
        (kkInt (fun a => unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ) (ι a))
          (fun a => unitMMomenta (repBClass i) (repBSlot i) ![1, 1] p p' (ι a)) (kkJ hok) Qq
          (fun a => dkMasses R (ι a)) √(x * (1 - x)) t ε) := by
    unfold kkLimX
    congr 1
    funext ε
    rw [funext (kkT_eq_kkInt (kkJ_spec hok) hQ hx ε)]
  rw [e]
  exact h

end Terms

end QED.ChainPilot.Cubic.Long
end
