/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamFactorized
public import QED.ChainProof.SetDWardParamRows
import QED.ChainProof.SetDWardParamWordGap
import QED.ChainProof.SetDWardParamCertificates

/-! # The regulator limit for the first numerator-derivative word -/

public section

open Complex Filter MvPolynomial
open scoped Topology
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint_mem_stdSimplex)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetDNest
open QED.TwoLoop.Bridge (electronNumerator electronNumerator_apply)

namespace QED.ChainProof.SetDWard

/-- An entry of the electron numerator as a polynomial of its line momentum. -/
@[expose] noncomputable def sdElectronPoly (m : ℝ) (r s : Fin 4) :
    MvPolynomial (Fin 4) ℂ :=
  C (if r = s then (m : ℂ) else 0) -
    ∑ μ, ∑ ν, C ((Minkowski.metric μ ν : ℝ) : ℂ) * X ν * C (Dirac.gamma μ r s)

theorem sd_electronPoly_eval (m : ℝ) (r s : Fin 4) (k : Fin 4 → ℝ) :
    eval (fun μ => (k μ : ℂ)) (sdElectronPoly m r s) = electronNumerator m k r s := by
  simp only [sdElectronPoly, map_sub, eval_C, map_sum, map_mul, eval_X, electronNumerator_apply]

theorem sd_electronPoly_degree (m : ℝ) (r s : Fin 4) :
    (sdElectronPoly m r s).totalDegree ≤ 1 := by
  unfold sdElectronPoly
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, add_zero]
  exact (totalDegree_mul _ _).trans (by simp)

/-- The first ordering with photon flow c,a,b and the numerator of the post-gap line
differentiated. The third inner slot is the post-gap line. -/
@[expose] noncomputable def sdPilotFactors (m M : ℝ) (v : Fin 4 → ℝ)
    (rs : Fin 9 → Fin 4 × Fin 4) : Fin 9 → MvPolynomial (Fin 4) ℂ :=
  let E (i : Fin 9) := sdElectronPoly (if i = 3 ∨ i = 4 then m else M) (rs i).1 (rs i).2
  ![1, 1, 1, E 3, E 4, E 5, E 6, C (-Dirac.slash v (rs 7).1 (rs 7).2), E 8]

/-- The regulator-free Feynman value of the first differentiated word. -/
@[expose] noncomputable def sdPilotValue (γ : Fin 3 → ℝ) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) : ℂ :=
  pvL (sdParamAlpha false 0) (sdParamOffsets 0 p q) (sdParamMasses γ m M)
    (sdProductPoly (sdParamAlpha false 0) (sdParamOffsets 0 p q) (sdPilotFactors m M v rs) K)

/-- P2 applied end to end to the first differentiated word at equal external energies
sufficiently near the rest mass. All simplex and loop integrability estimates are internal. -/
theorem sd_tendsto_first_numeratorWord (γ : Fin 3 → ℝ) (m M b E : ℝ)
    (p q v : Fin 4 → ℝ) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hE : E ^ 2 ≤ m ^ 2 + min (m ^ 2) b / 8) (hp : p 0 = E) (hq : q 0 = 0) :
    Tendsto (fun ε : ℝ => QED.TwoLoop.jointEnergyFirstIntegral 3 fun ℓ =>
      K * (∏ i : Fin 9, let k := lineMomentum (sdParamAlpha false 0) (sdParamOffsets 0 p q) i ℓ
        if i = 3 ∨ i = 4 then electronNumerator m k (rs i).1 (rs i).2
        else if i = 7 then -Dirac.slash v (rs i).1 (rs i).2
        else if i = 5 ∨ i = 6 ∨ i = 8 then electronNumerator M k (rs i).1 (rs i).2
        else 1) *
        ∏ i, (lineDenom (sdParamAlpha false 0) (sdParamOffsets 0 p q)
          (sdParamMasses γ m M) ε i ℓ)⁻¹)
        (𝓝[>] 0) (𝓝 (sdPilotValue γ m M p q v rs K)) := by
  let d : Fin 9 → ℕ := ![0, 0, 0, 1, 1, 1, 1, 0, 1]
  have hr (i : Fin 9) : sdParamRows false 0 i = sdWardRows false (sdParamClass 0 i) ∨
      sdParamRows false 0 i = -sdWardRows false (sdParamClass 0 i) := by
    unfold sdParamRows
    split <;> simp
  have hd (i : Fin 9) : (sdPilotFactors m M v rs i).totalDegree ≤ d i := by
    fin_cases i <;>
      first | exact sd_electronPoly_degree _ _ _ | exact (totalDegree_C _).le
  have hmerge : mergeE (sdParamClass 0) (fun i => 2 - d i) =
      sdParamBase + sdWardAdd 0 1 + sdWardAdd 0 1 := by
    funext j
    fin_cases j <;> rfl
  have hCrit : BasisCrit (sdWardRows false)
      (fun x => mergeE (sdParamClass 0) (fun i => 2 - d i) x * 3) 13 := by
    rw [hmerge]
    exact sd_paramBasis_derivative false 0 0
  have hD (i : Fin 9) : d i ≤ 2 := by fin_cases i <;> decide +kernel
  have hdSum : (∑ i, d i) + 12 < 2 * (8 + 1) := by decide +kernel
  have hL := (sd_factorizedWord_limit_and_integrable (n := 8)
    (sdParamRows false 0) (sdWardRows false)
    (sdParamClass 0) hr (sdParamOffsets 0 p q) (sdParamMasses γ m M)
    (sdPilotFactors m M v rs) K d hd hD hdSum hCrit (sd_paramAlpha_span false 0)
    (show 0 < min (m ^ 2) b / 8 by positivity) (fun x hx hU =>
      sd_paramWord_gap_of_small_energy false 0 γ m M b E p q hm hb hγ hM hE hp hq _
        (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU)).2
  unfold sdPilotValue
  simp only [sd_productPoly_eval_real] at hL
  refine hL.congr' (Eventually.of_forall fun ε => ?_)
  apply congrArg (QED.TwoLoop.jointEnergyFirstIntegral 3)
  funext ℓ
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i <;> simp [sdPilotFactors, sd_electronPoly_eval]
  all_goals rfl

end QED.ChainProof.SetDWard

end
