/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.SetDPauliFixed
public import QED.ChainProof.SetAPauliLink
import QED.ChainProof.SetAPauliFinal
import QED.ChainProof.SetDPauliVertex

/-! # The regulator-free set (d) model vertex in derivative form -/

public section

open Complex Matrix Filter Set
open scoped Topology
open QED.WickModel (Params IsOnePI)
open QED.ChainProof.SetDNest
open QED.ChainProof.RegLink
open QED.ChainProof.SetAPauli (RegCt SetAAdm)
open QED.TwoLoop

namespace QED.ChainProof.SetDWard

private theorem sd_regFlavour_sum (P₀ : Params) (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (K : ℝ → ℂ) :
    let Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ
    (∑ f, (Φ.coeff f : ℂ) * K (Φ.mass f)) =
      K P₀.m + (c₁ : ℂ) * K M₁ + (c₂ : ℂ) * K M₂ := by
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_empty, add_zero, Fin.sum_univ_three]
  change (1 : ℂ) * K P₀.m + (c₁ : ℂ) * K M₁ + (c₂ : ℂ) * K M₂ = _
  rw [one_mul]

private theorem sd_familyVertex_ward_eq (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F)
    (hH : SetALink.IntHypA P Φ D rep) (p' p : Fin 4 → ℝ) (ρ α β : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p ρ α β =
      (-(1 / I)) *
        (-(∑ μ, (Minkowski.lower (p' - p) μ : ℂ) *
          jointEnergyFirstIntegral 3
            (sdModelDerivative P Φ p (p' - p) (sdRaisedDirection ρ) α β (Dirac.gamma μ))) +
        ((P.ε : ℂ) * I) * jointEnergyFirstIntegral 3
          (sdModelRemainder P Φ p (p' - p) (sdRaisedDirection ρ) α β)) := by
  rw [SetDPauli.familyVertex_setD_eq_classes, Matrix.of_apply,
    ← sd_summedWard_regulated P Φ D rep hH p' p α β ρ]
  simp only [SetDPauli.fermionSign_repSD, Int.cast_neg, Int.cast_one, one_mul,
    Finset.sum_neg_distrib, mul_neg, neg_mul]

private theorem sd_parametric_vertex_is_limit (P₀ : Params)
    (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (D : RegCt) (hAdm : SetAAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D)
    (p' p : Fin 4 → ℝ) (hpq : IsPairQ P₀.m p' p) :
    SetDPauli.setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D p' p
        (fun ρ => ∑ μ, (-(Minkowski.lower (p' - p) μ : ℂ)) •
          (sdSoftTensor P₀.e P₀.m mγ Λ P₀.m p' p +
            (c₁ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₁ p' p +
            (c₂ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₂ p' p) μ ρ) := by
  intro ρ α β
  let P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
  let Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ
  let q := p' - p
  let v := sdRaisedDirection ρ
  have hm : 0 < P₀.m := by linarith [hAdm.2.2.2.2.1, hAdm.2.2.2.2.2.2.2.1]
  have hM (f) : 0 < Φ.mass f := hm.trans_le (SetAPauliFinal.mass_floor_setA hAdm f)
  have hγ : 0 < P.mγ := hAdm.2.2.2.2.1
  have hΛ : P.mγ ≤ P.Λ := hAdm.2.2.2.2.2.2.1.le
  have ho : Φ.mass Φ.openLine = P₀.m := rfl
  have hq : 0 ≤ Minkowski.dot q q := hpq.2.2.2.2.le
  have hd (μ : Fin 4) := sd_modelDerivative_limit P Φ p' p v α β (Dirac.gamma μ)
    (by simpa only [ho] using hm) hγ hΛ hM (by simpa only [ho] using hpq.1)
    (by simpa only [ho] using hpq.2.1) hq
  have hr := sd_modelRemainder_regulator_limit_zero P Φ p' p v α β
    (by simpa only [ho] using hm) hγ hΛ hM (by simpa only [ho] using hpq.1)
    (by simpa only [ho] using hpq.2.1) hq
  let Q (μ : Fin 4) := sdModelNorm P * ∑ f, (Φ.coeff f : ℂ) *
    sdParamFlavourDerivative P.mγ P.Λ P₀.m (Φ.mass f) p q v α β (Dirac.gamma μ)
  have hx : Tendsto (fun ε : ℝ =>
      ∑ μ, (Minkowski.lower q μ : ℂ) * jointEnergyFirstIntegral 3
        (sdModelDerivative {P with ε := ε} Φ p q v α β (Dirac.gamma μ))) (𝓝[>] 0)
      (𝓝 (∑ μ, (Minkowski.lower q μ : ℂ) * Q μ)) := by
    refine tendsto_finsetSum Finset.univ fun μ _ => ?_
    simpa only [Q, ho] using (hd μ).const_mul (Minkowski.lower q μ : ℂ)
  have hlim := (hx.neg.add hr).const_mul (-(1 / I))
  have hv : (∑ μ, (-(Minkowski.lower (p' - p) μ : ℂ)) •
      (sdSoftTensor P₀.e P₀.m mγ Λ P₀.m p' p +
        (c₁ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₁ p' p +
        (c₂ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₂ p' p) μ ρ) α β =
      (-(1 / I)) * (-(∑ μ, (Minkowski.lower q μ : ℂ) * Q μ) + 0) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, sdSoftTensor, Matrix.of_apply, add_zero, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hf := sd_regFlavour_sum P₀ M₁ M₂ c₁ c₂ mγ Λ fun M =>
      sdParamFlavourDerivative P.mγ P.Λ P₀.m M p q v α β (Dirac.gamma μ)
    dsimp only at hf
    have hQ : Q μ = sdModelNorm P * _ := congrArg (sdModelNorm P * ·) hf
    rw [hQ]
    dsimp only [sdSoftVertexNorm, sdModelNorm, P, q, v]
    ring
  change Tendsto (fun ε : ℝ =>
    Graded.familyVertex {P with ε := ε} Φ D
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p ρ α β) (𝓝[>] 0) _
  rw [← hv] at hlim
  refine hlim.congr' ?_
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hε] with ε hε
  have hH : SetALink.IntHypA {P with ε := ε} Φ D Graded.leptonRep :=
    SetAPauliFinal.intHypA_setA hAdm hε
  exact (sd_familyVertex_ward_eq {P with ε := ε} Φ D Graded.leptonRep hH p' p ρ α β).symm

/-- The regulator-free set (d) vertex is the contraction of the three per-flavour soft tensors. -/
theorem setDVertexLimit_eq_derivative (P₀ : Params)
    (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (D : RegCt) (hAdm : SetAAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D)
    (p' p : Fin 4 → ℝ) (hpq : IsPairQ P₀.m p' p) {V}
    (hV : SetDPauli.setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D p' p V) (ρ : Fin 4) :
    V ρ = ∑ μ, (-(Minkowski.lower (p' - p) μ : ℂ)) •
      (sdSoftTensor P₀.e P₀.m mγ Λ P₀.m p' p +
        (c₁ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₁ p' p +
        (c₂ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₂ p' p) μ ρ := by
  ext α β
  exact tendsto_nhds_unique (hV ρ α β)
    (sd_parametric_vertex_is_limit P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm p' p hpq ρ α β)

/-- The set (d) regulator limit exists at fixed admissible photon and lepton regulators. -/
theorem exists_setDVertexLimit (P₀ : Params)
    (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (D : RegCt) (hAdm : SetAAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D)
    (p' p : Fin 4 → ℝ) (hpq : IsPairQ P₀.m p' p) :
    ∃ V, SetDPauli.setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D p' p V :=
  ⟨_, sd_parametric_vertex_is_limit P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm p' p hpq⟩

end QED.ChainProof.SetDWard

end
