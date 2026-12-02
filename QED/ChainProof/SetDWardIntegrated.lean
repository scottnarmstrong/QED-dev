/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSpatial
import QED.ChainProof.SetDWardFTC
import QED.GradedProof.SE2Decomp

/-! # The fixed-regulator derivative form of the six set (d) model values -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop QED.ChainProof.SetDLink
open QED.ChainProof.SetALink (IntHypA)
open QED.TwoLoop.ClassLimit
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.GradedProof.SE2 (jointEnergyFirstIntegral_sum)

private theorem sd_raised_timeDirection : sdRaisedDirection 0 = Fin.cons (-1) 0 := by
  funext μ
  fin_cases μ <;> rfl

private theorem sd_timeCurve_shift (s : Fin 3 → Fin 3 → ℝ) (v : Fin 2 → ℝ) (x y : ℝ) :
    sdShiftInner (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))
        (sdRaisedDirection 0) (x - y) =
      fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) y v j) (s j) := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · funext μ
    refine Fin.cases ?_ (fun _ => ?_) μ
    · simp [sdShiftInner, sd_raised_timeDirection]
    · simp [sdShiftInner, sd_raised_timeDirection]

private theorem sd_hasDerivAt_modelTriangle_time (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (hε : 0 < P.ε) (p q : Fin 4 → ℝ) (α β : Fin 4)
    (s : Fin 3 → Fin 3 → ℝ) (v : Fin 2 → ℝ) (x : ℝ) :
    HasDerivAt
      (fun y => -sdModelTriangle P Φ p q α β
        (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) y v j) (s j)))
      (sdModelTotalDerivative P Φ p q (sdRaisedDirection 0) α β
        (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))) x := by
  have h := sd_hasDerivAt_modelTriangle_shift P Φ hε p q (sdRaisedDirection 0) α β
    (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))
  have hs : HasDerivAt (fun y : ℝ => x - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub x
  have hc := (h.scomp_of_eq x hs (by simp)).neg
  change HasDerivAt
    (-(fun y => sdModelTriangle P Φ p q α β
      (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) y v j) (s j))))
    _ x
  simpa only [Function.comp_def, sd_timeCurve_shift, neg_smul, one_smul, neg_neg] using hc

/-- The total derivative from the triangle endpoint vanishes in the model's joint prescription. -/
theorem sd_integral_modelTotalDerivative_zero (P : Params)
    {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (rep : F → F) (hH : IntHypA P Φ D rep) (p' p : Fin 4 → ℝ) (α β ρ : Fin 4) :
    jointEnergyFirstIntegral 3
      (sdModelTotalDerivative P Φ p (p' - p) (sdRaisedDirection ρ) α β) = 0 := by
  have hT := sd_joint_modelTriangle P Φ D rep hH p (p' - p) α β
  have hD (μ : Fin 4) := sd_joint_modelTotalDerivative P Φ D rep hH p' p α β μ
  refine Fin.cases ?_ (fun r => ?_) ρ
  · refine sd_joint_energy_deriv_zero (fun ℓ => -sdModelTriangle P Φ p (p' - p) α β ℓ)
      _ (by simpa only [neg_one_mul] using jointEnergyFirstIntegrable_const_mul (-1) hT)
      (hD 0) ?_
    exact sd_hasDerivAt_modelTriangle_time P Φ hH.hε p (p' - p) α β
  · refine sd_joint_spatial_deriv_zero r _ _ hT (hD r.succ) ?_
    intro s₀ s₁ s x
    have he (y : ℝ) (t : Fin 3 → ℝ) :
        (fun j => (Fin.cons (t j) (![s₀, s₁, r.insertNth y s] j) : Fin 4 → ℝ)) =
          sdSpatialLoop r s₀ s₁ s y t := by
      funext j
      fin_cases j <;> rfl
    simp only [he]
    exact sd_hasDerivAt_modelTriangle_energy P Φ hH.hε p (p' - p) α β r s₀ s₁ s x

private theorem sd_modelPack_weighted_sum {ι : Type*} (s : Finset ι) (P : Params)
    {F : Type} [Fintype F] (Φ : Lepton.Flavors F) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4)
    (c : ι → ℂ) (A : ι → ℝ → (Fin 3 → Fin 4) → ℂ) :
    sdModelPack P Φ p q ℓ α β (fun M u => ∑ i ∈ s, c i * A i M u) =
      ∑ i ∈ s, c i * sdModelPack P Φ p q ℓ α β (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sdModelPack]
  | insert i s hi ih => simp only [Finset.sum_insert hi, sd_modelPack_add, sd_modelPack_mul, ih]

theorem sd_modelDerivative_slash (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (hε : 0 < P.ε) (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelDerivative P Φ p q v α β (Dirac.slash q) ℓ =
      ∑ μ, (Minkowski.lower q μ : ℂ) * sdModelDerivative P Φ p q v α β (Dirac.gamma μ) ℓ := by
  have h (M : ℝ) (u : Fin 3 → Fin 4) :
      sdWardBoxesDeriv M P.ε q v ℓ u (Dirac.slash q) =
        ∑ μ, (Minkowski.lower q μ : ℂ) * sdWardBoxesDeriv M P.ε q v ℓ u (Dirac.gamma μ) := by
    simp only [sdWardBoxesDeriv, sdOrientations, sd_anchoredBoxes_deriv_slash _ _ hε,
      mul_add, Finset.sum_add_distrib]
  simp only [sdModelDerivative, h]
  exact sd_modelPack_weighted_sum Finset.univ P Φ p q ℓ α β _ _

/-- The derivative of the cyclic sum is the sum of the six differentiated orderings. -/
theorem sd_WardBoxesDeriv_sum_orderings (M ε : ℝ) (hε : 0 < ε) (q v : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) :
    sdWardBoxesDeriv M ε q v ℓ u G =
      ∑ i : Fin 6, deriv (fun t : ℝ =>
        sdAnchoredDiagram M ε i (q + t • v) ℓ u G) 0 := by
  have ha (k : Fin 4 → ℝ) (i : Fin 6) (j : Fin 2) :
      sdAbsorbed k ℓ (sdIndependentOrder i j) = ℓ (sdIndependentOrder i j) := by
    fin_cases i <;> fin_cases j <;> rfl
  have H (A B C : SetDSpinMatrix) (a b : Fin 4 → ℝ) (j : Fin 3) :
      DifferentiableAt ℝ (fun t : ℝ => sdAnchoredBox M ε A B C G (ℓ 2) a b (q + t • v) j) 0 := by
    simp only [sd_anchoredBox_eq_slotTrace]
    exact sd_differentiableAt_maskedWord M ε hε (sdSlotGammas A B C G j) (fun _ => false)
      j (ℓ 2) a b q v
  have h (i : Fin 6) : DifferentiableAt ℝ
      (fun t : ℝ => sdAnchoredDiagram M ε i (q + t • v) ℓ u G) 0 := by
    simp only [sdAnchoredDiagram, ha]
    exact H _ _ _ _ _ _
  have hD (A B C : SetDSpinMatrix) (a b : Fin 4 → ℝ) :
      DifferentiableAt ℝ (fun t : ℝ => sdAnchoredBoxes M ε A B C G (ℓ 2) a b (q + t • v)) 0 := by
    simp only [← sd_sum_anchoredBox]
    exact (HasDerivAt.fun_sum fun j _ => (H A B C a b j).hasDerivAt).differentiableAt
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6)))
    fun i _ => (h i).hasDerivAt).deriv
  simp only [sd_six_boxes_eq, sdWardBoxes, sdOrientations] at hsum
  rw [deriv_fun_add (hD _ _ _ _ _) (hD _ _ _ _ _)] at hsum
  exact hsum

/-- The summed set (d) derivative form at fixed regulator, with the explicit integrable Ward
remainder. The derivative holds the two independent photon momenta and the external current fixed,
and uses the closed-loop origin immediately after the dependent photon. -/
theorem sd_summedWard_regulated (P : Params)
    {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (rep : F → F) (hH : IntHypA P Φ D rep) (p' p : Fin 4 → ℝ) (α β ρ : Fin 4) :
    (∑ i : Fin 6, Graded.contractionValue P Φ D (repSD i) 0 (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => ρ)) =
      -(∑ μ, (Minkowski.lower (p' - p) μ : ℂ) * jointEnergyFirstIntegral 3
        (sdModelDerivative P Φ p (p' - p) (sdRaisedDirection ρ) α β (Dirac.gamma μ))) +
        ((P.ε : ℂ) * I) * jointEnergyFirstIntegral 3
          (sdModelRemainder P Φ p (p' - p) (sdRaisedDirection ρ) α β) := by
  let q := p' - p
  let v := sdRaisedDirection ρ
  let W := sdModelDerivative P Φ p q v α β (Dirac.slash q)
  let T := sdModelTotalDerivative P Φ p q v α β
  let R := sdModelRemainder P Φ p q v α β
  let V (ℓ : Fin 3 → Fin 4 → ℝ) :=
    sdModelPack P Φ p q ℓ α β (fun M u => sdWardBoxes M P.ε q ℓ u (Dirac.gamma ρ))
  have hW := jointEnergyFirstIntegrable_const_mul (-1)
    (sd_joint_modelDerivative P Φ hH.hε p q v α β (Dirac.slash q))
  have hT := jointEnergyFirstIntegrable_const_mul (-1)
    (sd_joint_modelTotalDerivative P Φ D rep hH p' p α β ρ)
  have hR := jointEnergyFirstIntegrable_const_mul ((P.ε : ℂ) * I)
    (sd_joint_modelRemainder P Φ hH.hε p q v α β)
  have hz : jointEnergyFirstIntegral 3 T = 0 :=
    sd_integral_modelTotalDerivative_zero P Φ D rep hH p' p α β ρ
  have hp (ℓ : Fin 3 → Fin 4 → ℝ) :
      V ℓ = (-1) * W ℓ + (-1) * T ℓ + ((P.ε : ℂ) * I) * R ℓ := by
    have h := sd_wardModelKernels P Φ hH.hε p q v ℓ α β
    rw [show Dirac.slash v = Dirac.gamma ρ from sd_slash_raisedDirection ρ] at h
    simpa only [V, W, T, R, sdModelDerivative, sdModelTotalDerivative, sdModelRemainder,
      neg_one_mul, sub_eq_add_neg] using h
  have hw : jointEnergyFirstIntegral 3 W =
      ∑ μ, (Minkowski.lower q μ : ℂ) * jointEnergyFirstIntegral 3
        (sdModelDerivative P Φ p q v α β (Dirac.gamma μ)) := by
    change jointEnergyFirstIntegral 3 (fun ℓ =>
      sdModelDerivative P Φ p q v α β (Dirac.slash q) ℓ) = _
    simp only [sd_modelDerivative_slash P Φ hH.hε]
    exact jointEnergyFirstIntegral_sum Finset.univ _ _ fun μ _ =>
      sd_joint_modelDerivative P Φ hH.hε p q v α β (Dirac.gamma μ)
  rw [sd_sum_contractionValue_anchored P Φ D rep hH]
  change jointEnergyFirstIntegral 3 V = _
  rw [show V = _ from funext hp,
    jointEnergyFirstIntegral_add (jointEnergyFirstIntegrable_add hW hT) hR,
    jointEnergyFirstIntegral_add hW hT, jointEnergyFirstIntegral_const_mul,
    jointEnergyFirstIntegral_const_mul, jointEnergyFirstIntegral_const_mul, hz, hw]
  ring

end QED.ChainProof.SetDNest

end
