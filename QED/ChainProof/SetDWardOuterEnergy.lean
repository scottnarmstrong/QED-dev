/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestDiagonal
public import QED.ChainProof.SetDWardEnergyBounds
import QED.ChainProof.SetALinkIntVRot
import QED.ChainProof.RepsIntBBJoint

/-! # An integrable energy majorant with the outer spatial momenta held fixed -/

public section

open MeasureTheory Complex
open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.ChainProof.SetALinkV QED.ChainProof.RepsIntBB
open QED.OneLoop (photonPropagator electronPropagator)
open QED.TwoLoop.Bridge (photonPropagator_eq_sub)

@[expose] noncomputable def sdEnergyWeight (t : ℝ) : ℝ := (1 + |t|)⁻¹

theorem sd_energyWeight_nonneg (t : ℝ) : 0 ≤ sdEnergyWeight t := by
  unfold sdEnergyWeight
  positivity

theorem sd_energyWeight_le_one (t : ℝ) : sdEnergyWeight t ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])

private theorem sd_photon_energy_bound (P : Params) (hε : 0 < P.ε) (a B : ℝ) (u : Fin 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (y : Fin 3 → ℝ), ‖y‖ ≤ B →
      ‖photonPropagator P.mγ P.Λ P.ε (Fin.cons (t + a) y) u u‖ ≤ K * sdEnergyWeight t ^ 2 := by
  obtain ⟨C, hC, h1⟩ := sd_invDenom_energy_bound P.mγ P.ε a B hε
  obtain ⟨D, hD, h2⟩ := sd_invDenom_energy_bound P.Λ P.ε a B hε
  let g : ℂ := (Minkowski.metric u u : ℝ)
  refine ⟨‖g‖ * (C + D), by positivity, fun t y hy => ?_⟩
  rw [photonPropagator_eq_sub, norm_mul]
  have hb := (norm_sub_le _ _).trans (add_le_add (h1 t y hy) (h2 t y hy))
  simpa only [g, sdEnergyWeight, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left hb (norm_nonneg g)

private theorem sd_openMatrix_energy_bound (G₀ G₁ G₂ S₀ S₁ : SetDSpinMatrix) (α β : Fin 4) :
    ‖(G₀ * S₀ * G₁ * S₁ * G₂) α β‖ ≤ ‖G₀‖ * ‖S₀‖ * ‖G₁‖ * ‖S₁‖ * ‖G₂‖ := by
  refine (norm_entry_le _ _ _).trans ?_
  calc
    ‖G₀ * S₀ * G₁ * S₁ * G₂‖ ≤ ‖G₀ * S₀ * G₁ * S₁‖ * ‖G₂‖ := norm_mul_le _ _
    _ ≤ ‖G₀ * S₀ * G₁‖ * ‖S₁‖ * ‖G₂‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖G₀ * S₀‖ * ‖G₁‖ * ‖S₁‖ * ‖G₂‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ _ := by gcongr; exact norm_mul_le _ _

/-- Two exterior photon lines give independent integrable energy factors. -/
theorem sd_exterior_energy_bound (P : Params) (hε : 0 < P.ε) (m : ℝ) (p q : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (s₀ s₁ : Fin 3 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : Fin 3 → ℝ) (s₂ : Fin 3 → ℝ),
      ‖sdExterior P m p q ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) s₂] u α β‖ ≤
        K * (sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2) := by
  let y := s₀ + s₁ - Fin.tail q
  let z₀ := Fin.tail (p + q) - s₀
  let z₁ := Fin.tail (p + q) - s₀ - s₁
  obtain ⟨D₀, hD₀, hd₀⟩ := sd_photon_energy_bound P hε 0 ‖s₀‖ (u 0)
  obtain ⟨D₁, hD₁, hd₁⟩ := sd_photon_energy_bound P hε 0 ‖s₁‖ (u 1)
  obtain ⟨D₂, hD₂, hd₂⟩ := sd_photon_energy_bound P hε (-q 0) ‖y‖ (u 2)
  obtain ⟨N₀, hN₀, hn₀⟩ := sd_prop_energy_bound m P.ε ((p + q) 0) ‖z₀‖ hε (norm_nonneg _)
  obtain ⟨N₁, hN₁, hn₁⟩ := sd_prop_energy_bound m P.ε ((p + q) 0) ‖z₁‖ hε (norm_nonneg _)
  let G (i : Fin 3) := Dirac.gamma (u i)
  let C := ‖G 0‖ * N₀ * ‖G 1‖ * N₁ * ‖G 2‖
  refine ⟨D₀ * D₁ * D₂ * C, by dsimp [C]; positivity, fun t s₂ => ?_⟩
  let ℓ : Fin 3 → Fin 4 → ℝ := ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) s₂]
  change ‖sdExterior P m p q ℓ u α β‖ ≤ _
  have h0 : -sdAbsorbed q ℓ 0 = Fin.cons (-t 0 + 0) (-s₀) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [ℓ, sdAbsorbed]
  have h1 : -sdAbsorbed q ℓ 1 = Fin.cons (-t 1 + 0) (-s₁) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [ℓ, sdAbsorbed]
  have h2 : -sdAbsorbed q ℓ 2 = Fin.cons (t 0 + t 1 + -q 0) y := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [ℓ, y, sdAbsorbed, Fin.tail] <;> abel
  have h3 : p + q - ℓ 0 = Fin.cons (-t 0 + (p + q) 0) z₀ := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [ℓ, z₀, Fin.tail]; abel
  have h4 : p + sdAbsorbed q ℓ 2 = Fin.cons (-t 0 - t 1 + (p + q) 0) z₁ := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [ℓ, z₁, sdAbsorbed, Fin.tail] <;> abel
  have b0 := hd₀ (-t 0) (-s₀) (by rw [norm_neg])
  have b1 := hd₁ (-t 1) (-s₁) (by rw [norm_neg])
  have b2 := (hd₂ (t 0 + t 1) y le_rfl).trans
    (mul_le_of_le_one_right hD₂ (pow_le_one₀ (sd_energyWeight_nonneg _) (sd_energyWeight_le_one _)))
  have b3 := (hn₀ (-t 0) z₀ le_rfl).trans (mul_le_of_le_one_right hN₀ (sd_energyWeight_le_one _))
  have b4 := (hn₁ (-t 0 - t 1) z₁ le_rfl).trans
    (mul_le_of_le_one_right hN₁ (sd_energyWeight_le_one _))
  have bC : ‖(G 0 * electronPropagator m P.ε (p + q - ℓ 0) * G 1 *
        electronPropagator m P.ε (p + sdAbsorbed q ℓ 2) * G 2) α β‖ ≤ C := by
    refine (sd_openMatrix_energy_bound _ _ _ _ _ _ _).trans ?_
    unfold C
    rw [h3, h4]
    gcongr
  rw [sdExterior, Fin.prod_univ_three, norm_mul, norm_mul, norm_mul, h0, h1, h2]
  refine (mul_le_mul (mul_le_mul (mul_le_mul b0 b1 (norm_nonneg _) (by positivity)) b2
    (norm_nonneg _) (by positivity)) bC (norm_nonneg _) (by positivity)).trans ?_
  simp only [sdEnergyWeight, abs_neg]
  exact le_of_eq (by ring)

private theorem sd_integrable_energy_prod (a b : ℤ) :
    Integrable fun t : Fin 3 → ℝ =>
      sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2 *
        sdEnergyWeight (t 2 - (a : ℝ) * t 0 - (b : ℝ) * t 1) ^ 2 := by
  let r : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![-a, -b, 1]]
  let T : Tri 3 := (0, 1, 2)
  have hdet : |triDet r T| = 1 := by
    simp [r, T, triDet, det3]
  have h := integrable_basis (E := ℝ) r T hdet
    (fun M hm => by rw [QED.TwoLoop.JointIntegralInvariance.det_matrixAct_real]; exact_mod_cast hm)
    (integrable_inv_one_add_abs_pow (k := 2) le_rfl)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Fin.prod_univ_three]
  simp [T, r, triRow, linF_real, sdEnergyWeight, Fin.sum_univ_three, inv_pow]
  ring
  simp

/-- A common majorant for either cyclic orientation of the inner triangle. -/
@[expose] noncomputable def sdTriangleEnergyMajorant (t : Fin 3 → ℝ) : ℝ :=
  sdEnergyWeight (t 0) ^ 2 * sdEnergyWeight (t 1) ^ 2 *
    (sdEnergyWeight (t 2) ^ 2 + sdEnergyWeight (t 2 - t 0) ^ 2 + sdEnergyWeight (t 2 - t 1) ^ 2)

theorem sd_integrable_triangleEnergyMajorant : Integrable sdTriangleEnergyMajorant := by
  unfold sdTriangleEnergyMajorant
  simp only [mul_add]
  exact ((sd_integrable_energy_prod 0 0).add (sd_integrable_energy_prod 1 0)).add
    (sd_integrable_energy_prod 0 1) |>.congr (Filter.Eventually.of_forall fun t => by simp)

end QED.ChainProof.SetDNest

end
