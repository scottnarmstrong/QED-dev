/-
Adapted from QED/ChainProof/RepsIntBBJoint.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.BubbleRegular

/-!
# Energy-first integrability of arbitrarily long chains at positive prescription

For each Lorentz component, keep all bubble momenta under the integral.
No on-shell or positivity assumption on external momenta is needed here.
The conclusion does not yet interchange the bubble and outer integrations.
-/

@[expose] public section
open Complex MeasureTheory QED.Integration.ThreeLoop QED.WickModel
open QED.TwoLoop.JointIntegralInvariance QED.ChainProof.RepsIntBB
namespace QED.ChainPilot.Energy
noncomputable section

theorem join_measure (m : ℕ) :
    MeasurePreserving (fun x : (Fin m → Spatial) × (Fin m → ℝ) => joinMomenta x.2 x.1) := by
  have h1 : MeasurePreserving (Prod.swap : (Fin m → Spatial) × (Fin m → ℝ) → _) :=
    Measure.measurePreserving_swap
  have h2 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ Spatial (Fin m)).symm
  have h3 := volume_preserving_pi (ι := Fin m)
    (fun _ => (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm)
  have := h3.comp (h2.comp h1)
  convert this using 1
  funext x s
  simp [joinMomenta, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
    MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem real_axis {m : ℕ} (τ : Fin m → ℝ) (v : Fin m → Spatial) :
    cv ∘ joinMomenta τ v = rotate 1 τ v := by
  funext i
  simp [rotate, arg, joinMomenta,cv_cons]

theorem rescale {m : ℕ} (z : ℂ) (τ : Fin m → ℝ) (v : Fin m → Spatial) (a : ℝ) :
    rotate z (a • τ) v = rotate (a*z) τ v := by
  funext i
  simp only [rotate,arg,Pi.smul_apply,smul_eq_mul,ofReal_mul]
  ring_nf

theorem ray_axis {m : ℕ} (s : ℝ) (τ : Fin m → ℝ) (v : Fin m → Spatial) :
    turned s (joinMomenta τ v) = rotate (1+s*I) τ v := by
  simp [turned,joinMomenta]

variable {n r h : ℕ} (D : Data n r) (P : Params)

theorem joint (deg : r+n+5 ≤ 4*h) (hε : 0 < P.ε) (h₁ : 1 + P.c₁ + P.c₂ = 0)
    (h₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0) :
    TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm D P h) := by
  let A := 1 + D.p 0 ^ 2 + (D.p 0 + D.transfer 0) ^ 2
  have ha : 0 < A := by unfold A; positivity
  let u := min 1 (P.ε/(4*A))
  have hu : 0 < u := lt_min one_pos (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have key (x : ℝ) (hx : x ≤ u) (a : ℝ) (haa : a^2 ≤ A) : x * a^2 ≤ P.ε/4 := by
    calc
      _ ≤ P.ε/(4*A) * A :=
        mul_le_mul (hx.trans (min_le_right _ _)) haa (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hp : D.p 0^2 ≤ A := by unfold A; linarith [sq_nonneg (D.p 0 + D.transfer 0)]
  have hp' : (D.p 0 + D.transfer 0)^2 ≤ A := by unfold A; linarith [sq_nonneg (D.p 0)]
  let s := u / 2
  have hs := half_pos hu
  have hs' : s < u := half_lt_self hu
  have hrect := rect D P (h:=h) (by omega) hε (hu:=hu1) (hp:=key u le_rfl _ hp)
    (hp':=key u le_rfl _ hp')
  have hg := fun {z} (hz : z ∈ rotRect u) =>
    good D P hε (key u le_rfl _ hp) (key u le_rfl _ hp') hz
  have cont (z) (hz : z ∈ rotRect u) (v : Fin (n+1) → Spatial) :
      Continuous fun τ => term D P h (rotate z τ v) :=
    slice_cont D P h z continuous_id continuous_const (fun τ => hg hz τ v)
  change (∀ v, Integrable fun τ => realTerm D P h (joinMomenta τ v)) ∧
    Integrable (fun v => ∫ τ, realTerm D P h (joinMomenta τ v))
  simp only [realTerm,real_axis]
  constructor
  · intro v
    obtain ⟨C,hC⟩ := hrect v
    exact Integrable.mono' ((energyBound_int n).const_mul C)
      (cont 1 (one_mem_rotRect hu.le) v).aestronglyMeasurable
      (ae_of_all _ (hC 1 (one_mem_rotRect hu.le)))
  have rot_eq (v : Fin (n+1) → Spatial) :
      (∫ τ, term D P h (rotate 1 τ v)) =
      (1+s*I)^(n+1) * ∫ τ, term D P h (rotate (1+s*I) τ v) := by
    obtain ⟨C,hC⟩ := hrect v
    exact integral_eq_rotate (f := fun z τ => term D P h (rotate z τ v))
      (fun z τ a _ => by rw [rescale]) hu ((energyBound_int n).const_mul C) hC
      (fun τ z hz => rotating D P h τ v (hg hz τ v))
      (fun z hz => (cont z hz v).aestronglyMeasurable) hs hs'
  simp_rw [rot_eq]
  apply Integrable.const_mul
  obtain ⟨C,hC⟩ := rot D P deg hε h₁ h₂ hs (hs'.le.trans hu1) (key s hs'.le _ hp)
    (key s hs'.le _ hp')
  let K : (Fin (n+1) → Vec) → ℂ := fun ℓ => term D P h (turned s ℓ)
  have hcon : Continuous K := by
    apply slice_cont D P h (1+s*I) (τ:=fun ℓ : Fin (n+1) → Vec => fun i => ℓ i 0)
      (v:=fun ℓ => fun i => Fin.tail (ℓ i))
    · fun_prop
    · exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j.succ).comp (continuous_apply i)
    · exact fun _ => hg (one_add_mem_rotRect hs.le hs'.le) _ _
  have hint : Integrable K := Integrable.mono' ((weight_int n).const_mul C)
    hcon.aestronglyMeasurable (ae_of_all _ hC)
  have ik := ((join_measure (n+1)).integrable_comp hint.aestronglyMeasurable).mpr hint
  have ii : Integrable fun v : Fin (n+1) → Spatial => ∫ τ, K (joinMomenta τ v) := ik.integral_prod_left
  simpa only [K,ray_axis] using ii

/-- h = number of insertions plus one, r = twice the number of photon counterterms. -/
theorem chain (n d : ℕ) (cfg : Data n (2*d)) (hpos : 1 ≤ n+d) (hε : 0 < P.ε)
    (h₁ : 1 + P.c₁ + P.c₂ = 0)
    (h₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0) :
    TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm cfg P (n+d+1)) :=
  joint cfg P (by omega) hε h₁ h₂

theorem triple (n : ℕ) (hn : n ≤ 3) (cfg : Data n (2*(3-n))) (hε : 0 < P.ε)
    (h₁ : 1 + P.c₁ + P.c₂ = 0)
    (h₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0) :
    TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm cfg P 4) :=
  joint cfg P (by omega) hε h₁ h₂

end
end QED.ChainPilot.Energy
end
