/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonForm

@[expose] public section

open Filter Topology Complex
open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.GradedProof.VP2
open QED.Minkowski (dot)

namespace QED.Textbook

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {n : ℕ}

/-- The full polarization of order `e^(2n)` has the indicated transverse form factor throughout
the region below the explicit threshold. -/
def photonLimitIs (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (Pi : ℝ → ℂ) : Prop :=
  ∀ k : Vec, -(lightRadius P)^2 < dot k k → ∀ μ ν : Fin 4,
    Tendsto (fun ε : ℝ => vacuumPolarizationPart {P with ε} Φ D n k μ ν)
      (𝓝[>] 0) (𝓝 (Pi (dot k k) * vpT k μ ν))

private theorem scalar_den (s : ℝ) :
    vpT (PowerCounting.axis s) 0 0 + vpT (PowerCounting.axis s) 1 1 =
      -(1 + (s : ℂ)^2) / 2 := by
  simp only [vpT, PowerCounting.axis_sq]
  simp [PowerCounting.axis, Minkowski.metric]
  ring

private theorem scalar_den_ne (s : ℝ) : -(1 + (s : ℂ)^2) / 2 ≠ 0 := by
  have h : (1 + (s : ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (1 + s^2 : ℝ) ≠ 0 by positivity)
  exact div_ne_zero (neg_ne_zero.mpr h) (by norm_num)

/-- A scalar transverse form factor is uniquely determined on the invariant-momentum region. -/
theorem photon_scalar_unique {f g : ℝ → ℂ}
    (hf : photonLimitIs P Φ D n f) (hg : photonLimitIs P Φ D n g) :
    Set.EqOn f g (Set.Ioi (-(lightRadius P)^2)) := by
  intro s hs
  have h : -(lightRadius P)^2 < dot (PowerCounting.axis s) (PowerCounting.axis s) := by
    rw [PowerCounting.axis_sq]
    exact hs
  have h0 := tendsto_nhds_unique (hf _ h 0 0) (hg _ h 0 0)
  have h1 := tendsto_nhds_unique (hf _ h 1 1) (hg _ h 1 1)
  rw [PowerCounting.axis_sq] at h0 h1
  have he : f s * (-(1 + (s : ℂ)^2) / 2) = g s * (-(1 + (s : ℂ)^2) / 2) := by
    rw [← scalar_den, mul_add, mul_add, h0, h1]
  exact mul_right_cancel₀ (scalar_den_ne s) he

/-- Any transverse form factor of the regulated photon polarization is analytic throughout the
explicit invariant-momentum region. -/
theorem photon_scalar_analytic (hA : Admissible P Φ rep) (hD : BlockedBelow D rep n)
    {f : ℝ → ℂ} (hf : photonLimitIs P Φ D n f) :
    AnalyticOnNhd ℝ f (Set.Ioi (-(lightRadius P)^2)) := by
  let a (s : ℝ) : ℂ := photonLimit P Φ D n (PowerCounting.axis s) 0 0 +
      photonLimit P Φ D n (PowerCounting.axis s) 1 1
  let b (s : ℝ) : ℂ := -(1 + (s : ℂ)^2) / 2
  have hb (s : ℝ) : AnalyticAt ℝ b s := by
    have h : AnalyticAt ℝ (fun u : ℝ => (u : ℂ)) s := ofRealCLM.analyticAt s
    have h2 : AnalyticAt ℝ (fun u : ℝ => 1 + (u : ℂ)^2) s :=
      analyticAt_const.add (h.pow 2)
    exact h2.neg.div_const
  have he (s : ℝ) (hs : -(lightRadius P)^2 < s) : a s / b s = f s := by
    have h : -(lightRadius P)^2 < dot (PowerCounting.axis s) (PowerCounting.axis s) := by
      rwa [PowerCounting.axis_sq]
    have h0 := tendsto_nhds_unique (photonLimit_tendsto hA hD h 0 0) (hf _ h 0 0)
    have h1 := tendsto_nhds_unique (photonLimit_tendsto hA hD h 1 1) (hf _ h 1 1)
    simp only [PowerCounting.axis_sq] at h0 h1
    dsimp [a, b]
    rw [h0, h1, ← mul_add, scalar_den, mul_div_cancel_right₀ _ (scalar_den_ne s)]
  intro s hs
  have h : AnalyticAt ℝ a s :=
    (photon_axis_analytic hA hD 0 0 s hs).add (photon_axis_analytic hA hD 1 1 s hs)
  refine (h.div (hb s) (scalar_den_ne s)).congr ?_
  filter_upwards [lt_mem_nhds (show -(lightRadius P)^2 < s from hs)] with u hu
  exact he u hu

end

end QED.Textbook

end
