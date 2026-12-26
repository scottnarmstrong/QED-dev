/-
Adapted from QED/ChainProof/HCLimitBounds.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.BubbleSwap
public import QED.FourLoop.SetOne.BubbleJoint

/-!
# Outer factor with h photons and a degree r monomial
-/

@[expose] public section
open Complex MeasureTheory QED.ChainProof.RepsIntBB QED.ChainProof.HCLimit
open QED.TwoLoop.NestedVPFubiniBound QED.OneLoop QED.WickModel
namespace QED.ChainPilot.Energy
noncomputable section

variable {n r : ℕ} (D : Data n r) (P : Params) (h : ℕ)

def outer (k : Vec) : ℂ :=
  spin D P (cv k) * delta P (cv k)^h * ∏ j, cv k (D.monomial j)

def indices (i : Fin n) : Pair := (D.left i,D.right i)

def reduced (k : Vec) : ℂ := outer D P h k * ∏ i, piEps P k (indices D i)

theorem delta_photon (k : Vec) :
    delta P (cv k) = photonPropagator P.mγ P.Λ P.ε k 1 1 := by
  rw [← phC_cv]
  simp [phC,Minkowski.metric,delta]

theorem spin_outer (k : Vec) :
    spin D P (cv k) = TwoLoop.NestedVP.outerChain P D.p D.transfer k D.μ D.ρ D.ν D.α D.β := by
  simp only [spin,outerChainC, TwoLoop.NestedVP.outerChain, ← cv_add, ← cv_sub, epC_cv]

theorem continuous_outer (hε : 0 < P.ε) : Continuous (outer D P h) := by
  have hc : Continuous fun k =>
      TwoLoop.NestedVP.outerChain P D.p D.transfer k D.μ D.ρ D.ν := by
    unfold TwoLoop.NestedVP.outerChain
    exact ((((continuous_const.matrix_mul (continuous_electronPropagator_comp P.m hε
      (continuous_const.sub continuous_id))).matrix_mul continuous_const).matrix_mul
        (continuous_electronPropagator_comp P.m hε (continuous_const.sub continuous_id))).matrix_mul
          continuous_const)
  unfold outer
  simp only [spin_outer,delta_photon]
  have hs := (continuous_apply D.β).comp ((continuous_apply D.α).comp hc)
  exact (hs.mul ((continuous_photonPropagator_comp _ _ hε continuous_id _ _).pow h)).mul
    (continuous_finsetProd _ fun _ _ => ofRealCLM.continuous.comp (continuous_apply _))

theorem decays_outer (hε : 0 < P.ε) (w : Spatial) :
    DecaysLike (fun t => outer D P h (Fin.cons t w)) (2+4*h-r) := by
  have hs := (decaysLike_outerChain P hε D.p D.transfer w D.μ D.ρ D.ν).apply D.α D.β
  have hd := decaysLike_photonPropagator P.mγ P.Λ hε
    (fun t => (Fin.cons t w : Vec)) (fun t => by simp) (fun t i => by simp) 1 1
  have hk := prod_decay (fun _ : Fin h => fun t : ℝ =>
    photonPropagator P.mγ P.Λ P.ε (Fin.cons t w) 1 1) fun _ => hd
  have hm : ∀ j, DecaysLike (fun t : ℝ => cv (Fin.cons t w) (D.monomial j)) (-1) := by
    intro j
    refine DecaysLike.of_linear (C := 1+‖w‖) fun t => ?_
    rw [cv,norm_real, mul_comm]
    exact (norm_le_pi_norm (Fin.cons t w : Vec) (D.monomial j)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (one_add_norm_cons_le t w))
  have hh := (hs.mul hk).mul (prod_decay _ hm)
  apply DecaysLike.congr (hh.mono (n':=2+4*h-r) (by omega))
  intro t
  simp [outer,delta_photon,spin_outer]

theorem time_meas (hε : 0 < P.ε) (w : Spatial) :
    StronglyMeasurable fun t : ℝ => outer D P h (Fin.cons t w) :=
  ((continuous_outer D P h hε).comp
    (continuous_cons_fst continuous_id continuous_const)).stronglyMeasurable

end
end QED.ChainPilot.Energy
end
