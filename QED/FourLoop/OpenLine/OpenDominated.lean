/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenHalf

/-!
# Integrate the envelope and pass continuity through the loop integrations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QFT.PowerSimplex QED.TwoLoop.LoopBound
variable {t : ℕ}

variable {C : ℝ} {g : Point t → ℂ} {F : Point t → Euclidean L → ℂ}

def fee (t : ℕ) (C : ℝ) (x : Point t) :=
  C * product x ^ (reserve t : ℝ)⁻¹ / product x

theorem pass_envelope (hl : 0 < L)
    (h : ∀ x ∈ inside t, g x = ∫ ℓ, F x ℓ)
    (hf : ∀ x ∈ inside t, Continuous (F x))
    (hx : ∀ x ∈ inside t, ∀ ℓ, ContinuousAt (fun y => F y ℓ) x)
    (he : ∀ x ∈ inside t, ∀ ℓ, ‖F x ℓ‖ * product x ≤
        C * product x ^ (reserve t : ℝ)⁻¹ * envelope ℓ) :
    ContinuousOn g (inside t) ∧ Estimate (reserve t) g (C * (16 * (L:ℝ)) ^ (4*L)) := by
  have h1 (x) (hm : x ∈ inside t) (ℓ) :
      ‖F x ℓ‖ ≤ fee t C x * envelope ℓ := by
    rw [fee,div_mul_eq_mul_div,le_div_iff₀ (product_pos hm)]
    exact he _ hm ℓ
  constructor
  · refine ContinuousOn.congr (f:=fun x => ∫ ℓ, F x ℓ)
      (fun x h0 => ContinuousAt.continuousWithinAt ?_) h
    have hh : ContinuousAt (fee t C) x :=
      (continuousAt_const.mul (continuous_product.continuousAt.rpow_const
        (Or.inl (product_pos h0).ne'))).div continuous_product.continuousAt (product_pos h0).ne'
    refine continuousAt_of_dominated (F:=F)
      ((isOpen_inside.eventually_mem h0).mono fun x hx => (hf x hx).aestronglyMeasurable) ?_
      ((env_integrable hl).const_mul (fee t C x + 1)) (.of_forall (hx x h0))
    filter_upwards [isOpen_inside.eventually_mem h0,
      hh.eventually (gt_mem_nhds (lt_add_one _))] with y hy hlt
    exact .of_forall fun ℓ => (h1 y hy ℓ).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hlt) (env_pos ℓ).le)
  · intro x hm
    have hr := norm_integral_le_of_norm_le ((env_integrable hl).const_mul (fee t C x))
      (.of_forall (h1 x hm))
    rw [integral_const_mul,env_int hl,← h x hm] at hr
    refine (mul_le_mul_of_nonneg_right hr (product_pos hm).le).trans_eq ?_
    rw [fee,mul_right_comm,div_mul_cancel₀ _ (product_pos hm).ne']
    ring

end Shell

end
end QED.OpenCatalogue.Routing
end
