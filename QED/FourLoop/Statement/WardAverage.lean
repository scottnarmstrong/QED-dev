/-
Released under Apache 2.0.
-/
module


public import QED.FourLoop.Statement.WardSymmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing to a symmetric difference without differentiating the regulated integral
-/

@[expose] public section

open Complex Filter Topology Matrix QED.Dirac
open QED.Graded QED.GradedProof.GEx2
open QED.WickModel (Params)
namespace QED.Numerical.Level.Ward
noncomputable section

variable {S V : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {e : ℝ}

def defect (e : ℝ) (S V : ℝ → ℝ → ℂ) (t ε : ℝ) :=
  (t:ℂ) * V t ε + (e:ℂ) * (S t ε - S 0 ε)

def Vanishes (e : ℝ) (S V : ℝ → ℝ → ℂ) :=
  ∀ᶠ t in 𝓝[≠] (0:ℝ), Tendsto (defect e S V t) (𝓝[>] 0) (𝓝 0)

theorem Vanishes.quotient (h : Vanishes e S V)
    (hg : ∀ᶠ t in 𝓝 0, Tendsto (S t) (𝓝[>] 0) (𝓝 (g t))) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      Tendsto (V t) (𝓝[>] 0) (𝓝 (secant (fun u => -(e:ℂ)*g u) t)) := by
  filter_upwards [h,hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hs hn
  have hc := ofReal_ne_zero.mpr (show t ≠ 0 from hn)
  have hd := (ht.sub ((hs.sub hg.self_of_nhds).const_mul (e:ℂ))).const_mul (t:ℂ)⁻¹
  simp only [defect,add_sub_cancel_right,inv_mul_cancel_left₀ hc] at hd
  convert hd using 2
  unfold secant
  ring

theorem Vanishes.transfer {z : ℂ} (h : Vanishes e S V)
    (hg : ∀ᶠ t in 𝓝 0, Tendsto (S t) (𝓝[>] 0) (𝓝 (g t)))
    (hn : Nearby V)
    (hz : Tendsto (average (fun t => -(e:ℂ) * g t)) (𝓝[≠] 0) (𝓝 z)) :
    Tendsto (V 0) (𝓝[>] 0) (𝓝 z) := by
  apply hn.limit _ hz
  have ha := h.quotient hg
  filter_upwards [ha,flip.eventually ha] with t hu hv
  exact (hu.add hv).div_const 2

theorem Nearby.of_estimate {r : ℝ → ℝ}
    (hr : Tendsto r (𝓝[≠] 0) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
       ‖V 0 ε - (V t ε + V (-t) ε)/2‖ ≤ r t) : Nearby V := by
  intro η hη
  filter_upwards [h,hr.eventually (gt_mem_nhds hη)] with t ht hr'
  filter_upwards [ht] with ε he
  rw [dist_eq_norm]
  exact he.trans_lt hr'

theorem vanish_residue {f R : ℝ → ℂ} {r : ℝ → ℝ}
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε = (ε:ℂ) * R ε)
    (hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * ‖R ε‖ ≤ r ε)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 0)) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' _ hr
  filter_upwards [he,hb,self_mem_nhdsWithin] with ε hf hh hε
  rw [hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 < ε from hε).le]
  exact hh

end
end QED.Numerical.Level.Ward
end
