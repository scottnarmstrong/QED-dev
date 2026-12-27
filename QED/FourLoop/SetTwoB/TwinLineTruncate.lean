/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The response estimate at fixed size after changing the value at the origin
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

def cut (R : ℝ → ℝ) (s : ℝ) := if 0 < s then R s else 0

theorem cut_eq (R : ℝ → ℝ) : EqOn R (cut R) (Ioi (0:ℝ)) :=
  fun _ hs => (ite_eq_left hs).symm

theorem root_four : √(4:ℝ) = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]

theorem tiny (h : Small (1/4) R) (hr : Regular R) : Ready 4 (cut R) := by
  have he (s : ℝ) (hs : 0 < s) : cut R =ᶠ[𝓝 s] R :=
    (lt_mem_nhds hs).mono fun x hx => (cut_eq R hx).symm
  have hm : Measurable (cut R) := hr.meas.ite measurableSet_Ioi measurable_const
  have hd := hr.congr hm (cut_eq R)
  refine ⟨by norm_num,ite_eq_right (lt_irrefl _),hm,hd.decay,fun s hs => ?_,?_⟩
  · rw [(he _ hs).eq_of_nhds,(he _ hs).deriv_eq]
    have hv := h.slope _ hs
    rw [abs_mul,abs_of_pos hs] at hv
    exact ⟨(le_mul_of_one_le_left (abs_nonneg _) (factor_one s)).trans (h.value _ hs),
      (le_mul_of_one_le_left (by positivity) (factor_one s)).trans (hv.trans (by norm_num))⟩
  rw [root_four]
  refine ⟨by norm_num,fun s hs => ?_,fun s hs => ?_⟩
  · rw [(he _ hs).eq_of_nhds,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (factor_root s) (abs_nonneg _)).trans
      ((h.value _ hs).trans (by norm_num))
  have hv := h.slope _ hs
  rw [abs_mul,abs_of_pos hs] at hv
  rw [(he _ hs).deriv_eq,le_div_iff₀ (by positivity),
    show |deriv R s| * (s*√s) = √s*(s*|deriv R s|) by ring]
  exact (mul_le_mul_of_nonneg_right (factor_root s) (by positivity)).trans
    (hv.trans (by norm_num))
end
end QED.ChainPilot.Twin.Line
end
