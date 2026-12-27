/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Closed operations on the regular photon lines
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

structure Regular (R : ℝ → ℝ) : Prop where
  meas : Measurable R
  decay : ∃ C, Curve C R

theorem Regular.add (h : Regular R) (k : Regular S) : Regular (R + S) := by
  obtain ⟨C,hC⟩ := h.decay
  obtain ⟨K,hK⟩ := k.decay
  have he (s : ℝ) (hs : 0 < s) : deriv (R+S) s = deriv R s + deriv S s :=
    deriv_add (hC.smooth _ hs) (hK.smooth _ hs)
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (deriv (R+S)) (deriv (deriv R) s + deriv (deriv S) s) s :=
    (((hC.twice _ hs).hasDerivAt).add ((hK.twice _ hs).hasDerivAt)).congr_of_eventuallyEq
      ((lt_mem_nhds hs).mono fun t ht => he t ht)
  refine ⟨h.meas.add k.meas,C+K,add_nonneg hC.nonneg hK.nonneg,
    fun _ hs => (hC.smooth _ hs).add (hK.smooth _ hs),
    fun _ hs => (hd _ hs).differentiableAt,?_,?_,?_⟩
  · intro s hs
    rw [Pi.add_apply,add_div]
    exact (abs_add_le ..).trans (add_le_add (hC.bound _ hs) (hK.bound _ hs))
  · intro s hs
    rw [he s hs,add_div]
    exact (abs_add_le ..).trans (add_le_add (hC.slope _ hs) (hK.slope _ hs))
  intro s hs
  rw [(hd s hs).deriv,add_div]
  exact (abs_add_le ..).trans (add_le_add (hC.second _ hs) (hK.second _ hs))

theorem Regular.smul (h : Regular R) (c : ℝ) : Regular (c • R) := by
  obtain ⟨C,hC⟩ := h.decay
  have he (s : ℝ) (hs : 0 < s) : deriv (c • R) s = c * deriv R s :=
    ((hC.smooth _ hs).hasDerivAt.const_mul _).deriv
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (deriv (c • R)) (c * deriv (deriv R) s) s :=
    (((hC.twice _ hs).hasDerivAt).const_mul c).congr_of_eventuallyEq
      ((lt_mem_nhds hs).mono fun t ht => he t ht)
  refine ⟨measurable_const.mul h.meas,|c| * C,mul_nonneg (abs_nonneg _) hC.nonneg,
    fun _ hs => (hC.smooth _ hs).const_mul _,fun _ hs => (hd _ hs).differentiableAt,?_,?_,?_⟩
  · intro s hs
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC.bound _ hs) (abs_nonneg _)
  · intro s hs
    rw [he s hs,abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC.slope _ hs) (abs_nonneg _)
  intro s hs
  rw [(hd s hs).deriv,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC.second _ hs) (abs_nonneg _)

theorem Regular.sub (h : Regular R) (k : Regular S) : Regular (R - S) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))
end
end QED.ChainPilot.Twin.Line
end
