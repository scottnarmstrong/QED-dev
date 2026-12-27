/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLocalResult
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two local terms as a symmetric operator on photon weights
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Share
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

def credit (R S : ℝ → ℝ) :=
  (val R * seShellSlope S 1 - 2 * (massVal R * seShellVal S 1)) / 2

def correction (R S : ℝ → ℝ) := credit R S + credit S R

structure Bound (C : ℝ) (S : ℝ → ℝ) : Prop extends Envelope S C where
  smooth : ∀ x, 0 < x → DifferentiableAt ℝ S x
  slope : ∀ x, 0 < x → ‖x * deriv S x‖ ≤ C

def Good (S : ℝ → ℝ) := ∃ C, Bound C S

theorem Bound.add (h : Bound C S) (k : Bound K V) : Bound (C+K) (S+V) := by
  refine ⟨⟨add_nonneg h.nonneg k.nonneg,h.measurable.add k.measurable,?_⟩,
    fun x hx => (h.smooth x hx).add (k.smooth x hx),?_⟩
  · intro x hx
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.decay x hx) (k.decay x hx))
  intro x hx
  rw [deriv_add (h.smooth x hx) (k.smooth x hx),mul_add]
  exact (norm_add_le ..).trans (add_le_add (h.slope x hx) (k.slope x hx))

theorem Bound.smul (h : Bound C S) (c : ℝ) : Bound (‖c‖*C) (c • S) := by
  refine ⟨⟨mul_nonneg (norm_nonneg _) h.nonneg,measurable_const.mul h.measurable,?_⟩,
    fun x hx => (h.smooth x hx).const_mul _,?_⟩
  · intro x hx
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.decay x hx) (norm_nonneg _)
  intro x hx
  rw [show deriv (c • S) x = c * deriv S x from
    ((h.smooth x hx).hasDerivAt.const_mul c).deriv,mul_left_comm,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.slope x hx) (norm_nonneg _)

theorem Good.add (h : Good S) (k : Good V) : Good (S+V) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.add k⟩

theorem Good.smul (h : Good S) (c : ℝ) : Good (c • S) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.smul c⟩

theorem Good.sub (h : Good S) (k : Good V) : Good (S-V) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))
end
end QED.ChainPilot.Twin.Share
end
