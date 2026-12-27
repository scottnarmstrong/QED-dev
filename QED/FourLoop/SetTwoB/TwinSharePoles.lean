/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Positive one, two and three pole products and their radial derivatives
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

def one (a s : ℝ) := (s+a)⁻¹
def two (a b s : ℝ) := one a s * one b s
def three (a b s : ℝ) := two a b s * one a s
def site (A X : ℝ) := (X-A) • two A X

theorem one_pos (ha : 0 < a) (hs : 0 ≤ s) : 0 < one a s := inv_pos.mpr (by linarith)
theorem one_le (ha : 0 < A) (ha' : A ≤ a) (hs : 0 ≤ s) : one a s ≤ A⁻¹ :=
  (inv_anti₀ ha (show A ≤ s+a by linarith))
theorem one_times (ha : 0 < a) (hs : 0 ≤ s) : s * one a s ≤ 1 := by
  rw [one,← div_eq_mul_inv]
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem one_deriv (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (one a) (-one a s * one a s) s := by
  refine (((hasDerivAt_id' s).add_const a).inv (by dsimp; linarith)).congr_deriv ?_
  simp [one,neg_div,sq]

theorem two_deriv (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    HasDerivAt (two a b) (-(one a s + one b s) * two a b s) s := by
  refine ((one_deriv ha hs).mul (one_deriv hb hs)).congr_deriv ?_
  unfold two
  ring

theorem three_deriv (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    HasDerivAt (three a b) (-(one a s + one b s + one a s) * three a b s) s := by
  refine ((two_deriv ha hb hs).mul (one_deriv ha hs)).congr_deriv ?_
  unfold three
  ring

theorem site_difference (ha : 0 < A) (hx : 0 < X) (hs : 0 ≤ s) :
    site A X s = one A s - one X s := by
  have h₁ : 0 < s+A := by linarith
  have h₂ : 0 < s+X := by linarith
  simp only [site,Pi.smul_apply,smul_eq_mul,two,one]
  field_simp
  ring
end
end QED.ChainPilot.Twin.Share
end
