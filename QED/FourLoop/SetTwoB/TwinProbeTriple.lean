/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeDivided
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The diagonal value at a collision of three poles
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host.Probe
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical

variable {n r s L : ℕ} {C : Plate n r s}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

open Ports.Uniform (Cover)
variable {G H : CVec → ℂ} {c : ℝ}

open Photon (small scale)
variable {a y : ℝ}

theorem triple_value (h : Setup P T) (ha : small P ≤ a) (hb : small P ≤ b) (hne : b ≠ a) :
    apply P T (triple P a b) = -(slope (realSample P T) a b -
      slope (realSample P T) a a) / (b-a) := by
  have hf : Allowed P (secant P a b) := ⟨_,secant_bound h.toRegulated ha hb⟩
  have hg : Allowed P (secant P a a) := ⟨_,secant_bound h.toRegulated ha ha⟩
  have hk : Allowed P (fun v => secant P a b v - secant P a a v) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.smul (-1))
  rw [slope_eq h ha hb,slope_eq h ha ha,neg_div,div_eq_mul_inv,mul_comm,← neg_mul,
    ← sub h hf hg,← smul h hk]
  apply agree
  intro x
  have h₁ := (transfer h.toRegulated ha x).1
  have h₂ := (transfer h.toRegulated hb x).1
  have h₃ : (b:ℂ) - a ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  unfold triple secant fraction
  push_cast
  field_simp
  ring

theorem slope_derivative (h : Setup P T) (ha : small P ≤ a) :
    HasDerivWithinAt (slope (realSample P T) a) (-apply P T (triple P a a)) (Set.Ioi a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Set.Ioi a from lt_irrefl a),slope_fun_def_field]
  have hb : ∀ᶠ b in 𝓝[>] a, Bounded P (cost P * (8/small P)) (triple P a b) := by
    filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    exact triple_bound h.toRegulated ha (ha.trans hb.le)
  refine (stable h (triple_bound h.toRegulated ha ha) hb
    (fun x => (triple_cont h.toRegulated ha x).tendsto.mono_left nhdsWithin_le_nhds)).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hab : a < b)
  rw [triple_value h ha (ha.trans hab.le) hab.ne',neg_div,neg_neg]

theorem bend_eq (h : Setup P T) (ha : small P ≤ a) (hb : small P ≤ b) :
    bend (realSample P T) a b = apply P T (triple P a b) := by
  by_cases he : b = a
  · subst b
    rw [bend,slope,ite_eq_left rfl,right,
      (slope_derivative h ha).derivWithin (uniqueDiffWithinAt_Ioi a),neg_neg]
  rw [triple_value h ha hb he,bend,slope,ite_eq_right he,neg_div]
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
