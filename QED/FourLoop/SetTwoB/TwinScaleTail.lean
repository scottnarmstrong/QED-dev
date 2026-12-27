/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleTadpole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Evaluate the radial factor at fixed photon cutoffs
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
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
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open Drive (Factor additional mass spectral Growth)

def tailValue (P : Params) (T : ℝ) := photonTail (Balance.single P T) 0

theorem tail_eq (hp : Regulated P) (hlt : P.mγ < P.Λ) (ht : 4 ≤ T) :
    zeta * Axial.tail P T = I * (π:ℂ)^2 * tailValue P T := by
  have hh := QED.ChainPilot.Cubic.Long.tadpole hp.hm P.mγ P.Λ T hp.hγ hlt (by linarith)
  have eqn := tendsto_nhds_unique (scalar_limit hp ht) hh
  have hne : Drive.jump P ≠ 0 := by
    have hs : P.Λ^2 - P.mγ^2 ≠ 0 := sub_ne_zero.mpr (pow_lt_pow_left₀ hlt hp.hγ.le
      (show 2 ≠ 0 by decide)).ne'
    simpa only [Drive.jump,ofReal_sub,ofReal_pow] using ofReal_ne_zero.mpr hs
  have hn : 4 * (zeta * sample P T) =
      4 * (π:ℂ)^2 * tailValue P T / Drive.jump P ^ 2 * I := by
    simpa only [tailValue,Balance.single,Drive.jump,ofReal_div,ofReal_mul,ofReal_pow,
      ofReal_sub,ofReal_ofNat] using eqn
  rw [tail_sample hp ht]
  calc
    _ = Drive.jump P ^ 2 * (4 * (zeta * sample P T)) / 4 := by ring
    _ = _ := by rw [hn];field_simp
end
end QED.ChainPilot.Twin.Ward.Link
end
