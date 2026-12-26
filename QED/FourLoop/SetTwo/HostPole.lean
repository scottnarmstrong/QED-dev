/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Admissible simple photon poles in the common test space
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

def simple (a : ℝ) (z : ℂ) := z / (z + a)
def strength (P : Params) := (P.e^2 / (4*π^2))^2
def signal (P : Params) (T : ℝ) (z : ℂ) := (strength P:ℂ) * simple (P.m^2*T) z

theorem away_add (ha : 4*Tube.Second.threshold P ^ 2 ≤ a)
    (hz : z ∈ zone P) : a/4 ≤ ‖z+(a:ℂ)‖ := by
  have hz' : -(Tube.Second.threshold P^2) < QFT.Fold.Extension.height z := hz
  have hn (t : ℂ) : QFT.Fold.Extension.height t ≤ 3*‖t‖ := by
    unfold QFT.Fold.Extension.height
    linarith [Complex.re_le_norm t,neg_le_abs t.im,abs_im_le_norm t]
  have h := hn (z+(a:ℂ))
  simp only [QFT.Fold.Extension.height,add_re,add_im,ofReal_re,ofReal_im,add_zero] at h hz'
  linarith

theorem test_pole (hp : Regulated P) (ha : 4*Tube.Second.threshold P^2 ≤ a) :
    Test P (a/4)⁻¹ (simple a) := by
  have ht := Tube.Second.threshold_pos hp
  have h0 : 0 < a/4 := by nlinarith
  refine ⟨by positivity,continuousOn_id.div (continuousOn_id.add continuousOn_const)
    (fun z hz => norm_pos_iff.mp (h0.trans_le (away_add ha hz))),fun z hz => ?_⟩
  rw [simple,norm_div,div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ h0 (away_add ha hz)) (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _) (by positivity)

theorem signal_acts (hp : Regulated P) (ht : 4*Tube.Second.threshold P^2 ≤ P.m^2*T) :
    Acts P (signal P T) :=
  ⟨_,(test_pole hp ht).scale (strength P)⟩

theorem admits (ht : 4*Tube.Second.threshold P^2 ≤ P.m^2*T) :
    Photon.admits P T := by
  change (4 * (Tube.Second.threshold P / 8))^2 ≤ _
  nlinarith [sq_nonneg (Tube.Second.threshold P)]

theorem strength_pos (hp : Regulated P) : 0 < strength P := by
  have := hp.he
  unfold strength
  positivity

theorem strength_cancel (hp : Regulated P) : units P * strength P = 1 := by
  have := hp.he
  unfold units strength
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
