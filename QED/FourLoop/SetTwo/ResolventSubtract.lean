/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove the constant ambiguity at zero momentum
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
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

variable {F G J : Reader}


def normalize (F G : Reader) (f : ℂ → ℂ) :=
  F f - G f - (f 0).re * (F (fun _ => 1) - G (fun _ => 1))

theorem normalized (hp : Regulated P) (hf : Rule P F) (hg : Rule P G) :
    Rule P (normalize F G) := by
  constructor
  · intro f g ha hb
    unfold normalize
    rw [hf.plus ha hb,hg.plus ha hb,Complex.add_re]
    ring
  · intro f ha c
    unfold normalize
    rw [hf.real ha c,hg.real ha c,Complex.mul_re,ofReal_re,ofReal_im]
    ring
  · intro Y f B h ha hb
    exact ((hf.closed h ha hb).sub (hg.closed h ha hb)).sub
      ((Complex.continuous_re.continuousAt.tendsto.comp (h.pointwise 0 (origin hp))).mul_const _)

theorem vanishes (hp : Regulated P) (hf : Rule P F) (hg : Rule P G)
    (he : ∀ T, floorMass P ≤ P.m^2*T → F (signal P T) = G (signal P T)) :
    Vanishes P (normalize F G) := by
  refine ⟨normalized hp hf hg,by simp [normalize],fun a ha => ?_⟩
  have hm := hp.hm
  have ht : P.m^2*(a/P.m^2) = a := by field_simp
  have h := he (a/P.m^2) (by rwa [ht])
  have hk : Fits P (simple a) := fit_pole hp ha
  have hs : signal P (a/P.m^2) = (fun z => (strength P:ℂ)*simple a z) := by
    funext z
    rw [signal,ht]
  rw [hs,hf.real hk,hg.real hk] at h
  have hh := mul_left_cancel₀ (strength_pos hp).ne' h
  rw [normalize,hh,sub_self]
  simp [simple]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
