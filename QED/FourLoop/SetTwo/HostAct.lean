/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostFunction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Closure of the analytic test domain under linear operations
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

theorem Test.weaken (h : Test P B f) (hle : B ≤ A) : Test P A f :=
  ⟨h.positive.trans hle,h.cont,fun z hz =>
    (h.bound z hz).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

theorem Test.add (hf : Test P B f) (hg : Test P A g) :
    Test P (B+A) (fun z => f z + g z) := by
  refine ⟨add_nonneg hf.positive hg.positive,hf.cont.add hg.cont,fun z hz => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound _ hz) (hg.bound _ hz))

theorem Test.scale (c : ℂ) (hf : Test P B f) : Test P (‖c‖*B) (fun z => c * f z) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.positive,continuousOn_const.mul hf.cont,fun z hz => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound _ hz) (norm_nonneg _)

theorem Test.constant (P : Params) (c : ℂ) : Test P ‖c‖ (fun _ => c) :=
  ⟨norm_nonneg _,continuousOn_const,fun _ _ =>
    le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))⟩

theorem Acts.add (hf : Acts P f) (hg : Acts P g) : Acts P (fun z => f z + g z) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  exact ⟨_,hf.add hg⟩

theorem Acts.scale (c : ℂ) (hf : Acts P f) : Acts P (fun z => c * f z) := by
  obtain ⟨_,hf⟩ := hf
  exact ⟨_,hf.scale c⟩

theorem Acts.same (hf : Acts P f) (he : EqOn f g (zone P)) : Acts P g := by
  obtain ⟨b,hb⟩ := hf
  exact ⟨b,hb.positive,hb.cont.congr he.symm,fun z hz => by rw [← he hz]; exact hb.bound z hz⟩

theorem Acts.constant (P : Params) (c : ℂ) : Acts P (fun _ => c) := ⟨_,Test.constant P c⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
