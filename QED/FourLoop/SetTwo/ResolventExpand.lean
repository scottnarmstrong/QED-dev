/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real-axis projection through finite complex sums and scalar multiples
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


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {w u : Ω → ℝ} {j : ℕ}

open QED.ChainPilot.Dispersion (Density)
open QED.ChainPilot.Dispersion.Continuation (atom term pole analytic zero_integrable section_int quarter)
open QED.ChainPilot.Spectral (b_pos)
variable {M y : ℝ} {c : ℂ}

theorem projects (hp : Regulated P) (hj : Vanishes P J)
    (h : Expansion (Tube.Second.threshold P) 1 f) : Projects P J f := by
  induction h with
  | line d r h => exact projects_line hp hj d r h
  | add _ _ ih ik =>
    intro c
    obtain ⟨g,hg,kg,eg⟩ := ih c
    obtain ⟨l,hl,kl,el⟩ := ik c
    refine ⟨_,hg.add hl,kg.add hj.toRule kl,fun s hs => ?_⟩
    simp only [Pi.add_apply,eg s hs,el s hs,mul_add,add_re,ofReal_add]
  | scale a _ ih =>
    intro c
    simpa only [mul_assoc] using ih (c*a)

theorem kernel (hp : Regulated P) (hj : Vanishes P J)
    (h : Expansion (Tube.Second.threshold P) 1 f)
    (he : ∀ s : ℝ, 0 < s → ((f s).re:ℂ) = f s) : J f = 0 := by
  obtain ⟨g,hg,kg,eg⟩ := projects hp hj h 1
  have hh := h.holomorphic (Tube.Second.threshold_pos hp)
  refine (kg.same hj.toRule (QFT.Fold.Extension.from_real hg hh
    (convex P).isPreconnected (origin hp) ?_)).2
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simpa only [one_mul,he s hs] using eg s hs
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
