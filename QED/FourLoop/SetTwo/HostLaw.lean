/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A testable class of functionals for the regulated one-mark problem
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

abbrev Reader := (ℂ → ℂ) → ℝ

structure Functional (P : Params) (L : Reader) : Prop where
  plus : ∀ {f g}, Acts P f → Acts P g → L (fun z => f z + g z) = L f + L g
  real : ∀ {f}, Acts P f → ∀ c : ℝ, L (fun z => c * f z) = c * L f
  closed : ∀ {Y : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {B : ℝ},
    Converges P B atTop Y f → Tendsto (fun i => L (Y i)) atTop (𝓝 (L f))

theorem functional (hp : Regulated P) (D : Ct) : Functional P (hostValue P D) :=
  ⟨fun hf hg => add hp D hf hg,fun hf => scale hp D hf,fun h => h.host hp D⟩

variable {L : Reader}

theorem Functional.eq_on (h : Functional P L) (hf : Acts P f) (he : EqOn f g (zone P)) :
    L f = L g := by
  obtain ⟨B,hf⟩ := hf
  have hg : Test P B g :=
    ⟨hf.positive,hf.cont.congr he.symm,fun z hz => by rw [← he hz]; exact hf.bound z hz⟩
  have hh : Converges P B atTop (fun _ : ℕ => f) g :=
    ⟨hg,.of_forall (fun _ => hf),fun z hz => by rw [← he hz]; exact tendsto_const_nhds⟩
  exact tendsto_nhds_unique tendsto_const_nhds (h.closed hh)

theorem Functional.zero (h : Functional P L) : L (fun _ => 0) = 0 := by
  simpa using h.real (Acts.constant P 0) 0

theorem Functional.neg (h : Functional P L) (hf : Acts P f) : L (fun z => -f z) = -L f := by
  simpa using h.real hf (-1)

theorem Functional.sub (h : Functional P L) (hf : Acts P f) (hg : Acts P g) :
    L (fun z => f z - g z) = L f - L g := by
  have hn : Acts P (fun z => -g z) := by simpa using hg.scale (-1)
  simp only [sub_eq_add_neg,h.plus hf hn,h.neg hg]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
