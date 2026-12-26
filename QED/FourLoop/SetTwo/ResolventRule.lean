/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostSites
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Closed linear tests on holomorphic input functions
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

def Fits (P : Params) (f : ℂ → ℂ) := Acts P f ∧ AnalyticOnNhd ℂ f (zone P)

theorem Fits.same (h : Fits P f) (he : EqOn f g (zone P)) :
    Fits P g := by
  refine ⟨h.1.same he,fun z hz => (h.2 z hz).congr ?_⟩
  filter_upwards [(Dispersion.Continuation.opened _).mem_nhds hz] with w hw
  exact he hw

theorem Fits.constant (P : Params) (c : ℂ) : Fits P (fun _ => c) :=
  ⟨.constant P c,analyticOnNhd_const⟩

theorem Fits.add (hf : Fits P f) (hg : Fits P g) :
    Fits P (fun z => f z + g z) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem Fits.scale (c : ℂ) (hf : Fits P f) : Fits P (fun z => c * f z) :=
  ⟨hf.1.scale c,analyticOnNhd_const.mul hf.2⟩

structure Rule (P : Params) (J : Reader) : Prop where
  plus : ∀ {f g}, Fits P f → Fits P g → J (fun z => f z + g z) = J f + J g
  real : ∀ {f}, Fits P f → ∀ c : ℝ, J (fun z => c * f z) = c * J f
  closed : ∀ {Y : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {B : ℝ}, Converges P B atTop Y f →
    AnalyticOnNhd ℂ f (zone P) → (∀ n, AnalyticOnNhd ℂ (Y n) (zone P)) →
    Tendsto (fun i => J (Y i)) atTop (𝓝 (J f))

theorem restrict (h : Functional P J) : Rule P J :=
  ⟨fun hf hg => h.plus hf.1 hg.1,fun hf => h.real hf.1,fun hY _ _ => h.closed hY⟩

theorem Rule.eq_on (h : Rule P J) (hf : Fits P f) (he : EqOn f g (zone P)) :
    J f = J g := by
  obtain ⟨B,ht⟩ := hf.1
  have hg : Test P B g :=
    ⟨ht.positive,ht.cont.congr he.symm,fun z hz => by rw [← he hz]; exact ht.bound z hz⟩
  have hh : Converges P B atTop (fun _ : ℕ => f) g :=
    ⟨hg,.of_forall (fun _ => ht),fun z hz => by rw [← he hz]; exact tendsto_const_nhds⟩
  exact tendsto_nhds_unique tendsto_const_nhds (h.closed hh (hf.same he).2 fun _ => hf.2)

theorem Rule.zero (h : Rule P J) : J (fun _ => 0) = 0 := by
  simpa using h.real (Fits.constant P 0) 0

theorem Rule.neg (h : Rule P J) (hf : Fits P f) : J (fun z => -f z) = -J f := by
  simpa using h.real hf (-1)

theorem Rule.sub (h : Rule P J) (hf : Fits P f) (hg : Fits P g) :
    J (fun z => f z - g z) = J f - J g := by
  have hn : Fits P (fun z => -g z) := by simpa using hg.scale (-1)
  simp only [sub_eq_add_neg,h.plus hf hn,h.neg hg]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
