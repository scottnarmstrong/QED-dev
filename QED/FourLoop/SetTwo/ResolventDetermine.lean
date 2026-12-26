/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventExpand
public import QED.FourLoop.SetTwo.ResolventSubtract
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The regulated II(a) value is determined by the massive photon hosts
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

open QED.Graded QED.GradedProof QED.ChainProof QED.ChainProof.HCValue
open QED.TwoLoop.VPHalfAtAssembly QED.ChainProof.SetAKS QED.ChainProof.SetARegLim
open QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.Chain QED.Chain.ChainB

theorem real_axis (hp : Physical P) (h : Valid P f) (s : ℝ) (hs : 0 < s) :
    ((f s).re:ℂ) = f s := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  have ha : SetAAdm P P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ D :=
    ⟨hp.h₁,hp.h₂,hp.ha,hp.hb,hp.hγ,hp.hΛ,hp.hL,hp.ht,hd⟩
  obtain ⟨A,hA⟩ := exists_isPol hp.hm ha
  have ht := Tube.Second.threshold_pos hp.toRegulated
  have hl : -(4 * P.m^2) < s := by nlinarith
  have hr := pol_im_eq_zero P (flavors P) D leptonRep P.m hp.hm (regFlavors_mass_ge ha) hp.hγ hp.hΛ
    leptonRep_idem (leptonFlavors_blockPV₁ P noHeavy hp.ha fun j => j.elim0)
    (leptonFlavors_blockPV₂ P noHeavy hp.hb fun j => j.elim0)
    (hD_of_renormalized _ _ _ hd) hA hl
  rw [h.2 s ((neg_lt_zero.mpr (sq_pos_of_pos ht)).trans hs),Tube.Second.form,
    setAPol_eq hp.he hp.hm ha hA hl]
  exact Complex.ext rfl (by simpa using hr.symm)

theorem unique (hp : Physical P) (hf : Rule P F) (hg : Rule P G)
    (he : ∀ T, floorMass P ≤ P.m^2*T → F (signal P T) = G (signal P T))
    (h : Valid P f) : F f = G f := by
  have hj := vanishes hp.toRegulated hf hg he
  have hk := kernel hp.toRegulated hj h.1 (real_axis hp h)
  simpa [normalize,h.zero hp,sub_eq_zero] using hk

theorem evaluate (hp : Physical P) (hg : Rule P G)
    (he : ∀ T, floorMass P ≤ P.m^2*T → G (signal P T) = Cubic.host P P.mγ P.Λ T)
    (h : Valid P f) : full P = G f := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  rw [full_eq hp hd h]
  exact unique hp (restrict (functional hp.toRegulated D)) hg
    (fun T ht => (at_signal hp hd ht).trans (he T ht).symm) h
theorem determine (hp : Physical P) (hg : Functional P G)
    (he : ∀ T, floorMass P ≤ P.m^2*T → G (signal P T) = Cubic.host P P.mγ P.Λ T)
    (h : Valid P f) : full P = G f := evaluate hp (restrict hg) he h
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
