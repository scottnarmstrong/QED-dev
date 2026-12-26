/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkKernel
public import QED.FourLoop.Roster.SoftPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From a linearly growing scalar test to the uniform Pauli reading of raw II(a)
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

def entry (P : Params) (D : Ct) (j : Idx) (u : ℝ) (f : ℂ → ℂ) :=
  total P D f (curveMomentum P.m u) (restMomentum P.m) j.1 j.2.1 j.2.2

def numerator (P : Params) (D : Ct) (u : ℝ) (f : ℂ → ℂ) :=
  pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
    (total P D f (curveMomentum P.m u) (restMomentum P.m))

def quotient (P : Params) (D : Ct) (u : ℝ) (f : ℂ → ℂ) :=
  evenQuot (fun v => numerator P D v f) u

def response (P : Params) (D : Ct) (f : ℂ → ℂ) :=
  Uniform.second (fun v => numerator P D v f)

theorem entry_cover (hp : Regulated P) (D : Ct) (B : ℝ) (j : Idx) :
    Cover (Test P B) (entry P D j) := by
  let t : Ends := (j.2.1,j.2.2,j.1)
  have h := Cover.sum (fun i => host hp (Drive.raw i) D t B)
  have c := Cover.sum (fun i => host hp (Drive.charge i) D t B)
  have m := Cover.sum (fun i => host hp (Drive.mass_ct i) D t B)
  exact ((h.add (c.add m)).scalar (1/I)).congr (fun _ _ _ => rfl)

theorem cover (hp : Regulated P) (D : Ct) (B : ℝ) :
    Cover (Test P B) (numerator P D) := by
  refine (Cover.sum (fun j => (Uniform.weight P.m j).mul (entry_cover hp D B j))).congr ?_
  exact fun u f _ => pauliNum_eq_sum_idx ..

theorem rest (P : Params) (D : Ct) (f : ℂ → ℂ) : numerator P D 0 f = 0 := by
  rw [numerator,curveMomentum_zero,pauliNum_self _ _ dot_restMomentum]

theorem bound (hp : Regulated P) (D : Ct) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ f, Test P B f → ‖quotient P D u f‖ ≤ K :=
  (cover hp D B).even (fun f _ => rest P D f)

theorem limit (hp : Regulated P) (D : Ct) (h : Acts P f) :
    PiecePauli P.m (total P D f) (response P D f) := by
  obtain ⟨B,hf⟩ := h
  exact (cover hp D B).limit hf (rest P D f)

open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger

theorem raw_curve (hp : Physical P) (hd : OrderNine.lower P D)
    (h : Expansion (Tube.Second.threshold P) 1 f) (hf : Matches P f) :
    PiecePauli P.m (Soft.value (Campaign.raw (lookup roster) .IIa) P D) (response P D f) := by
  refine Soft.near (limit hp.toRegulated D (of_expansion hp.toRegulated h)) ?_
  filter_upwards [Unity.nearby hp.toRegulated] with u hu
  exact (fixed hp hd hu.1 h hf).2

theorem physical (hp : Physical P) (hd : OrderNine.lower P D)
    (h : Expansion (Tube.Second.threshold P) 1 f) (hf : Matches P f) {η : ℝ} (hη : 0 < η) :
    OrderNine.At (Campaign.raw (lookup roster) .IIa)
      (Soft.reading P (response P D f)) η P D :=
  (Soft.job hp.toRegulated hd (j:=.IIa) (by decide) (by decide)).at_reading
    hp.toRegulated (raw_curve hp hd h hf) hη

theorem reduction (hp : Physical P) (hd : OrderNine.lower P D) :
    ∃ f, Expansion (Tube.Second.threshold P) 1 f ∧ Matches P f ∧
      ∀ η > 0, OrderNine.At (Campaign.raw (lookup roster) .IIa)
        (Soft.reading P (response P D f)) η P D := by
  obtain ⟨f,hf,hv⟩ := QED.ChainPilot.Dispersion.Continuation.exists_expansion hp hd
  exact ⟨f,hf,hv,fun _ hη => physical hp hd hf hv hη⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
