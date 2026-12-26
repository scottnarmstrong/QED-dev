/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the complete sampled Pauli quotient
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
variable {T : ℝ} {L : ℕ}
open Metric

def entry (P : Params) (D : Ct) (j : Idx) (u T : ℝ) :=
  Photon.sampled P D (curveMomentum P.m u) (restMomentum P.m) T j.1 j.2.1 j.2.2

def numerator (P : Params) (D : Ct) (u T : ℝ) :=
  pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
    (Photon.sampled P D (curveMomentum P.m u) (restMomentum P.m) T)

def quotient (P : Params) (D : Ct) (u T : ℝ) :=
  evenQuot (fun v => numerator P D v T) u

theorem entry_cover (hp : Regulated P) (D : Ct) (j : Idx) :
    Cover (Photon.admits P) (entry P D j) := by
  let t : Ends := (j.2.1,j.2.2,j.1)
  have h := Cover.sum (fun i => host hp (Drive.raw i) D t)
  have c := Cover.sum (fun i => host hp (Drive.charge i) D t)
  have m := Cover.sum (fun i => host hp (Drive.mass_ct i) D t)
  refine ((h.add (c.add m)).scalar (1/I)).congr ?_
  intro u T _
  rw [entry,Photon.sampled,Matrix.of_apply,
    collect (fun S => Photon.lineValue P D (curveMomentum P.m u) (restMomentum P.m) t S T)]

theorem numerator_cover (hp : Regulated P) (D : Ct) :
    Cover (Photon.admits P) (numerator P D) := by
  refine (Cover.sum (fun j => (weight P.m j).mul (entry_cover hp D j))).congr ?_
  exact fun u T _ => pauliNum_eq_sum_idx ..

theorem bound (hp : Regulated P) (D : Ct) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ T, Photon.admits P T →
      ‖quotient P D u T‖ ≤ B := by
  refine (numerator_cover hp D).even ?_
  intro T _
  rw [numerator,curveMomentum_zero,pauliNum_self _ _ dot_restMomentum]

theorem converge (hp : Physical P) (hd : lower P D) (h : Regular P T) :
    Tendsto (fun u => quotient P D u T) (𝓝[≠] 0) (𝓝 (Local.image P T)) :=
  Local.sample_pauli hp h hd
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
