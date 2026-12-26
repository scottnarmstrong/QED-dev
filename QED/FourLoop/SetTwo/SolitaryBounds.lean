/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryScalar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform zero-transfer bound before integrating the spectral mass
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.Cubic (charge)
open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open scoped Real

open Metric

def numerator (P : Params) (D : Ct) (u T : ℝ) :=
  pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
    (sample P D (curveMomentum P.m u) (restMomentum P.m) T)

def quotient (P : Params) (D : Ct) (u T : ℝ) :=
  evenQuot (fun v => numerator P D v T) u

theorem cover (hp : Regulated P) {C : Plate n a 0} (hc : Drive.Sound C) (D : Ct) (t : Ends) :
    Ports.Uniform.Cover (Photon.admits P) (fun u T =>
      C.value P D (curveMomentum P.m u) (restMomentum P.m) t T) := by
  have h := (hc.first_control D t hp).vary (Unity.at_curve P.m) (Unity.at_rest P.m)
    (by rw [curveMomentum_zero];exact Unity.rest_band hp)
  have hi := Ports.Uniform.integrate (A:=Photon.admits P) (ψ:=Ports.Uniform.fraction P C.j) h
    (fun _ ht => Ports.Uniform.frac hp C.j ht)
  exact hi.scalar (zeta^(0+1))

theorem entry_cover (hp : Regulated P) (D : Ct) (j : PauliZeroLimit.Idx) :
    Ports.Uniform.Cover (Photon.admits P) (fun u T =>
      sample P D (curveMomentum P.m u) (restMomentum P.m) T j.1 j.2.1 j.2.2) := by
  let t : Ends := (j.2.1,j.2.2,j.1)
  have c := Ports.Uniform.Cover.sum (fun i => cover hp (Drive.charge i) D t)
  have m := Ports.Uniform.Cover.sum (fun i => cover hp (Drive.mass_ct i) D t)
  refine ((c.add m).scalar (1/I)).congr ?_
  intro u T _
  simp only [sample,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.add_apply,
    Finset.sum_apply,Matrix.sum_apply,Unity.read,Matrix.of_apply]
  rfl

theorem numerator_cover (hp : Regulated P) (D : Ct) :
    Ports.Uniform.Cover (Photon.admits P) (numerator P D) := by
  refine (Ports.Uniform.Cover.sum (fun j => (Ports.Uniform.weight P.m j).mul (entry_cover hp D j))).congr ?_
  exact fun u T _ => pauliNum_eq_sum_idx ..

theorem bound (hp : Regulated P) (D : Ct) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ T, Photon.admits P T →
      ‖quotient P D u T‖ ≤ B := by
  refine (numerator_cover hp D).even ?_
  intro T _
  rw [numerator,curveMomentum_zero,pauliNum_self _ _ dot_restMomentum]
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
