/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostNode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pauli projection of the twelve marked metric terms
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open Single (Test Acts Converges bridge sampled sampled_mem probe cost away_ne)
open Ports.Uniform (Cover)

def total (P : Params) (D : Ct) (f : ℂ → ℂ) (p' p : Vec) : Vertex := fun μ => Matrix.of fun a b =>
  1/I * ∑ i, value (bare i) P D p' p (a,b,μ) f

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
  exact (h.scalar (1/I)).congr (fun _ _ _ => rfl)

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
end
end QED.ChainPilot.Twin.Ward.Host
end
