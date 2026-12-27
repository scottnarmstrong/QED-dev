/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostLinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stability under bounded pointwise limits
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

variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

variable [l.IsCountablyGenerated]

theorem total_limit (h : Converges P B l Y f) (hp : Regulated P)
    (D : Ct) (t : Ends) (hb : band P p' p) :
    Tendsto (fun i => total P D (Y i) p' p t.2.2 t.1 t.2.1) l
      (𝓝 (total P D f p' p t.2.2 t.1 t.2.1)) := by
  rcases t with ⟨a,b,μ⟩
  let t : Ends := (a,b,μ)
  simp only [total,Matrix.of_apply]
  exact Tendsto.const_mul _ (tendsto_finsetSum _ (fun i _ => step h hp (Drive.raw i) D t hb))

theorem numerator_limit (h : Converges P B l Y f) (hp : Regulated P) (D : Ct) :
    ∀ᶠ u in 𝓝 (0:ℝ), Tendsto (fun i => numerator P D u (Y i)) l
      (𝓝 (numerator P D u f)) := by
  filter_upwards [Unity.nearby hp] with u hu
  simp only [numerator,pauliNum_eq_sum_idx]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (total_limit h hp D (j.2.1,j.2.2,j.1) hu.1).const_mul _

theorem stable (h : Converges P B l Y f) (hp : Regulated P) (D : Ct) :
    Tendsto (fun i => response P D (Y i)) l (𝓝 (response P D f)) :=
  (cover hp D B).stable (fun y _ => rest P D y) h.limit h.bounded (numerator_limit h hp D)
end
end QED.ChainPilot.Twin.Ward.Host
end
