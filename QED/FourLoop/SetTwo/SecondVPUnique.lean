/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPReal
public import QED.FourLoop.Quadrature.ResolveSquare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniqueness of the marked tensor on the full open contour
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}
open QED.PowerCounting (CLoops Times Spaces move bent deform)
open QED.Integration.ThreeLoop QED.OneLoop
variable {b : ℝ}
open QED.PowerCounting (pole_eq inner_nz linear_inner time_bound inverse_rule innerCost innerCost_pos)
open QED.ChainPilot QED.ChainProof.SetANestedAt QED.TwoLoop.VPHalfAtAssembly
open QED.ChainProof QED.GradedProof QED.GradedProof.RPi4
open QED.Graded

variable {ζ : ℂ}

def Boundary (P : Params) (W : Panel.Link) :=
  ∀ (u : Space) (a : Duo), AnalyticOnNhd ℂ (fun z => W (mk z u) a) (strip (threshold P)) ∧
    ∀ b : ℝ, |b| < threshold P/2 →
      W (mk b u) a = I * form P (Minkowski.dot (pack b u) (pack b u)) * tensor (mk b u) a

theorem boundary (hp : KS.Physical P) (hd : OrderNine.lower P D) :
    Boundary P (second P D 0) :=
  fun u a => ⟨analytic_second hp.toRegulated D a le_rfl u,fun _ hb => original hp hd hb u a⟩

theorem along {F G : ℂ → ℂ} (hp : Regulated P)
    (hf : AnalyticOnNhd ℂ F (strip (threshold P))) (hg : AnalyticOnNhd ℂ G (strip (threshold P)))
    (h : ∀ b : ℝ, |b| < threshold P/2 → F b = G b) (hz : ζ ∈ strip (threshold P)) :
    F ζ = G ζ := by
  have h₀ : (0:ℂ) ∈ strip (threshold P) := by
    simpa using on_real (show |(0:ℝ)| < threshold P/2 by simpa using half_pos (threshold_pos hp))
  refine QFT.Fold.Extension.from_real hf hg (convex_strip _).isPreconnected h₀ ?_ hz
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, |t| < threshold P/2 :=
    (continuous_abs.tendsto _).eventually (gt_mem_nhds (by simpa using half_pos (threshold_pos hp)))
  exact (h₁.filter_mono nhdsWithin_le_nhds).mono h

theorem Boundary.unique {A B : Panel.Link} (h : Boundary P A) (g : Boundary P B)
    (hp : Regulated P) (hz : ζ ∈ strip (threshold P)) (u : Space) (a : Duo) :
    A (mk ζ u) a = B (mk ζ u) a :=
  along hp (h u a).1 (g u a).1 (fun b hb =>
    ((h u a).2 b hb).trans ((g u a).2 b hb).symm) hz

theorem independent {E : Ct} (hp : KS.Physical P)
    (hd : OrderNine.lower P D) (he : OrderNine.lower P E)
    (hz : ζ ∈ strip (threshold P)) (u : Space) (a : Duo) :
    second P D 0 (mk ζ u) a = second P E 0 (mk ζ u) a :=
  (boundary hp hd).unique (boundary hp he) hp.toRegulated hz u a
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
