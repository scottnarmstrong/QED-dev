/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPIdentification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Differentiate the actual trace wherever the physical denominators are nonzero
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
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {p : W}

theorem d_pair {u : W → Mom} (hu : DifferentiableAt ℂ u p)
    (hn : denC m P.ε (u p) ≠ 0) (a : Id) :
    DifferentiableAt ℂ (fun y => pairC P m a (u y)) p :=
  (differentiableAt_const (gamma a)).mul (differentiableAt_epC m P.ε hu hn)

theorem d_extra {u : W → Mom} (hu : DifferentiableAt ℂ u p)
    (hn : denC m P.ε (u p) ≠ 0) (c : Extra) :
    DifferentiableAt ℂ (fun y => extraC P m (u y) c) p := by
  rcases c with _|⟨a,b⟩
  · exact differentiableAt_const _
  unfold extraC kinC
  exact (((differentiableAt_const (a:ℂ)).smul (differentiableAt_slashC hu)).add
    (differentiableAt_const (((b*m:ℝ):ℂ) • (1:Mat)))).mul (differentiableAt_epC m P.ε hu hn)

theorem d_two {u v : W → Mom} (hu : DifferentiableAt ℂ u p) (hv : DifferentiableAt ℂ v p)
    (h : Safe P P.ε (u p)) (g : Safe P P.ε (v p)) (a : Duo) (c : Extra) :
    DifferentiableAt ℂ (fun y => twoC P a c (u y) (v y)) p := by
  unfold twoC pv
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.const_mul ?_ _
  exact differentiableAt_trace (((d_pair hu (h i) _).mul (d_pair hv (g i) _)).mul
    (d_extra hv (g i) _))

theorem d_light {u : W → Mom} (hu : DifferentiableAt ℂ u p)
    (hn : Clear P P.ε (u p)) (a b : Id) :
    DifferentiableAt ℂ (fun y => phC P.mγ P.Λ P.ε (u y) a b) p := by
  unfold phC
  exact (differentiableAt_const _).mul
    ((differentiableAt_inv_denC P.mγ _ hu (hn _ ((min_le_right _ _).trans (min_le_left _ _)))).sub
      (differentiableAt_inv_denC P.Λ _ hu (hn _ ((min_le_right _ _).trans (min_le_right _ _)))))

theorem d_four {u : W → Mom} {v : W → Id → Mom} (hu : DifferentiableAt ℂ u p)
    (hv : ∀ i, DifferentiableAt ℂ (fun y => v y i) p) (h : Clear P P.ε (u p))
    (g : ∀ i, Safe P P.ε (v p i)) (a : Id → Id → Id → Id) :
    DifferentiableAt ℂ (fun y => fourC P a (v y) (u y)) p := by
  unfold fourC pv
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (d_light hu h i j).mul (DifferentiableAt.fun_sum fun f _ => ?_)
  have hp (r : Id) := d_pair (P:=P) (hv r) (g r f) (a i j r)
  exact (differentiableAt_trace ((((hp 0).mul (hp 1)).mul (hp 2)).mul (hp 3))).const_mul _
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
