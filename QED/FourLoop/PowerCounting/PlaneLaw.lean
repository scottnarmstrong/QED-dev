/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneSum
public import QED.FourLoop.PowerCounting.JointWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lorentz covariance for all selectors of proper vertices through order nine
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi q : Fin 1 → Vec}
open Network

theorem sandwich (Sel : Selector) {K : ℕ} (h : IsSpinLift M S T)
    (hc : Covariant M S T
      (chosenEntries P D Sel K (fun _ => p') (fun _ => p) (fun _ => p'-p))
      (chosenEntries P D Sel K (fun _ => M *ᵥ p') (fun _ => M *ᵥ p)
        (fun _ => M *ᵥ p'-M *ᵥ p))) (μ : Idx) :
    S * vertex0 P D Sel K (M *ᵥ p') (M *ᵥ p) μ * T =
      vecAct M (vertex0 P D Sel K p' p) μ := by
  let X := vertex0 P D Sel K p' p
  let Y := vertex0 P D Sel K (M *ᵥ p') (M *ᵥ p)
  change S * Y μ * T = vecAct M X μ
  have he : Y μ = T * vecAct M X μ * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := hc (embed (i,j,μ))
    rw [← embed.sum_comp] at hv
    simp only [Fintype.sum_prod_type,embed_action] at hv
    change Y μ i j = ∑ α, ∑ β, ∑ ν, T i α * S β j * (M μ ν : ℂ) * X ν α β at hv
    rw [hv]
    simp only [vecAct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,h.mul_eq_one,Matrix.one_mul,
    Matrix.mul_assoc,h.mul_eq_one,Matrix.mul_one]

theorem selected (hp : Regulated P) (hd : OrderNine.lower P D) (Sel : Selector)
    {K : ℕ} (hk : K ≤ 9)
    (hs : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (h : IsSpinLift M S T) (hr : VertexRegion P p' p) (μ : Idx) :
    S * vertex0 P D Sel K (M *ᵥ p') (M *ᵥ p) μ * T =
      vecAct M (vertex0 P D Sel K p' p) μ := by
  refine sandwich Sel h (chosen_sum Sel ?_) μ
  intro N κ C g hg hc
  have hi := hs C g hg hc
  exact contraction hp hi (ninth hd hi (by decide) (hg.le.trans hk) _) h hr

theorem total (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : IsSpinLift M S T) (hr : VertexRegion P p' p) (μ : Idx) :
    S * total0 P D (M *ᵥ p') (M *ᵥ p) μ * T =
      vecAct M (total0 P D p' p) μ :=
  selected hp hd (fun C _ => IsOnePI C) le_rfl (fun _ _ _ hc => hc) h hr μ

theorem transforms (hp : Regulated P) (hd : OrderNine.lower P D) :
    Joint.Transforms P D := by
  intro M S T h p' p hs _ _ μ
  exact total hp hd h (spacelike hp hs.1 hs.2.1 hs.2.2.2.2.le) μ

theorem law : Joint.LorentzLaw :=
  fun _ hp _ hd => transforms hp hd.lower

end
end QED.PowerCounting.Plane
end
