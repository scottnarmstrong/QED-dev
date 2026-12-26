/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneEntry
public import QED.FourLoop.PowerCounting.DiskSelected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the contraction identity in a neighborhood of zero external momenta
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
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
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
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Network

theorem scaling (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    ExternalCurve (fun t => t • po) (fun t => t • pi) (fun t => t • q) := by
  have he : EntireLift (fun t : ℝ => (t:ℂ)) := ⟨id,differentiable_id,fun _ => rfl⟩
  exact ⟨fun i => Curve.smul (po i) he,fun i => Curve.smul (pi i) he,fun i => Curve.smul (q i) he⟩

theorem zero_parts (C : Contraction nf na κ) : extPart C 0 0 0 = 0 := by
  funext i
  simp [extPart,externalMomentum]

theorem clear_near (hp : Regulated P) (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, Clear P (flavors P) (t • po) (t • pi) (t • q) C 0 :=
  Clear.open_path (by simp only [zero_smul]; exact straight hp (zero_parts C)) (scaling po pi q)

theorem cont_parts (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    Continuous (fun t : ℝ => extPart C (t • po) (t • pi) (t • q)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h := EntireLift.continuous ((scaling po pi q).line i)
  simpa only [Function.comp_def,cv,Complex.ofReal_re] using
    continuous_re.comp ((continuous_apply j).comp h)

theorem act_scale (M : RealMat) (t : ℝ) {d : ℕ} (p : Fin d → Vec) :
    t • act M p = act M (t • p) :=
  funext fun i => ((Matrix.mulVecLin M).map_smul t (p i)).symm

theorem small (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (h : IsSpinLift M S T)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ e,
      entry P D C g (t • act M po) (t • act M pi) (t • act M q) e =
      ∑ b, outer M S T e b * entry P D C g (t • po) (t • pi) (t • q) b := by
  have hr := orbit hp hc h (cont_parts C (act M po) (act M pi) (act M q)).continuousAt
    (by simp only [zero_smul,zero_parts])
  filter_upwards [hr,clear_near hp C po pi q,
    clear_near hp C (act M po) (act M pi) (act M q)] with t ho ht ht'
  intro e
  rw [straight_entry hp hc hd ht',← ho D g (t • act M pi) (t • act M q) e,
    act_scale,act_scale,act_scale,moved hp hc hd ht h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [straight_entry hp hc hd ht];ring

end
end QED.PowerCounting.Plane
end
