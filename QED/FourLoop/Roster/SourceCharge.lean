/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceNull
public import QED.GradedProof.V5ZeroDirac
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance leaves one complex number in the on-shell charge condition
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Source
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
open Plane
open QED.GradedProof QED.GradedProof.GEx2 QED.TwoLoop.ReflCovariance
variable {k : ℕ} {s a c b : ℝ}

def temporal (m : ℝ) (F : Vec → OrderNine.Vertex) : ℂ :=
  trace (massProj m (restVec m) * F (restVec m) 0 * massProj m (restVec m)) / (8*(m:ℂ)^2)

def OnShell (m : ℝ) (F : Vec → OrderNine.Vertex) (z : ℂ) :=
  ∀ p : Vec, dot p p = -m^2 → 0 < p 0 → ∀ μ, sameSpin m p p (F p μ) (z • gamma μ)

theorem temporal_eq {m : ℝ} {F : Vec → OrderNine.Vertex} {z : ℂ} (hm : 0 < m)
    (h : OnShell m F z) : temporal m F = z := by
  have hx := h (restVec m) (rest_dot _) hm 0
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold temporal
  unfold sameSpin at hx
  rw [hx,Matrix.mul_smul,Matrix.smul_mul,trace_smul,projector_norm,smul_eq_mul,
    mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hm'))]

theorem charge_shape (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4) :
    OnShell P.m (charge0 P D k) (temporal P.m (charge0 P D k)) := by
  have hc (M : RealMat) (S T : Mat) (h : IsSpinLift M S T)
      (p : Vec) (ho : dot p p = -P.m^2) (_ : 0 < p 0) (_ : 0 < (M *ᵥ p) 0) (μ : Idx) :
      S * charge0 P D k (M *ᵥ p) μ * T = vecAct M (charge0 P D k p) μ :=
    Plane.selected hp hd (fun C _ => IsOnePI C) (K:=2*k+1) (by omega)
      (fun _ _ _ hx => hx) h (Network.spacelike hp ho ho (by simp [dot_eq])) μ
  obtain ⟨z,hz⟩ := V5Zero.Dirac.exists_sandwich_eq_of_cov hp.hm (charge0 P D k) hc
  have hv : OnShell P.m (charge0 P D k) z := by
    intro p ho ht μ
    rw [sameSpin_iff hp.hm ho ho]
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact hz p ho ht μ
  rwa [temporal_eq hp.hm hv]

theorem charge_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    ChargeData P (OrderNine.flavors P) (cleared D 2) 3 electron c ↔
      temporal P.m (charge0 P (cleared D 2) 3) = c := by
  rw [PowerCounting.charge_iff hp (clear_lower hd)]
  change (∀ p, dot p p = -P.m^2 → 0 < p 0 → ∀ μ u w, _ → _ → _) ↔ _
  rw [← charge_check hp.hm (F:=charge0 P (cleared D 2) 3)]
  refine ⟨fun h => temporal_eq hp.hm h,fun h => ?_⟩
  have hx := charge_shape hp (clear_lower hd) (k:=3) (by decide)
  rwa [h] at hx

end
end QED.PowerCounting.Source
end
