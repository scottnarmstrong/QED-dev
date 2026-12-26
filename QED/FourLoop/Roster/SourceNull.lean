/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceLocus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vacuum condition on the light cone reduces to two entries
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
open SE2 (nullVec dot_nullVec reflect_sub_self)
open VP2 (TCov rAct rAct_of_eq cov_fix)
variable {w : Vec → Idx → Idx → ℂ} {r : ℝ}

theorem on_null (hw : TCov r w) (hr : -r^2 < 0)
    (hcont : Tendsto (fun t : ℝ => w (t • nullVec) 2 2) (𝓝[>] 0) (𝓝 (w 0 2 2)))
    (hz : w 0 2 2 = 0) (hn : dot p p = 0) (μ ν : Idx) :
    w p μ ν = w nullVec 0 0 * ((p μ * p ν : ℝ):ℂ) := by
  by_cases hp : p = 0
  · subst p
    have hc : -r^2 < dot 0 0 := by rwa [hn]
    have hh := canonical hw hc rfl rfl rfl hz
    have hx : w 0 0 1 = 0 := VP2.eq_zero_of_flip hw 0 rfl hc (by decide)
    have h01 := congrFun (congrFun hh 0) 1
    simp [nullVec,hx] at h01
    rw [hh]
    simp [h01.symm]
  have h22 := (at_zero hw hr hcont).trans hz
  have hh := canonical hw (p:=nullVec) (by rwa [dot_nullVec]) rfl rfl rfl h22
  have h0 : w nullVec = fun i j => -w nullVec 0 0 * VP2.vpT nullVec i j := by
    refine hh.trans ?_
    simp [VP2.vpT,dot_nullVec]
  rw [VP2.form_of_null hw hr hp hn h0]
  simp [VP2.vpT,hn]

theorem light_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    PhotonData P (OrderNine.flavors P) (cleared D 2) 3 b ↔
      vacuum0 P (cleared D 2) 3 0 2 2 = 0 ∧
      vacuum0 P (cleared D 2) 3 PowerCounting.ray 0 0 = b := by
  rw [PowerCounting.light_iff hp hd]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp [dot_eq]) 2 2,
           by simpa [PowerCounting.ray] using h _ ray_sq 0 0⟩
  · rintro ⟨hz,he⟩ p hn μ ν
    have ht := fun {p : Vec} => on_null (p:=p) (light_covariant hp hd (k:=3) le_rfl)
      (neg_neg_of_pos (sq_pos_of_pos (radius_pos hp)))
      (light_continuity hp hd le_rfl _ _ _) hz
    have hb := ht ray_sq 0 0
    rw [he] at hb
    simp [PowerCounting.ray] at hb
    simp only [ht hn,hb.symm,ofReal_mul]

end
end QED.PowerCounting.Source
end
