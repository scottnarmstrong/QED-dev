/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reality of the on-shell mass, derivative, charge and polarization readings
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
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
open QED.GradedProof.SE2Real
open scoped ComplexConjugate
open Source (spinPair lightPair spin_action light_action self_admits light_admits)
variable {k : ℕ}

open QED.GradedProof.GEx2 (shellFun)

theorem imaginary_zero {z : ℂ} (h : conj z = z) : z.im = 0 := by
  have hh := congrArg Complex.im h
  rw [conj_im] at hh
  linarith

theorem coeffs {m x : ℝ} {F : Vec → M4}
    (h : sharp (F (PowerCounting.axis x)) = F (PowerCounting.axis x)) :
    conj (coeffA F x) = coeffA F x ∧ conj (coeffB m F x) = coeffB m F x := by
  simp only [coeffA,coeffB,map_div₀,← trace_sharp,sharp_mul,sharp_slash,h,
    map_mul,conj_ofReal,and_self,show conj (4:ℂ) = 4 by exact map_ofNat _ _]

theorem shell_reality (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    {z : ℝ} (hz : -(P.m+collar P)^2 < -z^2) :
    conj (scalar P.m (self0 P D k) z) = scalar P.m (self0 P D k) z := by
  have hh := self_fixed hp hd hk (p:=PowerCounting.axis (-z^2)) (by rwa [axis_sq])
  obtain ⟨ha,hb⟩ := coeffs (m:=P.m) hh
  simp only [scalar,shellFun,map_add,map_mul,ha,hb,conj_ofReal]

theorem mass (hp : Regulated P) (hd : OrderNine.lower P D) :
    (Source.shell P D).im = 0 ∧ (massReading P D).im = 0 := by
  have hz : -(P.m+collar P)^2 < -(-P.m)^2 := by
    rw [neg_sq]
    nlinarith [hp.hm,collar_pos hp]
  have hh := fun {z : ℝ} => shell_reality hp (clear_lower hd) (k:=3) (z:=z) (by decide)
  refine ⟨imaginary_zero (hh hz),imaginary_zero ?_⟩
  have hd' := (self_derivative hp (clear_lower hd) (k:=3) (by decide)).2
  apply hd'.star.unique
  apply hd'.congr_of_eventuallyEq
  have hx : ∀ᶠ z : ℝ in 𝓝 (-P.m), -(P.m+collar P)^2 < -z^2 :=
    continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg hz
  exact hx.mono fun z h => hh h

theorem charge (hp : Regulated P) (hd : OrderNine.lower P D) :
    (Source.charge P D).im = 0 := by
  have hv : sharp (charge0 P (cleared D 2) 3 (restVec P.m) 0) =
      charge0 P (cleared D 2) 3 (restVec P.m) 0 :=
    vertex_fixed hp (clear_lower hd) (fun C _ => IsOnePI C) (k:=7) (by decide)
      (fun _ _ _ h => h)
      (Network.spacelike hp (rest_dot _) (rest_dot _) (by simp [dot_eq])) _
  apply imaginary_zero
  simp only [Source.charge,Source.temporal,map_div₀,← trace_sharp,sharp_mul,hv,
    massProj,sharp_sub,sharp_smul,sharp_slash,sharp_one,map_mul,map_pow,
    conj_ofReal,show conj (8:ℂ) = 8 by exact map_ofNat _ _]

theorem reality (hp : Regulated P) (hd : OrderNine.lower P D) :
    Source.Reality P D :=
  ⟨mass hp hd,charge hp hd,imaginary_zero
    (light_fixed hp hd le_rfl (p:=PowerCounting.ray)
      (by rw [ray_sq];exact neg_neg_of_pos (sq_pos_of_pos (radius_pos hp))) 0 0)⟩

theorem matching_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    matching P D ↔ Source.transverse P D = 0 :=
  (Source.tests hp hd).trans (and_iff_right (reality hp hd))

theorem extension (hp : Regulated P) (hd : OrderNine.lower P D) :
    (∃ E, through P E) ↔ vacuum0 P (cleared D 2) 3 0 2 2 = 0 :=
  (fixed_iff hp hd).trans (matching_iff hp hd)

end
end QED.PowerCounting.RealForm
end
