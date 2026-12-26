/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The imaginary energy slice has no poles for positive masses
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof

theorem mass_positive (hp : Regulated P) (f : Fields) : 0 < (flavors P).mass f :=
  hp.hm.trans_le (le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) f)

theorem rotate_point (v : Vec) : rotate v = Plane.point (RealForm.plane 0) 0 v := by
  rw [Plane.point,show cv 0 = 0 from funext fun _ => ofReal_zero, add_zero]
  rfl

def quadratic (m : ℝ) (v : Vec) := sq3 (Fin.tail v) + m^2 + (v 0)^2/4

theorem quadratic_pos {m : ℝ} (hm : 0 < m) (v : Vec) : 0 < quadratic m v :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq3_nonneg _) (sq_pos_of_pos hm))
    (div_nonneg (sq_nonneg _) (by norm_num))

theorem quadratic_den (m : ℝ) (v : Vec) : denC m 0 (rotate v) = (quadratic m v : ℂ) := by
  rw [rotate_point,RealForm.plane_den,pole,RealForm.slope]
  simp only [quadratic,ofReal_add,ofReal_div,ofReal_pow,ofReal_zero,ofReal_one,
    Set.Icc.coe_zero,zero_add,add_zero,zero_mul,sub_zero]
  norm_num [mul_pow,I_sq]
  ring

theorem rotate_ne {m : ℝ} (hm : 0 < m) (v : Vec) : denC m 0 (rotate v) ≠ 0 := by
  rw [quadratic_den]
  exact ofReal_ne_zero.mpr (quadratic_pos hm _).ne'

theorem route_safe (h : Valid B w X g) (hp : Regulated P) (x : Loops (t+1)) :
    Safe P (flavors P) (h.route x) := by
  intro i m hm
  rcases i with i|j
  · obtain ⟨f,rfl⟩ := hm
    exact rotate_ne (mass_positive hp f) _
  · rcases (show m = P.mγ ∨ m = P.Λ from hm) with rfl|rfl
    · exact rotate_ne hp.hγ _
    · exact rotate_ne hp.hΛ _

end
end QED.PowerCounting.Polarization
end
