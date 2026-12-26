/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPLoops
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common resolvent bound for the shifted complex energy strip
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

theorem translated (hm : 0 < m) (he : ∀ j, 0 ≤ ε j) (hV : 0 ≤ V)
    {t : Y → ℝ} {y : Y → Vec}
    (ht : ∀ j, |t j| < m/2) (hv : ∀ j, ‖y j‖ ≤ V) (x : Y → Vec) :
    Bounds m ε (asRadius x) (fun j => turn (t j) (x j + y j)) := by
  refine ⟨hm,fun _ hM j => nonzero hm (ht _) _ (he _) hM,?_,?_⟩
  · refine ⟨(7+|m|)*(1+V),by positivity,fun j i => ?_⟩
    rw [mul_assoc]
    exact (norm_le_pi_norm _ i).trans ((le_add_of_nonneg_left zero_le_one).trans
      ((Tube.size hm (ht _) _).trans (mul_le_mul_of_nonneg_left
        (Tube.compare (x:=x j) (hv j)).1 (by positivity))))
  intro M hM
  have hd := margin_pos hm
  refine ⟨(1+V)^2 * (18 / margin m),by positivity,fun j => ?_⟩
  have hn := nonzero hm (ht j) (x j+y j) (he j) hM
  rw [norm_mul,norm_pow,Radius.norm,norm_inv,mul_inv_le_iff₀ (norm_pos_iff.mpr hn),mul_assoc]
  refine (pow_le_pow_left₀ ((asRadius x).pos j).le
    (Tube.compare (x:=x j) (hv j)).2 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (denominator hm (ht _) _ (he _) hM) (sq_nonneg _)

theorem origin (hm : 0 < m) (he : ∀ j, 0 ≤ ε j) (x : Y → Vec) :
    Bounds m ε (asRadius x) (fun j => turn 0 (x j)) := by
  simpa only [add_zero] using translated hm he (le_refl (0:ℝ))
    (t:=fun _ => 0) (y:=fun _ => 0) (fun _ => by rw [abs_zero];exact half_pos hm)
    (fun _ => by simp) x

theorem shifted (hm : 0 < m) (he : ∀ j, 0 ≤ ε j)
    {z : Y → ℂ} (hz : ∀ j, z j ∈ strip m) (hv : ∀ j, ‖z j‖ ≤ V)
    (u : Space) (x : Y → Vec) (hV : 0 ≤ V) :
    Bounds m ε (asRadius x) (fun j => turn 0 (x j) + mk (z j) u) := by
  simp_rw [turn_add]
  refine translated hm he (V:=2*V+‖u‖) (by positivity) hz (fun j => ?_) x
  refine (norm_cons_le _ _).trans (add_le_add_left ?_ _)
  rw [along,abs_mul,abs_two]
  exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (hv j)) zero_le_two
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
