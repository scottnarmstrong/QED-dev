/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPLimit
public import QED.FourLoop.SetTwo.TubeRect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Control of the moving time contours below every exchanged mass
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

theorem room_all (hp : Regulated P) (hb : |b| < threshold P/2)
    (hM : threshold P ≤ M) (y : Space) : b^2 < sq3 y + M^2 := by
  have ht := threshold_pos hp
  have h := pow_lt_pow_left₀ ((hb.trans (half_lt_self ht)).trans_le hM) (abs_nonneg _)
    (show 2 ≠ 0 by decide)
  rw [sq_abs] at h
  exact h.trans_le (le_add_of_nonneg_left (sq3_nonneg y))

theorem rectangle (hp : Regulated P) (he : 0 < e) (hb : |b| < threshold P/2)
    (hz : ∀ j, z j ∈ rotRect 1) (t : Y → ℝ) (y : Space) :
    Bounds (threshold P) (fun _ => e) (asRadius t) (fun j => mk (z j*t j+b) y) := by
  refine ⟨threshold_pos hp,fun M hM j => ?_,?_,fun M hM => ?_⟩
  · rw [pole_eq]
    exact inner_nz (hz j) he (room_all hp hb hM _) _
  · refine ⟨4+|b|+‖y‖,by positivity,fun j i => ?_⟩
    refine (norm_le_pi_norm _ i).trans ?_
    change _ ≤ _ * (1+‖t j‖)
    rw [Real.norm_eq_abs]
    linarith [linear_inner (hz j) (t j) b y,abs_nonneg (t j),
      mul_nonneg (abs_nonneg b) (abs_nonneg (t j)),mul_nonneg (norm_nonneg y) (abs_nonneg (t j))]
  have hu := room_all hp hb hM y
  refine ⟨innerCost (sq3 y+M^2) b e,(innerCost_pos ((sq_nonneg b).trans hu.le) he).le,
    fun j => ?_⟩
  rw [norm_mul,norm_pow,Radius.norm,pole_eq]
  change (1+‖t j‖)^2 * _ ≤ _
  rw [Real.norm_eq_abs,mul_comm,norm_inv,← div_eq_inv_mul]
  exact (div_le_iff₀ (norm_pos_iff.mpr (inner_nz (hz j) he hu _))).mpr
    (time_bound (hz j) he hu _)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
