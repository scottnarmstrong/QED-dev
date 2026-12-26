/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendFeasible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common energy functional for a pair of arbitrarily boosted on-shell legs
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

open Minkowski (dot dot_eq)
open OrderNine

def velocity (p : Vec) : Space := fun i => p i.succ / p 0

theorem time_dot {p : Vec} (hp : p 0 ≠ 0) (q : Vec) :
    p 0 * residual (velocity p) q = -dot p q := by
  have hi (i : Fin 3) : p 0 * (velocity p i * Fin.tail q i) = p i.succ * q i.succ := by
    rw [← mul_assoc,velocity, mul_div_cancel₀ _ hp]; rfl
  change p 0 * (q 0 - ∑ i, velocity p i * Fin.tail q i) = _
  rw [mul_sub,Finset.mul_sum]
  simp only [hi,Fin.sum_univ_three,dot_eq, show (0 : Fin 3).succ = 1 by rfl,
    show (1 : Fin 3).succ = 2 by rfl,show (2 : Fin 3).succ = 3 by rfl]
  ring

theorem own_time {p : Vec} (hp : p 0 ≠ 0) :
    residual (velocity p) p = (1 - sq3 (velocity p)) * p 0 := by
  have hi (i : Fin 3) : velocity p i * Fin.tail p i = velocity p i ^ 2 * p 0 := by
    rw [sq,mul_assoc]
    exact congrArg (velocity p i * ·) (div_mul_cancel₀ (p i.succ) hp).symm
  change p 0 - ∑ i, velocity p i * Fin.tail p i = _
  rw [sq3,sub_mul,one_mul,Finset.sum_mul]
  simp only [hi]

theorem frame_sq {p : Vec} (hp : p 0 ≠ 0) :
    (1 - sq3 (velocity p)) * p 0 ^ 2 = -dot p p := by
  rw [← time_dot hp, own_time hp]
  ring

theorem future {p : Vec} (hp : p 0 ≠ 0) (hn : dot p p < 0) :
    0 < 1 - sq3 (velocity p) :=
  pos_of_mul_pos_left (by rw [frame_sq hp]; exact neg_pos.mpr hn) (sq_nonneg (p 0))

theorem orthogonal {m : ℝ} {p' p : Vec} (hp : dot p p = -m^2) (hp' : dot p' p' = -m^2) :
    dot (p'+p) (p'-p) = 0 := by
  rw [show dot (p'+p) (p'-p) = dot p' p' - dot p p by
    simp only [dot_eq,Pi.add_apply,Pi.sub_apply]; ring,hp',hp,sub_self]

theorem total_sq {m : ℝ} {p' p : Vec} (hp : dot p p = -m^2) (hp' : dot p' p' = -m^2) :
    -dot (p'+p) (p'+p) = 4*m^2 + dot (p'-p) (p'-p) := by
  rw [show -dot (p'+p) (p'+p) = -2 * (dot p' p'+dot p p) + dot (p'-p) (p'-p) by
    simp only [dot_eq,Pi.add_apply,Pi.sub_apply]; ring,hp',hp]
  ring

/-- q² can be zero, which includes the charge-normalization point. -/
theorem common_time {m : ℝ} {p' p : Vec} (hm : 0 < m) (hp : dot p p = -m^2)
    (hp' : dot p' p' = -m^2) (ht : 0 < p' 0 + p 0) (hq : 0 ≤ dot (p'-p) (p'-p)) :
    let u := velocity (p'+p)
    0 < 1 - sq3 u ∧ residual u p' = residual u p ∧ residual u (p'-p) = 0 ∧
      (residual u p)^2 = (1 - sq3 u) * (m^2 + dot (p'-p) (p'-p)/4) := by
  let u := velocity (p'+p)
  have h₀ : (p'+p) 0 ≠ 0 := ht.ne'
  have hh := total_sq hp hp'
  have he : residual u (p'-p) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left h₀
    rw [time_dot h₀,orthogonal hp hp',neg_zero]
  have he' : residual u p' = residual u p := by rwa [map_sub,sub_eq_zero] at he
  refine ⟨future h₀ (by nlinarith [sq_pos_of_pos hm]),he',he,?_⟩
  have hx := own_time h₀
  rw [map_add,he'] at hx
  have hs : residual u p = (1 - sq3 u) * (p'+p) 0 / 2 := by
    change residual u p + residual u p = (1 - sq3 u) * (p'+p) 0 at hx
    linarith
  change (residual u p)^2 = (1-sq3 u)*(m^2 + dot (p'-p) (p'-p)/4)
  rw [hs]
  have hy : (1-sq3 u) * (p'+p) 0 ^ 2 = _ := (frame_sq h₀).trans hh
  calc
    _ = (1-sq3 u)*((1-sq3 u)*(p'+p) 0 ^ 2)/4 := by ring
    _ = _ := by rw [hy]; ring

end
end QED.PowerCounting
end
