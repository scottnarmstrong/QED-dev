/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEdgeBase
public import QED.FourLoop.SetTwoB.TwinSpaceDiag
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The averages near equal squares, first order

Let `t = s + d` with `0 < d ≤ 1`. The combination `pole s t` of the averages of `1/C`, `1/C²` and
`B/C` satisfies `p' = 2 p / d + g` in `d` with a bounded `g`, and it is bounded. Hence it is at most
a constant times `d`. The derivatives of the averages in `d` have the form `v p / d + w` with
bounded `v` and `w`. Hence they are bounded, and the averages differ from their values at `t = s`
by at most a constant times `d`, uniformly for `s` in a compact set.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section
open Diag

variable {K : Set ℝ} {s d : ℝ}

/-- The average of `1/C`, of `1/C²` and of `B/C` at `t = s + d`, continued to `d = 0`. -/
def one (s d : ℝ) : ℝ := joined 0 s (s + d)

@[inherit_doc one]
def two (s d : ℝ) : ℝ := joined 1 s (s + d)

@[inherit_doc one]
def right (s d : ℝ) : ℝ := joined 3 s (s + d)

/-- The coefficient of the simple pole at `t = s + d`. -/
def res (s d : ℝ) : ℝ := pole s (s + d)

theorem res_eq (s d : ℝ) :
    res s d = one s d + 4 * (s + 1) * two s d + 3 * right s d - (3 * s + 2) / s := rfl

theorem res_zero (hs : 0 < s) : res s 0 = 0 := by rw [res, add_zero, pole_zero hs]

/-- The factor `d² + 8 d + 16 s + 16`. -/
def den (s d : ℝ) : ℝ := d ^ 2 + 8 * d + 16 * s + 16

theorem den_pos (hs : 0 < s) (hd : 0 ≤ d) : 0 < den s d := by unfold den; positivity

theorem quad_eq (s d : ℝ) : Flow.quad s (s + d) = den s d := by rw [Flow.quad, den]; ring

/-! ### The equations in `d` -/

/-- An average as a function of `d = t - s`. -/
theorem joined_deriv (hs : 0 < s) (hd : 0 < d) (n : Fin 7) :
    HasDerivAt (fun d => joined n s (s + d)) (Flow.speed n s (s + d)) d := by
  have ht : 0 < s + d := by positivity
  have h := (Flow.flow_second hs ht (by linarith : s < s + d).ne n).comp_const_add s d
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hd] with x hx
  exact (joined_eq hs (by positivity) (by linarith : s < s + x).ne n).symm

/-- The average of `A/C` in terms of that of `B/C`. -/
theorem left_eq (hs : 0 < s) (hd : 0 < d) :
    average (-1) 0 1 s (s + d) = right s d - d * (s + d)⁻¹ := by
  have ht : 0 < s + d := by positivity
  have h : s < s + d := by linarith
  have e : right s d = average 0 (-1) 1 s (s + d) := rfl
  rw [e, averages.left s _ hs ht h.ne, averages.right s _ hs ht h.ne, max_eq_right h.le]
  field_simp
  ring

/-- The part of the derivative of `one` without a pole. -/
def restOne (s d : ℝ) : ℝ := (3 * two s d + (2 - s) * s⁻¹ * (s + d)⁻¹) * (s + d)⁻¹

theorem one_deriv (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (one s) (res s d * d⁻¹ * (s + d)⁻¹ + restOne s d) d := by
  have ht : 0 < s + d := by positivity
  refine (joined_deriv hs hd 0).congr_deriv ?_
  have e₀ : average 0 0 1 s (s + d) = one s d := rfl
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₃ : average 0 (-1) 1 s (s + d) = right s d := rfl
  rw [Flow.speedOne hs ht, left_eq hs hd, e₀, e₁, e₃, res_eq, restOne,
    show s - (s + d) = -d by ring]
  field_simp
  ring

/-- The part of the derivative of `right` without a pole. -/
def restRight (s d : ℝ) : ℝ := two s d - right s d * (s + d)⁻¹ + (s + 2) * s⁻¹ * (s + d)⁻¹

theorem right_deriv (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (right s) (res s d * d⁻¹ + restRight s d) d := by
  have ht : 0 < s + d := by positivity
  refine (joined_deriv hs hd 3).congr_deriv ?_
  have e₀ : average 0 0 1 s (s + d) = one s d := rfl
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₃ : average 0 (-1) 1 s (s + d) = right s d := rfl
  rw [Flow.speedRight hs ht, left_eq hs hd, e₀, e₁, e₃, res_eq, restRight,
    show s - (s + d) = -d by ring]
  field_simp
  ring

/-- The bounded part of the equation for `res`. -/
def restPole (s d : ℝ) : ℝ :=
  (((d ^ 2 + 5 * d * s + 13 * d - 4 * s - 4) * res s d +
    (3 * d ^ 3 + 3 * d ^ 2 * s + 27 * d ^ 2 - 12 * d * s ^ 2 + 8 * d * s + 20 * d + 32 * s ^ 2 +
      32 * s) * two s d - 3 * d * (d + 4 * s + 12) * right s d) +
    (3 * d ^ 3 * s + 6 * d ^ 3 + 15 * d ^ 2 * s ^ 2 + 49 * d ^ 2 * s + 58 * d ^ 2 +
      12 * d * s ^ 3 + 32 * d * s ^ 2 + 76 * d * s + 56 * d - 8 * s ^ 3 + 24 * s ^ 2 + 32 * s) *
      s⁻¹ * (s + d)⁻¹) * ((s + d)⁻¹ * (den s d)⁻¹)

theorem res_deriv (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (res s) (2 * res s d / d + restPole s d) d := by
  have ht : 0 < s + d := by positivity
  have h := (((one_deriv hs hd).add ((joined_deriv hs hd 1).const_mul (4 * (s + 1)))).add
    ((right_deriv hs hd).const_mul 3)).sub_const ((3 * s + 2) / s)
  refine h.congr_deriv ?_
  have hq := (den_pos hs hd.le).ne'
  have e₀ : average 0 0 1 s (s + d) = one s d := rfl
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₃ : average 0 (-1) 1 s (s + d) = right s d := rfl
  have e : one s d = res s d - 4 * (s + 1) * two s d - 3 * right s d + (3 * s + 2) / s := by
    rw [res_eq]; ring
  rw [Flow.speedTwo hs ht, left_eq hs hd, e₀, e₁, e₃, e, restOne, restRight, restPole, quad_eq,
    show s - (s + d) = -d by ring]
  generalize res s d = p
  generalize two s d = x
  generalize right s d = y
  have hq' : den s d = d ^ 2 + 8 * d + 16 * s + 16 := rfl
  generalize den s d = q at *
  field_simp
  rw [hq']
  ring

/-! ### Bounds on compact sets -/

/-- The averages are continuous in `s` and `0 ≤ d ≤ 1`. -/
theorem joined_line (hK : K ⊆ Ioi 0) (n : Fin 7) :
    ContinuousOn (fun z : ℝ × ℝ => joined n z.1 (z.1 + z.2)) (K ×ˢ Icc 0 1) :=
  (joined_cont n).comp (f := fun z : ℝ × ℝ => (z.1, z.1 + z.2)) (by fun_prop) fun z hz =>
    ⟨hK hz.1, add_pos_of_pos_of_nonneg (hK hz.1) hz.2.1⟩

theorem joined_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) (n : Fin 7) :
    Small K 1 fun s d => joined n s (s + d) := Small.of_cont hK (joined_line hp n)

theorem joined_edge (hK : IsCompact K) (hp : K ⊆ Ioi 0) (n : Fin 7) :
    Small K 1 fun s _ => joined n s s := Small.of_param hK ((edge_cont n).mono hp)

theorem joined_unit (hs : 0 < s) (n : Fin 7) :
    ContinuousOn (fun d => joined n s (s + d)) (Icc 0 1) :=
  (joined_line (K := {s}) (by simpa using hs) n).comp (f := fun d : ℝ => (s, d)) (by fun_prop)
    fun _ hd => ⟨rfl, hd⟩

/-- Inverses of continuous functions without zeros are bounded. -/
theorem inv_size (hK : IsCompact K) {F : ℝ → ℝ → ℝ} (h : Continuous fun z : ℝ × ℝ => F z.1 z.2)
    (hF : ∀ s ∈ K, ∀ d, 0 ≤ d → F s d ≠ 0) : Small K 1 fun s d => (F s d)⁻¹ :=
  Small.of_cont hK (h.continuousOn.inv₀ fun z hz => hF z.1 hz.1 z.2 hz.2.1)

theorem poly_size (hK : IsCompact K) {F : ℝ → ℝ → ℝ} (h : Continuous fun z : ℝ × ℝ => F z.1 z.2) :
    Small K 1 F := Small.of_cont hK h.continuousOn

theorem shift_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s d => (s + d)⁻¹ :=
  inv_size hK (by fun_prop) fun _ hs _ hd => (add_pos_of_pos_of_nonneg (hp hs) hd).ne'

theorem param_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s _ => s⁻¹ :=
  inv_size hK (F := fun s _ => s) (by fun_prop) fun _ hs _ _ => (hp hs).ne'

theorem den_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s d => (den s d)⁻¹ :=
  inv_size hK (by unfold den; fun_prop) fun _ hs _ hd => (den_pos (hp hs) hd).ne'

theorem res_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 res := by
  have h₀ := joined_size hK hp 0
  have h₁ := joined_size hK hp 1
  have h₃ := joined_size hK hp 3
  have i := param_size hK hp
  exact (((h₀.add ((poly_size hK (F := fun s _ => 4 * (s + 1)) (by fun_prop)).mul_one h₁)).add
    ((Small.const 3).mul_one h₃)).sub ((poly_size hK (F := fun s _ => 3 * s + 2)
      (by fun_prop)).mul_one i)).congr fun _ _ _ _ _ => rfl

theorem restPole_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 restPole := by
  have h₁ := joined_size hK hp 1
  have h₃ := joined_size hK hp 3
  exact ((((poly_size hK (by fun_prop)).mul_one (res_size hK hp)).add
    ((poly_size hK (by fun_prop)).mul_one h₁)).sub ((poly_size hK (by fun_prop)).mul_one h₃)).add
      (((poly_size hK (by fun_prop)).mul_one (param_size hK hp)).mul_one (shift_size hK hp))
        |>.mul_one ((shift_size hK hp).mul_one (den_size hK hp))

/-- **The coefficient of the simple pole is of first order.** -/
theorem res_first (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K (fun d => d) res :=
  round_one (fun _ hs _ hd _ => res_deriv (hp hs) hd) (res_size hK hp) (restPole_size hK hp)

theorem quotient_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s d => res s d * d⁻¹ := by
  obtain ⟨C, hC, h⟩ := res_first hK hp
  refine ⟨C, hC, fun s hs d h₀ h₁ => ?_⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr h₀), ← div_eq_mul_inv, div_le_iff₀ h₀, Pi.one_apply, mul_one]
  exact h s hs d h₀ h₁

/-- A function with a bounded derivative in `d` is Lipschitz at `d = 0`. -/
theorem flat_of {n : Fin 7} (hK : IsCompact K) (hp : K ⊆ Ioi 0) {G : ℝ → ℝ → ℝ}
    (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → HasDerivAt (fun d => joined n s (s + d)) (G s d) d)
    (h : Small K 1 G) : Flat K (fun s d => joined n s (s + d)) fun s => joined n s s :=
  ⟨joined_edge hK hp n, ((rise (fun _ hs => joined_unit (hp hs) n) hd
    (fun _ _ _ _ _ => le_rfl) h).scale fun d _ _ => (mul_one d).le).congr
      fun s _ d _ _ => by rw [add_zero]⟩

theorem one_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K one fun s => joined 0 s s :=
  flat_of hK hp (fun _ hs _ hd _ => one_deriv (hp hs) hd)
    (((quotient_size hK hp).mul_one (shift_size hK hp)).add
      ((((Small.const 3).mul_one (joined_size hK hp 1)).add (((poly_size hK (by fun_prop)).mul_one
        (param_size hK hp)).mul_one (shift_size hK hp))).mul_one (shift_size hK hp)))

theorem right_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K right fun s => joined 3 s s :=
  flat_of hK hp (fun _ hs _ hd _ => right_deriv (hp hs) hd)
    ((quotient_size hK hp).add (((joined_size hK hp 1).sub ((joined_size hK hp 3).mul_one
      (shift_size hK hp))).add (((poly_size hK (by fun_prop)).mul_one (param_size hK hp)).mul_one
        (shift_size hK hp))))

theorem two_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K two fun s => joined 1 s s := by
  have i : Small K 1 fun s _ => (4 * (s + 1))⁻¹ := inv_size hK (F := fun s _ => 4 * (s + 1))
    (by fun_prop) fun s hs _ _ => by have : 0 < s := hp hs; positivity
  refine ⟨joined_edge hK hp 1, ((((res_first hK hp).sub (one_flat hK hp).near).sub
    ((Small.const 3).one_mul (right_flat hK hp).near)).mul_one i).congr fun s hs d _ _ => ?_⟩
  have h : 0 < s := hp hs
  have e := res_eq s d
  have e₀ : joined 0 s s + 4 * (s + 1) * joined 1 s s + 3 * joined 3 s s - (3 * s + 2) / s = 0 :=
    pole_zero h
  rw [← div_eq_mul_inv, eq_div_iff (by positivity)]
  linear_combination -e - e₀

/-- **First order near equal squares**, for the averages of `1/C`, `1/C²` and `B/C`: near every
`s₀ > 0` they differ from their values at `t = s` by at most a constant times `t - s`. -/
theorem close {s₀ : ℝ} (hs₀ : 0 < s₀) {n : Fin 7} (hn : n = 0 ∨ n = 1 ∨ n = 3) :
    ∃ U ∈ 𝓝 s₀, ∃ C, ∀ s ∈ U, ∀ d, 0 < d → d ≤ 1 →
      |joined n s (s + d) - joined n s s| ≤ C * d := by
  have hK : IsCompact (Icc (s₀ / 2) (2 * s₀)) := isCompact_Icc
  have hp : Icc (s₀ / 2) (2 * s₀) ⊆ Ioi 0 := fun s hs => (half_pos hs₀).trans_le hs.1
  refine ⟨Icc (s₀ / 2) (2 * s₀), Icc_mem_nhds (half_lt_self hs₀) (by linarith), ?_⟩
  rcases hn with rfl | rfl | rfl
  · obtain ⟨C, -, h⟩ := (one_flat hK hp).near
    exact ⟨C, h⟩
  · obtain ⟨C, -, h⟩ := (two_flat hK hp).near
    exact ⟨C, h⟩
  · obtain ⟨C, -, h⟩ := (right_flat hK hp).near
    exact ⟨C, h⟩

end
end QED.ChainPilot.Twin.Space.Edge
end
