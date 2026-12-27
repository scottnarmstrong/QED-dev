/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEdgeRows
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The system of fourteen differential equations at equal squares

The coefficient `bend` of the second order is differentiable in `s`: the derivative of the average
of `1/C` along lines of constant difference has an expansion up to the second order with an error
which is uniform on compact sets. This completes the linear system for the seven functions `edge`
and for their products with `L = 2 arsinh (√s / 2)`.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section
open Diag

variable {K : Set ℝ} {s d : ℝ}

/-- A quotient of continuous functions of `s` is bounded on compact sets. -/
theorem ratio_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) {p q : ℝ → ℝ} (h : Continuous p)
    (h' : Continuous q) (hq : ∀ s, 0 < s → q s ≠ 0) : Small K 1 fun s _ => p s / q s :=
  Small.of_param hK (h.continuousOn.div h'.continuousOn fun s hs => hq s (hp hs))

/-- The last coefficient of an expansion is bounded if the others are. -/
theorem Full.size {F : ℝ → ℝ → ℝ} {A₀ A₁ V A₂ : ℝ → ℝ} (h : Full K F A₀ A₁ V A₂)
    (hF : Small K 1 F) (h₀ : Small K 1 fun s _ => A₀ s) (h₁ : Small K 1 fun s _ => A₁ s) :
    Small K 1 fun s _ => A₂ s := by
  obtain ⟨C, hC, k⟩ := (((hF.sub h₀).sub h₁).sub (Small.scale (e' := 1) h fun d hd hd' => by
    have a : d * ell d ≤ 1 := by
      have := add_one_le_exp (-log d)
      rw [exp_neg, exp_log hd] at this
      rw [ell]
      calc d * (1 - log d) ≤ d * d⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hd.le
        _ = 1 := mul_inv_cancel₀ hd.ne'
    have b : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd'
    calc d ^ 3 * ell d = d ^ 2 * (d * ell d) := by ring
      _ ≤ 1 * 1 := mul_le_mul b a (mul_nonneg hd.le (zero_le_one.trans (ell_one hd hd')))
        zero_le_one
      _ = 1 := one_mul 1))
  refine ⟨C, hC, fun s hs d _ _ => ?_⟩
  have := k s hs 1 one_pos le_rfl
  simp only [log_one, one_pow, mul_zero, mul_one, add_zero, Pi.one_apply] at this ⊢
  convert this using 2
  ring

/-- The expansion after division by `d²`. -/
theorem Full.quotient {F : ℝ → ℝ → ℝ} {A₀ A₁ V A₂ : ℝ → ℝ} (h : Full K F A₀ A₁ V A₂) :
    Small K (fun d => d ^ (0 + 1) * ell d) fun s d =>
      (F s d - (A₀ s + A₁ s * d + V s * (d ^ 2 * log d))) / d ^ 2 - A₂ s :=
  ((Small.quotient (e' := fun d => d ^ 2 * ell d) h fun _ _ => by ring).quotient
    (e' := fun d => d ^ (0 + 1) * ell d) fun _ _ => by ring).congr fun s _ d hd _ => by
      field_simp
      ring

/-- The derivative of `tiltOne`. -/
def tiltRate (s : ℝ) : ℝ := edgeRate 1 s / s - twoAt s / s ^ 2 + 1 / s ^ 3

/-- The derivative of `gamma s / (2 s)`. -/
def logRate (s : ℝ) : ℝ :=
  3 * (s + 2) / (8 * s ^ 3) * twoAt s - 3 * (s + 1) / (8 * s ^ 2) * edgeRate 1 s +
    3 / (4 * s ^ 3) * rightAt s - 3 / (8 * s ^ 2) * edgeRate 2 s - 3 * (4 * s + 3) / (16 * s ^ 4)

theorem tilt_deriv (hs : 0 < s) : HasDerivAt tiltOne (tiltRate s) s := by
  have h := ((two_edge_deriv hs).fun_div (hasDerivAt_id s) hs.ne').sub
    ((hasDerivAt_const s 1).fun_div ((hasDerivAt_pow 2 s).const_mul 2) (by positivity))
  refine h.congr_deriv ?_
  simp only [id_eq, tiltRate]
  field_simp
  push_cast
  ring

theorem log_deriv (hs : 0 < s) : HasDerivAt (fun s => gamma s / (2 * s)) (logRate s) s := by
  have i := hasDerivAt_id s
  have h₁ := ((i.add_const 1).const_mul 3).fun_div (i.const_mul 4) (by simpa using hs.ne')
  have h₂ := (hasDerivAt_const s 3).fun_div (i.const_mul 4) (by simpa using hs.ne')
  have h₃ := (((i.const_mul 2).add_const 1).const_mul 3).fun_div
    ((hasDerivAt_pow 2 s).const_mul 8) (by positivity)
  have h := (((h₁.neg.mul (two_edge_deriv hs)).sub (h₂.mul (right_edge_deriv hs))).add
    h₃).fun_div (i.const_mul 2) (by simpa using hs.ne')
  refine h.congr_deriv ?_
  simp only [id_eq, logRate, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
  field_simp
  push_cast
  ring

/-- **The derivative of the average of `1/C` along lines of constant difference**, up to the second
order. -/
theorem line_second (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Full K (line 0) rateOne tiltRate logRate (edgeRate 6) := by
  obtain ⟨hr, hO, h₂, -⟩ := second_order hK hp
  have a₂ : Small K 1 fun s _ => twoAt s := joined_edge hK hp 1
  have a₃ : Small K 1 fun s _ => rightAt s := joined_edge hK hp 3
  have r₂ : Small K 1 fun s _ => edgeRate 1 s := (line_two_flat hK hp).bound
  have r₃ : Small K 1 fun s _ => edgeRate 2 s := (line_right_flat hK hp).bound
  have t₂ : Small K 1 fun s _ => tiltTwo s := (two_jet hK hp).bound₁
  have g : Small K 1 fun s _ => gamma s := (restPole_jet hK hp).bound₁
  have q : Small K 1 fun s _ => bend s := hO.size (one_flat hK hp).size
    (one_flat hK hp).bound (one_jet hK hp).bound₁
  have b : Small K 1 fun s _ => bendPole s := hr.size (res_size hK hp) (Small.const 0)
    (beta_size hK hp).neg
  have b₂ : Small K 1 fun s _ => bendTwo s := h₂.size (two_flat hK hp).size
    (two_flat hK hp).bound t₂
  have i := param_size hK hp
  have hT := shift_size hK hp
  have j : Small K 1 fun s _ => s := poly_size hK (by fun_prop)
  have R {p q : ℝ → ℝ} (h : Continuous p) (h' : Continuous q) (hq : ∀ s, 0 < s → q s ≠ 0) :=
    ratio_size hK hp h h' hq
  have B₁ : Small K 1 fun s _ => tiltRate s :=
    (((r₂.mul_one i).sub (a₂.mul_one (i.mul_one i))).add (i.mul_one (i.mul_one i))).congr
      fun s hs _ _ _ => by have h : 0 < s := hp hs; rw [tiltRate]; field_simp
  have W : Small K 1 fun s _ => logRate s :=
    ((((((R (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one a₂).sub
      ((R (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one r₂)).add
        ((R (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one a₃)).sub
          ((R (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one r₃)).sub
            (R (by fun_prop) (by fun_prop) fun s hs => by positivity))
  have Q : Small K 1 fun s _ => edgeRate 6 s :=
    (((R (p := fun s => -(6 * s ^ 2 - 25 * s + 6)) (q := fun s => 32 * s ^ 4 * (s + 1))
      (by fun_prop) (by fun_prop) fun s hs => by positivity).add
      ((R (p := fun s => 3 * s ^ 2 - 7 * s + 6) (q := fun s => 16 * s ^ 3 * (s + 1))
        (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one a₂)).add
      ((R (p := fun s => 3 * (s - 6)) (q := fun s => 16 * s ^ 3 * (s + 1))
        (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one a₃)).add
      ((R (p := fun _ => -5) (q := fun s => 2 * s)
        (by fun_prop) (by fun_prop) fun s hs => by positivity).mul_one q) |>.congr
      fun s _ _ _ _ => by
        simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val, twoAt, rightAt]
        ring
  -- the terms of third order
  have k₀ := (((((j.mul_one b).neg.add ((j.mul_one j).mul_one b₂)).sub (j.mul_one t₂)).sub
    ((Small.const 2).mul_one (((j.mul_one j).mul_one j).mul_one Q))).sub ((j.mul_one j).mul_one B₁))
  have k₁ := ((j.mul_one b₂).neg.sub ((j.mul_one j).mul_one Q)).mul_one
    (Small.var.scale (e' := 1) fun _ _ h => h)
  have k₂ := ((j.mul_one g).neg.sub (j.mul_one (g.mul_one (R (p := fun _ => 1) (q := fun _ => 8)
    (by fun_prop) (by fun_prop) fun _ _ => by norm_num)))).sub
      ((Small.const 2).mul_one (((j.mul_one j).mul_one j).mul_one W))
  have k₃ := ((g.mul_one (R (p := fun _ => 1) (q := fun _ => 8)
    (by fun_prop) (by fun_prop) fun _ _ => by norm_num)).sub ((j.mul_one j).mul_one W)).mul_one
      (Small.var.scale (e' := 1) fun _ _ h => h)
  have c₁ : Small K (fun d => d ^ 3 * ell d) fun _ d => d ^ 3 := Small.self fun d h h' => by
    rw [abs_of_pos (pow_pos h 3)]
    exact le_mul_of_one_le_right (pow_pos h 3).le (ell_one h h')
  have c₂ : Small K (fun d => d ^ 3 * ell d) fun _ d => d ^ 3 * log d :=
    Small.self fun d h h' => by
      rw [abs_mul, abs_of_pos (pow_pos h 3)]
      exact mul_le_mul_of_nonneg_left (log_ell h h') (pow_pos h 3).le
  have m₁ := ((Small.neg hr).add ((poly_size hK (F := fun s d => 2 * s - d) (by fun_prop)).one_mul
    h₂)).mul_one (i.mul_one hT)
  have m₂ := ((c₁.mul_one (k₀.add k₁)).add (c₂.mul_one (k₂.add k₃))).mul_one
    ((i.mul_one hT).mul_one (i.mul_one hT))
  refine (m₁.add m₂).congr fun s hs d hd _ => ?_
  have h : 0 < s := hp hs
  have ht : 0 < s + d := by positivity
  have e₁ : edgeRate 1 s = -(6 * s + 1) / (4 * s ^ 2 * (s + 1)) +
      (s - 1) / (2 * s * (s + 1)) * twoAt s + 3 / (2 * s * (s + 1)) * rightAt s := by
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val, twoAt, rightAt]
    ring
  have e₂ : edgeRate 2 s = 2 / s - 2 * twoAt s - 2 / s * rightAt s := by
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val, twoAt, rightAt]
    ring
  have e₃ : edgeRate 6 s = -(6 * s ^ 2 - 25 * s + 6) / (32 * s ^ 4 * (s + 1)) +
      (3 * s ^ 2 - 7 * s + 6) / (16 * s ^ 3 * (s + 1)) * twoAt s +
      3 * (s - 6) / (16 * s ^ 3 * (s + 1)) * rightAt s - 5 / (2 * s) * bend s := by
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val, twoAt, rightAt]
    ring
  rw [line_one h hd]
  simp only [rateOne, tiltRate, logRate, e₁, e₂, e₃, bendPole, bendTwo, tiltTwo, beta, gamma]
  generalize twoAt s = x
  generalize rightAt s = y
  generalize bend s = z
  generalize res s d = p
  generalize two s d = w
  generalize log d = l
  field_simp
  ring

/-- **The coefficient of the second order is differentiable.** -/
theorem bend_deriv (hs : 0 < s) : HasDerivAt bend (edgeRate 6 s) s := by
  refine limit_deriv (F := fun s d => (one s d - (joined 0 s s + tiltOne s * d +
      gamma s / (2 * s) * (d ^ 2 * log d))) / d ^ 2)
    (F' := fun s d => (line 0 s d - (rateOne s + tiltRate s * d +
      logRate s * (d ^ 2 * log d))) / d ^ 2) (scale_limit 0)
    (fun s hs d hd _ => ((line_deriv hs hd 0).sub (((one_edge_deriv hs).add
      ((tilt_deriv hs).mul_const d)).add ((log_deriv hs).mul_const (d ^ 2 * log d)))).div_const _)
    (fun s hs => (second_limits hs).1) (fun K hK hp => (line_second hK hp).quotient) hs

/-- **The system at equal squares.** The seven functions `edge` satisfy a linear system of
differential equations with the coefficients `edgeRow`. -/
theorem edge_system (hs : 0 < s) (k : Fin 7) :
    HasDerivAt (edge k) (∑ j, edgeRow s k j * edge j s) s := by
  change HasDerivAt (edge k) (edgeRate k s) s
  fin_cases k
  · refine (hasDerivAt_const s (1 : ℝ)).congr_deriv ?_
    simp [edgeRate, Fin.sum_univ_seven, edgeRow]
  · exact two_edge_deriv hs
  · exact right_edge_deriv hs
  · exact joined_edge_deriv (n := 4) (fun _ hK hp => line_outer_flat hK hp) hs
  · exact joined_edge_deriv (n := 5) (fun _ hK hp => line_inner_flat hK hp) hs
  · exact joined_edge_deriv (n := 6) (fun _ hK hp => line_kite_flat hK hp) hs
  · exact bend_deriv hs

/-- The derivative of `2 arsinh (√s / 2)`. -/
theorem angle_deriv (hs : 0 < s) : HasDerivAt (fun s => 2 * arsinh (√s / 2)) (disc s)⁻¹ s := by
  have hq := sqrt_pos.mpr hs
  refine ((((hasDerivAt_sqrt hs.ne').div_const 2).arsinh).const_mul 2).congr_deriv ?_
  have e : √(1 + (√s / 2) ^ 2) = √(s + 4) / 2 := by
    rw [show 1 + (√s / 2) ^ 2 = (s + 4) / 2 ^ 2 by rw [div_pow, sq_sqrt hs.le]; ring,
      sqrt_div (by positivity), sqrt_sq (by norm_num)]
  have h : disc s = √s * √(s + 4) := by
    rw [disc, ← sqrt_mul hs.le]; congr 1; ring
  have hr : 0 < √(s + 4) := sqrt_pos.mpr (by positivity)
  simp only [e, h, smul_eq_mul]
  field_simp

/-- **The system with the factor `L = 2 arsinh (√s / 2)`.** The products of the seven functions
with `L` satisfy the same equations, with the additional terms `edge k s / √(s² + 4 s)`. -/
theorem edge_log_system (hs : 0 < s) (k : Fin 7) :
    HasDerivAt (fun s => 2 * arsinh (√s / 2) * edge k s)
      (∑ j, edgeRow s k j * (2 * arsinh (√s / 2) * edge j s) + (disc s)⁻¹ * edge k s) s := by
  refine ((angle_deriv hs).fun_mul (edge_system hs k)).congr_deriv ?_
  rw [Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end
end QED.ChainPilot.Twin.Space.Edge
end
