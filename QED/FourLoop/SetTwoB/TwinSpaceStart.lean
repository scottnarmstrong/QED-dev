/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceSystem
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The start values at `s = 4/3`: the system in `t`

At the fixed first square `s = 4/3`, where `root s = 1/3`, the sixteen functions `Tele.comp` satisfy
a linear system in `t` for `t > s`, with rational coefficients. The forty forms are linear in these
functions. So each finite part is the sum of three integrals: one near `t = s`, one over a compact
interval, and one near infinity (`part_split_ends`). In the variables `t = s + b x` and `t = T / x`
with `0 < x ≤ 1` the first and the last are integrals up to a singular point `x = 0` of the linear
system, without their counterterms.

The file contains the system in the three variables. The leading terms of the sixteen functions at
the two ends are in `far_leading` and `near_leading`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology Matrix
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open Tele (Comb root comp form shape)

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-- The first square of the start point. -/
def base : ℝ := 4 / 3

theorem base_pos : 0 < base := by norm_num [base]

/-! ### The system in `t` -/

/-- The sixteen functions at `s = 4/3`. -/
def state (t : ℝ) (c : Fin 16) : ℝ := comp c base t

/-- The sum of the entries with number `j` in a combination. -/
def pick (x y : ℝ) (j : Fin 16) : Comb → ℝ
  | [] => 0
  | r :: l => (if r.1 = j then r.2.val x y else 0) + pick x y j l

theorem pick_sum (x y : ℝ) (v : Fin 16 → ℝ) : ∀ l : Comb,
    ∑ j, pick x y j l * v j = Comb.val x y v l
  | [] => by simp [pick, Comb.val]
  | r :: l => by
    simp only [pick, Comb.val, add_mul, Finset.sum_add_distrib, pick_sum x y v l, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The matrix of the system in `t`. -/
def stepMatrix (t : ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  of fun c j => pick (root base) t j (Tele.second c)

/-- **The system in `t`.** -/
theorem state_deriv {t : ℝ} (h : base < t) : HasDerivAt state (stepMatrix t *ᵥ state t) t := by
  refine hasDerivAt_pi.mpr fun c => ?_
  refine (Tele.comp_second base_pos (base_pos.trans h) h.ne c).congr_deriv ?_
  rw [← Tele.second_val base_pos h c, ← pick_sum]
  rfl

/-- The row of form `k`. -/
def formRow (k : Fin 40) (t : ℝ) : Fin 16 → ℝ :=
  Pi.single (shape k).1 (Tele.power (shape k).2 base t)

theorem form_row (k : Fin 40) (t : ℝ) : form k base t = ∑ j, formRow k t j * state t j := by
  rw [Finset.sum_eq_single (shape k).1 (fun j _ hj => by simp [formRow, hj])
    fun h => absurd (Finset.mem_univ _) h]
  simp [formRow, form, state]

/-! ### The two ends -/

/-- The matrix near infinity, for `t = T / x`. -/
def farMatrix (T x : ℝ) : Matrix (Fin 16) (Fin 16) ℝ := (-(T / x)) • stepMatrix (T / x)

/-- The matrix near `t = s`, for `t = s + b x`. -/
def nearMatrix (b x : ℝ) : Matrix (Fin 16) (Fin 16) ℝ := (b * x) • stepMatrix (base + b * x)

theorem far_system {T : ℝ} (hT : base < T) : ∀ x ∈ 𝕀, HasDerivWithinAt (fun x => state (T / x))
    (x⁻¹ • (farMatrix T x *ᵥ state (T / x))) 𝕀 x := fun x hx => by
  have hx₀ := hx.1
  have ht : base < T / x := hT.trans_le ((le_div_iff₀ hx₀).mpr (by nlinarith [hx.2, base_pos]))
  have hd : HasDerivAt (fun x => T / x) (-T / x ^ 2) x := by
    refine ((hasDerivAt_const x T).fun_div (hasDerivAt_id' x) hx₀.ne').congr_deriv ?_
    ring
  refine ((state_deriv ht).scomp x hd).hasDerivWithinAt.congr_deriv ?_
  rw [farMatrix, smul_mulVec, smul_smul]
  congr 1
  field_simp

theorem near_system {b : ℝ} (hb : 0 < b) : ∀ x ∈ 𝕀,
    HasDerivWithinAt (fun x => state (base + b * x))
      (x⁻¹ • (nearMatrix b x *ᵥ state (base + b * x))) 𝕀 x := fun x hx => by
  have hx₀ := hx.1
  have ht : base < base + b * x := by have := mul_pos hb hx₀; linarith
  have hd : HasDerivAt (fun x => base + b * x) b x :=
    (((hasDerivAt_id' x).const_mul b).const_add base).congr_deriv (mul_one b)
  refine ((state_deriv ht).scomp x hd).hasDerivWithinAt.congr_deriv ?_
  rw [nearMatrix, smul_mulVec, smul_smul]
  congr 1
  field_simp

/-- The integrand of form `k` near infinity in the variable `x`, without its counterterm. -/
def farRest (T : ℝ) (k : Fin 40) (x : ℝ) : ℝ := T / x ^ 2 * (form k base (T / x) -
  (Forms.head k base 0 + Forms.head k base 1 * (T / x)⁻¹ + Forms.head k base 2 * log (T / x) +
    Forms.head k base 3 * (log (T / x) / (T / x))))

/-- The integrand of form `k` near `t = s` in the variable `x`, without its pole. -/
def nearRest (b : ℝ) (k : Fin 40) (x : ℝ) : ℝ :=
  b * form k base (base + b * x) - Forms.residue k base / x

/-- The counterterm at infinity at the point `T`. -/
def tailAt (T : ℝ) (k : Fin 40) : ℝ := Forms.head k base 0 * T + Forms.head k base 1 * log T +
  Forms.head k base 2 * (T * log T - T) + Forms.head k base 3 * (log T ^ 2 / 2)

/-! ### The statements -/

end
end QED.ChainPilot.Twin.Space.Start
end
