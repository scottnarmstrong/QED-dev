/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStart
public import QED.FourLoop.SetTwoB.TwinSpaceLead
public import QED.Quadrature.RegularEndLead
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The start values at `s = 4/3`: the leading terms at infinity

The leading terms of the sixteen functions at large `t`, and the same terms in the variable
`t = T / x`, in the form which `Normal.limits_solve` uses. These terms fix the solution of the
linear system.
-/

@[expose] public section

open Real Set Filter Topology Asymptotics
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open Large (Leads)
open QED.Quadrature.RegularEnd (term)

/-- The function `t ^ a`. -/
def pw (a : ℝ) (t : ℝ) : ℝ := t ^ a

theorem pw_mul {f g : ℝ → ℝ} {a b c : ℝ} (hf : f =O[atTop] pw a) (hg : g =O[atTop] pw b)
    (h : a + b ≤ c) : (fun t => f t * g t) =O[atTop] pw c := by
  refine (hf.mul hg).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h₀ : 0 < t := by linarith
  rw [one_mul, pw, pw, pw, ← rpow_add h₀, norm_of_nonneg (rpow_nonneg h₀.le _),
    norm_of_nonneg (rpow_nonneg h₀.le _)]
  exact rpow_le_rpow_of_exponent_le ht h

theorem pw_mono {f : ℝ → ℝ} {a b : ℝ} (hf : f =O[atTop] pw a) (h : a ≤ b) : f =O[atTop] pw b := by
  have := pw_mul hf (isBigO_refl (pw 0) atTop) (c := b) (by linarith)
  refine this.congr' ?_ .rfl
  filter_upwards with t
  simp [pw]

theorem pw_const (c : ℝ) : (fun _ => c) =O[atTop] pw 0 := by
  refine IsBigO.of_bound |c| (.of_forall fun t => ?_)
  simp [pw]

theorem pw_log : log =O[atTop] pw (1 / 2) := (isLittleO_log_rpow_atTop (by norm_num)).isBigO

theorem pw_inv : (fun t : ℝ => t⁻¹) =O[atTop] pw (-1) := by
  refine (isBigO_refl _ _).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pw, rpow_neg_one]

theorem pw_id : (fun t : ℝ => t) =O[atTop] pw 1 := by
  refine (isBigO_refl _ _).congr' .rfl (.of_forall fun t => ?_)
  simp [pw]

/-- The remainder after the first two terms. -/
theorem leads_rest {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads f a₀ a₁) :
    (fun t => f base t - (a₀ base + a₁ base * t⁻¹)) =O[atTop] pw (-2) := by
  obtain ⟨A, hA, a⟩ := h
  obtain ⟨U, K, M, hs, x⟩ := hA base base_pos
  obtain ⟨C, hC, r⟩ := x.remainder 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (4 * K), eventually_gt_atTop 0] with t ht h₀
  have h₁ := (r base hs t ht).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    (a base base_pos).1, (a base base_pos).2] at h₁
  rw [norm_eq_abs, pw, norm_of_nonneg (rpow_nonneg h₀.le _), rpow_neg h₀.le, rpow_two,
    ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact h₁

/-! ### The elementary functions -/

theorem disc_rest : (fun t => disc t - (t + 2)) =O[atTop] pw (-1) := by
  refine (pw_mul pw_id (leads_rest Large.leads_root) (c := -1) (by norm_num)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Large.disc_eq ht]
  field_simp

theorem angle_rest : (fun t => Tele.angle t - (log t + 2 * t⁻¹)) =O[atTop] pw (-2) := by
  refine (leads_rest Large.leads_angle).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Large.angle_eq ht]; ring

/-- The leading terms of the product of the root and the angle. -/
def arcLead (t : ℝ) : ℝ := t * log t + 2 * log t + 2

theorem arc_rest : (fun t => Tele.arc t - arcLead t) =O[atTop] pw (-1 / 2) := by
  have hd : disc =O[atTop] pw 1 := by
    refine ((pw_mono disc_rest (by norm_num)).add (pw_id.add (pw_mono (pw_const 2)
      zero_le_one))).congr' (.of_forall fun t => ?_) .rfl
    ring
  have h₁ := pw_mul hd angle_rest (c := -1 / 2) (by norm_num)
  have h₂ := pw_mul disc_rest (pw_log.add (pw_mono (pw_mul (pw_const 2) pw_inv le_rfl)
    (by norm_num))) (c := -1 / 2) (by norm_num)
  have h₃ := pw_mul (pw_const 4) pw_inv (c := -1 / 2) (by norm_num)
  refine ((h₁.add h₂).add h₃).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Tele.arc, arcLead]
  field_simp
  ring

theorem arc_large : Tele.arc =O[atTop] pw (3 / 2) := by
  have h : arcLead =O[atTop] pw (3 / 2) := ((pw_mul pw_id pw_log (by norm_num)).add
    (pw_mul (pw_const 2) pw_log (by norm_num))).add (pw_mono (pw_const 2) (by norm_num))
  refine ((pw_mono arc_rest (by norm_num)).add h).congr' (.of_forall fun t => ?_) .rfl
  ring

/-- The product of an average with `arc`. -/
theorem product_rest {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (h : (fun t => f t - (a₀ + a₁ * t⁻¹)) =O[atTop] pw (-2)) :
    (fun t => f t * Tele.arc t - (a₀ * arcLead t + a₁ * log t)) =O[atTop] pw (-1 / 2) := by
  have h₁ := pw_mul h arc_large (c := -1 / 2) (by norm_num)
  have h₂ := pw_mul (pw_const a₀) arc_rest (c := -1 / 2) (by norm_num)
  have h₃ : (fun t => Tele.arc t - t * log t) =O[atTop] pw (1 / 2) := by
    refine ((pw_mono arc_rest (by norm_num)).add ((pw_mul (pw_const 2) pw_log (by norm_num)).add
      (pw_mono (pw_const 2) (by norm_num)))).congr' (.of_forall fun t => ?_) .rfl
    simp only [arcLead]; ring
  have h₄ := pw_mul (pw_mul (pw_const a₁) pw_inv le_rfl) h₃ (c := -1 / 2) (by norm_num)
  refine ((h₁.add h₂).add h₄).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  ring

/-! ### All sixteen functions -/

/-- The value of `phi` at `s = 4/3`. -/
theorem phi_base : phi base = 1 / 2 := by
  have h : disc base = 8 / 3 := by
    rw [disc, show base ^ 2 + 4 * base = (8 / 3) ^ 2 by norm_num [base]]
    exact sqrt_sq (by norm_num)
  rw [Tele.phi_disc base_pos, h]
  norm_num [base]

/-- The coefficients of `t`, `t log t`, `1`, `log t` and `1/t` in the sixteen functions. -/
def farTable : Fin 16 → Fin 5 → ℚ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 2, 0, 0], ![0, 0, 0, 1, 2], ![0, 1, 2, 2, 0], ![0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 1 / 2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 1, 2, 2, 0], ![0, 0, 0, 1 / 2, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]]

/-- The order of the remainder: `3/2` for the constant, the angle and the averages, and `1/2` for
the root and the products with `arc`. -/
def farOrder : Fin 16 → ℚ :=
  ![3 / 2, 1 / 2, 3 / 2, 1 / 2, 3 / 2, 3 / 2, 3 / 2, 3 / 2, 3 / 2, 3 / 2, 1 / 2, 1 / 2, 1 / 2,
    1 / 2, 1 / 2, 1 / 2]

/-- The sum of the leading terms. -/
def farLead (c : Fin 16) (t : ℝ) : ℝ := farTable c 0 * t + farTable c 1 * (t * log t) +
  farTable c 2 + farTable c 3 * log t + farTable c 4 * t⁻¹

/-- **The sixteen functions at large `t`.** -/
theorem state_rest (c : Fin 16) :
    (fun t => state t c - farLead c t) =O[atTop] pw (-(farOrder c : ℝ)) := by
  have x₁ := leads_rest Large.leads_one
  have x₂ := leads_rest (Large.leads_zero 0 (j := 0) (k := 2) (by norm_num))
  have x₃ := leads_rest Large.leads_right
  have y₁ := leads_rest Large.leads_first
  have y₂ := leads_rest (Large.leads_zero 0 (j := 1) (k := 1) (by norm_num))
  have z := leads_rest (Large.leads_zero 1 (j := 1) (k := 1) (by norm_num))
  rw [phi_base] at y₁
  have avg {f : ℝ → ℝ} {a₀ a₁ : ℝ} {c : Fin 16}
      (h : (fun t => f t - (a₀ + a₁ * t⁻¹)) =O[atTop] pw (-2)) (e : ∀ t, state t c = f t)
      (el : ∀ t, farLead c t = a₀ + a₁ * t⁻¹) (o : farOrder c = 3 / 2) :
      (fun t => state t c - farLead c t) =O[atTop] pw (-(farOrder c : ℝ)) := by
    rw [o]
    simp only [e, el]
    exact pw_mono h (by norm_num)
  have prod {f : ℝ → ℝ} {a₀ a₁ : ℝ} {c : Fin 16}
      (h : (fun t => f t - (a₀ + a₁ * t⁻¹)) =O[atTop] pw (-2))
      (e : ∀ t, state t c = f t * Tele.arc t)
      (el : ∀ t, farLead c t = a₀ * arcLead t + a₁ * log t) (o : farOrder c = 1 / 2) :
      (fun t => state t c - farLead c t) =O[atTop] pw (-(farOrder c : ℝ)) := by
    rw [o]
    simp only [e, el]
    exact pw_mono (product_rest h) (by norm_num)
  have lead : ∀ (c : Fin 16) (t : ℝ), farLead c t = farTable c 0 * t + farTable c 1 * (t * log t) +
    farTable c 2 + farTable c 3 * log t + farTable c 4 * t⁻¹ := fun _ _ => rfl
  fin_cases c
  · refine (isBigO_zero _ _).congr' (.of_forall fun t => ?_) .rfl
    change 0 = state t 0 - farLead 0 t
    rw [lead]; norm_num [farTable, state, Tele.comp]
  · refine (pw_mono disc_rest (b := -(farOrder 1 : ℝ)) (by norm_num [farOrder])).congr'
      (.of_forall fun t => ?_) .rfl
    change disc t - (t + 2) = state t 1 - farLead 1 t
    rw [lead]; norm_num [farTable, state, Tele.comp]
  · refine (pw_mono angle_rest (b := -(farOrder 2 : ℝ)) (by norm_num [farOrder])).congr'
      (.of_forall fun t => ?_) .rfl
    change Tele.angle t - (log t + 2 * t⁻¹) = state t 2 - farLead 2 t
    rw [lead]; norm_num [farTable, state, Tele.comp]
  · refine (pw_mono arc_rest (b := -(farOrder 3 : ℝ)) (by norm_num [farOrder])).congr'
      (.of_forall fun t => ?_) .rfl
    change Tele.arc t - arcLead t = state t 3 - farLead 3 t
    rw [lead]; norm_num [farTable, state, Tele.comp, arcLead]; ring
  · exact avg x₁ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact avg x₂ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact avg x₃ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact avg y₁ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact avg y₂ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact avg z (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact prod x₁ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact prod x₂ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact prod x₃ (fun _ => rfl)
      (fun t => by rw [lead]; norm_num [farTable, arcLead]; ring) rfl
  · exact prod y₁ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact prod y₂ (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl
  · exact prod z (fun _ => rfl) (fun t => by rw [lead]; norm_num [farTable]) rfl

/-! ### In the variable `x = T / t` -/

/-- The coefficients of `x⁻¹`, `x⁻¹ log x`, `1`, `log x` and `x` in the sixteen functions at
`t = T / x`. -/
def farCoef (T : ℝ) (c : Fin 16) : Fin 5 → ℝ :=
  ![T * (farTable c 0 + farTable c 1 * log T), -(T * farTable c 1),
    farTable c 2 + farTable c 3 * log T, -farTable c 3, farTable c 4 / T]

/-- The exponents and the powers of the logarithm of these terms. -/
def farTerm : Fin 5 → ℝ × ℕ := ![(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)]

/-- **The leading terms at infinity** in the variable `x = T / t`. -/
theorem far_leading {T : ℝ} (hT : 0 < T) (c : Fin 16) : ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ),
    |state (T / x) c - ∑ j, farCoef T c j * term (farTerm j) x| ≤ C * x ^ (farOrder c : ℝ) := by
  obtain ⟨C, hC⟩ := (state_rest c).bound
  have ht : Tendsto (fun x : ℝ => T / x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hT
  refine ⟨C * T ^ (-(farOrder c : ℝ)), ?_⟩
  filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with x h hx
  have hx : 0 < x := hx
  have e : ∑ j, farCoef T c j * term (farTerm j) x = farLead c (T / x) := by
    simp only [Fin.sum_univ_five, farCoef, farTerm, Matrix.cons_val, term, rpow_zero, rpow_one,
      rpow_neg_one, pow_zero, pow_one, mul_one, farLead, log_div hT.ne' hx.ne']
    field_simp
    ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [pw, norm_of_nonneg (rpow_nonneg (div_pos hT hx).le _), div_rpow hT.le hx.le,
    rpow_neg hx.le, div_inv_eq_mul, mul_assoc]

end
end QED.ChainPilot.Twin.Space.Start
end
