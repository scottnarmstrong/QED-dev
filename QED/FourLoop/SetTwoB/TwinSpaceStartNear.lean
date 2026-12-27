/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartRim
public import QED.Quadrature.RegularEndLead
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The start values at `s = 4/3`: the leading terms at `t = s`

In the variable `t = s + b x` the values of the averages at `t = s`, and the coefficient of
`(t - s)²` in the average of `1/C`, are coefficients of the leading terms, in the form which
`Normal.leading_value` uses.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open QED.Quadrature.RegularEnd (term)

theorem small_scale {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 1 ∧ b * x ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (inv_pos.mpr hb)] with x h₁ h₂
  refine ⟨h₁.1, h₁.2, ?_⟩
  calc b * x ≤ b * b⁻¹ := mul_le_mul_of_nonneg_left h₂.2 hb.le
    _ = 1 := mul_inv_cancel₀ hb.ne'

/-- **The values at `t = s` as leading terms**, for the functions with the numbers
`0, 5, 6, 7, 8, 9`. -/
theorem near_leading {b : ℝ} (hb : 0 < b) (k : Fin 6) : ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ),
    |state (base + b * x) (rimIndex k) - ∑ _j : Fin 1,
      Edge.edge (k.castLE (by norm_num)) base * term (0, 0) x| ≤ C * x ^ (1 : ℝ) := by
  have main (n : Fin 7) : ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ), |Flow.entry n base (base + b * x) -
      ∑ _j : Fin 1, Diag.joined n base base * term (0, 0) x| ≤ C * x ^ (1 : ℝ) := by
    obtain ⟨C, -, h⟩ := (Edge.all_flat (K := {base}) isCompact_singleton
      (by simpa using base_pos) n).near
    refine ⟨C * b, ?_⟩
    filter_upwards [small_scale hb] with x hx
    have hd := mul_pos hb hx.1
    have := h base rfl (b * x) hd hx.2.2
    have h₀ := base_pos
    beta_reduce at this
    rw [← Diag.joined_eq base_pos (by linarith) (by linarith : base < base + b * x).ne n] at this
    simpa [term, mul_assoc] using this
  fin_cases k
  · refine ⟨0, .of_forall fun x => ?_⟩
    simp [state, rimIndex, Tele.comp, Edge.edge, term]
  · exact main 1
  · exact main 3
  · exact main 4
  · exact main 5
  · exact main 6

/-- The coefficients of the leading terms of the average of `1/C` in the variable `x`. -/
def secondCoef (b : ℝ) : Fin 4 → ℝ :=
  ![average 0 0 1 base base, Edge.tiltOne base * b, Edge.gamma base / (2 * base) * b ^ 2,
    Edge.edge 6 base * b ^ 2 + Edge.gamma base / (2 * base) * b ^ 2 * log b]

/-- The exponents and the powers of the logarithm of these terms. -/
def secondTerm : Fin 4 → ℝ × ℕ := ![(0, 0), (1, 0), (2, 1), (2, 0)]

/-- **The average of `1/C` up to the order `(t - s)²`.** -/
theorem near_second {b : ℝ} (hb : 0 < b) : ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ),
    |state (base + b * x) 4 - ∑ j, secondCoef b j * term (secondTerm j) x| ≤
      C * x ^ (5 / 2 : ℝ) := by
  obtain ⟨-, ⟨C, hC, h⟩, -⟩ := Edge.second_order (K := {base}) isCompact_singleton
    (by simpa using base_pos)
  refine ⟨C * (3 * b ^ (5 / 2 : ℝ)), ?_⟩
  filter_upwards [small_scale hb] with x hx
  have hx₀ := hx.1
  have hd := mul_pos hb hx₀
  have h₁ := h base rfl (b * x) hd hx.2.2
  have h₀ := base_pos
  have e : Edge.one base (b * x) = state (base + b * x) 4 :=
    (Diag.joined_eq base_pos (by linarith) (by linarith : base < base + b * x).ne 0).symm
  have e₁ : Diag.joined 0 base base = average 0 0 1 base base := rfl
  have e₂ : ∑ j, secondCoef b j * term (secondTerm j) x = Diag.joined 0 base base +
      Edge.tiltOne base * (b * x) + Edge.gamma base / (2 * base) *
        ((b * x) ^ 2 * log (b * x)) + Edge.bend base * (b * x) ^ 2 := by
    have q : Edge.edge 6 base = Edge.bend base := rfl
    rw [log_mul hb.ne' hx₀.ne', e₁]
    simp only [Fin.sum_univ_four, secondCoef, secondTerm, Matrix.cons_val, term, rpow_zero,
      rpow_one, rpow_ofNat, pow_zero, pow_one, mul_one, q]
    ring
  beta_reduce at h₁
  rw [e] at h₁
  rw [e₂]
  refine h₁.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  set d := b * x with hdd
  -- the logarithm costs half a power
  have hl : Edge.ell d ≤ 3 * d ^ (-(1 / 2) : ℝ) := by
    have l₁ := add_one_le_exp (-(1 / 2) * log d)
    have l₂ : exp (-(1 / 2) * log d) = d ^ (-(1 / 2) : ℝ) := by
      rw [rpow_def_of_pos hd, mul_comm]
    have l₃ : 1 ≤ d ^ (-(1 / 2) : ℝ) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos hd hx.2.2 (by norm_num)
    rw [l₂] at l₁
    rw [Edge.ell]
    linarith
  calc d ^ 3 * Edge.ell d ≤ d ^ 3 * (3 * d ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 3 * d ^ (5 / 2 : ℝ) := by
        rw [← rpow_natCast, mul_left_comm, ← rpow_add hd]; norm_num
    _ = _ := by rw [hdd, mul_rpow hb.le hx₀.le]; ring

end
end QED.ChainPilot.Twin.Space.Start
end
