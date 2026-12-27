/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular singular points: the start value from the components that occur in the equations

`start_rows` is `start_value` with leading terms only for the components of the solution that occur
in the equations. Nothing is needed about the other components.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
open Filter Topology
namespace Data
noncomputable section

variable {d : Data} {c : LeadData}

/-- **The solution at `x = 1` from the leading terms of some components.** The leading terms of a
component `i` that occurs in the equations are `ζ i j` times `x ^ a (log x) ^ k`, `(a, k) = P i j`,
up to `O(x ^ σ i)`. The vector `S 1 *ᵥ Z 1` is the integer left inverse, applied to the known
coefficients, up to an explicit error. -/
theorem start_rows {κι : Type*} (h : Passed d) (h' : PassedLead d c)
    (hr : ∀ t < d.n, (eqn c t).1 < d.n) {Z : ℝ → Fin d.n → ℝ} {J : Fin d.n → Finset κι}
    {P : Fin d.n → κι → ℝ × ℕ} {ζ : Fin d.n → κι → ℝ} {C σ : Fin d.n → ℝ} {γ : Fin d.n → ℝ}
    {b μ H : ℝ} {lo top : ℕ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hf : ∀ i < d.n, lo ≤ nth 0 d.f i ∧ nth 0 d.f i ≤ top) (hg : c.T ≤ d.g)
    (hz : ∀ t : Fin d.n, ∀ᶠ x in 𝓝[>] 0,
      |Z x ⟨_, hr t t.2⟩ - ∑ j ∈ J ⟨_, hr t t.2⟩, ζ ⟨_, hr t t.2⟩ j *
        term (P ⟨_, hr t t.2⟩ j) x| ≤ C ⟨_, hr t t.2⟩ * x ^ σ ⟨_, hr t t.2⟩)
    (hμ : μ = d.k - d.r - d.p - ((top : ℝ) - lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : ∀ t : Fin d.n, σ ⟨_, hr t t.2⟩ ≤ μ + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : ∀ t : Fin d.n, σ ⟨_, hr t t.2⟩ ≤ c.T + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (ha : ∀ t : Fin d.n, ((exEq d (eqn c t)).1 : ℝ) < σ ⟨_, hr t t.2⟩)
    (hγ : ∀ i, ∑ t : Fin d.n, (invQ d c i t : ℝ) * ∑ j ∈ J ⟨_, hr t t.2⟩ with
      P ⟨_, hr t t.2⟩ j = (((exEq d (eqn c t)).1 : ℝ), (exEq d (eqn c t)).2),
        ζ ⟨_, hr t t.2⟩ j = γ i)
    (hb : ∀ i, |γ i| ≤ d.rw' i * b) (hb₀ : 0 ≤ b)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : 6 * H ≤ μ) (i : Fin d.n) :
    |(d.mS 1 *ᵥ Z 1) i - γ i| ≤ d.rw' i * (6 * b * H / μ) := by
  obtain ⟨E, ep, hep₀, hQ, hep⟩ := split_U h c.T
  obtain ⟨he, he'⟩ := ex_bounds hf
  have hH₀ : 0 ≤ H := (rate_nonneg h).trans hH
  have p₁ := rate_le hμ₀ hH (by linarith)
  have hμ' : μ = d.k - d.r - d.p - (((top : ℝ) - d.h) / 2 - ((lo : ℝ) - d.h) / 2) -
      2 * d.theta := by rw [hμ]; ring
  have lim := h.normal.limits_solve (τ := Fin d.n) (exZ_eq h'.pow) (powQ_eq h h'.pow) (T := c.T)
    (q := coefQ d) (row := fun t => ⟨_, hr t t.2⟩) (ex := fun t => exEq d (eqn c t))
    (K := invQ d c) (J := J) (P := P) (ζ := ζ) (C := C) (σ := σ) hZ he he' hμ' hμ₀ hg hQ hep₀ hep
    hz h₁ h₂ ha (inverse h h' hr)
  simp only [hγ] at lim
  have hδ : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) *
      Real.exp (2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) /
        (d.d - bound d.nD d.eD : ℝ) / μ) / μ ≤ 3 * H / μ := by
    refine div_le_div_of_nonneg_right ?_ hμ₀.le
    rw [mul_comm 3 H]
    exact mul_le_mul hH p₁ (Real.exp_pos _).le hH₀
  refine (h.normal.start hZ he he' lim hb hμ' hμ₀ rfl (hδ.trans ?_) i).trans ?_
  · rw [div_le_div_iff₀ hμ₀ (by norm_num)]; linarith
  · refine mul_le_mul_of_nonneg_left ?_ (h.normal.weight i).le
    calc _ ≤ 2 * b * (3 * H / μ) := mul_le_mul_of_nonneg_left hδ (by linarith)
      _ = _ := by ring

end
end Data
end QED.Quadrature.RegularEnd.Check
end
