/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The value of an integral with divergent terms, with the start error by component

`Data.value_counter_component` is `Data.value_counter` with a separate bound `δ` for the influence
of the errors of the start values on the finite sum, instead of the bound through the weights.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
namespace Data
noncomputable section

variable {d : Data} {ρ : RowData} {σ : StartData}

/-- The finite sum for the coordinates `γ`. -/
def finite (d : Data) (ρ : RowData) (l : ℕ → ℝ) (γ : Fin d.n → ℝ) : ℝ :=
  ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
    (∑ j, coeff d.mL (d.fullQ ρ l) i j * γ j) *
      moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2

/-- The rounding of the results. -/
theorem round_error (h : Passed d) (hσ : d.testStart ρ σ = true) (hv : d.testValue ρ σ = true)
    (hs : 0 < ρ.sig) {l : ℕ → ℝ} (hl : ∀ a, |l a| ≤ 1) :
    |∑ a ∈ range ρ.C, l a * (((d.numer ρ σ a).z : ℝ) / (d.dnm ρ σ : ℕ)) -
        ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤ ρ.C * (1 / 2 ^ σ.Q) := by
  obtain ⟨hTt, hLc, hgs⟩ := good_start hσ
  have hP₀ : (0 : ℝ) < 2 ^ σ.P := by positivity
  have hM := (mL_eq h.nil fun i hi => (good (h.row i hi)).kap).1
  have hD : 0 < d.dnm ρ σ := by
    simp only [dnm, Nat.mul_eq, Nat.pow_eq]; positivity
  have hD' : (0 : ℝ) < (d.dnm ρ σ : ℕ) := by exact_mod_cast hD
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun a ha => ?_)
    (factor_sum hl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ σ.Q)))
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h₂ := all_sound hv (Nat.zero_le a) (by simpa using mem_range.mp ha)
  rw [Bool.and_eq_true] at h₂
  have h₃ : (d.numer ρ σ a).p * 2 ^ σ.Q + (nth zero σ.A a).n * d.dnm ρ σ ≤
      (d.numer ρ σ a).n * 2 ^ σ.Q + (nth zero σ.A a).p * d.dnm ρ σ + d.dnm ρ σ :=
    Nat.le_of_ble_eq_true h₂.1
  have h₄ : (d.numer ρ σ a).n * 2 ^ σ.Q + (nth zero σ.A a).p * d.dnm ρ σ ≤
      (d.numer ρ σ a).p * 2 ^ σ.Q + (nth zero σ.A a).n * d.dnm ρ σ + d.dnm ρ σ :=
    Nat.le_of_ble_eq_true h₂.2
  have h₅ : ((d.numer ρ σ a).p : ℝ) * 2 ^ σ.Q + (nth zero σ.A a).n * (d.dnm ρ σ : ℕ) ≤
      (d.numer ρ σ a).n * 2 ^ σ.Q + (nth zero σ.A a).p * (d.dnm ρ σ : ℕ) +
        (d.dnm ρ σ : ℕ) := by exact_mod_cast h₃
  have h₆ : ((d.numer ρ σ a).n : ℝ) * 2 ^ σ.Q + (nth zero σ.A a).p * (d.dnm ρ σ : ℕ) ≤
      (d.numer ρ σ a).p * 2 ^ σ.Q + (nth zero σ.A a).n * (d.dnm ρ σ : ℕ) +
        (d.dnm ρ σ : ℕ) := by exact_mod_cast h₄
  rw [div_sub_div _ _ hD'.ne' (by positivity), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (d.dnm ρ σ : ℕ) * 2 ^ σ.Q),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold Num.z
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- **The value of the integral with divergent terms, with the start error by component.** The
number `δ` bounds the change of the finite sum under the errors of the start values. -/
theorem value_counter_component {κι : Type*} {J : Finset κι} {P' : κι → ℝ × ℕ} {β : κι → ℝ}
    (h : Passed d) (h' : PassedRow d ρ) (hσ : d.testStart ρ σ = true)
    (hv : d.testValue ρ σ = true) {Z : ℝ → Fin d.n → ℝ} {F : ℝ → ℝ}
    {l : ℕ → ℝ} {P : ℕ → ℝ → Fin d.n → ℝ} {κ μ M N H px ro ep T₃ δ : ℝ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x = ∑ j, total ρ.rho ρ.K (d.fullR ρ l P) x j * Z x j)
    (hJ : ∀ j ∈ J, (P' j).1 ≤ -1)
    (hi : MeasureTheory.IntegrableOn (fun x => F x - ∑ j ∈ J, β j * term (P' j) x) (Set.Ioc 0 1))
    (hl : ∀ a, |l a| ≤ 1)
    (hP : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ k < ρ.K, ∑ i, |P k x i| * d.rv i ≤ px) (hpx : 0 ≤ px)
    (hg : ρ.g ≤ d.g) (hz : ∀ j, |Z 1 j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P)
    (hro : ro = ρ.C * 2 ^ ρ.tQ) (hep : ep = ρ.C * (1 / 2 ^ ρ.tE) + px)
    (hM : 2 * ∑ k ∈ range ρ.K, k.factorial / d.theta ^ k * ro ≤ M)
    (hN : 2 * ∑ k ∈ range ρ.K, k.factorial / d.theta ^ k *
      (ep + (ro + ep) * (1 / 2 ^ d.tG) * (1 - 1 / 2 ^ d.tG)⁻¹) ≤ N)
    (hμ : μ = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / μ ≤ κ)
    (hg₁ : 2 * ρ.rho + d.h ≤ 2 * ρ.g + σ.lo + ρ.pole)
    (hq : ρ.pole / 2 + 2 * d.theta < μ + 1)
    (hν : -1 < (ρ.g : ℝ) - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta))
    (hT : ro * ∑ k ∈ range ρ.K, ∑ s ∈ range (2 ^ d.sq),
      (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) ≤ T₃)
    (he : ∀ γ : Fin d.n → ℝ, (∀ i, |γ i - gam d σ i| ≤
      ∑ j, |d.mS 1 i j| * ((nth 0 σ.del j : ℕ) / 2 ^ σ.P)) →
        |finite d ρ l γ - finite d ρ l (gam d σ)| ≤ δ) :
    |(∫ x in Set.Ioc (0 : ℝ) 1, (F x - ∑ j ∈ J, β j * term (P' j) x)) -
        ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤
      (M + N) * κ / (μ - (ρ.pole / 2 + 2 * d.theta) + 1) +
        N * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS + κ) /
          (ρ.g - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta) + 1) +
        κ * T₃ + δ + ρ.C * (1 / 2 ^ σ.Q) := by
  obtain ⟨hTt, hLc, hgs⟩ := good_start hσ
  obtain ⟨-, -, hs, -⟩ := norm_facts h' h.width
  have hP₀ : (0 : ℝ) < 2 ^ σ.P := by positivity
  have hκ₀ : 0 ≤ κ := by
    refine le_trans ?_ hκ
    have h₁ := h.normal.de_pos
    have h₂ : 0 < (1 - 1 / 2 ^ d.tG : ℝ)⁻¹ := inv_pos.mpr (sub_pos.mpr h.normal.ka_lt)
    have h₃ : 0 ≤ H := le_trans (by positivity) hH
    positivity
  have hn (i : Fin d.n) := gam_near h hσ hz i
  have hc : ∀ i, |(d.mS 1 *ᵥ Z 1) i| ≤ d.rw' i * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) := fun i => by
    have h₁ := abs_sub_abs_le_abs_sub ((d.mS 1 *ᵥ Z 1) i) (gam d σ i)
    rw [mul_add]
    linarith [(hn i).1, (hn i).2]
  have key := integral_counter h h' hZ hF hJ hi hl hP hpx (γ := d.mS 1 *ᵥ Z 1)
    (b := 1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) (ε := 0) (lo := σ.lo) (top := σ.top)
    (fun i hi => ⟨(hgs i hi).lo, (hgs i hi).top⟩) hg (fun i => by simp) hc (by positivity) le_rfl
    (κ := κ) hro hep hM hN hμ hμ₀ hH hH' (by rwa [add_zero]) hg₁ hq hν
  have h₂ : |finite d ρ l (d.mS 1 *ᵥ Z 1) - finite d ρ l (gam d σ)| ≤ δ := by
    refine he _ fun i => ?_
    have e : (d.mS 1 *ᵥ Z 1) i - gam d σ i = ∑ j, d.mS 1 i j * (Z 1 j - zr d σ j) := by
      rw [gam, mulVec, mulVec, dotProduct, dotProduct, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
  have h₃ := round_error h hσ hv hs hl
  rw [← finite_sum h hσ hs l] at h₃
  have h₄ := mul_le_mul_of_nonneg_left ((weight_sum h h' hl).trans (hro ▸ hT)) hκ₀
  rw [add_zero, zero_add] at key
  refine (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add
    (key.trans ?_) h₂)) h₃)
  linarith

end
end Data
end QED.Quadrature.RegularEnd.Check
end
