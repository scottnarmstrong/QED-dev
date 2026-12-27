/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTraceBase
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds for the parametric integrands

The determinant is at least each of three products of two loop sums. Taking a weighted geometric
mean of the three bounds, a product of powers of the parameters over the determinant is at most a
product of integrable powers of the single parameters, times a power of the sum of all parameters.
The exponent and the photon factors provide exponential decay in all directions.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Finite
noncomputable section
variable {p : Fin 5 → ℝ}

/-- The parameters of the four graphs: all are positive except the second line, which may be
missing. -/
structure Dom (p : Fin 5 → ℝ) : Prop where
  h₀ : 0 < p 0
  h₁ : 0 < p 1
  h₂ : 0 ≤ p 2
  h₃ : 0 < p 3
  h₄ : 0 < p 4

/-- One plus the sum of all parameters. -/
def reach (p : Fin 5 → ℝ) : ℝ := 1 + p 0 + p 1 + p 2 + p 3 + p 4

theorem det_eq (p : Fin 5 → ℝ) : det₂ (coefficient p) =
    (p 0 + p 3) * (p 2 + p 4) + p 1 * (p 0 + p 3 + (p 2 + p 4)) := by
  simp only [det₂, coefficient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem Dom.det (h : Dom p) : 0 < det₂ (coefficient p) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  rw [det_eq]; positivity

theorem Dom.reach (h : Dom p) : 1 ≤ reach p := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  unfold Finite.reach; linarith

/-! ### Powers -/

/-- The bound for the first momentum. -/
def scale₁ (p : Fin 5 → ℝ) : ℝ := √(reach p / (p 0 + p 3))
/-- The bound for the second momentum. -/
def scale₂ (p : Fin 5 → ℝ) : ℝ := √(reach p / (p 2 + p 4))

/-- The linear inequality behind the weighted geometric mean. -/
theorem logs {x y z μ I K c m n N L lA lB lg lD la lx lb : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hs : x + y + z = 2) (h₁ : x + y + m ≤ 1 + 2 * μ + I)
    (h₂ : x + z + n ≤ 1 + μ + c) (h₃ : y + z ≤ K + μ) (hμ : 0 ≤ μ) (hI : 0 ≤ I) (hL : 0 ≤ L)
    (hN : 4 * μ + I + c + K ≤ N + 2) (d₁ : lA + lB ≤ lD) (d₂ : lg + lA ≤ lD) (d₃ : lg + lB ≤ lD)
    (e₁ : lA ≤ L) (e₂ : lB ≤ L) (e₃ : lg ≤ L) (f₁ : la ≤ lA) (f₂ : lx ≤ lA) (f₃ : lb ≤ lB) :
    la + lb + I * lx + K * lg + c * lB - 2 * lD + (m * (L - lA) + n * (L - lB)) ≤
      N * L - μ * (lx + lg + la + lb) := by
  have t₁ := mul_nonneg hx (sub_nonneg.mpr d₁)
  have t₂ := mul_nonneg hy (sub_nonneg.mpr d₂)
  have t₃ := mul_nonneg hz (sub_nonneg.mpr d₃)
  have t₄ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr e₁)
  have t₅ := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr e₂)
  have t₆ := mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr e₃)
  have t₇ := mul_nonneg (by linarith : 0 ≤ 1 + μ) (sub_nonneg.mpr f₁)
  have t₈ := mul_nonneg (by linarith : 0 ≤ I + μ) (sub_nonneg.mpr f₂)
  have t₉ := mul_nonneg (by linarith : 0 ≤ 1 + μ) (sub_nonneg.mpr f₃)
  have t₀ := mul_nonneg (sub_nonneg.mpr hN) hL
  have hz' : z = 2 - x - y := by linarith
  subst hz'
  nlinarith

/-- A product of powers over the squared determinant, bounded by single powers. -/
theorem powers (h : Dom p) {x y z μ c H G : ℝ} {I K m n N : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hs : x + y + z = 2) (h₁ : x + y + m / 2 ≤ 1 + 2 * μ + I)
    (h₂ : x + z + n / 2 ≤ 1 + μ + c) (h₃ : y + z ≤ K + μ) (hμ : 0 ≤ μ)
    (hN : 4 * μ + I + c + K ≤ N + 2) (hH : 0 < H) (hG : 0 < G)
    (hc : log H - log G ≤ c * log (p 2 + p 4)) :
    p 3 * p 4 * (p 0 ^ I * p 1 ^ K * H) / det₂ (coefficient p) ^ 2 *
        (scale₁ p ^ m * scale₂ p ^ n) ≤
      reach p ^ N * (p 0 ^ (-μ) * p 1 ^ (-μ) * G * p 3 ^ (-μ) * p 4 ^ (-μ)) := by
  have hr := h.reach
  have hr₀ : 0 < reach p := zero_lt_one.trans_le hr
  have hd := h.det
  obtain ⟨h₀', h₁', h₂', h₃', h₄'⟩ := h
  have hA : 0 < p 0 + p 3 := by positivity
  have hB : 0 < p 2 + p 4 := by positivity
  have s₁ : 0 < scale₁ p := Real.sqrt_pos.mpr (div_pos hr₀ hA)
  have s₂ : 0 < scale₂ p := Real.sqrt_pos.mpr (div_pos hr₀ hB)
  have q₁ : log (scale₁ p) = (log (reach p) - log (p 0 + p 3)) / 2 := by
    rw [scale₁, log_sqrt (div_pos hr₀ hA).le, log_div hr₀.ne' hA.ne']
  have q₂ : log (scale₂ p) = (log (reach p) - log (p 2 + p 4)) / 2 := by
    rw [scale₂, log_sqrt (div_pos hr₀ hB).le, log_div hr₀.ne' hB.ne']
  have d₁ : log (p 0 + p 3) + log (p 2 + p 4) ≤ log (det₂ (coefficient p)) := by
    rw [← log_mul hA.ne' hB.ne']
    refine log_le_log (by positivity) ?_
    rw [det_eq]
    exact le_add_of_nonneg_right (by positivity)
  have d₂ : log (p 1) + log (p 0 + p 3) ≤ log (det₂ (coefficient p)) := by
    rw [← log_mul h₁'.ne' hA.ne']
    refine log_le_log (by positivity) ?_
    rw [det_eq]
    have : 0 ≤ (p 0 + p 3) * (p 2 + p 4) + p 1 * (p 2 + p 4) := by positivity
    linarith
  have d₃ : log (p 1) + log (p 2 + p 4) ≤ log (det₂ (coefficient p)) := by
    rw [← log_mul h₁'.ne' hB.ne']
    refine log_le_log (by positivity) ?_
    rw [det_eq]
    have : 0 ≤ (p 0 + p 3) * (p 2 + p 4) + p 1 * (p 0 + p 3) := by positivity
    linarith
  have key := logs (m := m / 2) (n := n / 2) (I := I) (K := K) (N := N) hx hy hz hs h₁ h₂ h₃ hμ
    (Nat.cast_nonneg I) (log_nonneg hr) hN d₁ d₂ d₃
    (log_le_log hA (by unfold reach; linarith)) (log_le_log hB (by unfold reach; linarith))
    (log_le_log h₁' (by unfold reach; linarith)) (log_le_log h₃' (by linarith))
    (log_le_log h₀' (by linarith)) (log_le_log h₄' (by linarith))
  rw [← log_le_log_iff (by positivity) (by positivity)]
  have r₀ := (rpow_pos_of_pos h₀' (-μ)).ne'
  have r₁ := (rpow_pos_of_pos h₁' (-μ)).ne'
  have r₃ := (rpow_pos_of_pos h₃' (-μ)).ne'
  have r₄ := (rpow_pos_of_pos h₄' (-μ)).ne'
  have g := hG.ne'
  have e₁ : log (p 3 * p 4 * (p 0 ^ I * p 1 ^ K * H) / det₂ (coefficient p) ^ 2 *
      (scale₁ p ^ m * scale₂ p ^ n)) = log (p 3) + log (p 4) + (I * log (p 0) + K * log (p 1) +
        log H) - 2 * log (det₂ (coefficient p)) +
          (m * log (scale₁ p) + n * log (scale₂ p)) := by
    rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow]
    norm_num
  have e₂ : log (reach p ^ N * (p 0 ^ (-μ) * p 1 ^ (-μ) * G * p 3 ^ (-μ) * p 4 ^ (-μ))) =
      N * log (reach p) + (-μ * log (p 0) + -μ * log (p 1) + log G + -μ * log (p 3) +
        -μ * log (p 4)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) r₄,
      log_mul (by positivity) r₃, log_mul (by positivity) g, log_mul r₀ r₁, log_pow,
      log_rpow h₀', log_rpow h₁', log_rpow h₃', log_rpow h₄']
  rw [e₁, e₂, q₁, q₂]
  linarith

/-! ### Exponential decay -/

theorem drop_le {a x u : ℝ} (ha : 4 ≤ a) (hx : a ≤ x) (hu : 0 < u) :
    |drop a x u| ≤ x * (u * exp (-(4 * u))) := by
  have h₁ : exp (-(a * u)) ≤ exp (-(4 * u)) := by
    refine exp_le_exp.mpr ?_
    nlinarith
  have h₂ : exp (-(x * u)) = exp (-(a * u)) * exp (-((x - a) * u)) := by
    rw [← exp_add]; ring_nf
  have h₃ := add_one_le_exp (-((x - a) * u))
  have h₄ : exp (-((x - a) * u)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h₅ := exp_pos (-(a * u))
  rw [drop, h₂, abs_of_nonneg (by nlinarith)]
  calc exp (-(a * u)) - exp (-(a * u)) * exp (-((x - a) * u)) ≤ exp (-(a * u)) * (x * u) := by
        nlinarith [mul_nonneg h₅.le (by nlinarith : 0 ≤ a * u +
          (exp (-((x - a) * u)) - (-((x - a) * u) + 1)))]
    _ ≤ exp (-(4 * u)) * (x * u) :=
        mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by linarith) hu.le)
    _ = _ := by ring

/-- The exponent grows in the electron parameters. -/
theorem energy_ge (h : Dom p) :
    (p 0 + p 1 + p 2) / 2 - (p 3 + p 4) / 2 ≤ energy p := by
  have hd := h.det
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  rw [energy, le_div_iff₀ hd, ← sub_nonneg]
  simp only [adj₂, det₂, coefficient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  positivity

theorem reach_pow (h : Dom p) (N : ℕ) :
    reach p ^ N ≤ (4 * (N + 1)) ^ N * exp (reach p / 4) := by
  have hr := h.reach
  have hN : (0 : ℝ) < 4 * (N + 1) := by positivity
  have h₁ : reach p ≤ 4 * (N + 1) * exp (reach p / (4 * (N + 1))) := by
    have := add_one_le_exp (reach p / (4 * (N + 1)))
    calc reach p = 4 * (N + 1) * (reach p / (4 * (N + 1))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hN.le
  calc reach p ^ N ≤ (4 * (N + 1) * exp (reach p / (4 * (N + 1)))) ^ N := by gcongr
    _ = (4 * (N + 1)) ^ N * exp (N * (reach p / (4 * (N + 1)))) := by
        rw [mul_pow, ← exp_nat_mul]
    _ ≤ _ := by
        gcongr
        rw [mul_div_assoc', div_le_div_iff₀ hN (by norm_num)]
        nlinarith

/-- All exponential factors together. -/
theorem decay (h : Dom p) (N : ℕ) : reach p ^ N * (exp (-energy p) *
    (exp (-(4 * p 3)) * exp (-(4 * p 4)))) ≤ (4 * (N + 1)) ^ N * exp 1 *
      (exp (-(p 0 / 4)) * exp (-(p 1 / 4)) * exp (-(p 2 / 4)) * exp (-(p 3 / 4)) *
        exp (-(p 4 / 4))) := by
  have h₁ := energy_ge h
  have h₂ := reach_pow h N
  obtain ⟨h₀, h₁', h₂', h₃, h₄⟩ := h
  calc _ ≤ (4 * (N + 1)) ^ N * exp (reach p / 4) * (exp (-energy p) *
        (exp (-(4 * p 3)) * exp (-(4 * p 4)))) := by gcongr
    _ = (4 * (N + 1)) ^ N * exp (reach p / 4 + (-energy p + (-(4 * p 3) + -(4 * p 4)))) := by
        rw [exp_add, exp_add, exp_add]; ring
    _ ≤ (4 * (N + 1)) ^ N * exp (1 + (-(p 0 / 4) + -(p 1 / 4) + -(p 2 / 4) + -(p 3 / 4) +
        -(p 4 / 4))) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        unfold reach
        linarith
    _ = _ := by simp only [exp_add]; ring

/-! ### The majorant -/

/-- An integrable function of one parameter. -/
def single (u : ℝ) : ℝ := u ^ (-(7 / 8) : ℝ) * exp (-(u / 4))

theorem single_int : IntegrableOn single (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(7 / 8)) (b := 1 / 4)
    (by norm_num) one_pos (by norm_num)
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  change u ^ (-(7 / 8) : ℝ) * exp (-(1 / 4) * u ^ (1 : ℝ)) = _
  rw [rpow_one, single]
  ring_nf

theorem orthant_eq (n : ℕ) : orthant n = univ.pi fun _ => Ioi 0 := by
  ext p; simp [orthant]

theorem orthant_meas (n : ℕ) : MeasurableSet (orthant n) := by
  rw [orthant_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi

theorem product_int (n : ℕ) : IntegrableOn (fun p : Fin n → ℝ => ∏ i, single (p i))
    (orthant n) := by
  rw [IntegrableOn, orthant_eq, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => single_int
end
end QED.ChainPilot.Twin.Space.Finite
end
