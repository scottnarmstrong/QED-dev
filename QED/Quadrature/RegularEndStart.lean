/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndTest
public import QED.Quadrature.RegularEndIntegralCounter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates and leading coefficients as rational numbers

The coordinates of the approximate start value of `StartData` and the leading coefficients which
follow from them are rational numbers.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
open Filter Topology
namespace Data
noncomputable section

variable {d : Data} {ρ : RowData} {σ : StartData} {c : LeadData}

/-- The approximate coordinates as rational numbers. -/
def gamQ (d : Data) (σ : StartData) (i : ℕ) : ℚ := (nth zero (d.vec σ 0) i).z / 2 ^ σ.P

theorem gam_eq (h : Passed d) (i : Fin d.n) : gam d σ i = (gamQ d σ i : ℝ) := by
  have h₂ := vec_spec (σ := σ) h 0 i
  rw [pow_zero, pow_zero, one_mulVec, one_mul] at h₂
  rw [gamQ]; push_cast
  rw [h₂]; field_simp

/-- **The coordinates of the solution** are near those of the approximate start value. -/
theorem gam_near (h : Passed d) (hσ : d.testStart ρ σ = true) {z : Fin d.n → ℝ}
    (hz : ∀ j, |z j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P) (i : Fin d.n) :
    |(d.mS 1 *ᵥ z) i - gam d σ i| ≤ d.rw' i * (1 / 2 ^ σ.tS) ∧
      |gam d σ i| ≤ d.rw' i * (1 / 2 ^ σ.tB) := by
  obtain ⟨-, -, hgs⟩ := good_start hσ
  have hP₀ : (0 : ℝ) < 2 ^ σ.P := by positivity
  have mag_cast (x : Num) : ((mag x : ℕ) : ℝ) = |(x.z : ℝ)| := by
    have := mag_eq x
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  constructor
  · have h₁ := (hgs i i.2).error
    have h₂ : (d.mS 1 *ᵥ z) i - gam d σ i = ∑ j, d.mS 1 i j * (z j - zr d σ j) := by
      rw [gam, mulVec, mulVec, dotProduct, dotProduct, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h₂]
    have h₃ : |∑ j, d.mS 1 i j * (z j - zr d σ j)| ≤
        (∑ j ∈ range d.n, mag (atOne d.a (d.s i j)) * nth 0 σ.del j : ℕ) / 2 ^ σ.P := by
      rw [Finset.sum_range, Nat.cast_sum, sum_div]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, mS_one, ← mag_cast]
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hz j) (Nat.cast_nonneg _)
    refine h₃.trans ?_
    rw [mul_one_div, div_le_div_iff₀ hP₀ (by positivity), rw']
    have : (2 : ℝ) ^ σ.tS * (∑ j ∈ range d.n, mag (atOne d.a (d.s i j)) * nth 0 σ.del j : ℕ) ≤
      2 ^ σ.P * (d.wn i : ℕ) := by exact_mod_cast h₁
    linarith
  · have h₁ := (hgs i i.2).size
    have h₂ := vec_spec (σ := σ) h 0 i
    rw [pow_zero, pow_zero, one_mulVec, one_mul] at h₂
    have h₃ : |gam d σ i| = (mag (nth zero (d.vec σ 0) i) : ℕ) / 2 ^ σ.P := by
      rw [mag_cast, h₂, abs_mul, abs_of_pos hP₀, mul_div_cancel_left₀ _ hP₀.ne']
    rw [h₃, mul_one_div, div_le_div_iff₀ hP₀ (by positivity), rw']
    have : (2 : ℝ) ^ σ.tB * (mag (nth zero (d.vec σ 0) i) : ℕ) ≤ 2 ^ σ.P * (d.wn i : ℕ) := by
      exact_mod_cast h₁
    linarith

/-- The value of the leading coefficient with the equation `q`. -/
def leadQ (d : Data) (c : LeadData) (σ : StartData) (q : ℕ × ℕ × ℕ) : ℚ :=
  (∑ j ∈ range d.n, d.eqz c q j * gamQ d σ j) / facQ d c q

/-- The influence of the errors of the coordinates on it. -/
def leadE (d : Data) (c : LeadData) (q : ℕ × ℕ × ℕ) : ℚ :=
  (∑ j ∈ range d.n, |(d.eqz c q j : ℚ)| * d.wn j) / facQ d c q

/-- **A leading coefficient from the approximate start value**, with rational numbers. -/
theorem lead_near {κι : Type*} (h : Passed d) (hσ : d.testStart ρ σ = true)
    (h' : d.testPow c = true) {q : ℕ × ℕ × ℕ} (hq : d.testEq q = true) (hi : q.1 < d.n)
    {Z : ℝ → Fin d.n → ℝ} {J : Finset κι} {P : κι → ℝ × ℕ} {ζ : κι → ℝ} {C s μ : ℝ} {κ H : ℚ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x) (hg : c.T ≤ d.g)
    (hv : ∀ j, |Z 1 j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P)
    (hz : ∀ᶠ x in 𝓝[>] 0, |Z x ⟨q.1, hi⟩ - ∑ j ∈ J, ζ j * term (P j) x| ≤ C * x ^ s)
    (hμ : μ = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : s ≤ μ + ((σ.lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : s ≤ c.T + ((σ.lo : ℝ) - d.h) / 2 - 2 * d.theta) (ha : ((exEq d q).1 : ℝ) < s)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / μ ≤ κ) :
    |∑ j ∈ J with P j = (((exEq d q).1 : ℝ), (exEq d q).2), ζ j - (leadQ d c σ q : ℝ)| ≤
      ((leadE d c q * (1 / 2 ^ σ.tS + κ) : ℚ) : ℝ) := by
  obtain ⟨-, -, hgs⟩ := good_start hσ
  have key := leading h h' hq hi (γ := gam d σ) (b := 1 / 2 ^ σ.tB) (ε := 1 / 2 ^ σ.tS) hZ
    (fun i hi => ⟨(hgs i hi).lo, (hgs i hi).top⟩) hg hz hμ hμ₀ h₁ h₂ ha
    (fun i => (gam_near h hσ hv i).1) (fun i => (gam_near h hσ hv i).2) (by positivity)
    (by positivity) hH hH' hκ
  have e₁ : (∑ j : Fin d.n, (d.eqz c q j : ℝ) * gam d σ j) / facQ d c q =
      (leadQ d c σ q : ℝ) := by
    rw [leadQ, Finset.sum_range]; push_cast
    congr 1
    exact sum_congr rfl fun j _ => by rw [gam_eq h]
  have e₂ : (∑ j : Fin d.n, |(d.eqz c q j : ℝ)| * d.rw' j) / facQ d c q = (leadE d c q : ℝ) := by
    rw [leadE, Finset.sum_range]; push_cast; rfl
  rw [e₁, e₂] at key
  push_cast
  exact key

end
end Data
end QED.Quadrature.RegularEnd.Check
end
