/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndValue
public import QED.Quadrature.RegularEndCounter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The integral with divergent terms from finite tests

`Data.integral_counter` and `Data.value_counter` extend `Data.integral` and `Data.value` to
integrands which become integrable when finitely many divergent terms are subtracted.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
namespace Data
noncomputable section

variable {d : Data} {ρ : RowData}

/-- **The integral of a row with divergent terms, from the tests.** As `Data.integral`, but only the
difference of the integrand and of finitely many terms with exponents at most `-1` is
integrable. -/
theorem integral_counter {κι : Type*} {J : Finset κι} {P' : κι → ℝ × ℕ} {β : κι → ℝ}
    (h : Passed d) (h' : PassedRow d ρ) {Z : ℝ → Fin d.n → ℝ} {F : ℝ → ℝ}
    {l : ℕ → ℝ} {P : ℕ → ℝ → Fin d.n → ℝ} {γ : Fin d.n → ℝ} {b ε κ μ M N H px ro ep : ℝ}
    {lo top : ℕ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x = ∑ j, total ρ.rho ρ.K (d.fullR ρ l P) x j * Z x j)
    (hJ : ∀ j ∈ J, (P' j).1 ≤ -1)
    (hi : MeasureTheory.IntegrableOn (fun x => F x - ∑ j ∈ J, β j * term (P' j) x) (Set.Ioc 0 1))
    (hl : ∀ a, |l a| ≤ 1)
    (hP : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ k < ρ.K, ∑ i, |P k x i| * d.rv i ≤ px) (hpx : 0 ≤ px)
    (hf : ∀ i < d.n, lo ≤ nth 0 d.f i ∧ nth 0 d.f i ≤ top) (hg : ρ.g ≤ d.g)
    (hγ : ∀ i, |(d.mS 1 *ᵥ Z 1) i - γ i| ≤ d.rw' i * ε) (hb : ∀ i, |γ i| ≤ d.rw' i * b)
    (hb₀ : 0 ≤ b) (hε : 0 ≤ ε) (hro : ro = ρ.C * 2 ^ ρ.tQ) (hep : ep = ρ.C * (1 / 2 ^ ρ.tE) + px)
    (hM : 2 * ∑ k ∈ range ρ.K, k.factorial / d.theta ^ k * ro ≤ M)
    (hN : 2 * ∑ k ∈ range ρ.K, k.factorial / d.theta ^ k *
      (ep + (ro + ep) * (1 / 2 ^ d.tG) * (1 - 1 / 2 ^ d.tG)⁻¹) ≤ N)
    (hμ : μ = d.k - d.r - d.p - ((top : ℝ) - lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (b + ε) / μ ≤ κ)
    (hg₁ : 2 * ρ.rho + d.h ≤ 2 * ρ.g + lo + ρ.pole)
    (hq : ρ.pole / 2 + 2 * d.theta < μ + 1)
    (hν : -1 < (ρ.g : ℝ) - (ρ.rho - ((lo : ℝ) - d.h) / 2 + 2 * d.theta)) :
    |(∫ x in Set.Ioc (0 : ℝ) 1, (F x - ∑ j ∈ J, β j * term (P' j) x)) -
        ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
          (∑ j, coeff d.mL (d.fullQ ρ l) i j * γ j) *
            moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| ≤
      (M + N) * κ / (μ - (ρ.pole / 2 + 2 * d.theta) + 1) +
        N * (b + ε + κ) / (ρ.g - (ρ.rho - ((lo : ℝ) - d.h) / 2 + 2 * d.theta) + 1) +
        (ε + κ) * ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
          (∑ j, |coeff d.mL (d.fullQ ρ l) i j| * d.rw' j) *
            |moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| := by
  have hw := h.normal.weight
  have hka : (0 : ℝ) < 1 - 1 / 2 ^ d.tG := sub_pos.mpr h.normal.ka_lt
  have hθ := h.normal.rate
  have hde := h.normal.de_pos
  have hro₀ : 0 ≤ ro := by rw [hro]; positivity
  have hep₀ : 0 ≤ ep := by rw [hep]; positivity
  have hH₀ : 0 ≤ (2 : ℝ) ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) /
      (d.d - bound d.nD d.eD : ℝ) := by
    have := inv_pos.mpr hka
    positivity
  have hH₁ : 0 ≤ H := hH₀.trans hH
  have hκ₀ : 0 ≤ κ := le_trans (by positivity) hκ
  refine h.normal.integral_counter (ρ := ρ.rho) (K := ρ.K) (T := ρ.T) (g₁ := ρ.g)
    (R := d.fullR ρ l P)
    (E := fun k x => ∑ a ∈ range ρ.C, l a • d.mE ρ (a * ρ.K + k) x + P k x ᵥ* d.mU x)
    (q := d.fullQ ρ l) (ro := fun _ => ro) (ep := fun _ => ep)
    (e₀ := ((lo : ℝ) - d.h) / 2) (e₁ := ((top : ℝ) - d.h) / 2) (q₀ := ρ.pole / 2) (b := b)
    (ε := ε) (κ := κ) (μ := μ) (M := M) (N := N) (γ := γ) hZ hF hJ hi (fun i => ?_) (fun i => ?_) hg
    (fun x hx k hk => ?_) (fun k hk t _ j h0 => ?_) ?_ (fun _ _ => hro₀)
    (fun k hk => ?_) (fun _ _ => hep₀) (fun x hx k hk => ?_) hM hN hγ hb hb₀ hε hκ₀ ?_
    hμ₀ ?_ hq hν
  · have : (lo : ℝ) ≤ (nth 0 d.f i : ℕ) := by exact_mod_cast (hf i i.2).1
    unfold ex; linarith
  · have : ((nth 0 d.f i : ℕ) : ℝ) ≤ top := by exact_mod_cast (hf i i.2).2
    unfold ex; linarith
  · have e₁ : polyRow (d.fullQ ρ l) ρ.T k x =
        ∑ a ∈ range ρ.C, l a • polyRow (d.mQ ρ) ρ.T (a * ρ.K + k) x := by
      ext i
      simp only [polyRow, fullQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun t _ => mul_assoc _ _ _
    rw [fullR, add_vecMul, sum_vecMul, smul_vecMul, e₁, smul_add, ← add_assoc]
    congr 1
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [smul_vecMul, (one_row h h' (index_lt ha hk)).1 x hx, smul_add, smul_comm]
  · have : ∃ a ∈ range ρ.C, d.mQ ρ (a * ρ.K + k) t j ≠ 0 := by
      by_contra hne
      push Not at hne
      refine h0 ?_
      rw [fullQ, Finset.sum_apply]
      exact sum_eq_zero fun a ha => by rw [Pi.smul_apply, hne a ha, smul_zero]
    obtain ⟨a, ha, h₁⟩ := this
    have h₂ := (one_row h h' (index_lt ha hk)).2.1 t j h₁
    have h₃ : (2 * ρ.rho + d.h : ℝ) ≤ 2 * t + ρ.pole + (nth 0 d.f j : ℕ) := by exact_mod_cast h₂
    unfold ex; linarith
  · have h₃ : (2 * ρ.rho + d.h : ℝ) ≤ 2 * ρ.g + lo + ρ.pole := by exact_mod_cast hg₁
    linarith
  · rw [hro]; exact fullQ_norm h h' hl hk
  · rw [hep]
    refine RowOp.add ((RowOp.sum (fun a ha =>
      ((one_row h h' (index_lt ha hk)).2.2.2 x hx).smul (l a)) hw).mono
        (factor_sum hl (by positivity))) ?_ hw
    rw [← mul_one px]
    exact RowOp.vecMul_mid (hP x hx k hk) (h.normal.bound_U x hx) hw zero_le_one
  · rw [hμ]; ring
  · refine le_trans ?_ hκ
    refine div_le_div_of_nonneg_right ?_ hμ₀.le
    have h₁ : Real.exp (2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) /
        (d.d - bound d.nD d.eD : ℝ) / μ) ≤ 3 := by
      refine (Real.exp_le_exp.mpr ((div_le_one hμ₀).mpr (hH.trans hH'))).trans ?_
      linarith [Real.exp_one_lt_d9]
    calc _ ≤ H * ((b + ε) * 3) := mul_le_mul hH (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (by positivity) hH₁
      _ = _ := by ring

variable {σ : StartData}

/-- **The value of the integral with divergent terms.** As `Data.value`, but only the difference of
the integrand and of finitely many terms with exponents at most `-1` is integrable. -/
theorem value_counter {κι : Type*} {J : Finset κι} {P' : κι → ℝ × ℕ} {β : κι → ℝ}
    (h : Passed d) (h' : PassedRow d ρ) (hσ : d.testStart ρ σ = true)
    (hv : d.testValue ρ σ = true) {Z : ℝ → Fin d.n → ℝ} {F : ℝ → ℝ}
    {l : ℕ → ℝ} {P : ℕ → ℝ → Fin d.n → ℝ} {κ μ M N H px ro ep T₃ : ℝ}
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
      (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) ≤ T₃) :
    |(∫ x in Set.Ioc (0 : ℝ) 1, (F x - ∑ j ∈ J, β j * term (P' j) x)) -
        ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤
      (M + N) * κ / (μ - (ρ.pole / 2 + 2 * d.theta) + 1) +
        N * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS + κ) /
          (ρ.g - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta) + 1) +
        (1 / 2 ^ σ.tS + κ) * T₃ + ρ.C * (1 / 2 ^ σ.Q) := by
  obtain ⟨hTt, hLc, hgs⟩ := good_start hσ
  obtain ⟨-, -, hs, -⟩ := norm_facts h' h.width
  have hP₀ : (0 : ℝ) < 2 ^ σ.P := by positivity
  have hκ₀ : 0 ≤ κ := by
    refine le_trans ?_ hκ
    have h₁ := h.normal.de_pos
    have h₂ : 0 < (1 - 1 / 2 ^ d.tG : ℝ)⁻¹ := inv_pos.mpr (sub_pos.mpr h.normal.ka_lt)
    have h₃ : 0 ≤ H := le_trans (by positivity) hH
    positivity
  have mag_cast (x : Num) : ((mag x : ℕ) : ℝ) = |(x.z : ℝ)| := by
    have := mag_eq x
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have key := integral_counter h h' hZ hF hJ hi hl hP hpx (γ := gam d σ) (b := 1 / 2 ^ σ.tB)
    (ε := 1 / 2 ^ σ.tS) (lo := σ.lo) (top := σ.top) (fun i hi => ⟨(hgs i hi).lo, (hgs i hi).top⟩)
    hg (fun i => ?_) (fun i => ?_) (by positivity) (by positivity) hro hep hM hN hμ hμ₀ hH hH' hκ
    hg₁ hq hν
  · rw [finite_sum h hσ hs l] at key
    have h₁ : |∑ a ∈ range ρ.C, l a * (((d.numer ρ σ a).z : ℝ) / (d.dnm ρ σ : ℕ)) -
        ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤ ρ.C * (1 / 2 ^ σ.Q) := by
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
    have h₂ := mul_le_mul_of_nonneg_left ((weight_sum h h' hl).trans (hro ▸ hT))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ σ.tS + κ)
    refine (abs_sub_le _ _ _).trans (add_le_add (key.trans ?_) h₁)
    linarith
  · have h₁ := (hgs i i.2).error
    have h₂ : (d.mS 1 *ᵥ Z 1) i - gam d σ i = ∑ j, d.mS 1 i j * (Z 1 j - zr d σ j) := by
      rw [gam, mulVec, mulVec, dotProduct, dotProduct, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h₂]
    have h₃ : |∑ j, d.mS 1 i j * (Z 1 j - zr d σ j)| ≤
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

end
end Data
end QED.Quadrature.RegularEnd.Check
end
