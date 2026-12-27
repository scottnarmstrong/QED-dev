/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndResult
public import QED.Quadrature.RegularEndRow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The integral up to a regular singular end point from finite tests

`Data.integral` bounds the difference of the integral and a finite sum of elementary integrals, if
the data pass the tests of the normal form and of the integrand.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix
namespace Data
noncomputable section

variable {d : Data} {ρ : RowData}

variable (d ρ) in
/-- The rows of the integrand with the real factors `l` and the remainder `P`. -/
def fullR (l : ℕ → ℝ) (P : ℕ → ℝ → Fin d.n → ℝ) (k : ℕ) (x : ℝ) : Fin d.n → ℝ :=
  ∑ a ∈ range ρ.C, l a • d.mR ρ (a * ρ.K + k) x + x ^ ρ.g • P k x

variable (d ρ) in
/-- The leading part with the real factors `l`. -/
def fullQ (l : ℕ → ℝ) (k t : ℕ) : Fin d.n → ℝ :=
  ∑ a ∈ range ρ.C, l a • d.mQ ρ (a * ρ.K + k) t

/-- One row in the coordinates. -/
theorem one_row (h : Passed d) (h' : PassedRow d ρ) {k : ℕ} (hk : k < ρ.C * ρ.K) :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, d.mR ρ k x ᵥ* d.mU x =
      polyRow (d.mQ ρ) ρ.T k x + x ^ ρ.g • d.mE ρ k x) ∧
    (∀ t j, d.mQ ρ k t j ≠ 0 → (2 * ρ.rho + d.h : ℕ) ≤ 2 * t + ρ.pole + nth 0 d.f j) ∧
    (∑ j, (∑ t ∈ range ρ.T, |d.mQ ρ k t j|) * d.rw' j ≤ 2 ^ ρ.tQ) ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, RowOp d.rw' (d.mE ρ k x) (1 / 2 ^ ρ.tE) := by
  obtain ⟨hD, hD₀, hσ, hk'⟩ := norm_facts h' h.width
  obtain ⟨hl, hq, he⟩ := hk' k hk
  have hτ (i : Fin d.n) : (0 : ℝ) < (nth 0 d.tau i : ℕ) := by
    exact_mod_cast (good (h.row i i.2)).tau
  have hσ' : (0 : ℝ) < ρ.sig := by exact_mod_cast hσ
  have hw (i : Fin d.n) : d.rw' i = (nth 0 d.tau i : ℕ) * (nth 0 d.wt i : ℕ) := by
    simp only [rw', wn, Nat.mul_eq]; push_cast; rfl
  have test (j : Fin d.n) := by
    have := h'.four k hk j j.2
    rw [testFour, Bool.and_eq_true, Bool.and_eq_true] at this
    exact this
  have lead_sound (j : Fin d.n) := entry_sound (is_code h.width ρ.b (lead ρ k j)) (test j).2.1
  refine ⟨fun x hx => ?_, fun t j h0 => ?_, ?_, fun x hx => ?_⟩
  · have hd : 0 < denR ρ x := hD₀.trans_le (hD x hx)
    ext j
    have e₁ : (d.mR ρ k x ᵥ* d.mU x) j =
        (∑ l ∈ range d.n, aeval x (poly ρ.a (nth nil (nth [] ρ.R k) l)) *
          aeval x (poly d.u (nth nil (nth [] d.U j) l))) /
            (ρ.sig * denR ρ x * (nth 0 d.tau j : ℕ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => aeval x (poly ρ.a (nth nil (nth [] ρ.R k) l)) *
        aeval x (poly d.u (nth nil (nth [] d.U j) l))), sum_div]
      change ∑ l, d.mR ρ k x l * d.mU x l j = _
      refine sum_congr rfl fun l _ => ?_
      rw [mU, of_apply, mR]
      exact div_mul_div_comm _ _ _ _
    have e₂ : polyRow (d.mQ ρ) ρ.T k x j =
        aeval x (poly ρ.b (lead ρ k j)) / (ρ.sig * (nth 0 d.tau j : ℕ)) := by
      rw [← sum_coeff ρ.b (lead ρ k j) (Nat.le_of_ble_eq_true (test j).2.2) x, sum_div]
      exact sum_congr rfl fun t _ => div_mul_eq_mul_div _ _ _
    have e₃ : aeval x (d.pFour ρ k j) = ∑ l ∈ range d.n,
        aeval x (poly ρ.a (nth nil (nth [] ρ.R k) l)) *
          aeval x (poly d.u (nth nil (nth [] d.U j) l)) -
            denR ρ x * aeval x (poly ρ.b (lead ρ k j)) := by
      simp only [pFour, map_add, map_neg, map_sum, map_mul, denR, sub_eq_add_neg]
    have hxg := pow_ne_zero ρ.g hx.1.ne'
    have := (hτ j).ne'
    rw [e₁, Pi.add_apply, e₂, Pi.smul_apply, smul_eq_mul, mE, e₃, ← mul_assoc,
      mul_inv_cancel₀ hxg, one_mul]
    field_simp
    ring
  · refine low_spec (not_lt.mp fun ht => h0 ?_)
    rw [mQ, (lead_sound j t).2 (Or.inl ht)]; simp
  · have h₁ (j : Fin d.n) : ∑ t ∈ range ρ.T, |d.mQ ρ k t j| ≤
        bound ρ.T (e ρ.eQ k j) / (ρ.sig * (nth 0 d.tau j : ℕ)) := by
      have h₂ (t : ℕ) : |d.mQ ρ k t j| =
          |((poly ρ.b (lead ρ k j)).coeff t : ℝ)| / (ρ.sig * (nth 0 d.tau j : ℕ)) := by
        rw [mQ, abs_div, abs_of_pos (mul_pos hσ' (hτ j))]
      rw [sum_congr rfl fun t _ => h₂ t, ← sum_div]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hσ' (hτ j)).le
      have h₃ := lead_sound j
      rcases h₄ : e ρ.eQ k j with _ | m
      · rw [h₄] at h₃
        rw [sum_eq_zero fun t _ => by
          rw [(h₃ t).2 (by simp only [ite_true]; omega), Int.cast_zero, abs_zero]]
        simp [bound]
      · rw [h₄] at h₃
        refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ m) fun t _ => ?_).trans (le_of_eq ?_)
        · have := (h₃ t).1
          rw [Nat.add_sub_cancel] at this
          exact_mod_cast this
        · rw [card_range, nsmul_eq_mul]; simp [bound]
    calc ∑ j, (∑ t ∈ range ρ.T, |d.mQ ρ k t j|) * d.rw' j
        ≤ ∑ j : Fin d.n, ((bound ρ.T (e ρ.eQ k j) * nth 0 d.wt j : ℕ) : ℝ) / ρ.sig := by
          refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (h₁ j)
            (by rw [hw]; positivity)).trans_eq ?_
          have := (hτ j).ne'
          rw [hw]
          push_cast
          field_simp
      _ = (∑ j ∈ range d.n, bound ρ.T (e ρ.eQ k j) * nth 0 d.wt j : ℕ) / ρ.sig := by
          rw [Finset.sum_range, ← sum_div, Nat.cast_sum]
      _ ≤ _ := by
          rw [div_le_iff₀ hσ']; exact_mod_cast hq
  · have hd : 0 < denR ρ x := hD₀.trans_le (hD x hx)
    have hx' : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have h₁ (j : Fin d.n) : |d.mE ρ k x j| ≤ bound ρ.nE (e ρ.eE k j) /
        (ρ.sig * (ρ.d - bound ρ.nD ρ.eD : ℝ) * (nth 0 d.tau j : ℕ)) := by
      have h₂ := entry_le (is_four h.width hl) (test j).1 hx'
      have hxg : 0 < x ^ ρ.g := pow_pos hx.1 _
      rw [mE, abs_mul, abs_div, abs_inv, abs_of_pos hxg,
        abs_of_pos (mul_pos (mul_pos hσ' hd) (hτ j)), inv_mul_le_iff₀ hxg, ← mul_div_assoc]
      rw [abs_of_pos hx.1, mul_comm] at h₂
      refine div_le_div₀ (by positivity) h₂ (mul_pos (mul_pos hσ' hD₀) (hτ j)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD x hx) hσ'.le) (hτ j).le
    calc ∑ j, |d.mE ρ k x j| * d.rw' j
        ≤ ∑ j : Fin d.n, ((bound ρ.nE (e ρ.eE k j) * nth 0 d.wt j : ℕ) : ℝ) /
            (ρ.sig * (ρ.d - bound ρ.nD ρ.eD : ℝ)) := by
          refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (h₁ j)
            (by rw [hw]; positivity)).trans_eq ?_
          have := (hτ j).ne'
          rw [hw]
          push_cast
          field_simp
      _ = (∑ j ∈ range d.n, bound ρ.nE (e ρ.eE k j) * nth 0 d.wt j : ℕ) /
            (ρ.sig * (ρ.d - bound ρ.nD ρ.eD : ℝ)) := by
          rw [Finset.sum_range, ← sum_div, Nat.cast_sum]
      _ ≤ _ := by
          rw [div_le_div_iff₀ (mul_pos hσ' hD₀) (by positivity)]
          linarith

theorem index_lt {a k : ℕ} (ha : a ∈ range ρ.C) (hk : k < ρ.K) :
    a * ρ.K + k < ρ.C * ρ.K := by
  have h₁ : a + 1 ≤ ρ.C := mem_range.mp ha
  calc a * ρ.K + k < (a + 1) * ρ.K := by rw [add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

theorem factor_sum {l : ℕ → ℝ} (hl : ∀ a, |l a| ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    ∑ a ∈ range ρ.C, |l a| * y ≤ ρ.C * y := by
  refine (sum_le_card_nsmul _ _ y fun a _ => mul_le_of_le_one_left hy (hl a)).trans_eq ?_
  rw [card_range, nsmul_eq_mul]

/-- The norm of the leading part. -/
theorem fullQ_norm (h : Passed d) (h' : PassedRow d ρ) {l : ℕ → ℝ} (hl : ∀ a, |l a| ≤ 1) {k : ℕ}
    (hk : k < ρ.K) :
    ∑ i, (∑ t ∈ range ρ.T, |d.fullQ ρ l k t i|) * d.rw' i ≤ ρ.C * 2 ^ ρ.tQ := by
  refine le_trans ?_ (factor_sum hl (by positivity : (0 : ℝ) ≤ 2 ^ ρ.tQ))
  have h₁ : ∑ i, (∑ t ∈ range ρ.T, |d.fullQ ρ l k t i|) * d.rw' i ≤
      ∑ a ∈ range ρ.C, |l a| *
        ∑ i, (∑ t ∈ range ρ.T, |d.mQ ρ (a * ρ.K + k) t i|) * d.rw' i := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    simp only [← mul_assoc, ← sum_mul, mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ (h.normal.weight i).le
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [fullQ, Finset.sum_apply]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ => abs_mul _ _)
  exact h₁.trans (sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (one_row h h' (index_lt ha hk)).2.2.1 (abs_nonneg _))

/-- **The integral of a row up to a regular singular end point, from the tests.** The coefficients
`γ` approximate `S 1 *ᵥ Z 1`. -/
theorem integral (h : Passed d) (h' : PassedRow d ρ) {Z : ℝ → Fin d.n → ℝ} {F : ℝ → ℝ}
    {l : ℕ → ℝ} {P : ℕ → ℝ → Fin d.n → ℝ} {γ : Fin d.n → ℝ} {b ε κ μ M N H px ro ep : ℝ}
    {lo top : ℕ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x = ∑ j, total ρ.rho ρ.K (d.fullR ρ l P) x j * Z x j)
    (hi : MeasureTheory.IntegrableOn F (Set.Ioc 0 1)) (hl : ∀ a, |l a| ≤ 1)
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
    |(∫ x in Set.Ioc (0 : ℝ) 1, F x) -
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
  refine h.normal.integral (ρ := ρ.rho) (K := ρ.K) (T := ρ.T) (g₁ := ρ.g) (R := d.fullR ρ l P)
    (E := fun k x => ∑ a ∈ range ρ.C, l a • d.mE ρ (a * ρ.K + k) x + P k x ᵥ* d.mU x)
    (q := d.fullQ ρ l) (ro := fun _ => ro) (ep := fun _ => ep)
    (e₀ := ((lo : ℝ) - d.h) / 2) (e₁ := ((top : ℝ) - d.h) / 2) (q₀ := ρ.pole / 2) (b := b)
    (ε := ε) (κ := κ) (μ := μ) (M := M) (N := N) (γ := γ) hZ hF hi (fun i => ?_) (fun i => ?_) hg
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
      ((one_row h h' (index_lt ha hk)).2.2.2 x hx).smul (l a))
      hw).mono (factor_sum hl (by positivity))) ?_ hw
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

end
end Data
end QED.Quadrature.RegularEnd.Check
end
