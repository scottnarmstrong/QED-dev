/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndSystem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The integral of a row up to a regular singular end point

The integrand is `x ^ (-ρ) ∑ k, (log x) ^ k (R k · Z)` for a solution `Z` of the system. If the
rows `R k U` are polynomials `Q k` up to remainders of the order `x ^ g`, the integral over
`(0, 1]` is a finite sum of elementary integrals, with coefficients which are linear in the start
vector `S(1) Z(1)`, up to an explicit error.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory Matrix
namespace QED.Quadrature.RegularEnd
noncomputable section

/-- The interval `(0, 1]`. -/
local notation "𝕀" => Set.Ioc (0 : ℝ) 1

variable {n : ℕ} {w e : Fin n → ℝ} {L : Matrix (Fin n) (Fin n) ℝ} {m p r g k : ℕ}
  {A S S' U G W : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → ℝ} {x θ Γ om up ka de ρ : ℝ}
  {v : Fin n → ℝ}

/-- The row of the integrand: `K` rows for the powers of the logarithm. -/
def total (ρ : ℝ) (K : ℕ) (R : ℕ → ℝ → Fin n → ℝ) (x : ℝ) : Fin n → ℝ :=
  x ^ (-ρ) • ∑ k ∈ range K, log x ^ k • R k x

/-- The indices of the terms: the power of the logarithm, the power of `x`, the component, and the
power of the nilpotent matrix. -/
abbrev Index (n : ℕ) := (ℕ × ℕ) × Fin n × ℕ

/-- The set of all indices. -/
def indices (n K T m : ℕ) : Finset (Index n) := 
  (Finset.range K ×ˢ Finset.range T) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ Finset.range m

/-- The exponent of `x` and the power of the logarithm of a term. -/
def expo (e : Fin n → ℝ) (ρ : ℝ) (i : Index n) : ℝ × ℕ :=
  (i.1.2 - ρ + e i.2.1, i.1.1 + i.2.2)

/-- The coefficients of a term. -/
def coeff (L : Matrix (Fin n) (Fin n) ℝ) (q : ℕ → ℕ → Fin n → ℝ) (i : Index n) (j : Fin n) : ℝ :=
  q i.1.1 i.1.2 i.2.1 * ((L ^ i.2.2) i.2.1 j / i.2.2.factorial)

/-- The polynomial rows with the coefficients `q`. -/
def polyRow (q : ℕ → ℕ → Fin n → ℝ) (T : ℕ) (k : ℕ) (x : ℝ) : Fin n → ℝ :=
  fun i => ∑ t ∈ range T, q k t i * x ^ t

/-- The leading part of the row in the coordinates is the sum of the terms. -/
theorem total_terms (hx : 0 < x) (q : ℕ → ℕ → Fin n → ℝ) (K T : ℕ) (j : Fin n) :
    (total ρ K (polyRow q T) x ᵥ* flow e L m x) j =
      ∑ i ∈ indices n K T m, coeff L q i j * term (expo e ρ i) x := by
  have h₁ (i : Fin n) : total ρ K (polyRow q T) x i * flow e L m x i j =
      ∑ k ∈ range K, ∑ t ∈ range T, ∑ s ∈ range m,
        coeff L q ((k, t), i, s) j * term (expo e ρ ((k, t), i, s)) x := by
    have e₁ : total ρ K (polyRow q T) x i =
        x ^ (-ρ) * ∑ k ∈ range K, log x ^ k * ∑ t ∈ range T, q k t i * x ^ t := by
      simp only [total, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, polyRow]
    have e₂ : flow e L m x i j =
        x ^ e i * ∑ s ∈ range m, log x ^ s / s.factorial * (L ^ s) i j := by
      simp only [flow, pows, diagonal_mul, grow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e₁, e₂, mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [coeff, expo, term]
    rw [rpow_add hx, sub_eq_add_neg, rpow_add hx, rpow_natCast, pow_add]
    ring
  change ∑ i : Fin n, total ρ K (polyRow q T) x i * flow e L m x i j = _
  rw [sum_congr rfl fun i _ => h₁ i, indices, sum_product, sum_product, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [sum_product]

theorem total_vecMul (ρ : ℝ) (K : ℕ) (R : ℕ → ℝ → Fin n → ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    total ρ K R x ᵥ* M x = total ρ K (fun k x => R k x ᵥ* M x) x := by
  rw [total, total, smul_vecMul, sum_vecMul]
  congr 1
  exact sum_congr rfl fun k _ => smul_vecMul _ _ _

theorem total_sub (ρ : ℝ) (K : ℕ) (R R' : ℕ → ℝ → Fin n → ℝ) (x : ℝ) :
    total ρ K R x - total ρ K R' x = total ρ K (fun k x => R k x - R' k x) x := by
  simp only [total, ← smul_sub, ← sum_sub_distrib]

/-- The bound of a row with powers of the logarithm. -/
theorem total_bound {K : ℕ} {R : ℕ → ℝ → Fin n → ℝ} {a : ℕ → ℝ} (hw : ∀ i, 0 < w i) (hx : 0 < x)
    (hx' : x ≤ 1) (hθ : 0 < θ) (ha : ∀ k < K, 0 ≤ a k) (h : ∀ k < K, RowOp w (R k x) (a k)) :
    RowOp w (total ρ K R x) ((∑ k ∈ range K, k.factorial / θ ^ k * a k) * x ^ (-ρ - θ)) := by
  have h₁ : RowOp w (∑ k ∈ range K, log x ^ k • R k x)
      (∑ k ∈ range K, k.factorial / θ ^ k * a k * x ^ (-θ)) := by
    refine RowOp.sum (fun k hk => ((h k (Finset.mem_range.mp hk)).smul _).mono ?_) hw
    rw [abs_pow]
    calc |log x| ^ k * a k ≤ k.factorial / θ ^ k * x ^ (-θ) * a k :=
          mul_le_mul_of_nonneg_right (log_pow_le hx hx' hθ k) (ha k (Finset.mem_range.mp hk))
      _ = _ := by ring
  refine (h₁.smul (x ^ (-ρ))).mono (le_of_eq ?_)
  rw [abs_of_nonneg (rpow_nonneg hx.le _), ← sum_mul, sub_eq_add_neg, rpow_add hx]
  ring

namespace Normal

theorem frame_assoc (x : ℝ) :
    U x * (fix G g x * flow e L m x) = frame e L m g U G x := (Matrix.mul_assoc _ _ _).symm

variable (h : Normal w v e L m p r g k A S S' U G W D θ Γ om up ka de) {K T g₁ : ℕ}
  {R E : ℕ → ℝ → Fin n → ℝ} {q : ℕ → ℕ → Fin n → ℝ} {ro ep : ℕ → ℝ} {e₀ e₁ q₀ : ℝ}
include h

omit h in
/-- The bound of the leading part of the row, with the true order `q₀` of its pole. -/
theorem leading_bound (hw : ∀ i, 0 < w i) (hθ : 0 < θ) (hΓ : 0 ≤ Γ)
    (hG : ∀ t, Op w (grow L m t) (Γ * exp (θ * |t|))) (hx : x ∈ 𝕀)
    (hq₀ : ∀ k < K, ∀ t < T, ∀ i, q k t i ≠ 0 → ρ - q₀ ≤ t + e i) (hro₀ : ∀ k < K, 0 ≤ ro k)
    (hro : ∀ k < K, ∑ i, (∑ t ∈ range T, |q k t i|) * w i ≤ ro k) :
    RowOp w (total ρ K (polyRow q T) x ᵥ* flow e L m x)
      (Γ * (∑ k ∈ range K, k.factorial / θ ^ k * ro k) * x ^ (-(q₀ + 2 * θ))) := by
  have gr : Op w (grow L m (log x)) (Γ * x ^ (-θ)) := by
    have := hG (log x)
    rwa [exp_log_abs hx.1 hx.2] at this
  have h₁ (k : ℕ) (hk : k < K) :
      RowOp w (polyRow q T k x ᵥ* pows e x) (x ^ (ρ - q₀) * ro k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hro k hk) (rpow_nonneg hx.1.le _))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [pows, vecMul_diagonal, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hw i).le
    rw [polyRow, abs_mul, abs_of_nonneg (rpow_nonneg hx.1.le _), mul_sum]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
      (rpow_nonneg hx.1.le _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun t ht => ?_
    rcases eq_or_ne (q k t i) 0 with h0 | h0
    · simp [h0]
    · have := rpow_le_rpow_of_exponent_ge hx.1 hx.2 (hq₀ k hk t (Finset.mem_range.mp ht) i h0)
      rw [rpow_add hx.1, rpow_natCast] at this
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _), mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have h₂ := (total_bound (ρ := ρ) (R := fun k x => polyRow q T k x ᵥ* pows e x) hw hx.1 hx.2 hθ
    (fun k hk => mul_nonneg (rpow_nonneg hx.1.le _) (hro₀ k hk)) h₁).vecMul gr hw
      (mul_nonneg hΓ (rpow_nonneg hx.1.le _))
  rw [← total_vecMul ρ K (polyRow q T) (pows e) x, vecMul_vecMul] at h₂
  refine h₂.mono (le_of_eq ?_)
  have e₄ : ∑ k ∈ range K, (k.factorial : ℝ) / θ ^ k * (x ^ (ρ - q₀) * ro k) =
      x ^ (ρ - q₀) * ∑ k ∈ range K, (k.factorial : ℝ) / θ ^ k * ro k := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e₄, show -(q₀ + 2 * θ) = (ρ - q₀) + ((-ρ - θ) + -θ) by ring, rpow_add hx.1, rpow_add hx.1]
  ring

/-- The remainder of the row in the coordinates. -/
theorem row_remainder (he : ∀ i, e₀ ≤ e i) (hx : x ∈ 𝕀) (hg : g₁ ≤ g)
    (hQ : ∀ k < K, R k x ᵥ* U x = polyRow q T k x + x ^ g₁ • E k x)
    (hro₀ : ∀ k < K, 0 ≤ ro k) (hro : ∀ k < K, RowOp w (R k x ᵥ* U x) (ro k))
    (hep₀ : ∀ k < K, 0 ≤ ep k) (hep : ∀ k < K, RowOp w (E k x) (ep k)) :
    RowOp w (total ρ K R x ᵥ* frame e L m g U G x - total ρ K (polyRow q T) x ᵥ* flow e L m x)
      (Γ * (∑ k ∈ range K, k.factorial / θ ^ k * (ep k + ro k * ka * (1 - ka)⁻¹)) *
        x ^ (g₁ - (ρ - e₀ + 2 * θ))) := by
  have hka : 0 ≤ (1 - ka)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le)
  have gr : Op w (grow L m (log x)) (Γ * x ^ (-θ)) := by
    have := h.growth (log x)
    rwa [exp_log_abs hx.1 hx.2] at this
  have hx₀ := hx.1
  have a₀ (k : ℕ) (hk : k < K) : 0 ≤ ep k + ro k * ka * (1 - ka)⁻¹ :=
    add_nonneg (hep₀ k hk) (mul_nonneg (mul_nonneg (hro₀ k hk) h.ka_nonneg) hka)
  have h₁ (k : ℕ) (hk : k < K) : RowOp w (R k x ᵥ* U x ᵥ* fix G g x - polyRow q T k x)
      (x ^ g₁ * (ep k + ro k * ka * (1 - ka)⁻¹)) := by
    have e₁ : fix G g x = 1 - (x ^ g • G x) * fix G g x := by
      have := (h.fix_spec hx).1
      rw [Matrix.add_mul, Matrix.one_mul] at this
      exact eq_sub_iff_add_eq.mpr this
    have e₂ : R k x ᵥ* U x ᵥ* fix G g x - polyRow q T k x =
        x ^ g₁ • (E k x + (-(x ^ (g - g₁))) • (R k x ᵥ* U x ᵥ* G x ᵥ* fix G g x)) := by
      nth_rewrite 1 [e₁]
      rw [vecMul_sub, vecMul_one, Matrix.smul_mul, vecMul_smul, ← vecMul_vecMul, hQ k hk,
        smul_add, smul_smul, mul_neg, ← pow_add, Nat.add_sub_cancel' hg, neg_smul]
      abel
    have h₂ := ((hro k hk).vecMul (h.bound_G x hx) h.weight h.ka_nonneg).vecMul
      (h.fix_spec hx).2.2 h.weight hka
    have h₃ := ((hep k hk).add (h₂.smul (-(x ^ (g - g₁)))) h.weight).smul (x ^ g₁)
    rw [e₂]
    refine h₃.mono ?_
    rw [abs_of_nonneg (pow_nonneg hx₀.le _), abs_neg, abs_of_nonneg (pow_nonneg hx₀.le _)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (pow_nonneg hx₀.le _)
    exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hro₀ k hk) h.ka_nonneg) hka)
      (pow_le_one₀ hx₀.le hx.2)
  have h₂ := (total_bound (ρ := ρ) (R := fun k x => R k x ᵥ* U x ᵥ* fix G g x - polyRow q T k x)
    h.weight hx.1 hx.2 h.rate (fun k hk => mul_nonneg (pow_nonneg hx₀.le _) (a₀ k hk)) h₁).flow
      (e₀ := e₀) h.weight hx.1 hx.2 he h.size gr
  have e₃ : total ρ K R x ᵥ* frame e L m g U G x - total ρ K (polyRow q T) x ᵥ* flow e L m x =
      total ρ K (fun k x => R k x ᵥ* U x ᵥ* fix G g x - polyRow q T k x) x ᵥ* flow e L m x := by
    rw [← total_sub, sub_vecMul, ← total_vecMul ρ K (fun k x => R k x ᵥ* U x) (fix G g) x,
      ← total_vecMul ρ K R U x, vecMul_vecMul, vecMul_vecMul, frame_assoc]
  rw [e₃]
  refine h₂.mono (le_of_eq ?_)
  rw [show (g₁ : ℝ) - (ρ - e₀ + 2 * θ) = g₁ + ((-ρ - θ) + (e₀ - θ)) by ring, rpow_add hx.1,
    rpow_add hx.1, rpow_natCast]
  have e₄ : ∑ k ∈ range K, (k.factorial : ℝ) / θ ^ k * (x ^ g₁ * (ep k + ro k * ka * (1 - ka)⁻¹)) =
      x ^ g₁ * ∑ k ∈ range K, (k.factorial : ℝ) / θ ^ k * (ep k + ro k * ka * (1 - ka)⁻¹) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e₄]
  ring

/-- **The integral of a row up to a regular singular end point.** Let `Z` solve `x Z' = A Z` on
`(0, 1]` and let `S 1 *ᵥ Z 1` be known up to `ε`. The integral of the row `total ρ K R` applied to
`Z` is the finite sum of the elementary integrals of the terms with an exponent greater than `-1`,
up to the stated error. The number `q₀` is the order of the pole of the row in the coordinates. -/
theorem integral {Z : ℝ → Fin n → ℝ} {F : ℝ → ℝ} {γ : Fin n → ℝ} {b ε κ μ M N : ℝ}
    (hZ : ∀ x ∈ 𝕀, HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x)
    (hF : ∀ x ∈ 𝕀, F x = ∑ j, total ρ K R x j * Z x j) (hi : IntegrableOn F 𝕀)
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁) (hg : g₁ ≤ g)
    (hQ : ∀ x ∈ 𝕀, ∀ k < K, R k x ᵥ* U x = polyRow q T k x + x ^ g₁ • E k x)
    (hq₀ : ∀ k < K, ∀ t < T, ∀ i, q k t i ≠ 0 → ρ - q₀ ≤ t + e i) (hg₁ : ρ - q₀ ≤ g₁ + e₀)
    (hro₀ : ∀ k < K, 0 ≤ ro k)
    (hro : ∀ k < K, ∑ i, (∑ t ∈ range T, |q k t i|) * w i ≤ ro k)
    (hep₀ : ∀ k < K, 0 ≤ ep k) (hep : ∀ x ∈ 𝕀, ∀ k < K, RowOp w (E k x) (ep k))
    (hM : Γ * ∑ k ∈ range K, k.factorial / θ ^ k * ro k ≤ M)
    (hN : Γ * ∑ k ∈ range K, k.factorial / θ ^ k * (ep k + (ro k + ep k) * ka * (1 - ka)⁻¹) ≤ N)
    (hγ : ∀ i, |(S 1 *ᵥ Z 1) i - γ i| ≤ w i * ε) (hb : ∀ i, |γ i| ≤ w i * b)
    (hb₀ : 0 ≤ b) (hε : 0 ≤ ε) (hκ₀ : 0 ≤ κ)
    (hμ : μ = k - r - p - (e₁ - e₀) - 2 * θ) (hμ₀ : 0 < μ)
    (hκ : Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de *
      ((b + ε) * exp (Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de / μ)) / μ ≤ κ)
    (hq : q₀ + 2 * θ < μ + 1) (hν : -1 < g₁ - (ρ - e₀ + 2 * θ)) :
    |(∫ x in 𝕀, F x) - ∑ i ∈ indices n K T m with -1 < (expo e ρ i).1,
        (∑ j, coeff L q i j * γ j) * moment (expo e ρ i).1 1 (expo e ρ i).2| ≤
      (M + N) * κ / (μ - (q₀ + 2 * θ) + 1) +
        N * (b + ε + κ) / (g₁ - (ρ - e₀ + 2 * θ) + 1) +
        (ε + κ) * ∑ i ∈ indices n K T m with -1 < (expo e ρ i).1,
          (∑ j, |coeff L q i j| * w j) * |moment (expo e ρ i).1 1 (expo e ρ i).2| := by
  obtain ⟨H, hc, hH⟩ := h.coefficients hZ he he'
  have one : coords e L m p S 1 = S 1 := by
    rw [coords, back_one h.order, Matrix.one_mul, one_pow, inv_one, one_smul]
  have row (x : ℝ) (hx : x ∈ 𝕀) (k : ℕ) (hk : k < K) :
      RowOp w (R k x ᵥ* U x) (ro k + ep k) := by
    rw [hQ x hx k hk]
    refine RowOp.add ?_ (((hep x hx k hk).smul _).mono ?_) h.weight
    · refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (h.weight i).le)
        (hro k hk)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2)
    · rw [abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact mul_le_of_le_one_left (hep₀ k hk) (pow_le_one₀ hx.1.le hx.2)
  have rem (x : ℝ) (hx : x ∈ 𝕀) :
      RowOp w (total ρ K R x ᵥ* frame e L m g U G x - total ρ K (polyRow q T) x ᵥ* flow e L m x)
        (N * x ^ (g₁ - (ρ - e₀ + 2 * θ))) :=
    (h.row_remainder (ρ := ρ) he hx hg (hQ x hx) (fun k hk => add_nonneg (hro₀ k hk) (hep₀ k hk))
      (row x hx) hep₀ (hep x hx)).mono (mul_le_mul_of_nonneg_right hN (rpow_nonneg hx.1.le _))
  refine regular_end_terms (c := fun x => coords e L m p S x *ᵥ Z x)
    (l := fun x => total ρ K R x ᵥ* frame e L m g U G x) (H := H) (μ := μ) (κ := κ)
    (h := Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de) h.weight hμ₀ hc
    (fun x hx i => by rw [hμ]; exact hH x hx i) (fun i => by simpa only [one] using hγ i) hb
    hκ hκ₀ hb₀ hε (fun x hx => ?_) hi (fun x hx => ?_) hq (fun x hx => ?_) hν
  · rw [hF x hx]
    exact row_coefficients (h.frame_coords hx) _ _
  · have h₁ := ((leading_bound h.weight h.rate h.size h.growth hx hq₀ hro₀ hro).mono
      (mul_le_mul_of_nonneg_right hM (rpow_nonneg hx.1.le _))).add (rem x hx) h.weight
    rw [add_sub_cancel] at h₁
    refine h₁.mono ?_
    have hN₀ : 0 ≤ N := le_trans (mul_nonneg h.size (sum_nonneg fun k hk => ?_)) hN
    · rw [add_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hN₀)
      exact rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
    · have hk' := Finset.mem_range.mp hk
      have := h.rate
      exact mul_nonneg (by positivity) (add_nonneg (hep₀ k hk') (mul_nonneg (mul_nonneg
        (add_nonneg (hro₀ k hk') (hep₀ k hk')) h.ka_nonneg)
          (inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le))))
  · refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (rem x hx)
    rw [Pi.sub_apply, total_terms hx.1]

end Normal

end
end QED.Quadrature.RegularEnd
end
