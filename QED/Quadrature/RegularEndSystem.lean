/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A linear system near a regular singular end point

Let `x Z' = A(x) Z` on `(0, 1]`. The matrices `S` and `U` are given functions with
`S U = x ^ p (1 + x ^ g G)` and
`D x ^ r (x S' - (p + Λ) S) + S (D x ^ r A) = x ^ k W`,
where `Λ` is the matrix of the powers with logarithms. The coefficients
`c = x ^ (-p) x ^ (-Λ) S Z` then solve a system with a matrix of the order `x ^ (μ - 1)`, and a row
applied to `Z` is a sum of powers with logarithms applied to `c`, up to a remainder. All constants
are explicit, and the integral up to the end point follows from `regular_end`.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory Matrix
namespace QED.Quadrature.RegularEnd
noncomputable section

/-- The interval `(0, 1]`. -/
local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-! ### Terms given by a list -/

theorem moment_one {a : ℝ} (ha : -1 < a) (k : ℕ) :
    moment a 1 k = (-1) ^ k * k.factorial / (a + 1) ^ (k + 1) := by
  have h : a + 1 ≠ 0 := by linarith
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    rw [moment, ih, log_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring

variable {n : ℕ} {w : Fin n → ℝ}

/-- **Regular singular end point `0` of `(0, 1]`**, with the terms of the row given as a family in
which the same power may occur several times. -/
theorem regular_end_terms {ι : Type*} {I : Finset ι} {P : ι → ℝ × ℕ} {α : ι → Fin n → ℝ}
    {c l : ℝ → Fin n → ℝ} {F : ℝ → ℝ} {H : ℝ → Fin n → Fin n → ℝ} {γ : Fin n → ℝ}
    {g ε h μ κ lam q d ν : ℝ} (hw : ∀ i, 0 < w i) (hμ : 0 < μ)
    (hc : ∀ t ∈ 𝕀, HasDerivWithinAt c (fun i => ∑ j, H t i j * c t j) 𝕀 t)
    (hH : ∀ t ∈ 𝕀, ∀ i, ∑ j, |H t i j| * w j ≤ h * t ^ (μ - 1) * w i)
    (hγ : ∀ i, |c 1 i - γ i| ≤ w i * ε) (hg : ∀ i, |γ i| ≤ w i * g)
    (hκ : h * ((g + ε) * exp (h / μ)) / μ ≤ κ) (hκ0 : 0 ≤ κ) (hg0 : 0 ≤ g) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ 𝕀, F x = ∑ j, l x j * c x j) (hi : IntegrableOn F 𝕀)
    (hl : ∀ x ∈ 𝕀, ∑ j, |l x j| * w j ≤ lam * x ^ (-q)) (hq : q < μ + 1)
    (hr : ∀ x ∈ 𝕀, ∑ j, |l x j - ∑ i ∈ I, α i j * term (P i) x| * w j ≤ d * x ^ ν)
    (hν : -1 < ν) :
    |(∫ x in 𝕀, F x) -
        ∑ i ∈ I with -1 < (P i).1, (∑ j, α i j * γ j) * moment (P i).1 1 (P i).2| ≤
      lam * κ / (μ - q + 1) + d * (g + ε + κ) / (ν + 1) +
        (ε + κ) * ∑ i ∈ I with -1 < (P i).1, (∑ j, |α i j| * w j) * |moment (P i).1 1 (P i).2| := by
  classical
  set T := I.image P
  set β : ℝ × ℕ → Fin n → ℝ := fun p j => ∑ i ∈ I with P i = p, α i j
  have hm : ∀ i ∈ I, P i ∈ T := fun i hi => mem_image_of_mem P hi
  have gather (f : ℝ × ℕ → ℝ) (j : Fin n) :
      ∑ p ∈ T, β p j * f p = ∑ i ∈ I, α i j * f (P i) := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have fib (f : ι → ℝ) : ∑ p ∈ regular T, ∑ i ∈ I with P i = p, f i =
      ∑ i ∈ I with -1 < (P i).1, f i := by
    have hreg : regular T = T.filter fun p => -1 < p.1 := by unfold regular; congr
    rw [hreg, ← sum_fiberwise_of_maps_to (s := I.filter fun i => -1 < (P i).1)
      (t := T.filter fun p => -1 < p.1) (g := P) fun i hi => mem_filter.mpr
        ⟨hm i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩]
    refine sum_congr rfl fun p hp => sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; exact (mem_filter.mp hp).2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  obtain ⟨c₀, -, -, -, h₀⟩ := regular_end (T := T) (α := β) (κ := κ) (q := q) (lam := lam)
    (d := d) (ν := ν) (μ := μ) (h := h) (g := g) (ε := ε) (γ := γ) hw one_pos hμ hc hH hγ hg
    (by simpa using hκ) hκ0 hg0 hε hF hi hl hq
    (fun x hx => by simpa only [gather (fun p => term p x)] using hr x hx) hν
  have e₁ : ∑ p ∈ regular T, (∑ j, β p j * γ j) * moment p.1 1 p.2 =
      ∑ i ∈ I with -1 < (P i).1, (∑ j, α i j * γ j) * moment (P i).1 1 (P i).2 := by
    rw [← fib]
    refine sum_congr rfl fun p _ => ?_
    simp only [β, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have e₂ : ∑ p ∈ regular T, (∑ j, |β p j| * w j) * |moment p.1 1 p.2| ≤
      ∑ i ∈ I with -1 < (P i).1, (∑ j, |α i j| * w j) * |moment (P i).1 1 (P i).2| := by
    rw [← fib]
    refine sum_le_sum fun p _ => ?_
    have h₁ : ∑ j, |β p j| * w j ≤ ∑ i ∈ I with P i = p, ∑ j, |α i j| * w j := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (hw j).le
    refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [e₁] at h₀
  refine h₀.trans ?_
  simp only [one_rpow, mul_one, mul_one_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e₂ (by positivity))

/-! ### Bounds of powers with logarithms -/

variable {e : Fin n → ℝ} {L : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {x θ Γ : ℝ}

theorem exp_log_abs (hx : 0 < x) (hx' : x ≤ 1) (θ : ℝ) : exp (θ * |log x|) = x ^ (-θ) := by
  rw [abs_of_nonpos (log_nonpos hx.le hx'), rpow_def_of_pos hx]
  congr 1; ring

/-- A power of the logarithm. -/
theorem log_pow_le (hx : 0 < x) (hx' : x ≤ 1) (hθ : 0 < θ) (k : ℕ) :
    |log x| ^ k ≤ k.factorial / θ ^ k * x ^ (-θ) := by
  have h := pow_div_factorial_le_exp (θ * |log x|) (by positivity) k
  rw [exp_log_abs hx hx', mul_pow, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- A row times the matrix of powers with logarithms. -/
theorem RowOp.flow {l : Fin n → ℝ} {a e₀ : ℝ} (h : RowOp w l a) (hw : ∀ i, 0 < w i)
    (hx : 0 < x) (hx' : x ≤ 1) (he : ∀ i, e₀ ≤ e i) (hΓ : 0 ≤ Γ)
    (hG : Op w (grow L m (log x)) (Γ * x ^ (-θ))) :
    RowOp w (l ᵥ* flow e L m x) (Γ * a * x ^ (e₀ - θ)) := by
  have h₁ : RowOp w (l ᵥ* pows e x) (x ^ e₀ * a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (rpow_nonneg hx.le e₀))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [pows, vecMul_diagonal, abs_mul, abs_of_nonneg (rpow_nonneg hx.le _)]
    have := rpow_le_rpow_of_exponent_ge hx hx' (he j)
    calc |l j| * x ^ e j * w j = x ^ e j * (|l j| * w j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (mul_nonneg (abs_nonneg _) (hw j).le)
  have h₂ := h₁.vecMul hG hw (by positivity)
  rw [vecMul_vecMul] at h₂
  refine h₂.mono (le_of_eq ?_)
  rw [sub_eq_add_neg, rpow_add hx]; ring

/-- Conjugation with the matrix of powers with logarithms. -/
theorem Op.conj {A : Matrix (Fin n) (Fin n) ℝ} {a e₀ e₁ : ℝ} (h : Op w A a) (hw : ∀ i, 0 < w i)
    (ha : 0 ≤ a) (hx : 0 < x) (hx' : x ≤ 1) (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁)
    (hΓ : 0 ≤ Γ) (hG : Op w (grow L m (log x)) (Γ * x ^ (-θ)))
    (hG' : Op w (grow L m (-log x)) (Γ * x ^ (-θ))) :
    Op w (back e L m x * A * RegularEnd.flow e L m x)
      (Γ ^ 2 * a * x ^ (-(e₁ - e₀) - 2 * θ)) := by
  have h₁ : Op w (pows (-e) x * A * pows e x) (x ^ (-(e₁ - e₀)) * a) := by
    intro i
    rw [show x ^ (-(e₁ - e₀)) * a * w i = x ^ (-(e₁ - e₀)) * (a * w i) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (rpow_nonneg hx.le _))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [pows, pows, mul_diagonal, diagonal_mul, abs_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg hx.le _), abs_of_nonneg (rpow_nonneg hx.le _), Pi.neg_apply]
    have := rpow_le_rpow_of_exponent_ge hx hx'
      (by linarith [he j, he' i] : -(e₁ - e₀) ≤ -e i + e j)
    rw [rpow_add hx] at this
    calc x ^ (-e i) * |A i j| * x ^ e j * w j = x ^ (-e i) * x ^ e j * (|A i j| * w j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (mul_nonneg (abs_nonneg _) (hw j).le)
  have h₂ := (hG'.mul h₁ hw (by positivity)).mul hG hw (by positivity)
  have e₂ : back e L m x * A * RegularEnd.flow e L m x =
      grow L m (-log x) * (pows (-e) x * A * pows e x) * grow L m (log x) := by
    rw [back, RegularEnd.flow]; simp only [Matrix.mul_assoc]
  rw [e₂]
  refine h₂.mono hw (le_of_eq ?_)
  rw [show -(e₁ - e₀) - 2 * θ = -(e₁ - e₀) + -θ + -θ by ring, rpow_add hx, rpow_add hx]; ring

/-! ### The system -/

/-- **Approximate normal form at a regular singular point.** The matrix `S` with the approximate
inverse `U` takes the system `x Z' = A Z` on `(0, 1]` to its normal form with the exponents `e`
and the nilpotent matrix `L`, up to a remainder of the order `x ^ k`. The numbers `om`, `up`, `ka`
and `de` bound the four given functions, with the weight `w` for the coordinates and the weight `v`
for the solutions, and `Γ` bounds the exponential of `L`. -/
structure Normal (w v e : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (m p r g k : ℕ)
    (A S S' U G W : ℝ → Matrix (Fin n) (Fin n) ℝ) (D : ℝ → ℝ) (θ Γ om up ka de : ℝ) : Prop where
  weight : ∀ i, 0 < w i
  order : 0 < m
  nilpotent : L ^ m = 0
  rate : 0 < θ
  size : 0 ≤ Γ
  growth : ∀ t, Op w (grow L m t) (Γ * exp (θ * |t|))
  deriv : ∀ x ∈ 𝕀, ∀ i j, HasDerivAt (fun x => S x i j) (S' x i j) x
  system : ∀ x ∈ 𝕀, (D x * x ^ r) • (x • S' x - (p : ℝ) • S x - resonant e L x * S x) +
    S x * ((D x * x ^ r) • A x) = x ^ k • W x
  inverse : ∀ x ∈ 𝕀, S x * U x = x ^ p • (1 + x ^ g • G x)
  bound_W : ∀ x ∈ 𝕀, ∀ i, ∑ j, |W x i j| * v j ≤ om * w i
  bound_U : ∀ x ∈ 𝕀, ∀ i, ∑ j, |U x i j| * w j ≤ up * v i
  bound_G : ∀ x ∈ 𝕀, Op w (G x) ka
  bound_D : ∀ x ∈ 𝕀, de ≤ |D x|
  om_nonneg : 0 ≤ om
  up_nonneg : 0 ≤ up
  ka_nonneg : 0 ≤ ka
  ka_lt : ka < 1
  de_pos : 0 < de

namespace Normal
variable {p r g k : ℕ} {A S S' U G W : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → ℝ}
  {om up ka de : ℝ} {v : Fin n → ℝ}

/-- The correction `(1 + x ^ g G)⁻¹` of the approximate inverse. -/
def fix (G : ℝ → Matrix (Fin n) (Fin n) ℝ) (g : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + x ^ g • G x)⁻¹

/-- The coefficients of a solution. -/
def coords (e : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (m p : ℕ)
    (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (x ^ p)⁻¹ • (back e L m x * S x)

/-- The approximate fundamental matrix. -/
def frame (e : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (m g : ℕ)
    (U G : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U x * fix G g x * flow e L m x

variable (h : Normal w v e L m p r g k A S S' U G W D θ Γ om up ka de)
include h

theorem small (hx : x ∈ 𝕀) : Op w (x ^ g • G x) ka := by
  refine ((h.bound_G x hx).smul (x ^ g)).mono h.weight ?_
  rw [abs_of_nonneg (pow_nonneg hx.1.le g)]
  exact mul_le_of_le_one_left h.ka_nonneg (pow_le_one₀ hx.1.le hx.2)

theorem fix_spec (hx : x ∈ 𝕀) : (1 + x ^ g • G x) * fix G g x = 1 ∧
    fix G g x * (1 + x ^ g • G x) = 1 ∧ Op w (fix G g x) (1 - ka)⁻¹ :=
  (h.small hx).inverse h.weight h.ka_lt

theorem frame_coords (hx : x ∈ 𝕀) :
    frame e L m g U G x * coords e L m p S x = 1 := by
  have h₁ : S x * ((x ^ p)⁻¹ • (U x * fix G g x)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, h.inverse x hx, Matrix.smul_mul,
      (h.fix_spec hx).1, smul_smul, inv_mul_cancel₀ (pow_ne_zero p hx.1.ne'), one_smul]
  rw [frame, coords, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (flow e L m x),
    flow_back h.order h.nilpotent hx.1, Matrix.one_mul, ← Matrix.smul_mul]
  exact mul_eq_one_comm.mp h₁

/-- The matrix of the system for the coefficients. -/
theorem coords_deriv (hx : x ∈ 𝕀) (i j : Fin n) :
    HasDerivAt (fun x => coords e L m p S x i j)
      (((x ^ p)⁻¹ • x⁻¹ • (back e L m x * (x • S' x - (p : ℝ) • S x -
        resonant e L x * S x))) i j) x := by
  have hx₀ := hx.1.ne'
  have h₁ : HasDerivAt (fun x => ∑ l, back e L m x i l * S x l j)
      (∑ l, (-(x⁻¹ * (back e L m x * resonant e L x) i l) * S x l j +
        back e L m x i l * S' x l j)) x :=
    HasDerivAt.fun_sum fun l _ => (back_deriv h.nilpotent hx.1 i l).mul (h.deriv x hx l j)
  have h₂ := ((hasDerivAt_pow p x).fun_inv (pow_ne_zero p hx₀)).mul h₁
  refine (h₂.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [coords, Matrix.smul_apply, smul_eq_mul, mul_apply, Pi.mul_apply]
  have e₁ : ∑ l, (-(x⁻¹ * (back e L m x * resonant e L x) i l) * S x l j +
      back e L m x i l * S' x l j) =
      -(x⁻¹ * (back e L m x * (resonant e L x * S x)) i j) + (back e L m x * S' x) i j := by
    rw [sum_add_distrib, ← Matrix.mul_assoc, mul_apply (M := back e L m x * resonant e L x),
      mul_apply (M := back e L m x) (N := S' x), mul_sum, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  have e₂ : ∑ l, back e L m x i l * S x l j = (back e L m x * S x) i j := mul_apply.symm
  rw [e₁, e₂]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have e₃ : (p : ℝ) * x ^ (p - 1) = p * x ^ p / x := by
    rcases p with _ | p
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [e₃]
  field_simp
  ring

/-- **The system for the coefficients.** -/
theorem coefficients {Z : ℝ → Fin n → ℝ} (hZ : ∀ x ∈ 𝕀,
      HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x) {e₀ e₁ : ℝ}
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁) :
    ∃ H : ℝ → Fin n → Fin n → ℝ,
      (∀ x ∈ 𝕀, HasDerivWithinAt (fun x => coords e L m p S x *ᵥ Z x)
        (fun i => ∑ j, H x i j * (coords e L m p S x *ᵥ Z x) j) 𝕀 x) ∧
      ∀ x ∈ 𝕀, ∀ i, ∑ j, |H x i j| * w j ≤
        Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de *
          x ^ ((k : ℝ) - r - p - (e₁ - e₀) - 2 * θ - 1) * w i := by
  refine ⟨fun x i j => ((((x ^ p)⁻¹ • x⁻¹ • (back e L m x * (x • S' x - (p : ℝ) • S x -
    resonant e L x * S x))) + coords e L m p S x * (x⁻¹ • A x)) * frame e L m g U G x) i j,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine coefficient_deriv (B := x⁻¹ • A x) (V := frame e L m g U G x)
      (by rw [smul_mulVec]; exact hZ x hx) (fun i j => (h.coords_deriv hx i j).hasDerivWithinAt)
      (h.frame_coords hx)
  · have hx₀ := hx.1.ne'
    have hD : D x ≠ 0 := fun h₀ => by
      have := h.bound_D x hx
      rw [h₀, abs_zero] at this
      exact absurd h.de_pos (not_lt.mpr this)
    have e₂ : (x ^ p)⁻¹ • x⁻¹ • (back e L m x * (x • S' x - (p : ℝ) • S x -
        resonant e L x * S x)) + coords e L m p S x * (x⁻¹ • A x) =
        ((x ^ p)⁻¹ * x⁻¹ * (D x * x ^ r)⁻¹ * x ^ k) • (back e L m x * W x) := by
      have h₁ := h.system x hx
      have h₂ : x • S' x - (p : ℝ) • S x - resonant e L x * S x + S x * A x =
          ((D x * x ^ r)⁻¹ * x ^ k) • W x := by
        rw [← smul_smul, ← h₁, smul_add, Matrix.mul_smul, smul_smul, smul_smul,
          inv_mul_cancel₀ (mul_ne_zero hD (pow_ne_zero r hx₀)), one_smul, one_smul]
      rw [coords, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← smul_add, ← smul_add,
        ← Matrix.mul_add, h₂, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1; ring
    have h₃ := ((Op.mul_mid (h.bound_W x hx) (h.bound_U x hx) h.weight h.up_nonneg).mul
      (h.fix_spec hx).2.2 h.weight (inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le)))
    have gr (t : ℝ) (ht : |t| = |log x|) : Op w (grow L m t) (Γ * x ^ (-θ)) := by
      have := h.growth t
      rwa [ht, exp_log_abs hx.1 hx.2] at this
    have h₄ := (h₃.conj h.weight (mul_nonneg (mul_nonneg h.om_nonneg h.up_nonneg)
      (inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le))) hx.1 hx.2 he he' h.size
        (gr _ rfl) (gr _ (abs_neg _))).smul ((x ^ p)⁻¹ * x⁻¹ * (D x * x ^ r)⁻¹ * x ^ k)
    intro i
    simp only [e₂]
    have e₃ : ((x ^ p)⁻¹ * x⁻¹ * (D x * x ^ r)⁻¹ * x ^ k) • (back e L m x * W x) *
        frame e L m g U G x = ((x ^ p)⁻¹ * x⁻¹ * (D x * x ^ r)⁻¹ * x ^ k) •
          (back e L m x * (W x * U x * fix G g x) * flow e L m x) := by
      rw [frame, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    rw [e₃]
    refine (h₄ i).trans (mul_le_mul_of_nonneg_right ?_ (h.weight i).le)
    have hka : 0 ≤ (1 - ka)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le)
    have e₄ : |(x ^ p)⁻¹ * x⁻¹ * (D x * x ^ r)⁻¹ * x ^ k| =
        |D x|⁻¹ * x ^ ((k : ℝ) - r - p - 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_inv, abs_inv, abs_mul, abs_of_pos hx.1,
        abs_of_pos (pow_pos hx.1 p), abs_of_pos (pow_pos hx.1 r), abs_of_pos (pow_pos hx.1 k),
        rpow_sub_one hx₀, rpow_sub hx.1, rpow_sub hx.1, rpow_natCast, rpow_natCast, rpow_natCast]
      field_simp
    rw [e₄, show (k : ℝ) - r - p - (e₁ - e₀) - 2 * θ - 1 =
      (k - r - p - 1) + (-(e₁ - e₀) - 2 * θ) by ring, rpow_add hx.1]
    have h₅ : |D x|⁻¹ ≤ de⁻¹ := inv_anti₀ h.de_pos (h.bound_D x hx)
    calc |D x|⁻¹ * x ^ ((k : ℝ) - r - p - 1) *
          (Γ ^ 2 * (om * up * (1 - ka)⁻¹) * x ^ (-(e₁ - e₀) - 2 * θ))
        = |D x|⁻¹ * (Γ ^ 2 * (om * up * (1 - ka)⁻¹) *
          (x ^ ((k : ℝ) - r - p - 1) * x ^ (-(e₁ - e₀) - 2 * θ))) := by ring
      _ ≤ de⁻¹ * (Γ ^ 2 * (om * up * (1 - ka)⁻¹) *
          (x ^ ((k : ℝ) - r - p - 1) * x ^ (-(e₁ - e₀) - 2 * θ))) := by
        have := h.om_nonneg
        have := h.up_nonneg
        have := hx.1
        exact mul_le_mul_of_nonneg_right h₅ (by positivity)
      _ = _ := by ring

end Normal

end
end QED.Quadrature.RegularEnd
end
