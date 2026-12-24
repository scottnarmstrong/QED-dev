/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomKernel
public import QED.ThreeLoopE.SetESep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The separated power bound for one monomial

At fixed interpolation parameters the kernel of f3j times a monomial is bounded by a product of
three block densities in the shifted electron parameters. The two gates `s α₂ α₅ / V ≤ b₄` and
`t W y (1 - y) ≤ b₃` are used with powers `θ` and `φ`.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open SetESep

/-- Two powers of nearby exponents, for the uniformity in the dimension. -/
@[expose] noncomputable def jdTwo (x : ℝ) : ℝ := x ^ (1 / 100 : ℝ) + x ^ (-(1 / 100) : ℝ)

theorem jdTwo_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ jdTwo x := by unfold jdTwo; positivity

private theorem exp_le_jdTwo {x e : ℝ} (hx : 0 < x) (he : |e| ≤ 1 / 100) :
    Real.exp (Real.log x * e) ≤ jdTwo x := by
  obtain ⟨h1, h2⟩ := abs_le.1 he
  rw [jdTwo, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
  rcases le_total 0 (Real.log x) with h | h
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h1 h)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- The prefactor `∏ αᵢ ^ (νᵢ - 1)`. -/
@[expose] def jdPre (α : Fin 6 → ℝ) : ℝ := α 3 ^ 2 * α 4 ^ 2 * α 5

/-- The real majorant of the kernel times a monomial, uniform in the dimension. -/
@[expose] noncomputable def jdMaj (m : JMon) (s t : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  jdPre α * (t ^ m.n * jdMon m s t α) *
    (jdTwo (jV α) * jdTwo (jdW s α) * jdTwo (jdT s t α)) *
    Real.exp (-2 * (Real.log (jV α) + Real.log (jdW s α) + Real.log (jdT s t α)) - jdPhi s t α)

variable {α : Fin 6 → ℝ} {s t : ℝ}

theorem jdPre_pos (h : ∀ i, 0 < α i) : 0 < jdPre α := by
  have := h 3; have := h 4; have := h 5
  unfold jdPre; positivity

theorem jdMaj_nonneg (m : JMon) (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ jdMaj m s t α := by
  have := jdPre_pos h; have := jdMon_pos h hs ht m
  have := jdTwo_nonneg (jdV_pos h); have := jdTwo_nonneg (jdW_pos h hs)
  have := jdTwo_nonneg (jdT_pos h hs ht)
  unfold jdMaj; positivity

theorem norm_jdK_le {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) (m : JMon) (h : ∀ i, 0 < α i) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : jdPre α * ‖jdK d m s t α‖ ≤ jdMaj m s t α := by
  have pV := jdV_pos h; have pW := jdW_pos h hs; have pT := jdT_pos h hs ht
  have pM : 0 ≤ t ^ m.n * jdMon m s t α := mul_nonneg (pow_nonneg ht _) (jdMon_pos h hs ht m).le
  have he : |2 - d.re / 2| ≤ 1 / 100 := by
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    rw [show 2 - d.re / 2 = -(d.re - 4) / 2 by ring, abs_div, abs_neg, abs_two]
    linarith
  set l := Real.log (jV α) + Real.log (jdW s α) + Real.log (jdT s t α) with hl
  have e1 : ‖jdKer d s t α‖ = Real.exp (-(d.re / 2) * l - jdPhi s t α) := by
    rw [jdKer, Complex.norm_exp, ← hl]
    congr 1
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.neg_re]
    simp
  have e2 : Real.exp (-(d.re / 2) * l - jdPhi s t α) =
      Real.exp (Real.log (jV α) * (2 - d.re / 2)) * Real.exp (Real.log (jdW s α) * (2 - d.re / 2)) *
        Real.exp (Real.log (jdT s t α) * (2 - d.re / 2)) *
        Real.exp (-2 * l - jdPhi s t α) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hl]; congr 1; ring
  rw [jdK, norm_mul, Complex.norm_real, Real.norm_of_nonneg pM, e1, e2, jdMaj, ← hl, ← mul_assoc,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (jdPre_pos h).le pM)
  exact mul_le_mul (mul_le_mul (exp_le_jdTwo pV he) (exp_le_jdTwo pW he) (Real.exp_pos _).le
    (jdTwo_nonneg pV)) (exp_le_jdTwo pT he) (Real.exp_pos _).le
    (mul_nonneg (jdTwo_nonneg pV) (jdTwo_nonneg pW))

/-! ### The gates -/

/-- The product of the gated powers, before the ends of the two fractions are separated. All
quantities are the positive block variables; `x' = 1 - x` and `y' = 1 - y`. -/
private theorem gate_identity {V x x' W y y' T z s t : ℝ} (hV : 0 < V) (hx : 0 < x) (hx' : 0 < x')
    (hW : 0 < W) (hy : 0 < y) (hy' : 0 < y') (hT : 0 < T) (hz : 0 < z) (hs : 0 < s) (ht : 0 < t)
    (m : JMon) (θ φ E : ℝ) :
    ((T * z) ^ 2 * (W * y) ^ 2 * (V * x)) * (t ^ m.n * (V⁻¹ ^ m.i * W⁻¹ ^ m.j * T⁻¹ ^ m.k *
      (x ^ m.a * x' ^ m.a') * (y ^ m.b * y' ^ m.b') * z ^ m.c)) *
      ((W * y / (s * (V * x * x'))) ^ θ * (T * z / (t * (W * y * y'))) ^ φ) *
      Real.exp (-2 * (Real.log V + Real.log W + Real.log T) - E) =
    s ^ (-θ) * t ^ (m.n - φ) * Real.exp (-E) *
      (V ^ (-1 - m.i - θ) * (x ^ (1 + m.a - θ) * x' ^ (m.a' - θ))) *
      (W ^ (-m.j + θ - φ) * (y ^ (2 + m.b + θ - φ) * y' ^ (m.b' - φ))) *
      (T ^ (-m.k + φ) * z ^ (2 + m.c + φ)) := by
  have g1 : 0 < W * y / (s * (V * x * x')) := by positivity
  have g2 : 0 < T * z / (t * (W * y * y')) := by positivity
  have l1 : Real.log (W * y / (s * (V * x * x'))) = Real.log W + Real.log y -
      (Real.log s + (Real.log V + Real.log x + Real.log x')) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hW.ne' hy.ne',
      Real.log_mul hs.ne' (by positivity), Real.log_mul (by positivity) hx'.ne',
      Real.log_mul hV.ne' hx.ne']
  have l2 : Real.log (T * z / (t * (W * y * y'))) = Real.log T + Real.log z -
      (Real.log t + (Real.log W + Real.log y + Real.log y')) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hT.ne' hz.ne',
      Real.log_mul ht.ne' (by positivity), Real.log_mul (by positivity) hy'.ne',
      Real.log_mul hW.ne' hy.ne']
  have zp {r : ℝ} (hr : 0 < r) (n : ℤ) : r ^ n = Real.exp (Real.log r * n) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr]
  have np {r : ℝ} (hr : 0 < r) (n : ℕ) : r ^ n = Real.exp (Real.log r * n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr]
  have id' {r : ℝ} (hr : 0 < r) : r = Real.exp (Real.log r) := (Real.exp_log hr).symm
  rw [Real.rpow_def_of_pos g1, Real.rpow_def_of_pos g2, l1, l2, zp (inv_pos.2 hV),
    zp (inv_pos.2 hW), zp (inv_pos.2 hT), zp hx, zp hx', zp hy, zp hy', zp hz, np ht,
    np (mul_pos hT hz), np (mul_pos hW hy), id' (mul_pos hV hx),
    Real.log_mul hV.ne' hx.ne', Real.log_mul hW.ne' hy.ne', Real.log_mul hT.ne' hz.ne',
    Real.log_inv, Real.log_inv, Real.log_inv]
  simp only [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hV,
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hW,
    Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hy', Real.rpow_def_of_pos hT,
    Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-! ### The two ends of a fraction -/

/-- Exponents of `x` and `1 - x` after the end that is not reached has been discarded. -/
@[expose] noncomputable def jdEnd (low : Bool) (e e' : ℝ) : ℝ × ℝ :=
  if low then (e, 0) else (20, e')

private theorem end_bound (low : Bool) (e e' : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x x' : ℝ, 0 < x → 0 < x' →
    x + x' = 1 → (if low then x ≤ 1 / 2 else 1 / 2 ≤ x) →
      x ^ e * x' ^ e' ≤ C * (x ^ (jdEnd low e e').1 * x' ^ (jdEnd low e e').2) := by
  have half (r f : ℝ) (h1 : 1 / 2 ≤ r) (h2 : r ≤ 1) : r ^ f ≤ (2 : ℝ) ^ |f| := by
    have hr : 0 < r := by linarith
    rcases le_total 0 f with hf | hf
    · exact (Real.rpow_le_one hr.le h2 hf).trans (Real.one_le_rpow one_le_two (abs_nonneg _))
    · rw [abs_of_nonpos hf]
      calc r ^ f ≤ (1 / 2 : ℝ) ^ f := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hf
        _ = _ := by rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  cases low
  · refine ⟨2 ^ |e - 20|, by positivity, fun x x' hx hx' h1 h2 => ?_⟩
    have h3 : (1 / 2 : ℝ) ≤ x := by simpa using h2
    have h4 := half x (e - 20) h3 (by linarith)
    have h5 : x ^ e = x ^ (e - 20) * x ^ (20 : ℝ) := by rw [← Real.rpow_add hx]; congr 1; ring
    simp only [jdEnd, Bool.false_eq_true, ite_false]
    rw [h5, mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · refine ⟨2 ^ |e'|, by positivity, fun x x' hx hx' h1 h2 => ?_⟩
    have h3 : x ≤ 1 / 2 := by simpa using h2
    have h4 := half x' e' (by linarith) (by linarith)
    simp only [jdEnd, ite_true]
    rw [Real.rpow_zero, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-! ### The separated bound -/

/-- A block density with the two nearby powers. -/
@[expose] noncomputable def jdBl (p q r a b : ℝ) : ℝ := jdTwo (a + b) * sepBlock p q r a b

theorem jdBl_nonneg (p q r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ jdBl p q r a b :=
  mul_nonneg (jdTwo_nonneg (add_pos ha hb)) (sepBlock_nonneg p q r ha hb)

/-- The separated bound of a monomial for gate powers `θ, φ` and chosen ends of `x` and `y`. -/
@[expose] noncomputable def jdSep (m : JMon) (θ φ : ℝ) (lx ly : Bool) (s t : ℝ)
    (α : Fin 6 → ℝ) : ℝ :=
  s ^ (-θ) * t ^ (m.n - φ) *
    (jdBl (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
        (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2 (α 2) (α 5) *
      jdBl (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
        (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2 (α 1) (jdB s α) *
      jdBl (-m.k + φ) (2 + m.c + φ) 0 (α 0) (jdC s t α))

theorem jdSep_nonneg (m : JMon) (θ φ : ℝ) (lx ly : Bool) (h : ∀ i, 0 < α i) (hs : 0 < s)
    (ht : 0 < t) : 0 ≤ jdSep m θ φ lx ly s t α := by
  have := jdBl_nonneg (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
    (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2 (h 2) (h 5)
  have := jdBl_nonneg (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
    (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2 (h 1) (jdB_pos h hs.le)
  have := jdBl_nonneg (-m.k + φ) (2 + m.c + φ) 0 (h 0) (jdC_pos h hs.le ht.le)
  unfold jdSep; positivity

/-- **The separated power bound** of the majorant of a monomial. -/
theorem jdMaj_le_sep (m : JMon) {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (lx ly : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Fin 6 → ℝ) (s t : ℝ), (∀ i, 0 < α i) → 0 < s → 0 < t →
      (if lx then α 5 / jV α ≤ 1 / 2 else 1 / 2 ≤ α 5 / jV α) →
      (if ly then jdB s α / jdW s α ≤ 1 / 2 else 1 / 2 ≤ jdB s α / jdW s α) →
      jdMaj m s t α ≤ C * jdSep m θ φ lx ly s t α := by
  obtain ⟨C₁, hC₁, b₁⟩ := end_bound lx (1 + m.a - θ) (m.a' - θ)
  obtain ⟨C₂, hC₂, b₂⟩ := end_bound ly (2 + m.b + θ - φ) (m.b' - φ)
  refine ⟨C₁ * C₂, by positivity, fun α s t h hs ht rx ry => ?_⟩
  have pV := jdV_pos h; have pB := jdB_pos h hs.le; have pW := jdW_pos h hs.le
  have pC := jdC_pos h hs.le ht.le; have pT := jdT_pos h hs.le ht.le
  have p0 := h 0; have p1 := h 1; have p2 := h 2; have p3 := h 3; have p4 := h 4; have p5 := h 5
  have px : 0 < α 5 / jV α := div_pos p5 pV
  have px' : 0 < α 2 / jV α := div_pos p2 pV
  have py : 0 < jdB s α / jdW s α := div_pos pB pW
  have py' : 0 < α 1 / jdW s α := div_pos p1 pW
  have pz : 0 < jdC s t α / jdT s t α := div_pos pC pT
  have ex : α 5 / jV α + α 2 / jV α = 1 := by
    rw [← add_div, add_comm (α 5)]; exact div_self pV.ne'
  have ey : jdB s α / jdW s α + α 1 / jdW s α = 1 := by
    rw [← add_div, add_comm (jdB s α)]; exact div_self pW.ne'
  have wB : jdW s α * (jdB s α / jdW s α) = jdB s α := mul_div_cancel₀ _ pW.ne'
  have tC : jdT s t α * (jdC s t α / jdT s t α) = jdC s t α := mul_div_cancel₀ _ pT.ne'
  have vA : jV α * (α 5 / jV α) = α 5 := mul_div_cancel₀ _ pV.ne'
  have dV : jV α * (α 5 / jV α) * (α 2 / jV α) = jdDel α := by
    rw [vA, jdDel, mul_comm (α 2), mul_div_assoc]
  have dW : jdW s α * (jdB s α / jdW s α) * (α 1 / jdW s α) = α 1 * jdB s α / jdW s α := by
    rw [wB, mul_comm (α 1), mul_div_assoc]
  -- the gates
  have g₁ : 1 ≤ (jdW s α * (jdB s α / jdW s α) /
      (s * (jV α * (α 5 / jV α) * (α 2 / jV α)))) ^ θ := by
    rw [wB, dV]
    exact sep_gate (mul_pos hs (jdDel_pos h)) (by unfold jdB; linarith) hθ
  have g₂ : 1 ≤ (jdT s t α * (jdC s t α / jdT s t α) /
      (t * (jdW s α * (jdB s α / jdW s α) * (α 1 / jdW s α)))) ^ φ := by
    rw [tC, dW]
    exact sep_gate (mul_pos ht (by positivity)) (by unfold jdC; linarith) hφ
  -- the prefactor
  have hp : jdPre α ≤ (jdT s t α * (jdC s t α / jdT s t α)) ^ 2 *
      (jdW s α * (jdB s α / jdW s α)) ^ 2 * (jV α * (α 5 / jV α)) := by
    rw [tC, wB, vA, jdPre]
    have h4 : α 4 ≤ jdB s α := le_add_of_nonneg_right (mul_nonneg hs.le (jdDel_pos h).le)
    have h3 : α 3 ≤ jdC s t α := le_add_of_nonneg_right (mul_nonneg ht.le (by positivity))
    gcongr
  have hM := jdMon_pos h hs.le ht.le m
  have two0 : 0 ≤ jdTwo (jV α) * jdTwo (jdW s α) * jdTwo (jdT s t α) :=
    mul_nonneg (mul_nonneg (jdTwo_nonneg pV) (jdTwo_nonneg pW)) (jdTwo_nonneg pT)
  have key := gate_identity pV px px' pW py py' pT pz hs ht m θ φ (jdPhi s t α)
  have hG := one_le_mul_of_one_le_of_one_le g₁ g₂
  -- step one: insert the gates
  have hN : 0 ≤ t ^ m.n * jdMon m s t α := by positivity
  have s0 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp hN).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) hN) hG))
    (Real.exp_pos (-2 * (Real.log (jV α) + Real.log (jdW s α) + Real.log (jdT s t α)) -
      jdPhi s t α)).le
  have s1 := s0.trans key.le
  -- step two: the ends
  have e₁ := b₁ _ _ px px' ex rx
  have e₂ := b₂ _ _ py py' ey ry
  have s2 := s1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e₁ (Real.rpow_nonneg pV.le _)) (by positivity))
    (mul_le_mul_of_nonneg_left e₂ (Real.rpow_nonneg pW.le _)) (by positivity) (by positivity))
    (by positivity))
  have hE : Real.exp (-jdPhi s t α) = Real.exp (-((α 2 + α 5) * (α 5 / (α 2 + α 5)) ^ 2)) *
      Real.exp (-((α 1 + jdB s α) * (jdB s α / (α 1 + jdB s α)) ^ 2)) *
      Real.exp (-((α 0 + jdC s t α) * (jdC s t α / (α 0 + jdC s t α)) ^ 2)) := by
    have q (r u : ℝ) (hr : 0 < r) : r * (u / r) ^ 2 = u ^ 2 / r := by
      have := hr.ne'; field_simp
    rw [q _ _ (add_pos p2 p5), q _ _ (add_pos p1 pB), q _ _ (add_pos p0 pC), ← Real.exp_add,
      ← Real.exp_add, jdPhi]
    congr 1
    change -(α 5 ^ 2 / (α 2 + α 5) + _ / (α 1 + jdB s α) + _ / (α 0 + jdC s t α)) = _
    ring
  rw [hE] at s2
  have s3 := mul_le_mul_of_nonneg_right s2 two0
  calc jdMaj m s t α = _ := by unfold jdMaj; ring
    _ ≤ _ := s3
    _ = _ := by
      simp only [jdSep, jdBl, sepBlock, Real.rpow_zero]
      change _ = C₁ * C₂ *
        (_ * (jdTwo (jV α) * _ * (jdTwo (jdW s α) * _) * (jdTwo (jdT s t α) * _)))
      simp only [show α 2 + α 5 = jV α from rfl, show α 1 + jdB s α = jdW s α from rfl,
        show α 0 + jdC s t α = jdT s t α from rfl]
      ring

end QED.ThreeLoopE.SetEF3j
