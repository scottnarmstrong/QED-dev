/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemCore

/-!
# Majorants of the lepton loop integrands

Pointwise bounds of the six kinds of loop integrands by their denominators (`abs_loopP_le`, …,
`abs_loopU_le`) and, for each of the twelve loop integrands, an integrable majorant on
`domain ×ˢ feynTri` (`exists_loop_majorant`): of the integrand itself for the first four, and of the
integrand times `Q₁² + Q₂²` for the other eight, both with the angular weight `(1 - t²)^(-1/2)`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The six kinds -/

section kinds

variable {s₁ s₂ s₃ x y : ℝ}

theorem one_le_denA (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) : 1 ≤ denA s₁ s₂ s₃ x y := by
  have := mul_nonneg h1 (mul_nonneg hx hy)
  have := mul_nonneg h2 (mul_nonneg hx hz)
  have := mul_nonneg h3 (mul_nonneg hy hz)
  unfold denA
  linarith

theorem one_le_denB (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) : 1 ≤ denB s₁ s₂ x y := by
  have := mul_nonneg h1 (mul_nonneg hx (by linarith : 0 ≤ 1 - x))
  have := mul_nonneg h2 (mul_nonneg hy (by linarith : 0 ≤ 1 - y))
  unfold denB
  linarith

theorem abs_one_sub_two_mul_le (hx : 0 ≤ x) (hx1 : x ≤ 1) : |1 - 2 * x| ≤ 1 :=
  abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_mul_le_of_abs_le_one {K θ : ℝ} (hK : 0 ≤ K) (hθ : |θ| ≤ 1) : |K * θ| ≤ K := by
  rw [abs_mul, abs_of_nonneg hK]
  exact mul_le_of_le_one_right hK hθ

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (one_mul 1).le

theorem abs_node_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1 - x - y) :
    |(1 - 2 * x) * (1 - 2 * y)| ≤ 1 :=
  abs_mul_le_one (abs_one_sub_two_mul_le hx (by linarith))
    (abs_one_sub_two_mul_le hy (by linarith))

theorem abs_loopP_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) :
    |loopP s₁ s₂ s₃ x y| ≤ 16 * (x * (1 - x - y)) * (denA s₁ s₃ s₂ x y ^ 2)⁻¹ +
      16 * (x * y) * (denA s₁ s₃ s₂ x y * denB s₃ s₂ x y)⁻¹ := by
  have hA := one_le_denA h1 h3 h2 hx hy hz
  have hB := one_le_denB h3 h2 hx hy hz
  have exy := abs_node_le hx hy hz
  unfold loopP
  generalize denA s₁ s₃ s₂ x y = A at *
  generalize denB s₃ s₂ x y = B at *
  have e : -16 * x * (1 - x - y) / A ^ 2 - 16 * x * y * (1 - 2 * x) * (1 - 2 * y) / (A * B) =
      16 * (x * (1 - x - y)) * (A ^ 2)⁻¹ * (-1) -
        16 * (x * y) * (A * B)⁻¹ * ((1 - 2 * x) * (1 - 2 * y)) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (abs_mul_le_of_abs_le_one (by positivity) (by simp))
    (abs_mul_le_of_abs_le_one (by positivity) exy))

theorem abs_loopQ_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) :
    |loopQ s₁ s₂ s₃ x y| ≤ 64 * ((x + y) * (1 - x - y)) * (denA s₃ s₁ s₂ x y ^ 2)⁻¹ +
      32 * (x * y) * (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ := by
  have hA := one_le_denA h3 h1 h2 hx hy hz
  have hB := one_le_denB h1 h2 hx hy hz
  have ex := abs_one_sub_two_mul_le hx (by linarith)
  have exy := abs_node_le hx hy hz
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hz1 : 1 - x - y ≤ 1 := by linarith
  have hq : |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| ≤ denA s₃ s₁ s₂ x y := by
    have a1 := mul_nonneg h1 (mul_nonneg hx hz)
    have a2 := mul_nonneg h2 (mul_nonneg hy hz)
    have a3 := mul_nonneg h3 (mul_nonneg hx hy)
    have b1 := mul_le_of_le_one_right a1 hy1
    have b2 := mul_le_of_le_one_right a2 hx1
    have b3 := mul_le_of_le_one_right a3 hz1
    have c1 := mul_nonneg a1 hy
    have c2 := mul_nonneg a2 hx
    have c3 := mul_nonneg a3 hz
    unfold denA
    rw [abs_le]
    constructor <;> linarith
  unfold loopQ
  generalize denA s₃ s₁ s₂ x y = A at *
  generalize denB s₁ s₂ x y = B at *
  have hA0 : 0 < A := by linarith
  have e : -32 * x * y * (1 - 2 * x) * (x + y) * (1 - x - y) ^ 2 * (s₁ - s₂ + s₃) / A ^ 3 -
      32 * (1 - x) * x * (x + y) * (1 - x - y) / A ^ 2 -
      32 * x * y * (1 - 2 * x) * (1 - 2 * y) / (A * B) =
      32 * ((x + y) * (1 - x - y)) * (A ^ 2)⁻¹ *
        ((1 - 2 * x) * (x * y * (1 - x - y) * (s₁ - s₂ + s₃) * A⁻¹) * (-1)) -
      32 * ((x + y) * (1 - x - y)) * (A ^ 2)⁻¹ * ((1 - x) * x) -
      32 * (x * y) * (A * B)⁻¹ * ((1 - 2 * x) * (1 - 2 * y)) := by
    field_simp
  rw [e]
  have k0 : 0 ≤ 32 * ((x + y) * (1 - x - y)) * (A ^ 2)⁻¹ := by positivity
  have t1 : |(1 - 2 * x) * (x * y * (1 - x - y) * (s₁ - s₂ + s₃) * A⁻¹) * (-1)| ≤ 1 := by
    refine abs_mul_le_one (abs_mul_le_one ex ?_) (by simp)
    rw [abs_mul, abs_of_pos (inv_pos.2 hA0), ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hq hA0.le
  have t2 : |(1 - x) * x| ≤ 1 := by
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_mul_le_of_abs_le_one (by positivity)
    exy)).trans ?_)
  have u1 := abs_mul_le_of_abs_le_one k0 t1
  have u2 := abs_mul_le_of_abs_le_one k0 t2
  linarith

theorem abs_loopR_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) :
    |loopR s₁ s₂ s₃ x y| ≤ 64 * (x * y ^ 2 * (1 - x - y)) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ := by
  have hA := one_le_denA h1 h3 h2 hx hy hz
  have ex := abs_one_sub_two_mul_le hx (by linarith)
  unfold loopR
  generalize denA s₁ s₃ s₂ x y = A at *
  have e : -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) / A ^ 3 =
      64 * (x * y ^ 2 * (1 - x - y)) * (A ^ 3)⁻¹ * ((1 - 2 * x) * -(1 - y)) := by ring
  rw [e]
  exact abs_mul_le_of_abs_le_one (by positivity)
    (abs_mul_le_one ex (abs_le.2 ⟨by linarith, by linarith⟩))

theorem abs_loopS_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) :
    |loopS s₁ s₂ s₃ x y| ≤
      32 * (x ^ 2 * y ^ 2) * (denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹ := by
  have hA := one_le_denA h3 h1 h2 hx hy hz
  have hB := one_le_denB h1 h2 hx hy hz
  have exy := abs_node_le hx hy hz
  unfold loopS
  generalize denA s₃ s₁ s₂ x y = A at *
  generalize denB s₁ s₂ x y = B at *
  have e : -32 * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y) / (A ^ 2 * B) =
      32 * (x ^ 2 * y ^ 2) * (A ^ 2 * B)⁻¹ * (-((1 - 2 * x) * (1 - 2 * y))) := by ring
  rw [e]
  exact abs_mul_le_of_abs_le_one (by positivity) (by rwa [abs_neg])

theorem abs_loopT_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) :
    |loopT s₁ s₂ s₃ x y| ≤ 64 * (x * y * (1 - x - y) *
      (y * (x + (1 - x - y)) + x * (1 - x - y))) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ := by
  have hA := one_le_denA h1 h3 h2 hx hy hz
  unfold loopT
  generalize denA s₁ s₃ s₂ x y = A at *
  have p0 : 0 ≤ x * y * (1 - x - y) := by positivity
  have hP0 : 0 ≤ (2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y := by
    have : (2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y =
        x * y * (x + y) + y * (1 - x - y) + x * (1 - x - y) * (1 - y) := by ring
    rw [this]
    have : 0 ≤ 1 - y := by linarith
    positivity
  have hP1 : (2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y ≤
      y * (x + (1 - x - y)) + x * (1 - x - y) := by nlinarith
  rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
  gcongr ?_ * _
  calc _ = 64 * (x * y * (1 - x - y) *
        ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y)) := by ring
    _ ≤ _ := by gcongr

theorem abs_loopU_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ 1 - x - y) :
    |loopU s₁ s₂ s₃ x y| ≤ 16 * (x * y * (1 - x - y)) *
      ((denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹ +
        (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y ^ 2)⁻¹) := by
  have hA := one_le_denA h3 h1 h2 hx hy hz
  have hB := one_le_denB h1 h2 hx hy hz
  have exy := abs_node_le hx hy hz
  unfold loopU
  generalize denA s₃ s₁ s₂ x y = A at *
  generalize denB s₁ s₂ x y = B at *
  have hA0 : A ≠ 0 := by linarith
  have hB0 : B ≠ 0 := by linarith
  have e : -16 * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y) / (A * B) *
      (1 / A + 1 / B) = 16 * (x * y * (1 - x - y)) * ((A ^ 2 * B)⁻¹ + (A * B ^ 2)⁻¹) *
        ((1 - 2 * x) * (1 - 2 * y) * -(x - y)) := by
    field_simp
  rw [e]
  exact abs_mul_le_of_abs_le_one (by positivity)
    (abs_mul_le_one exy (abs_le.2 ⟨by linarith, by linarith⟩))

end kinds

/-! ### Products of two one-variable factors -/

section products

variable {A B a b u v : ℝ}

theorem inv_sq_le_product (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 1 + a * u + b * v ≤ A) : (A ^ 2)⁻¹ ≤ (1 + a * u)⁻¹ * (1 + b * v)⁻¹ := by
  rw [← mul_inv]
  have h1 : 0 ≤ a * u := by positivity
  have h2 : 0 ≤ b * v := by positivity
  refine inv_anti₀ (by positivity) ?_
  nlinarith

theorem inv_mul_le_product (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : 1 + a * u ≤ A) (h2 : 1 + b * v ≤ B) :
    (A * B)⁻¹ ≤ (1 + a * u)⁻¹ * (1 + b * v)⁻¹ := by
  rw [← mul_inv]
  exact inv_anti₀ (by positivity)
    (mul_le_mul h1 h2 (by positivity) (by nlinarith [mul_nonneg ha hu]))

theorem inv_cube_le_product (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 1 + a * u + b * v ≤ A) :
    (u + v) * (A ^ 3)⁻¹ ≤ (a⁻¹ + b⁻¹) * ((1 + a * u)⁻¹ * (1 + b * v)⁻¹) := by
  have h1 : 0 ≤ a * u := by positivity
  have h2 : 0 ≤ b * v := by positivity
  have hA : 0 < A := by linarith
  have k := inv_sq_le_product ha.le hb.le hu hv h
  have e : u + v ≤ (a⁻¹ + b⁻¹) * A := by
    have c1 : u ≤ a⁻¹ * A := by
      rw [inv_mul_eq_div, le_div_iff₀ ha]
      linarith
    have c2 : v ≤ b⁻¹ * A := by
      rw [inv_mul_eq_div, le_div_iff₀ hb]
      linarith
    linarith
  calc _ ≤ (a⁻¹ + b⁻¹) * A * (A ^ 3)⁻¹ := by gcongr
    _ = (a⁻¹ + b⁻¹) * (A ^ 2)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

end products

theorem le_triWeight {p : ℝ × ℝ} (hp : p ∈ feynTri) {n a b C : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : n ^ 2 * (p.1 * p.2) ≤ C ^ 2 * (a * b) ∨
      n ^ 2 * (p.1 * (1 - p.1 - p.2)) ≤ C ^ 2 * (a * b) ∨
      n ^ 2 * (p.2 * (1 - p.1 - p.2)) ≤ C ^ 2 * (a * b)) :
    n ≤ C * (√a * √b * triWeight p) := by
  obtain ⟨hx, hy, hs⟩ := hp
  have hz : 0 < 1 - p.1 - p.2 := by linarith
  have key : ∀ c d : ℝ, 0 < c → 0 < d → n ^ 2 * (c * d) ≤ C ^ 2 * (a * b) →
      n ≤ C * (√a * √b * ((√c)⁻¹ * (√d)⁻¹)) := by
    intro c d hc hd h
    have sc := Real.sqrt_pos.2 hc
    have sd := Real.sqrt_pos.2 hd
    have h1 : n * (√c * √d) ≤ C * (√a * √b) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hd.le,
        Real.sq_sqrt ha, Real.sq_sqrt hb]
      exact h
    calc n = n * (√c * √d) * ((√c)⁻¹ * (√d)⁻¹) := by field_simp
      _ ≤ C * (√a * √b) * ((√c)⁻¹ * (√d)⁻¹) := by gcongr
      _ = _ := by ring
  have w1 : 0 ≤ (√p.1)⁻¹ * (√p.2)⁻¹ := by positivity
  have w2 : 0 ≤ (√p.1)⁻¹ * (√(1 - p.1 - p.2))⁻¹ := by positivity
  have w3 : 0 ≤ (√p.2)⁻¹ * (√(1 - p.1 - p.2))⁻¹ := by positivity
  rcases h with h | h | h
  · refine (key _ _ hx hy h).trans ?_
    unfold triWeight
    gcongr
    linarith
  · refine (key _ _ hx hz h).trans ?_
    unfold triWeight
    gcongr
    linarith
  · refine (key _ _ hy hz h).trans ?_
    unfold triWeight
    gcongr
    linarith

end QED.TotalProof.Lbl

end
