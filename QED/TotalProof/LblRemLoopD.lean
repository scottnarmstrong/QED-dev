/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemDir
import QED.TotalProof.LblRemTab
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loop functions of the terms 3 and 4

`PartLoopBound 2` and `PartLoopBound 3`. Both integrands are `loopQ`, with `S = Q₃²` in the third or in the
second place. With `z = 1 - x - y` and the denominators `A = p + c S` and `B`, the three terms of
`loopQ` are bounded by `8 (x + y) z / A`, `32 x (y + z) (x + y) z / A` and `32 x y nodeMaj / (A B)`.
For the decay `1 / A` or `1 / B` is at most `1 / (2 Q √v)` with `v` a product of two of `x, y, z`.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl.LoopD

/-! ### One point of the triangle -/

/-- The majorant of `loopQ`; `a` bounds the inverse of `A` and `b` the inverse of `A B`. -/
@[expose] noncomputable def majQ (x y a b : ℝ) : ℝ :=
  8 * ((x + y) * (1 - x - y)) * a + 32 * (x * (1 - x) * ((x + y) * (1 - x - y))) * a +
    32 * (x * y) * nodeMaj x y * b

variable {S S' x y s₁ s₂ s₃ r₁ r₂ r₃ p c a b : ℝ}

/-- The numerator of the first term of `loopQ` against its denominator. -/
theorem abs_num_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) :
    |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| ≤ denA s₃ s₁ s₂ x y ^ 2 / 4 := by
  have a1 : 0 ≤ s₁ * (x * (1 - x - y)) := by positivity
  have a2 : 0 ≤ s₂ * (y * (1 - x - y)) := by positivity
  have a3 : 0 ≤ s₃ * (x * y) := by positivity
  have b1 := mul_le_of_le_one_right a1 (by linarith : y ≤ 1)
  have b2 := mul_le_of_le_one_right a2 (by linarith : x ≤ 1)
  have b3 := mul_le_of_le_one_right a3 (by linarith : 1 - x - y ≤ 1)
  have c1 := mul_nonneg a1 hy.le
  have c2 := mul_nonneg a2 hx.le
  have c3 := mul_nonneg a3 hz.le
  have hA : |x * y * (1 - x - y) * (s₁ - s₂ + s₃)| ≤ denA s₃ s₁ s₂ x y - 1 := by
    unfold denA
    rw [abs_le]
    constructor <;> linarith
  nlinarith [sq_nonneg (denA s₃ s₁ s₂ x y - 2)]

/-- The Lipschitz bound of `loopQ` at a point. -/
theorem lip_loopQ (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (k1 : 0 ≤ r₁) (k2 : 0 ≤ r₂) (k3 : 0 ≤ r₃)
    (hp : 1 ≤ p) (hc : 0 ≤ c) (hA : denA s₃ s₁ s₂ x y = p + c * S)
    (hA' : denA r₃ r₁ r₂ x y = p + c * S')
    (hn : |x * y * (1 - x - y) * (s₁ - s₂ + s₃) - x * y * (1 - x - y) * (r₁ - r₂ + r₃)| ≤
      c * (S - S')) (ha : p⁻¹ ≤ a)
    (hB : Lip 2 S S' ((denA s₃ s₁ s₂ x y)⁻¹ * (denB s₁ s₂ x y)⁻¹)
      ((denA r₃ r₁ r₂ x y)⁻¹ * (denB r₁ r₂ x y)⁻¹) b) :
    Lip 4 S S' (loopQ s₁ s₂ s₃ x y) (loopQ r₁ r₂ r₃ x y) (majQ x y a b) := by
  have hp0 : 0 < p := by linarith
  have a0 : 0 ≤ a := (inv_pos.2 hp0).le.trans ha
  have b0 := hB.bound_nonneg
  have hx1 : 0 < 1 - x := by linarith
  have ex : |1 - 2 * x| ≤ 1 := abs_one_sub_two_mul_le hx.le (by linarith)
  have la := Lip.inv hS' hS hp0 hc hA hA' ha
  have l1 := Lip.inv hS' hS hp0 hc hA hA' (inv_le_one_of_one_le₀ hp)
  have lq := Lip.quarter hS' hS hp hc hA hA' (abs_num_le h1 h2 h3 hx hy hz)
    (abs_num_le k1 k2 k3 hx hy hz) hn
  have c1 : |-32 * ((x + y) * (1 - x - y)) * (1 - 2 * x)| ≤ 32 * ((x + y) * (1 - x - y)) := by
    rw [show -32 * ((x + y) * (1 - x - y)) * (1 - 2 * x) =
      32 * ((x + y) * (1 - x - y)) * -(1 - 2 * x) by ring]
    exact abs_mul_le_of_abs_le_one (by positivity) (by rwa [abs_neg])
  have c2 : |32 * (x * (1 - x) * ((x + y) * (1 - x - y)))| ≤
      32 * (x * (1 - x) * ((x + y) * (1 - x - y))) := (abs_of_nonneg (by positivity)).le
  have c3 : |32 * (x * y) * ((1 - 2 * x) * (1 - 2 * y))| ≤ 32 * (x * y) * nodeMaj x y := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_node_le_nodeMaj x y) (by positivity)
  have t1 := ((Lip.const hS' hS c1).mul (lq.mul la)).mono (k' := 4) (by norm_num) (by norm_num)
    le_rfl
  have t2 := ((Lip.const hS' hS c2).mul (l1.mul la)).mono (k' := 4) (by norm_num) (by norm_num)
    le_rfl
  have t3 := ((Lip.const hS' hS c3).mul hB).mono (k' := 4) (by norm_num) (by norm_num) le_rfl
  have e : ∀ q₁ q₂ q₃ : ℝ, loopQ q₁ q₂ q₃ x y =
      -32 * ((x + y) * (1 - x - y)) * (1 - 2 * x) * (x * y * (1 - x - y) * (q₁ - q₂ + q₃) *
        (denA q₃ q₁ q₂ x y)⁻¹ ^ 2 * (denA q₃ q₁ q₂ x y)⁻¹) -
      32 * (x * (1 - x) * ((x + y) * (1 - x - y))) *
        ((denA q₃ q₁ q₂ x y)⁻¹ * (denA q₃ q₁ q₂ x y)⁻¹) -
      32 * (x * y) * ((1 - 2 * x) * (1 - 2 * y)) *
        ((denA q₃ q₁ q₂ x y)⁻¹ * (denB q₁ q₂ x y)⁻¹) := by
    intro q₁ q₂ q₃
    unfold loopQ
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [e, e]
  refine ((t1.sub t2).sub t3).mono le_rfl (by norm_num) (le_of_eq ?_)
  unfold majQ
  ring

/-- The third integrand, for any bounds `a, b` of the inverses. -/
theorem lip_two {Q₁ Q₂ : ℝ} (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y)
    (ha : (1 + Q₁ ^ 2 * (x * (1 - x - y)) + Q₂ ^ 2 * (y * (1 - x - y)))⁻¹ ≤ a)
    (hb : (denB (Q₁ ^ 2) (Q₂ ^ 2) x y)⁻¹ ≤ b) :
    Lip (loopLip 2) S S' (loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y 2)
      (loopInt (Q₁ ^ 2) (Q₂ ^ 2) S' x y 2) (majQ x y a b) := by
  have hS0 := hS'.trans hS
  have hp : 1 ≤ 1 + Q₁ ^ 2 * (x * (1 - x - y)) + Q₂ ^ 2 * (y * (1 - x - y)) := by
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hB := one_le_denB (sq_nonneg Q₁) (sq_nonneg Q₂) hx.le hy.le hz.le
  have hA : ∀ T, denA T (Q₁ ^ 2) (Q₂ ^ 2) x y =
      1 + Q₁ ^ 2 * (x * (1 - x - y)) + Q₂ ^ 2 * (y * (1 - x - y)) + x * y * T := by
    intro T
    unfold denA
    ring
  have hc : 0 ≤ x * y := by positivity
  refine lip_loopQ (c := x * y) hS' hS hx hy hz (sq_nonneg _) (sq_nonneg _) hS0 (sq_nonneg _)
    (sq_nonneg _) hS' hp hc (hA S) (hA S') ?_ ha ?_
  · rw [show x * y * (1 - x - y) * (Q₁ ^ 2 - Q₂ ^ 2 + S) -
      x * y * (1 - x - y) * (Q₁ ^ 2 - Q₂ ^ 2 + S') = x * y * (S - S') * (1 - x - y) by ring]
    have h0 : 0 ≤ x * y * (S - S') := mul_nonneg hc (sub_nonneg.2 hS)
    rw [abs_of_nonneg (mul_nonneg h0 hz.le)]
    exact mul_le_of_le_one_right h0 (by linarith)
  · have l := (Lip.inv hS' hS (by linarith) hc (hA S) (hA S') (inv_le_one_of_one_le₀ hp)).mul
      (Lip.const (j := b) hS' hS (by rwa [abs_of_pos (inv_pos.2 (by linarith))]))
    exact l.mono (by norm_num) (by norm_num) (one_mul b).le

/-- The fourth integrand; the product of the inverses is bounded through one of the two. -/
theorem lip_three {Q₁ Q₂ : ℝ} (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y)
    (ha : (1 + Q₂ ^ 2 * (x * y) + Q₁ ^ 2 * (x * (1 - x - y)))⁻¹ ≤ a)
    (hb : (1 + Q₂ ^ 2 * (x * y) + Q₁ ^ 2 * (x * (1 - x - y)))⁻¹ ≤ b ∨
      (1 + Q₁ ^ 2 * (x * (1 - x)))⁻¹ ≤ b) :
    Lip (loopLip 3) S S' (loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y 3)
      (loopInt (Q₁ ^ 2) (Q₂ ^ 2) S' x y 3) (majQ x y a b) := by
  have hS0 := hS'.trans hS
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hp : 1 ≤ 1 + Q₂ ^ 2 * (x * y) + Q₁ ^ 2 * (x * (1 - x - y)) := by
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hq : 1 ≤ 1 + Q₁ ^ 2 * (x * (1 - x)) := le_add_of_nonneg_right (by positivity)
  have hA : ∀ T, denA (Q₂ ^ 2) (Q₁ ^ 2) T x y =
      1 + Q₂ ^ 2 * (x * y) + Q₁ ^ 2 * (x * (1 - x - y)) + y * (1 - x - y) * T := by
    intro T
    unfold denA
    ring
  have hB : ∀ T, denB (Q₁ ^ 2) T x y = 1 + Q₁ ^ 2 * (x * (1 - x)) + y * (1 - y) * T := by
    intro T
    unfold denB
    ring
  have hc : 0 ≤ y * (1 - x - y) := by positivity
  have hd : 0 ≤ y * (1 - y) := by positivity
  refine lip_loopQ (c := y * (1 - x - y)) hS' hS hx hy hz (sq_nonneg _) hS0 (sq_nonneg _)
    (sq_nonneg _) hS' (sq_nonneg _) hp hc (hA S) (hA S') ?_ ha ?_
  · rw [show x * y * (1 - x - y) * (Q₁ ^ 2 - S + Q₂ ^ 2) -
      x * y * (1 - x - y) * (Q₁ ^ 2 - S' + Q₂ ^ 2) = -(y * (1 - x - y) * (S - S') * x) by ring]
    have h0 : 0 ≤ y * (1 - x - y) * (S - S') := mul_nonneg hc (sub_nonneg.2 hS)
    rw [abs_neg, abs_of_nonneg (mul_nonneg h0 hx.le)]
    exact mul_le_of_le_one_right h0 (by linarith)
  · rcases hb with hb | hb
    · exact ((Lip.inv hS' hS (by linarith) hc (hA S) (hA S') hb).mul
        (Lip.inv hS' hS (by linarith) hd (hB S) (hB S') (inv_le_one_of_one_le₀ hq))).mono
          (by norm_num) (by norm_num) (mul_one b).le
    · exact ((Lip.inv hS' hS (by linarith) hc (hA S) (hA S') (inv_le_one_of_one_le₀ hp)).mul
        (Lip.inv hS' hS (by linarith) hd (hB S) (hB S') hb)).mono
          (by norm_num) (by norm_num) (one_mul b).le

/-! ### The integrals of the majorants -/

/-- A point of the triangle by the roots of its coordinates. -/
theorem exists_roots {q : ℝ × ℝ} (hq : q ∈ feynTri) : ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧
    √q.1 = u ∧ √q.2 = v ∧ √(1 - q.1 - q.2) = w ∧ q.1 = u ^ 2 ∧ q.2 = v ^ 2 ∧
      1 - u ^ 2 - v ^ 2 = w ^ 2 := by
  have h1 := hq.1
  have h2 := hq.2.1
  have h3 : 0 < 1 - q.1 - q.2 := by linarith [hq.2.2]
  have e1 := Real.sq_sqrt h1.le
  have e2 := Real.sq_sqrt h2.le
  refine ⟨_, _, _, Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2, Real.sqrt_pos.2 h3, rfl, rfl, rfl,
    e1.symm, e2.symm, ?_⟩
  rw [e1, e2, Real.sq_sqrt h3.le]

/-- The third part of the majorant with the weight `1 / √(x y)`. -/
theorem tri_node : HasTri (fun q => 16 * (triMono 1 1 0 q - 4 * triMono 3 3 0 q -
    2 * triMono 3 1 2 q - 2 * triMono 1 3 2 q)) (Real.pi / 6) :=
  ((((tri_1_1_0.sub (tri_3_3_0.const_mul 4)).sub (tri_3_1_2.const_mul 2)).sub
    (tri_1_3_2.const_mul 2)).const_mul 16).congr (fun _ _ => rfl) (by ring)

theorem tri_cap : HasTri (fun q => majQ q.1 q.2 1 1) (62 / 45) := by
  refine (((tri_2_0_2.add tri_0_2_2).const_mul 8).add
    ((((tri_4_2_2.add tri_4_0_4).add (tri_2_4_2.add tri_2_2_4)).const_mul 32).add
      ((((tri_2_2_0.sub (tri_4_4_0.const_mul 4)).sub (tri_4_2_2.const_mul 2)).sub
        (tri_2_4_2.const_mul 2)).const_mul 32))).congr (fun q hq => ?_) (by norm_num)
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, e3, x1, x2, x3⟩ := exists_roots hq
  simp only [triMono, e1, e2, e3, majQ, nodeMaj, zpow_ofNat]
  rw [x1, x2, x3, show 1 - u ^ 2 = v ^ 2 + w ^ 2 by linarith]
  ring

/-- Decay through `x z` in `A` and `x y` in the last term. -/
theorem tri_xz (Q : ℝ) : HasTri (fun q => majQ q.1 q.2 (Q⁻¹ * ((√q.1 * √(1 - q.1 - q.2))⁻¹ / 2))
    (Q⁻¹ * ((√q.1 * √q.2)⁻¹ / 2))) (Q⁻¹ * (109 / 120 * Real.pi)) := by
  refine ((((tri_1_0_1.add tri_n1_2_1).const_mul 4).add
    ((((tri_3_2_1.add tri_3_0_3).add (tri_1_4_1.add tri_1_2_3)).const_mul 16).add
      tri_node)).const_mul Q⁻¹).congr (fun q hq => ?_) (by ring)
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, e3, x1, x2, x3⟩ := exists_roots hq
  simp only [triMono, e1, e2, e3, majQ, nodeMaj, zpow_ofNat, zpow_neg_one]
  rw [x1, x2, x3, show 1 - u ^ 2 = v ^ 2 + w ^ 2 by linarith]
  field_simp
  ring

/-- Decay through `y z` in `A` and `x y` in the last term. -/
theorem tri_yz (Q : ℝ) : HasTri (fun q => majQ q.1 q.2 (Q⁻¹ * ((√q.2 * √(1 - q.1 - q.2))⁻¹ / 2))
    (Q⁻¹ * ((√q.1 * √q.2)⁻¹ / 2))) (Q⁻¹ * (31 / 30 * Real.pi)) := by
  refine ((((tri_2_n1_1.add tri_0_1_1).const_mul 4).add
    ((((tri_4_1_1.add tri_4_n1_3).add (tri_2_3_1.add tri_2_1_3)).const_mul 16).add
      tri_node)).const_mul Q⁻¹).congr (fun q hq => ?_) (by ring)
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, e3, x1, x2, x3⟩ := exists_roots hq
  simp only [triMono, e1, e2, e3, majQ, nodeMaj, zpow_ofNat, zpow_neg_one]
  rw [x1, x2, x3, show 1 - u ^ 2 = v ^ 2 + w ^ 2 by linarith]
  field_simp
  ring

/-- Decay through `x y` everywhere. -/
theorem tri_xy (Q : ℝ) : HasTri (fun q => majQ q.1 q.2 (Q⁻¹ * ((√q.1 * √q.2)⁻¹ / 2))
    (Q⁻¹ * ((√q.1 * √q.2)⁻¹ / 2))) (Q⁻¹ * (6 / 5 * Real.pi)) := by
  refine ((((tri_1_n1_2.add tri_n1_1_2).const_mul 4).add
    ((((tri_3_1_2.add tri_3_n1_4).add (tri_1_3_2.add tri_1_1_4)).const_mul 16).add
      tri_node)).const_mul Q⁻¹).congr (fun q hq => ?_) (by ring)
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, e3, x1, x2, x3⟩ := exists_roots hq
  simp only [triMono, e1, e2, e3, majQ, nodeMaj, zpow_ofNat, zpow_neg_one]
  rw [x1, x2, x3, show 1 - u ^ 2 = v ^ 2 + w ^ 2 by linarith]
  field_simp
  ring

/-! ### The two terms -/

/-- The decay of an inverse through the product `x y`. -/
theorem inv_le_roots {P Q : ℝ} (hQ : 0 < Q) (hx : 0 < x) (hy : 0 < y)
    (h : 1 + Q ^ 2 * (x * y) ≤ P) : P⁻¹ ≤ Q⁻¹ * ((√x * √y)⁻¹ / 2) := by
  refine inv_le_half hQ (mul_pos (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy)) ?_
  rwa [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

theorem decay_const {Q v K : ℝ} (hQ : 0 < Q) (h : v ≤ K) : Q⁻¹ * v ≤ K / Q ^ 1 := by
  rw [pow_one, div_eq_inv_mul]
  gcongr

/-- **Term 3.** -/
theorem partLoopT3 : PartLoopBound 2 := by
  have hpi := Real.pi_lt_d4
  refine partLoop_of (fun Q₁ Q₂ h1 h2 => ?_) (fun Q₁ Q₂ h1 h2 _ => ?_) fun Q₁ Q₂ h1 h2 _ => ?_
  · refine loopBd_of_lip h1 h2 tri_cap (by change _ ≤ (1.52 : ℝ); norm_num)
      fun S S' x y hS' hS hx hy hz => lip_two ((sq_nonneg _).trans hS') hS hx hy hz ?_ ?_
    · refine inv_le_one_of_one_le₀ ?_
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · exact inv_le_one_of_one_le₀ (one_le_denB (sq_nonneg _) (sq_nonneg _) hx.le hy.le hz.le)
  · refine loopBd_of_lip h1 h2 (tri_xz Q₁)
      (decay_const (K := 3.2) h1 (by linarith))
      fun S S' x y hS' hS hx hy hz => lip_two ((sq_nonneg _).trans hS') hS hx hy hz ?_ ?_
    · exact inv_le_roots h1 hx hz (le_add_of_nonneg_right (by positivity))
    · refine inv_le_roots h1 hx hy ?_
      have : 0 ≤ Q₁ ^ 2 * (x * (1 - x - y)) := by positivity
      have hy1 : 0 < 1 - y := by linarith
      have : 0 ≤ Q₂ ^ 2 * (y * (1 - y)) := by positivity
      unfold denB
      linarith
  · refine loopBd_of_lip h1 h2 (tri_yz Q₂)
      (decay_const (K := 3.6) h2 (by linarith))
      fun S S' x y hS' hS hx hy hz => lip_two ((sq_nonneg _).trans hS') hS hx hy hz ?_ ?_
    · refine inv_le_roots h2 hy hz ?_
      have : 0 ≤ Q₁ ^ 2 * (x * (1 - x - y)) := by positivity
      linarith
    · refine inv_le_roots h2 hx hy ?_
      have : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
      have hx1 : 0 < 1 - x := by linarith
      have : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) := by positivity
      unfold denB
      linarith

/-- **Term 4.** -/
theorem partLoopT4 : PartLoopBound 3 := by
  have hpi := Real.pi_lt_d4
  refine partLoop_of (fun Q₁ Q₂ h1 h2 => ?_) (fun Q₁ Q₂ h1 h2 _ => ?_) fun Q₁ Q₂ h1 h2 _ => ?_
  · have hA : ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y →
        (1 + Q₂ ^ 2 * (x * y) + Q₁ ^ 2 * (x * (1 - x - y)))⁻¹ ≤ 1 := by
      intro x y hx hy hz
      refine inv_le_one_of_one_le₀ ?_
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    exact loopBd_of_lip h1 h2 tri_cap (by change _ ≤ (1.52 : ℝ); norm_num)
      fun S S' x y hS' hS hx hy hz => lip_three ((sq_nonneg _).trans hS') hS hx hy hz
        (hA x y hx hy hz) (Or.inl (hA x y hx hy hz))
  · refine loopBd_of_lip h1 h2 (tri_xz Q₁)
      (decay_const (K := 3.2) h1 (by linarith))
      fun S S' x y hS' hS hx hy hz => lip_three ((sq_nonneg _).trans hS') hS hx hy hz ?_
        (Or.inr ?_)
    · refine inv_le_roots h1 hx hz ?_
      have : 0 ≤ Q₂ ^ 2 * (x * y) := by positivity
      linarith
    · refine inv_le_roots h1 hx hy ?_
      have : 0 ≤ Q₁ ^ 2 * (x * (1 - x - y)) := by positivity
      linarith
  · have hA : ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y →
        (1 + Q₂ ^ 2 * (x * y) + Q₁ ^ 2 * (x * (1 - x - y)))⁻¹ ≤ Q₂⁻¹ * ((√x * √y)⁻¹ / 2) :=
      fun x y hx hy hz => inv_le_roots h2 hx hy (le_add_of_nonneg_right (by positivity))
    exact loopBd_of_lip h1 h2 (tri_xy Q₂) (decay_const (K := 4.2) h2 (by linarith))
      fun S S' x y hS' hS hx hy hz => lip_three ((sq_nonneg _).trans hS') hS hx hy hz
        (hA x y hx hy hz) (Or.inl (hA x y hx hy hz))

end QED.TotalProof.Lbl.LoopD

end
