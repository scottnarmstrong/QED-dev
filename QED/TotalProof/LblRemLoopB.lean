/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import QED.TotalProof.LblRemDir
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loop functions of the terms 5 to 8

`PartLoopBound i` for `i = 4, 5, 6, 7`, from the Dirichlet integrals `PartDirichlet`. At a point of the
triangle the integrand is `N / ((p₁ + c₁ S) (p₂ + c₂ S) (p₃ + c₃ S))` as a function of `S = Q₃²`.
It is bounded by `j = |N| / (p₁ p₂ p₃)`, and its difference between `S` and `S' ≤ S` by
`3 (S - S') / S * j`. The functions `j` are bounded by sums of monomials: by `p ≥ 1` for all
momenta, and by `1 + v ≥ 2 √v` for the decay.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl.LoopB

/-! ### One point of the triangle -/

/-- A function of `S` of the form `N / ∏ (pᵢ + cᵢ S)` whose value without the `S` is at most `j`. -/
@[expose] def Frac (f : ℝ → ℝ) (j : ℝ) : Prop :=
  ∃ N p₁ p₂ p₃ c₁ c₂ c₃ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
    (∀ S, f S = N / ((p₁ + c₁ * S) * (p₂ + c₂ * S) * (p₃ + c₃ * S))) ∧
    |N| ≤ j * (p₁ * p₂ * p₃)

theorem Frac.size {f : ℝ → ℝ} {j S : ℝ} (h : Frac f j) (hS : 0 ≤ S) : |f S| ≤ j := by
  obtain ⟨N, p₁, p₂, p₃, c₁, c₂, c₃, h1, h2, h3, k1, k2, k3, hf, hN⟩ := h
  have hp : 0 < p₁ * p₂ * p₃ := by positivity
  have hj : 0 ≤ j := nonneg_of_mul_nonneg_left ((abs_nonneg N).trans hN) hp
  have e1 : p₁ ≤ p₁ + c₁ * S := le_add_of_nonneg_right (by positivity)
  have e2 : p₂ ≤ p₂ + c₂ * S := le_add_of_nonneg_right (by positivity)
  have e3 : p₃ ≤ p₃ + c₃ * S := le_add_of_nonneg_right (by positivity)
  have hd : p₁ * p₂ * p₃ ≤ (p₁ + c₁ * S) * (p₂ + c₂ * S) * (p₃ + c₃ * S) := by gcongr
  rw [hf, abs_div, abs_of_pos (hp.trans_le hd), div_le_iff₀ (hp.trans_le hd)]
  exact hN.trans (mul_le_mul_of_nonneg_left hd hj)

private theorem ratio_bounds {p c S S' : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hS : 0 < S)
    (h0 : 0 ≤ S') (h : S' ≤ S) : 0 ≤ (p + c * S') / (p + c * S) ∧
      (p + c * S') / (p + c * S) ≤ 1 ∧ 1 - (p + c * S') / (p + c * S) ≤ (S - S') / S := by
  have d : 0 < p + c * S := by positivity
  refine ⟨by positivity, (div_le_one d).2 (by gcongr), ?_⟩
  have e : 1 - (p + c * S') / (p + c * S) = c * (S - S') / (p + c * S) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ d hS]
  have := mul_nonneg hp.le (sub_nonneg.2 h)
  linarith

theorem Frac.diff {f : ℝ → ℝ} {j S S' : ℝ} (h : Frac f j) (hS : 0 < S) (h0 : 0 ≤ S')
    (hSS : S' ≤ S) : |f S - f S'| ≤ 3 * ((S - S') / S) * j := by
  have hsz := h.size h0
  obtain ⟨N, p₁, p₂, p₃, c₁, c₂, c₃, h1, h2, h3, k1, k2, k3, hf, hN⟩ := h
  obtain ⟨a1, b1, d1⟩ := ratio_bounds h1 k1 hS h0 hSS
  obtain ⟨a2, b2, d2⟩ := ratio_bounds h2 k2 hS h0 hSS
  obtain ⟨a3, b3, d3⟩ := ratio_bounds h3 k3 hS h0 hSS
  have e : f S - f S' = -(f S' * (1 - (p₁ + c₁ * S') / (p₁ + c₁ * S) *
      ((p₂ + c₂ * S') / (p₂ + c₂ * S)) * ((p₃ + c₃ * S') / (p₃ + c₃ * S)))) := by
    have : p₁ + c₁ * S ≠ 0 := by positivity
    have : p₂ + c₂ * S ≠ 0 := by positivity
    have : p₃ + c₃ * S ≠ 0 := by positivity
    have : p₁ + c₁ * S' ≠ 0 := by positivity
    have : p₂ + c₂ * S' ≠ 0 := by positivity
    have : p₃ + c₃ * S' ≠ 0 := by positivity
    rw [hf, hf]
    field_simp
    ring
  rw [e, abs_neg, abs_mul, mul_comm]
  generalize (p₁ + c₁ * S') / (p₁ + c₁ * S) = r₁ at *
  generalize (p₂ + c₂ * S') / (p₂ + c₂ * S) = r₂ at *
  generalize (p₃ + c₃ * S') / (p₃ + c₃ * S) = r₃ at *
  have g12 : r₁ * r₂ ≤ 1 := (mul_le_of_le_one_left a2 b1).trans b2
  have g : r₁ * r₂ * r₃ ≤ 1 := (mul_le_of_le_one_left a3 g12).trans b3
  have u2 : r₁ * (1 - r₂) ≤ 1 - r₂ := mul_le_of_le_one_left (by linarith) b1
  have u3 : r₁ * r₂ * (1 - r₃) ≤ 1 - r₃ := mul_le_of_le_one_left (by linarith) g12
  have hδ : 0 ≤ (S - S') / S := div_nonneg (sub_nonneg.2 hSS) hS.le
  rw [abs_of_nonneg (sub_nonneg.2 g)]
  exact mul_le_mul (by linarith) hsz (abs_nonneg _) (by positivity)

/-! ### From the integrand to the loop function -/

/-- The loop integrand `i` has a majorant with integral at most `G`. -/
@[expose] def Maj (Q₁ Q₂ : ℝ) (i : Fin 12) (G : ℝ) : Prop :=
  ∃ J : ℝ × ℝ → ℝ, IntegrableOn J feynTri ∧ ∫ p in feynTri, J p ≤ G ∧
    ∀ p ∈ feynTri, Frac (fun S => loopInt (Q₁ ^ 2) (Q₂ ^ 2) S p.1 p.2 i) (J p)

theorem measurable_loopInt_point (s₁ s₂ s₃ : ℝ) (i : Fin 12) :
    Measurable fun p : ℝ × ℝ => loopInt s₁ s₂ s₃ p.1 p.2 i := by
  fin_cases i <;>
    simp only [loopInt, loopP, loopQ, loopR, loopS, loopT, loopU, denA, denB, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

variable {Q₁ Q₂ : ℝ} {i : Fin 12} {G : ℝ}

theorem thirdSq_pos (h1 : 0 < Q₁) (h2 : 0 < Q₂) {t : ℝ} (ht : -1 < t) : 0 < thirdSq Q₁ Q₂ t := by
  unfold thirdSq
  nlinarith [sq_nonneg (Q₁ - Q₂), mul_pos (mul_pos h1 h2) (by linarith : 0 < 1 + t)]

theorem abs_integral_le {f J : ℝ × ℝ → ℝ} (hJ : IntegrableOn J feynTri)
    (h : ∀ p ∈ feynTri, |f p| ≤ J p) : |∫ p in feynTri, f p| ≤ ∫ p in feynTri, J p := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hJ (ae_restrict_of_forall_mem measurableSet_feynTri h)

theorem Maj.integrableOn (h : Maj Q₁ Q₂ i G) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun p : ℝ × ℝ => loopInt (Q₁ ^ 2) (Q₂ ^ 2) S p.1 p.2 i) feynTri := by
  obtain ⟨J, hJ, -, hf⟩ := h
  refine Integrable.mono' hJ (measurable_loopInt_point _ _ _ i).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => (hf p hp).size hS

theorem Maj.loopFun_eq (h : Maj Q₁ Q₂ i G) (h1 : 0 < Q₁) (h2 : 0 < Q₂) {t : ℝ} (ht : -1 < t) :
    loopFun Q₁ Q₂ t i =
      ∫ p in feynTri, loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i :=
  (setIntegral_feynTri (h.integrableOn (thirdSq_pos h1 h2 ht).le)).symm

theorem Maj.size (h : Maj Q₁ Q₂ i G) (h1 : 0 < Q₁) (h2 : 0 < Q₂) {t : ℝ} (ht : -1 < t) :
    |loopFun Q₁ Q₂ t i| ≤ G := by
  rw [h.loopFun_eq h1 h2 ht]
  obtain ⟨J, hJ, hG, hf⟩ := h
  exact (abs_integral_le hJ fun p hp => (hf p hp).size (thirdSq_pos h1 h2 ht).le).trans hG

theorem Maj.diff (h : Maj Q₁ Q₂ i G) (h1 : 0 < Q₁) (h2 : 0 < Q₂) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : |loopFun Q₁ Q₂ t i - loopFun Q₁ Q₂ (-t) i| ≤
      4 * 3 * (Q₁ * Q₂) * t / max Q₁ Q₂ ^ 2 * G := by
  obtain ⟨t0, t1⟩ := ht
  have p1 := thirdSq_pos h1 h2 (by linarith : -1 < t)
  have p2 := thirdSq_pos h1 h2 (by linarith : -1 < -t)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (h.size h1 h2 (by linarith : -1 < t))
  have hqq : 0 < Q₁ * Q₂ * t := by positivity
  have hd : thirdSq Q₁ Q₂ t - thirdSq Q₁ Q₂ (-t) = 4 * (Q₁ * Q₂ * t) := by
    unfold thirdSq
    ring
  have hM : 0 < max Q₁ Q₂ := lt_max_of_lt_left h1
  have hMS : max Q₁ Q₂ ^ 2 ≤ thirdSq Q₁ Q₂ t := by
    unfold thirdSq
    rcases max_choice Q₁ Q₂ with h | h <;> rw [h] <;> nlinarith [sq_nonneg Q₁, sq_nonneg Q₂]
  rw [h.loopFun_eq h1 h2 (by linarith), h.loopFun_eq h1 h2 (by linarith),
    ← integral_sub (h.integrableOn p1.le) (h.integrableOn p2.le)]
  obtain ⟨J, hJ, hG, hf⟩ := h
  have hle : thirdSq Q₁ Q₂ (-t) ≤ thirdSq Q₁ Q₂ t := by linarith
  refine (abs_integral_le (hJ.const_mul
    (3 * ((thirdSq Q₁ Q₂ t - thirdSq Q₁ Q₂ (-t)) / thirdSq Q₁ Q₂ t)))
    fun p hp => (hf p hp).diff p1 p2.le hle).trans ?_
  rw [integral_const_mul, hd]
  calc _ ≤ 3 * (4 * (Q₁ * Q₂ * t) / thirdSq Q₁ Q₂ t) * G := by gcongr
    _ ≤ 3 * (4 * (Q₁ * Q₂ * t) / max Q₁ Q₂ ^ 2) * G := by gcongr
    _ = _ := by ring

/-- The two conclusions of `PartLoopBound` from a majorant at small and one at large momenta. -/
theorem partLoop_of_maj (hl : loopLip i = 3) (hp : loopPow i = 3)
    (h0 : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Maj Q₁ Q₂ i (loopCap i))
    (hone : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Maj Q₁ Q₂ i (loopDecOne i / Q₁ ^ 3))
    (htwo : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Maj Q₁ Q₂ i (loopDecTwo i / Q₂ ^ 3)) :
    PartLoopBound i := by
  intro Q₁ Q₂ h1 h2
  have hd : Maj Q₁ Q₂ i ((if Q₁ ≤ Q₂ then loopDecTwo i else loopDecOne i) / max Q₁ Q₂ ^ 3) := by
    split_ifs with h
    · rw [max_eq_right h]
      exact htwo Q₁ Q₂ h1 h2
    · rw [max_eq_left (not_le.1 h).le]
      exact hone Q₁ Q₂ h1 h2
  have hc := h0 Q₁ Q₂ h1 h2
  rw [loopMaj, capDecay, hl, hp]
  refine ⟨fun t ht => le_min (hc.size h1 h2 ht.1) (hd.size h1 h2 ht.1), fun t ht => ?_⟩
  have ht0 := ht.1
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (hc.diff h1 h2 ht) (hd.diff h1 h2 ht)

/-! ### Dirichlet integrals -/

/-- A monomial on the triangle. -/
@[expose] noncomputable def mon (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c

theorem gamma_one' : Real.Gamma (0 + 1) = 1 := by rw [zero_add, Real.Gamma_one]
theorem gamma_two' : Real.Gamma (1 + 1) = 1 := by
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
theorem gamma_three' : Real.Gamma (2 + 1) = 2 := by
  rw [Real.Gamma_add_one two_ne_zero, ← one_add_one_eq_two, gamma_two', mul_one]
theorem gamma_neg_half' : Real.Gamma (-1 / 2 + 1) = √Real.pi := by
  rw [← Real.Gamma_one_half_eq]
  norm_num
theorem gamma_half' : Real.Gamma (1 / 2 + 1) = √Real.pi / 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring
theorem gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]
theorem gamma_five : Real.Gamma 5 = 24 := by
  rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]
theorem gamma_eight : Real.Gamma 8 = 5040 := by
  rw [show (8 : ℝ) = (7 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem integral_mon (hD : PartDirichlet) {a b c d g : ℝ} (ha : -1 < a) (hb : -1 < b)
    (hc : -1 < c) (hd : a + b + c + 3 = d)
    (hg : Real.Gamma (a + 1) * Real.Gamma (b + 1) * Real.Gamma (c + 1) / Real.Gamma d = g) :
    IntegrableOn (mon a b c) feynTri ∧ ∫ p in feynTri, mon a b c p = g := by
  obtain ⟨h1, h2⟩ := hD a b c ha hb hc
  exact ⟨h1, by rw [← hg, ← hd]; exact h2⟩

theorem maj_of_mon {f f' : ℝ × ℝ → ℝ} {I I' k : ℝ}
    (hf : IntegrableOn f feynTri ∧ ∫ p in feynTri, f p = I)
    (hf' : IntegrableOn f' feynTri ∧ ∫ p in feynTri, f' p = I') (hG : k * (I + I') ≤ G)
    (h : ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y →
      Frac (fun S => loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y i) (k * (f (x, y) + f' (x, y)))) :
    Maj Q₁ Q₂ i G := by
  refine ⟨fun p => k * (f p + f' p), (hf.1.add hf'.1).const_mul k, ?_, ?_⟩
  · rwa [integral_const_mul, integral_add hf.1 hf'.1, hf.2, hf'.2]
  · rintro ⟨x, y⟩ ⟨hx, hy, hs⟩
    exact h x y hx hy (by simp only at hs; linarith)

theorem zero_mon : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℝ)) feynTri ∧
    ∫ _ in feynTri, (0 : ℝ) = 0 := ⟨integrableOn_zero, by simp⟩

/-! ### Monomials at a point -/

section point

variable {x y z q p u : ℝ}

theorem rpow_half : ∀ x : ℝ, x ^ (1 / 2 : ℝ) = √x := fun x => (Real.sqrt_eq_rpow x).symm

theorem rpow_neg_half (hx : 0 < x) : x ^ (-1 / 2 : ℝ) = (√x)⁻¹ := by
  rw [neg_div, Real.rpow_neg hx.le, rpow_half]

theorem two_mul_le (hu : 0 ≤ u) (hp : 1 + q ^ 2 * u ≤ p) : 2 * (q * √u) ≤ p := by
  have := Real.sq_sqrt hu
  nlinarith [sq_nonneg (q * √u - 1)]

theorem cube_le (hq : 0 < q) (hu : 0 ≤ u) (hp : 1 + q ^ 2 * u ≤ p) :
    8 * q ^ 3 * (u * √u) ≤ p * p * p := by
  have h := two_mul_le hu hp
  have h0 : 0 ≤ 2 * (q * √u) := by positivity
  calc _ = 2 * (q * √u) * (2 * (q * √u)) * (2 * (q * √u)) := by
        linear_combination (-8 * q ^ 3 * √u) * Real.sq_sqrt hu
    _ ≤ _ := by
        have hp0 : 0 ≤ p := h0.trans h
        gcongr

theorem square_le (hq : 0 < q) (hu : 0 ≤ u) (hp : 1 + q ^ 2 * u ≤ p) :
    2 * q ^ 3 * (u * √u) ≤ p * p := by
  have h := two_mul_le hu hp
  have h0 : 0 ≤ 2 * (q * √u) := by positivity
  have h1 : 0 ≤ q ^ 2 * u := by positivity
  calc _ = 2 * (q * √u) * (q ^ 2 * u) := by ring
    _ ≤ _ := mul_le_mul h (by linarith) h1 (h0.trans h)

theorem mon_xy (hx : 0 < x) (hy : 0 < y) :
    (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * z ^ (1 : ℝ) +
      x ^ (-1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * z ^ (2 : ℝ)) * (x * y * √(x * y)) =
        x * y ^ 2 * z * (x + z) := by
  rw [rpow_half, rpow_half, rpow_neg_half hx, Real.rpow_one, Real.rpow_two, Real.sqrt_mul hx.le]
  have a := Real.sq_sqrt hx.le
  have b := Real.sq_sqrt hy.le
  have := Real.sqrt_pos.2 hx
  generalize √x = r at *
  generalize √y = s at *
  subst a b
  field_simp

theorem mon_yz (hy : 0 < y) (hz : 0 < z) :
    (x ^ (2 : ℝ) * y ^ (1 / 2 : ℝ) * z ^ (-1 / 2 : ℝ) +
      x ^ (1 : ℝ) * y ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ)) * (y * z * √(y * z)) =
        x * y ^ 2 * z * (x + z) := by
  rw [rpow_half, rpow_half, rpow_neg_half hz, Real.rpow_one, Real.rpow_two, Real.sqrt_mul hy.le]
  have a := Real.sq_sqrt hy.le
  have b := Real.sq_sqrt hz.le
  have := Real.sqrt_pos.2 hz
  generalize √y = r at *
  generalize √z = s at *
  subst a b
  field_simp

theorem mon_xz (hx : 0 < x) (hz : 0 < z) :
    (x ^ (1 / 2 : ℝ) * y ^ (2 : ℝ) * z ^ (-1 / 2 : ℝ) +
      x ^ (-1 / 2 : ℝ) * y ^ (2 : ℝ) * z ^ (1 / 2 : ℝ)) * (x * z * √(x * z)) =
        x * y ^ 2 * z * (x + z) := by
  rw [rpow_half, rpow_half, rpow_neg_half hx, rpow_neg_half hz, Real.rpow_two,
    Real.sqrt_mul hx.le]
  have a := Real.sq_sqrt hx.le
  have b := Real.sq_sqrt hz.le
  have := Real.sqrt_pos.2 hx
  have := Real.sqrt_pos.2 hz
  generalize √x = r at *
  generalize √z = s at *
  subst a b
  field_simp

end point

/-! ### The terms 5, 6, 7 -/

/-- The representation of `loopR` at a point, `p + c S` being its denominator. -/
theorem frac_loopR {f : ℝ → ℝ} {x y p c j : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (hp : 0 < p) (hc : 0 ≤ c)
    (hf : ∀ S, f S = -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) / (p + c * S) ^ 3)
    (hj : 64 * (x * y ^ 2 * (1 - x - y) * (x + (1 - x - y))) ≤ j * (p * p * p)) : Frac f j := by
  refine ⟨-64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y), p, p, p, c, c, c, hp, hp, hp,
    hc, hc, hc, fun S => by rw [hf S, pow_three'], ?_⟩
  refine le_trans ?_ hj
  have e : -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) =
      64 * (x * y ^ 2 * (1 - x - y) * (x + (1 - x - y))) * (-(1 - 2 * x)) := by ring
  rw [e]
  exact abs_mul_le_of_abs_le_one (by positivity)
    (by rw [abs_neg]; exact abs_one_sub_two_mul_le hx.le (by linarith))

/-- The common majorant at small momenta. -/
theorem maj_cap_loopR (hD : PartDirichlet) (i : Fin 12) (p c : ℝ → ℝ → ℝ)
    (h : ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y → 1 ≤ p x y ∧ 0 ≤ c x y ∧
      ∀ S, loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y i =
        -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) / (p x y + c x y * S) ^ 3) :
    Maj Q₁ Q₂ i 0.112 := by
  refine maj_of_mon (k := 64)
    (integral_mon hD (a := 2) (b := 2) (c := 1) (d := 8) (g := 4 / 5040) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [gamma_three', gamma_two', gamma_eight]; norm_num))
    (integral_mon hD (a := 1) (b := 2) (c := 2) (d := 8) (g := 4 / 5040) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [gamma_three', gamma_two', gamma_eight]; norm_num)) (by norm_num) ?_
  intro x y hx hy hz
  obtain ⟨hp, hc, hf⟩ := h x y hx hy hz
  refine frac_loopR hx hy hz (by linarith) hc hf ?_
  have h1 : 1 ≤ p x y * p x y * p x y :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hp) hp
  simp only [mon, Real.rpow_two, Real.rpow_one]
  refine le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) h1)

/-- The three kinds of decay: `u` is the product of two Feynman parameters. -/
theorem maj_dec_loopR {f f' : ℝ × ℝ → ℝ} {I I' Q K : ℝ} (hQ : 0 < Q) (i : Fin 12)
    (p c u : ℝ → ℝ → ℝ) (hf : IntegrableOn f feynTri ∧ ∫ p in feynTri, f p = I)
    (hf' : IntegrableOn f' feynTri ∧ ∫ p in feynTri, f' p = I') (hK : 8 * (I + I') ≤ K)
    (h : ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y → 0 ≤ u x y ∧ 0 ≤ f (x, y) + f' (x, y) ∧
      1 + Q ^ 2 * u x y ≤ p x y ∧ 0 ≤ c x y ∧
      (f (x, y) + f' (x, y)) * (u x y * √(u x y)) =
        x * y ^ 2 * (1 - x - y) * (x + (1 - x - y)) ∧
      ∀ S, loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y i =
        -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) / (p x y + c x y * S) ^ 3) :
    Maj Q₁ Q₂ i (K / Q ^ 3) := by
  refine maj_of_mon (k := 8 / Q ^ 3) hf hf' ?_ ?_
  · calc _ = 8 * (I + I') / Q ^ 3 := by ring
      _ ≤ _ := by gcongr
  · intro x y hx hy hz
    obtain ⟨hu, hm, hp, hc, he, hl⟩ := h x y hx hy hz
    have h0 : 0 ≤ Q ^ 2 * u x y := by positivity
    refine frac_loopR hx hy hz (by linarith) hc hl ?_
    rw [← he]
    calc _ = 8 / Q ^ 3 * (f (x, y) + f' (x, y)) * (8 * Q ^ 3 * (u x y * √(u x y))) := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cube_le hQ hu hp) (by positivity)

section dirichlet

variable (hD : PartDirichlet)
include hD

private theorem dir_h_h_1 : IntegrableOn (mon (1 / 2) (1 / 2) 1) feynTri ∧
    ∫ p in feynTri, mon (1 / 2) (1 / 2) 1 p = Real.pi / 96 :=
  integral_mon hD (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_two', gamma_five]
    linear_combination (1 / 96) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_n_h_2 : IntegrableOn (mon (-1 / 2) (1 / 2) 2) feynTri ∧
    ∫ p in feynTri, mon (-1 / 2) (1 / 2) 2 p = Real.pi / 24 :=
  integral_mon hD (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_neg_half', gamma_three', gamma_five]
    linear_combination (1 / 24) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_2_h_n : IntegrableOn (mon 2 (1 / 2) (-1 / 2)) feynTri ∧
    ∫ p in feynTri, mon 2 (1 / 2) (-1 / 2) p = Real.pi / 24 :=
  integral_mon hD (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_neg_half', gamma_three', gamma_five]
    linear_combination (1 / 24) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_1_h_h : IntegrableOn (mon 1 (1 / 2) (1 / 2)) feynTri ∧
    ∫ p in feynTri, mon 1 (1 / 2) (1 / 2) p = Real.pi / 96 :=
  integral_mon hD (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_two', gamma_five]
    linear_combination (1 / 96) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_h_2_n : IntegrableOn (mon (1 / 2) 2 (-1 / 2)) feynTri ∧
    ∫ p in feynTri, mon (1 / 2) 2 (-1 / 2) p = Real.pi / 24 :=
  integral_mon hD (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_neg_half', gamma_three', gamma_five]
    linear_combination (1 / 24) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_n_2_h : IntegrableOn (mon (-1 / 2) 2 (1 / 2)) feynTri ∧
    ∫ p in feynTri, mon (-1 / 2) 2 (1 / 2) p = Real.pi / 24 :=
  integral_mon hD (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_neg_half', gamma_three', gamma_five]
    linear_combination (1 / 24) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_h_h_0 : IntegrableOn (mon (1 / 2) (1 / 2) 0) feynTri ∧
    ∫ p in feynTri, mon (1 / 2) (1 / 2) 0 p = Real.pi / 24 :=
  integral_mon hD (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_one', gamma_four]
    linear_combination (1 / 24) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_1_h_n : IntegrableOn (mon 1 (1 / 2) (-1 / 2)) feynTri ∧
    ∫ p in feynTri, mon 1 (1 / 2) (-1 / 2) p = Real.pi / 12 :=
  integral_mon hD (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    rw [gamma_half', gamma_neg_half', gamma_two', gamma_four]
    linear_combination (1 / 12) * Real.sq_sqrt Real.pi_pos.le)

private theorem dir_2_2_0 : IntegrableOn (mon 2 2 0) feynTri ∧
    ∫ p in feynTri, mon 2 2 0 p = 4 / 720 :=
  integral_mon hD (d := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    have : Real.Gamma 7 = 720 := by
      rw [show (7 : ℝ) = (6 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [gamma_three', gamma_one', this]
    norm_num)

/-- **Term 5.** -/
theorem partLoop_four : PartLoopBound 4 := by
  have hpi := Real.pi_lt_d4
  have hl : ∀ Q₁ Q₂ S x y : ℝ, loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y 4 =
      -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) /
        ((1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y))) + x * (1 - x - y) * S) ^ 3 := by
    intro Q₁ Q₂ S x y
    change loopR _ _ _ _ _ = _
    unfold loopR denA
    ring_nf
  refine partLoop_of_maj rfl rfl (fun Q₁ Q₂ h1 h2 => ?_) (fun Q₁ Q₂ h1 h2 => ?_)
    fun Q₁ Q₂ h1 h2 => ?_
  · refine maj_cap_loopR hD 4 _ _ fun x y hx hy hz => ⟨?_, ?_, fun S => hl Q₁ Q₂ S x y⟩
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · positivity
  · refine maj_dec_loopR h1 4 _ _ (fun x y => x * y) (dir_h_h_1 hD) (dir_n_h_2 hD)
      (by change _ ≤ (1.45 : ℝ); linarith) fun x y hx hy hz =>
        ⟨by positivity, by unfold mon; positivity, ?_, ?_, mon_xy hx hy, fun S => hl Q₁ Q₂ S x y⟩
    · exact le_add_of_nonneg_right (by positivity)
    · positivity
  · refine maj_dec_loopR h2 4 _ _ (fun x y => y * (1 - x - y)) (dir_2_h_n hD) (dir_1_h_h hD)
      (by change _ ≤ (1.45 : ℝ); linarith) fun x y hx hy hz =>
        ⟨by positivity, by unfold mon; positivity, ?_, ?_, mon_yz hy hz, fun S => hl Q₁ Q₂ S x y⟩
    · have : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
      linarith
    · positivity

/-- **Term 6.** -/
theorem partLoop_five : PartLoopBound 5 := by
  have hpi := Real.pi_lt_d4
  have hl : ∀ Q₁ Q₂ S x y : ℝ, loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y 5 =
      -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) /
        ((1 + Q₂ ^ 2 * (x * (1 - x - y)) + Q₁ ^ 2 * (y * (1 - x - y))) + x * y * S) ^ 3 := by
    intro Q₁ Q₂ S x y
    change loopR _ _ _ _ _ = _
    unfold loopR denA
    ring_nf
  refine partLoop_of_maj rfl rfl (fun Q₁ Q₂ h1 h2 => ?_) (fun Q₁ Q₂ h1 h2 => ?_)
    fun Q₁ Q₂ h1 h2 => ?_
  · refine maj_cap_loopR hD 5 _ _ fun x y hx hy hz => ⟨?_, ?_, fun S => hl Q₁ Q₂ S x y⟩
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · positivity
  · refine maj_dec_loopR h1 5 _ _ (fun x y => y * (1 - x - y)) (dir_2_h_n hD) (dir_1_h_h hD)
      (by change _ ≤ (1.45 : ℝ); linarith) fun x y hx hy hz =>
        ⟨by positivity, by unfold mon; positivity, ?_, ?_, mon_yz hy hz, fun S => hl Q₁ Q₂ S x y⟩
    · have : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
      linarith
    · positivity
  · refine maj_dec_loopR h2 5 _ _ (fun x y => x * (1 - x - y)) (dir_h_2_n hD) (dir_n_2_h hD)
      (by change _ ≤ (2.3 : ℝ); linarith) fun x y hx hy hz =>
        ⟨by positivity, by unfold mon; positivity, ?_, ?_, mon_xz hx hz, fun S => hl Q₁ Q₂ S x y⟩
    · exact le_add_of_nonneg_right (by positivity)
    · positivity

/-- **Term 7.** -/
theorem partLoop_six : PartLoopBound 6 := by
  have hpi := Real.pi_lt_d4
  have hl : ∀ Q₁ Q₂ S x y : ℝ, loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y 6 =
      -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) /
        ((1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (x * (1 - x - y))) + y * (1 - x - y) * S) ^ 3 := by
    intro Q₁ Q₂ S x y
    change loopR _ _ _ _ _ = _
    unfold loopR denA
    ring_nf
  refine partLoop_of_maj rfl rfl (fun Q₁ Q₂ h1 h2 => ?_) (fun Q₁ Q₂ h1 h2 => ?_)
    fun Q₁ Q₂ h1 h2 => ?_
  · refine maj_cap_loopR hD 6 _ _ fun x y hx hy hz => ⟨?_, ?_, fun S => hl Q₁ Q₂ S x y⟩
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · positivity
  · refine maj_dec_loopR h1 6 _ _ (fun x y => x * y) (dir_h_h_1 hD) (dir_n_h_2 hD)
      (by change _ ≤ (1.45 : ℝ); linarith) fun x y hx hy hz =>
        ⟨by positivity, by unfold mon; positivity, ?_, ?_, mon_xy hx hy, fun S => hl Q₁ Q₂ S x y⟩
    · exact le_add_of_nonneg_right (by positivity)
    · positivity
  · refine maj_dec_loopR h2 6 _ _ (fun x y => x * (1 - x - y)) (dir_h_2_n hD) (dir_n_2_h hD)
      (by change _ ≤ (2.3 : ℝ); linarith) fun x y hx hy hz =>
        ⟨by positivity, by unfold mon; positivity, ?_, ?_, mon_xz hx hz, fun S => hl Q₁ Q₂ S x y⟩
    · have : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
      linarith
    · positivity

/-! ### The term 8 -/

omit hD in
theorem frac_seven {Q₁ Q₂ x y j : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (hj : 32 * (x ^ 2 * y ^ 2) ≤ j * ((1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y))) *
      (1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y))) * (1 + Q₂ ^ 2 * (y * (1 - y))))) :
    Frac (fun S => loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y 7) j := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨-32 * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y), _, _, _, x * (1 - x - y),
    x * (1 - x - y), x * (1 - x), ?_, ?_, ?_, ?_, ?_, ?_, fun S => ?_, le_trans ?_ hj⟩
  any_goals positivity
  · change loopS _ _ _ _ _ = _
    unfold loopS denA denB
    ring_nf
  · have e : -32 * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y) =
        32 * (x ^ 2 * y ^ 2) * -((1 - 2 * x) * (1 - 2 * y)) := by ring
    rw [e]
    exact abs_mul_le_of_abs_le_one (by positivity)
      (by rw [abs_neg]; exact abs_node_le hx.le hy.le hz.le)

/-- **Term 8.** -/
theorem partLoop_seven : PartLoopBound 7 := by
  have hpi := Real.pi_lt_d4
  refine partLoop_of_maj rfl rfl (fun Q₁ Q₂ h1 h2 => ?_) (fun Q₁ Q₂ h1 h2 => ?_)
    fun Q₁ Q₂ h1 h2 => ?_
  · refine maj_of_mon (k := 32) (dir_2_2_0 hD) zero_mon
      (by change _ ≤ (0.2 : ℝ); norm_num) fun x y hx hy hz => frac_seven hx hy hz ?_
    have hy1 : 0 < 1 - y := by linarith
    simp only [mon, Real.rpow_two, Real.rpow_zero, mul_one, add_zero]
    refine le_mul_of_one_le_right (by positivity) ?_
    have a : 1 ≤ 1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y)) := by
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have b : 1 ≤ 1 + Q₂ ^ 2 * (y * (1 - y)) := le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a a) b
  · refine maj_of_mon (k := 16 / Q₁ ^ 3) (dir_h_h_0 hD) zero_mon ?_
      fun x y hx hy hz => frac_seven hx hy hz ?_
    · change _ ≤ (2.3 : ℝ) / Q₁ ^ 3
      rw [div_mul_eq_mul_div]
      gcongr
      linarith
    have hy1 : 0 < 1 - y := by linarith
    have hu : 0 ≤ x * y := by positivity
    have a : 1 + Q₁ ^ 2 * (x * y) ≤ 1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y)) :=
      le_add_of_nonneg_right (by positivity)
    have b : 1 ≤ 1 + Q₂ ^ 2 * (y * (1 - y)) := le_add_of_nonneg_right (by positivity)
    have e : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * √(x * y) = x * y := by
      rw [rpow_half, rpow_half, ← Real.sqrt_mul hx.le, Real.mul_self_sqrt hu]
    simp only [mon, Real.rpow_zero, mul_one, add_zero]
    calc 32 * (x ^ 2 * y ^ 2) = 16 / Q₁ ^ 3 * (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) *
          (2 * Q₁ ^ 3 * (x * y * √(x * y)) * 1) := by
          have c : 16 / Q₁ ^ 3 * (2 * Q₁ ^ 3) = 32 := by
            field_simp
            norm_num
          linear_combination (-(x * y) * (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * √(x * y))) * c -
            32 * (x * y) * e
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (square_le h1 hu a) b zero_le_one (mul_self_nonneg _)
  · refine maj_of_mon (k := 16 / Q₂ ^ 3) (dir_1_h_n hD) zero_mon ?_
      fun x y hx hy hz => frac_seven hx hy hz ?_
    · change _ ≤ (4.6 : ℝ) / Q₂ ^ 3
      rw [div_mul_eq_mul_div]
      gcongr
      linarith
    have hy1 : 0 < 1 - y := by linarith
    have hu : 0 ≤ y * (1 - x - y) := by positivity
    have a : 1 + Q₂ ^ 2 * (y * (1 - x - y)) ≤
        1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y)) := by
      have : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
      linarith
    have a1 : 1 ≤ 1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y)) :=
      le_trans (le_add_of_nonneg_right (by positivity)) a
    have b : Q₂ ^ 2 * (y * x) ≤ 1 + Q₂ ^ 2 * (y * (1 - y)) := by
      have : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
      linarith
    have hz' := Real.sqrt_pos.2 hz
    have e : y ^ (1 / 2 : ℝ) * (1 - x - y) ^ (-1 / 2 : ℝ) * √(y * (1 - x - y)) = y := by
      rw [rpow_half, rpow_neg_half hz, Real.sqrt_mul hy.le]
      field_simp
      exact Real.sq_sqrt hy.le
    simp only [mon, Real.rpow_one, add_zero]
    calc 32 * (x ^ 2 * y ^ 2) = 16 / Q₂ ^ 3 * (x * y ^ (1 / 2 : ℝ) *
          (1 - x - y) ^ (-1 / 2 : ℝ)) *
          (2 * (Q₂ * √(y * (1 - x - y))) * 1 * (Q₂ ^ 2 * (y * x))) := by
          have c : 16 / Q₂ ^ 3 * (2 * Q₂ ^ 3) = 32 := by
            field_simp
            norm_num
          linear_combination (-(x ^ 2 * y) * (y ^ (1 / 2 : ℝ) * (1 - x - y) ^ (-1 / 2 : ℝ) *
            √(y * (1 - x - y)))) * c - 32 * (x ^ 2 * y) * e
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (mul_le_mul (two_mul_le hu a) a1 zero_le_one (by linarith)) b
            (by positivity) (mul_self_nonneg _)

end dirichlet

/-! ### Without the hypothesis -/

/-- **Term 5**, unconditional. -/
theorem partLoopT5 : PartLoopBound 4 := partLoop_four partDirichlet

/-- **Term 6**, unconditional. -/
theorem partLoopT6 : PartLoopBound 5 := partLoop_five partDirichlet

/-- **Term 7**, unconditional. -/
theorem partLoopT7 : PartLoopBound 6 := partLoop_six partDirichlet

/-- **Term 8**, unconditional. -/
theorem partLoopT8 : PartLoopBound 7 := partLoop_seven partDirichlet

end QED.TotalProof.Lbl.LoopB

end
