/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import QED.TotalProof.LblRemDir
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The loop functions of the terms 9 to 12

`partLoop_eight`, …, `partLoop_eleven` prove `PartLoopBound i` for `i = 8, 9, 10, 11` with the
Dirichlet integrals `partDirichlet`.

* Size. The integrand is bounded in absolute value by a sum of monomials in `√x, √y, √(1 - x - y)`:
  either all denominators are `≥ 1`, or the needed ones are estimated by `1 + u² ≥ 2 u`. For
  `i = 10` and `Q₁ ≤ Q₂` there are two regions: for `Q₁ ≥ 0.55 Q₂` the decay in `Q₁` is used, for
  `Q₁ ≤ 0.55 Q₂` the lower bound `Q₃² ≥ (0.45 Q₂)²`.
* Difference. Every integrand is a constant times products of three factors `(p + q S)⁻¹`, so it
  changes between `S' ≤ S` by at most `3 (S - S') / S` times its absolute value at `S'`
  (`loopInt_lip`), and `S = Q₃² ≥ max(Q₁, Q₂)²` for `t ≥ 0`. The bound of the size at `S'`, which
  is a bound of the integral of the absolute value, finishes the proof.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### Integrals of monomials -/

/-- An integrable function on the triangle with a known integral. -/
private def HasInt (G : ℝ × ℝ → ℝ) (v : ℝ) : Prop :=
  IntegrableOn G feynTri ∧ ∫ p in feynTri, G p = v

private theorem HasInt.add {G H : ℝ × ℝ → ℝ} {v w : ℝ} (hG : HasInt G v) (hH : HasInt H w) :
    HasInt (fun p => G p + H p) (v + w) :=
  ⟨hG.1.add hH.1, by rw [integral_add hG.1 hH.1, hG.2, hH.2]⟩

private theorem HasInt.mul {G : ℝ × ℝ → ℝ} {v : ℝ} (c : ℝ) (hG : HasInt G v) :
    HasInt (fun p => c * G p) (c * v) :=
  ⟨hG.1.const_mul c, by rw [integral_const_mul, hG.2]⟩

/-- The monomial with half-integer exponents `(a - 1)/2, (b - 1)/2, (c - 1)/2`. -/
private noncomputable def mono (a b c : ℕ) (p : ℝ × ℝ) : ℝ :=
  (√p.1 ^ a * √p.2 ^ b * √(1 - p.1 - p.2) ^ c) / (√p.1 * √p.2 * √(1 - p.1 - p.2))

/-- The values `Γ((n + 1)/2)`. -/
private noncomputable def halfGamma (n : ℕ) : ℝ := Real.Gamma (((n : ℝ) + 1) / 2)

private theorem hasInt_mono (hD : PartDirichlet) (a b c m : ℕ) (hm : a + b + c + 1 = 2 * m) :
    HasInt (mono a b c) (halfGamma a * halfGamma b * halfGamma c / m.factorial) := by
  have hg : ∀ n : ℕ, (-1 : ℝ) < ((n : ℝ) - 1) / 2 := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h := hD _ _ _ (hg a) (hg b) (hg c)
  have pw : ∀ (u : ℝ) (n : ℕ), 0 < u → u ^ (((n : ℝ) - 1) / 2) = √u ^ n / √u := fun u n hu => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_sub hu]
    congr 1
    ring
  have e : EqOn (fun p : ℝ × ℝ => p.1 ^ (((a : ℝ) - 1) / 2) * p.2 ^ (((b : ℝ) - 1) / 2) *
      (1 - p.1 - p.2) ^ (((c : ℝ) - 1) / 2)) (mono a b c) feynTri := by
    rintro p ⟨hx, hy, hs⟩
    have hz : 0 < 1 - p.1 - p.2 := by linarith
    simp only [mono, pw _ _ hx, pw _ _ hy, pw _ _ hz]
    have := Real.sqrt_pos.2 hx
    have := Real.sqrt_pos.2 hy
    have := Real.sqrt_pos.2 hz
    field_simp
  refine ⟨h.1.congr_fun e measurableSet_feynTri, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_feynTri e, h.2]
  have hm' : (a : ℝ) + b + c + 1 = 2 * m := by exact_mod_cast hm
  have g : ∀ n : ℕ, Real.Gamma (((n : ℝ) - 1) / 2 + 1) = halfGamma n := fun n => by
    rw [halfGamma]
    congr 1
    ring
  rw [g, g, g, ← Real.Gamma_nat_eq_factorial]
  congr 2
  linarith

private theorem halfGamma_zero : halfGamma 0 = √Real.pi := by
  rw [halfGamma, ← Real.Gamma_one_half_eq]
  norm_num

private theorem halfGamma_one : halfGamma 1 = 1 := by
  rw [halfGamma, ← Real.Gamma_one]
  norm_num

private theorem halfGamma_step (n : ℕ) : halfGamma (n + 2) = (n + 1) / 2 * halfGamma n := by
  have h : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
  rw [halfGamma, halfGamma, ← Real.Gamma_add_one h]
  congr 1
  push_cast
  ring

private theorem halfGamma_two : halfGamma 2 = √Real.pi / 2 := by
  rw [halfGamma_step 0, halfGamma_zero]
  push_cast
  ring

private theorem halfGamma_three : halfGamma 3 = 1 := by
  rw [halfGamma_step 1, halfGamma_one]
  norm_num

private theorem halfGamma_four : halfGamma 4 = 3 * √Real.pi / 4 := by
  rw [halfGamma_step 2, halfGamma_two]
  push_cast
  ring

private theorem halfGamma_five : halfGamma 5 = 2 := by
  rw [halfGamma_step 3, halfGamma_three]
  norm_num

/-! ### The change with the third momentum -/

section lip

variable {A A' B B' d K : ℝ}

private theorem ratio_bound (hA' : 0 < A') (hA : A' ≤ A) (hd : A - A' ≤ d * A) :
    0 < A' / A ∧ A' / A ≤ 1 ∧ 1 - A' / A ≤ d := by
  have h0 : 0 < A := hA'.trans_le hA
  refine ⟨by positivity, (div_le_one h0).2 hA, ?_⟩
  rw [one_sub_div h0.ne', div_le_iff₀ h0]
  exact hd

private theorem triple_bound {u v w : ℝ} (hu : 0 < u ∧ u ≤ 1 ∧ 1 - u ≤ d)
    (hv : 0 < v ∧ v ≤ 1 ∧ 1 - v ≤ d) (hw : 0 < w ∧ w ≤ 1 ∧ 1 - w ≤ d) :
    0 ≤ 1 - u * v * w ∧ 1 - u * v * w ≤ 3 * d := by
  obtain ⟨u0, u1, ud⟩ := hu
  obtain ⟨v0, v1, vd⟩ := hv
  obtain ⟨w0, w1, wd⟩ := hw
  have a1 : u * v ≤ 1 := by nlinarith
  have a2 : 1 - u * v ≤ (1 - u) + (1 - v) := by nlinarith
  have a0 : 0 < u * v := mul_pos u0 v0
  exact ⟨by nlinarith, by nlinarith⟩

private theorem lip_of_ratio {F F' θ : ℝ} (h : F = F' * θ) (h0 : 0 ≤ 1 - θ) (h1 : 1 - θ ≤ 3 * d) :
    |F - F'| ≤ 3 * d * |F'| := by
  rw [h, show F' * θ - F' = -(F' * (1 - θ)) by ring, abs_neg, abs_mul, abs_of_nonneg h0, mul_comm]
  gcongr

private theorem lip_mul (hA' : 0 < A') (hA : A' ≤ A) (hdA : A - A' ≤ d * A) (hB' : 0 < B')
    (hB : B' ≤ B) (hdB : B - B' ≤ d * B) :
    |K / (A ^ 2 * B) - K / (A' ^ 2 * B')| ≤ 3 * d * |K / (A' ^ 2 * B')| := by
  have a := ratio_bound hA' hA hdA
  have b := ratio_bound hB' hB hdB
  have h := triple_bound a a b
  have : 0 < A := hA'.trans_le hA
  have : 0 < B := hB'.trans_le hB
  exact lip_of_ratio (by field_simp) h.1 h.2

private theorem lip_cube (hA' : 0 < A') (hA : A' ≤ A) (hdA : A - A' ≤ d * A) :
    |K / A ^ 3 - K / A' ^ 3| ≤ 3 * d * |K / A' ^ 3| := by
  have h := lip_mul (K := K) hA' hA hdA hA' hA hdA
  simpa only [← pow_succ] using h

private theorem lip_two (hA' : 0 < A') (hA : A' ≤ A) (hdA : A - A' ≤ d * A) (hB' : 0 < B')
    (hB : B' ≤ B) (hdB : B - B' ≤ d * B) :
    |K / (A * B) * (1 / A + 1 / B) - K / (A' * B') * (1 / A' + 1 / B')| ≤
      3 * d * |K / (A' * B') * (1 / A' + 1 / B')| := by
  have : 0 < A := hA'.trans_le hA
  have : 0 < B := hB'.trans_le hB
  have h1 := lip_mul (K := 1) hA' hA hdA hB' hB hdB
  have h2 := lip_mul (K := 1) hB' hB hdB hA' hA hdA
  have e : ∀ a b : ℝ, 0 < a → 0 < b →
      K / (a * b) * (1 / a + 1 / b) = K * (1 / (a ^ 2 * b) + 1 / (b ^ 2 * a)) := by
    intro a b ha hb
    field_simp
  rw [e A B ‹_› ‹_›, e A' B' hA' hB', ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (show 0 < 1 / (A' ^ 2 * B') + 1 / (B' ^ 2 * A') by positivity)]
  rw [abs_of_pos (by positivity : 0 < 1 / (A' ^ 2 * B'))] at h1
  rw [abs_of_pos (by positivity : 0 < 1 / (B' ^ 2 * A'))] at h2
  have h3 : |1 / (A ^ 2 * B) + 1 / (B ^ 2 * A) - (1 / (A' ^ 2 * B') + 1 / (B' ^ 2 * A'))| ≤
      3 * d * (1 / (A' ^ 2 * B') + 1 / (B' ^ 2 * A')) := by
    rw [add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  calc _ ≤ |K| * (3 * d * (1 / (A' ^ 2 * B') + 1 / (B' ^ 2 * A'))) := by gcongr
    _ = _ := by ring

end lip

/-- A denominator `c + q S` with `c ≥ 1`, `q ≥ 0`. -/
private theorem den_step {S S' c q : ℝ} (hS' : 0 < S') (hS : S' ≤ S) (hc : 1 ≤ c) (hq : 0 ≤ q) :
    0 < c + q * S' ∧ c + q * S' ≤ c + q * S ∧
      c + q * S - (c + q * S') ≤ (S - S') / S * (c + q * S) := by
  have h0 : 0 < S := hS'.trans_le hS
  refine ⟨by positivity, by gcongr, ?_⟩
  have : (S - S') / S * (c + q * S) = (S - S') / S * c + (q * S - q * S') := by field_simp
  have h1 : 0 ≤ (S - S') / S * c := mul_nonneg (div_nonneg (sub_nonneg.2 hS) h0.le) (by linarith)
  linarith

private theorem loopInt_lip {s₁ s₂ S S' x y : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (hS' : 0 < S')
    (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y) (i : Fin 12) (hi : 8 ≤ i) :
    |loopInt s₁ s₂ S x y i - loopInt s₁ s₂ S' x y i| ≤
      3 * ((S - S') / S) * |loopInt s₁ s₂ S' x y i| := by
  have xy := mul_pos hx hy
  have xz := mul_pos hx hz
  have yz := mul_pos hy hz
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have xx := mul_pos hx hx1
  have yy := mul_pos hy hy1
  have a1 := mul_nonneg h1 xz.le
  have a2 := mul_nonneg h2 yz.le
  have a3 := mul_nonneg h1 xy.le
  have a4 := mul_nonneg h2 xy.le
  have a5 := mul_nonneg h1 xx.le
  have a6 := mul_nonneg h2 yy.le
  have eA1 : ∀ s, denA s s₁ s₂ x y = 1 + s₁ * (x * (1 - x - y)) + s₂ * (y * (1 - x - y)) +
      x * y * s := fun s => by unfold denA; ring
  have eA2 : ∀ s, denA s₁ s s₂ x y = 1 + s₁ * (x * y) + s₂ * (y * (1 - x - y)) +
      x * (1 - x - y) * s := fun s => by unfold denA; ring
  have eA3 : ∀ s, denA s₂ s₁ s x y = 1 + s₂ * (x * y) + s₁ * (x * (1 - x - y)) +
      y * (1 - x - y) * s := fun s => by unfold denA; ring
  have eB1 : ∀ s, denB s₁ s₂ x y = 1 + s₁ * (x * (1 - x)) + s₂ * (y * (1 - y)) + 0 * s :=
    fun s => by unfold denB; ring
  have eB2 : ∀ s, denB s₁ s x y = 1 + s₁ * (x * (1 - x)) + y * (1 - y) * s :=
    fun s => by unfold denB; ring
  obtain ⟨p1, p2, p3⟩ := den_step hS' hS (c := 1 + s₁ * (x * (1 - x - y)) +
    s₂ * (y * (1 - x - y))) (by linarith) xy.le
  obtain ⟨q1, q2, q3⟩ := den_step hS' hS (c := 1 + s₁ * (x * y) + s₂ * (y * (1 - x - y)))
    (by linarith) xz.le
  obtain ⟨r1, r2, r3⟩ := den_step hS' hS (c := 1 + s₂ * (x * y) + s₁ * (x * (1 - x - y)))
    (by linarith) yz.le
  obtain ⟨b1, b2, b3⟩ := den_step hS' hS (c := 1 + s₁ * (x * (1 - x)) + s₂ * (y * (1 - y)))
    (by linarith) (le_refl 0)
  obtain ⟨c1, c2, c3⟩ := den_step hS' hS (c := 1 + s₁ * (x * (1 - x))) (by linarith) yy.le
  rw [← eA1, ← eA1] at p2 p3
  rw [← eA2, ← eA2] at q2 q3
  rw [← eA3, ← eA3] at r2 r3
  rw [← eB1, ← eB1] at b2 b3
  rw [← eB2, ← eB2] at c2 c3
  rw [← eA1] at p1
  rw [← eA2] at q1
  rw [← eA3] at r1
  rw [← eB1] at b1
  rw [← eB2] at c1
  have hcases : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact lip_mul p1 p2 p3 b1 b2 b3
  · exact lip_cube q1 q2 q3
  · change |-loopU s₁ S s₂ x y - -loopU s₁ S' s₂ x y| ≤ _ * |-loopU s₁ S' s₂ x y|
    rw [neg_sub_neg, abs_sub_comm, abs_neg]
    exact lip_two r1 r2 r3 c1 c2 c3
  · exact lip_two p1 p2 p3 b1 b2 b3

/-! ### From the integral of the absolute value to `PartLoopBound` -/

/-- The integral of the absolute value of the integrand is bounded by the majorant. -/
private def AbsBound (Q₁ Q₂ t : ℝ) (i : Fin 12) (v : ℝ) : Prop :=
  ∃ G : ℝ × ℝ → ℝ, ∃ w, HasInt G w ∧ w ≤ v ∧ ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y →
    |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i| ≤ G (x, y)

private theorem AbsBound.integral {Q₁ Q₂ t v : ℝ} {i : Fin 12} (h : AbsBound Q₁ Q₂ t i v) :
    IntegrableOn (fun p : ℝ × ℝ => loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i) feynTri ∧
      ∫ p in feynTri, |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i| ≤ v := by
  obtain ⟨G, w, hG, hw, hb⟩ := h
  have hm : Measurable fun p : ℝ × ℝ =>
      loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i :=
    (measurable_loopInt i).comp (measurable_const (a := ((Q₁, Q₂, t) : ℝ × ℝ × ℝ)) |>.prodMk
      measurable_id)
  have hb' : ∀ p ∈ feynTri, |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i| ≤ G p :=
    fun p hp => hb p.1 p.2 hp.1 hp.2.1 (by linarith [hp.2.2])
  have hI : IntegrableOn (fun p : ℝ × ℝ =>
      loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i) feynTri :=
    hG.1.mono' hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_feynTri).2 (Filter.Eventually.of_forall hb'))
  refine ⟨hI, le_trans ?_ hw⟩
  rw [← hG.2]
  exact setIntegral_mono_on hI.abs hG.1 measurableSet_feynTri hb'

private theorem max_sq_le_thirdSq {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : 0 < t) :
    max Q₁ Q₂ ^ 2 ≤ thirdSq Q₁ Q₂ t := by
  have := mul_pos (mul_pos h1 h2) ht
  unfold thirdSq
  rcases max_choice Q₁ Q₂ with h | h <;> rw [h] <;> nlinarith [sq_nonneg Q₁, sq_nonneg Q₂]

private theorem thirdSq_pos {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) :
    0 < thirdSq Q₁ Q₂ t := by
  have := mul_pos (mul_pos h1 h2) (by linarith : 0 < t + 1)
  unfold thirdSq
  nlinarith [sq_nonneg (Q₁ - Q₂)]

private theorem partLoop_of_absBound (i : Fin 12) (hi : 8 ≤ i) (h : ∀ Q₁ Q₂ t : ℝ, 0 < Q₁ → 0 < Q₂ →
    t ∈ Ioo (-1 : ℝ) 1 → AbsBound Q₁ Q₂ t i (loopMaj Q₁ Q₂ i)) : PartLoopBound i := by
  intro Q₁ Q₂ h1 h2
  have e : ∀ t ∈ Ioo (-1 : ℝ) 1, loopFun Q₁ Q₂ t i =
      ∫ p in feynTri, loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i := fun t ht =>
    (setIntegral_feynTri (h Q₁ Q₂ t h1 h2 ht).integral.1).symm
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [e t ht]
    exact (abs_integral_le_integral_abs).trans (h Q₁ Q₂ t h1 h2 ht).integral.2
  · have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨i1, -⟩ := (h Q₁ Q₂ t h1 h2 ht1).integral
    obtain ⟨i2, b2⟩ := (h Q₁ Q₂ (-t) h1 h2 ht2).integral
    have hM : 0 < max Q₁ Q₂ := lt_max_of_lt_left h1
    have hS := max_sq_le_thirdSq h1 h2 ht.1
    have hS0 : 0 < thirdSq Q₁ Q₂ t := thirdSq_pos h1 h2 ht1.1
    have hS' : 0 < thirdSq Q₁ Q₂ (-t) := thirdSq_pos h1 h2 ht2.1
    have hd : thirdSq Q₁ Q₂ t - thirdSq Q₁ Q₂ (-t) = 4 * (Q₁ * Q₂) * t := by
      unfold thirdSq
      ring
    have hq : 0 ≤ 4 * (Q₁ * Q₂) * t := by
      have := ht.1
      positivity
    have hm0 : 0 ≤ loopMaj Q₁ Q₂ i := le_trans (integral_nonneg fun _ => abs_nonneg _) b2
    have hl : loopLip i = 3 := by
      have hcases : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> rfl
    rw [e t ht1, e (-t) ht2, ← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on (i1.sub i2).abs
      (i2.abs.const_mul (3 * ((thirdSq Q₁ Q₂ t - thirdSq Q₁ Q₂ (-t)) / thirdSq Q₁ Q₂ t)))
      measurableSet_feynTri fun p hp => loopInt_lip (sq_nonneg _) (sq_nonneg _) hS' (by linarith)
        hp.1 hp.2.1 (by linarith [hp.2.2]) i hi).trans ?_)
    rw [integral_const_mul, hd, hl]
    calc _ ≤ 3 * (4 * (Q₁ * Q₂) * t / max Q₁ Q₂ ^ 2) * loopMaj Q₁ Q₂ i := by gcongr
      _ = _ := by ring

/-! ### Bounds of the integrands -/

/-- Square roots as variables: `x = r²`, `y = s²`, `1 - x - y = w²`. -/
private theorem exists_roots {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y) :
    ∃ r s w : ℝ, 0 < r ∧ 0 < s ∧ 0 < w ∧ x = r ^ 2 ∧ y = s ^ 2 ∧ 1 - x - y = w ^ 2 ∧
      ∀ a b c : ℕ, mono a b c (x, y) = r ^ a * s ^ b * w ^ c / (r * s * w) :=
  ⟨√x, √y, √(1 - x - y), Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy, Real.sqrt_pos.2 hz,
    (Real.sq_sqrt hx.le).symm, (Real.sq_sqrt hy.le).symm, (Real.sq_sqrt hz.le).symm,
    fun _ _ _ => rfl⟩

section bounds

variable {M s₁ s₂ s₃ x y : ℝ}

/-- `1 + u² ≥ 2 u` for a denominator. -/
private theorem two_mul_le_of_sq {u A : ℝ} (h : 1 + u ^ 2 ≤ A) : 2 * u ≤ A := by
  nlinarith [sq_nonneg (u - 1)]

private theorem denA_ge (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : 1 + s₁ * (x * y) ≤ denA s₁ s₂ s₃ x y ∧
      1 + s₂ * (x * (1 - x - y)) ≤ denA s₁ s₂ s₃ x y ∧
      1 + s₃ * (y * (1 - x - y)) ≤ denA s₁ s₂ s₃ x y := by
  have a1 := mul_nonneg h1 (mul_pos hx hy).le
  have a2 := mul_nonneg h2 (mul_pos hx hz).le
  have a3 := mul_nonneg h3 (mul_pos hy hz).le
  unfold denA
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem denB_ge (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : 1 + s₁ * (x * y) ≤ denB s₁ s₂ x y ∧
      1 + s₂ * (y * x) ≤ denB s₁ s₂ x y ∧ 1 + s₂ * (y * (1 - x - y)) ≤ denB s₁ s₂ x y := by
  have a1 := mul_nonneg h1 (mul_pos hx hz).le
  have a2 := mul_nonneg h2 (mul_pos hy hz).le
  have a3 := mul_nonneg h1 (mul_pos hx hy).le
  have a4 := mul_nonneg h2 (mul_pos hy hx).le
  have e1 : s₁ * (x * (1 - x)) = s₁ * (x * y) + s₁ * (x * (1 - x - y)) := by ring
  have e2 : s₂ * (y * (1 - y)) = s₂ * (y * x) + s₂ * (y * (1 - x - y)) := by ring
  unfold denB
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem abs_loopU_le' (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) :
    |loopU s₁ s₂ s₃ x y| ≤ 16 * (x * y * (1 - x - y) * (x + y)) *
      ((denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹ +
        (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y ^ 2)⁻¹) := by
  have hA := one_le_denA h3 h1 h2 hx.le hy.le hz.le
  have hB := one_le_denB h1 h2 hx.le hy.le hz.le
  have exy := abs_node_le hx.le hy.le hz.le
  unfold loopU
  generalize denA s₃ s₁ s₂ x y = A at *
  generalize denB s₁ s₂ x y = B at *
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hs : 0 < x + y := by linarith
  have e : -16 * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y) / (A * B) *
      (1 / A + 1 / B) = 16 * (x * y * (1 - x - y) * (x + y)) * ((A ^ 2 * B)⁻¹ + (A * B ^ 2)⁻¹) *
        ((1 - 2 * x) * (1 - 2 * y) * (-(x - y) / (x + y))) := by
    field_simp
  rw [e]
  refine abs_mul_le_of_abs_le_one (by positivity) (abs_mul_le_one exy ?_)
  rw [abs_div, abs_of_pos hs, div_le_one hs, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem loopS_cap (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : |loopS s₁ s₂ s₃ x y| ≤ 32 * mono 5 5 1 (x, y) := by
  refine (abs_loopS_le h1 h2 h3 hx.le hy.le hz.le).trans ?_
  have hA := one_le_denA h3 h1 h2 hx.le hy.le hz.le
  have hB := one_le_denB h1 h2 hx.le hy.le hz.le
  have hi : (denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hB)
  refine (mul_le_of_le_one_right (by positivity) hi).trans (le_of_eq ?_)
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, -, hm⟩ := exists_roots hx hy hz
  rw [hm]
  field_simp

private theorem loopT_cap (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : |loopT s₁ s₂ s₃ x y| ≤
      64 * (mono 5 5 3 (x, y) + mono 3 5 5 (x, y) + mono 5 3 5 (x, y)) := by
  refine (abs_loopT_le h1 h2 h3 hx.le hy.le hz.le).trans ?_
  have hA := one_le_denA h1 h3 h2 hx.le hy.le hz.le
  refine (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hA))).trans (le_of_eq ?_)
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm, hm, hm, hz']
  field_simp

private theorem loopU_cap (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : |loopU s₁ s₂ s₃ x y| ≤
      32 * (mono 5 3 3 (x, y) + mono 3 5 3 (x, y)) := by
  refine (abs_loopU_le' h1 h2 h3 hx hy hz).trans ?_
  have hA := one_le_denA h3 h1 h2 hx.le hy.le hz.le
  have hB := one_le_denB h1 h2 hx.le hy.le hz.le
  have i1 : (denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hB)
  have i2 : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB))
  refine (mul_le_mul_of_nonneg_left (add_le_add i1 i2) (by positivity)).trans (le_of_eq ?_)
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm, hm, hz']
  field_simp
  ring

private theorem loopS_decOne (hM : 0 < M) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) :
    |loopS (M ^ 2) s₂ s₃ x y| ≤ (M ^ 3)⁻¹ * (16 * mono 2 3 0 (x, y)) := by
  have h1 := sq_nonneg M
  refine (abs_loopS_le h1 h2 h3 hx.le hy.le hz.le).trans ?_
  have hA := one_le_denA h3 h1 h2 hx.le hy.le hz.le
  obtain ⟨-, a, -⟩ := denA_ge h3 h1 h2 hx hy hz
  obtain ⟨b, -, -⟩ := denB_ge h1 h2 hx hy hz
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm]
  rw [hz'] at a
  generalize denA s₃ (M ^ 2) s₂ (r ^ 2) (s ^ 2) = A at *
  generalize denB (M ^ 2) s₂ (r ^ 2) (s ^ 2) = B at *
  have a' : 2 * (M * r * w) ≤ A := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) a)
  have k : 2 * (M * r * w) * (M ^ 2 * (r ^ 2 * s ^ 2)) ≤ A ^ 2 * B :=
    mul_le_mul (a'.trans (by nlinarith)) (by linarith) (by positivity) (by positivity)
  calc _ ≤ 32 * ((r ^ 2) ^ 2 * (s ^ 2) ^ 2) * (2 * (M * r * w) * (M ^ 2 * (r ^ 2 * s ^ 2)))⁻¹ := by
        gcongr
    _ = _ := by
        field_simp
        ring

private theorem loopS_swap : loopS s₁ s₂ s₃ x y = loopS s₂ s₁ s₃ y x := by
  have a : denA s₃ s₁ s₂ x y = denA s₃ s₂ s₁ y x := by unfold denA; ring
  have b : denB s₁ s₂ x y = denB s₂ s₁ y x := by unfold denB; ring
  unfold loopS
  rw [a, b]
  ring

private theorem loopU_swap : loopU s₁ s₂ s₃ x y = -loopU s₂ s₁ s₃ y x := by
  have a : denA s₃ s₁ s₂ x y = denA s₃ s₂ s₁ y x := by unfold denA; ring
  have b : denB s₁ s₂ x y = denB s₂ s₁ y x := by unfold denB; ring
  unfold loopU
  rw [a, b]
  ring

private theorem mono_swap (a b c : ℕ) : mono a b c (y, x) = mono b a c (x, y) := by
  simp only [mono, show 1 - y - x = 1 - x - y by ring]
  ring

private theorem loopT_decOne (hM : 0 < M) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : |loopT (M ^ 2) s₂ s₃ x y| ≤
      (M ^ 3)⁻¹ * (8 * (mono 2 2 3 (x, y) + mono 0 2 5 (x, y) + mono 2 0 5 (x, y))) := by
  have h1 := sq_nonneg M
  refine (abs_loopT_le h1 h2 h3 hx.le hy.le hz.le).trans ?_
  obtain ⟨a, -, -⟩ := denA_ge h1 h3 h2 hx hy hz
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm, hm, hm, hz']
  generalize denA (M ^ 2) s₃ s₂ (r ^ 2) (s ^ 2) = A at *
  have a' : 2 * (M * r * s) ≤ A := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) a)
  calc _ ≤ 64 * (r ^ 2 * s ^ 2 * w ^ 2 * (s ^ 2 * (r ^ 2 + w ^ 2) + r ^ 2 * w ^ 2)) *
        ((2 * (M * r * s)) ^ 3)⁻¹ := by gcongr
    _ = _ := by
        field_simp
        ring

private theorem loopT_decTwo (hM : 0 < M) (h1 : 0 ≤ s₁) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : |loopT s₁ (M ^ 2) s₃ x y| ≤
      (M ^ 3)⁻¹ * (8 * (mono 5 2 0 (x, y) + mono 3 2 2 (x, y) + mono 5 0 2 (x, y))) := by
  have h2 := sq_nonneg M
  refine (abs_loopT_le h1 h2 h3 hx.le hy.le hz.le).trans ?_
  obtain ⟨-, -, a⟩ := denA_ge h1 h3 h2 hx hy hz
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm, hm, hm, hz']
  rw [hz'] at a
  generalize denA s₁ s₃ (M ^ 2) (r ^ 2) (s ^ 2) = A at *
  have a' : 2 * (M * s * w) ≤ A := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) a)
  calc _ ≤ 64 * (r ^ 2 * s ^ 2 * w ^ 2 * (s ^ 2 * (r ^ 2 + w ^ 2) + r ^ 2 * w ^ 2)) *
        ((2 * (M * s * w)) ^ 3)⁻¹ := by gcongr
    _ = _ := by
        field_simp
        ring

private theorem loopU_decOne (hM : 0 < M) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : |loopU (M ^ 2) s₂ s₃ x y| ≤ (M ^ 3)⁻¹ *
      (2 * (mono 2 2 1 (x, y) + mono 0 4 1 (x, y) + mono 2 1 2 (x, y) + mono 0 3 2 (x, y))) := by
  have h1 := sq_nonneg M
  refine (abs_loopU_le' h1 h2 h3 hx hy hz).trans ?_
  obtain ⟨-, a, -⟩ := denA_ge h3 h1 h2 hx hy hz
  obtain ⟨b, -, -⟩ := denB_ge h1 h2 hx hy hz
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm, hm, hm, hm, hz']
  rw [hz'] at a
  generalize denA s₃ (M ^ 2) s₂ (r ^ 2) (s ^ 2) = A at *
  generalize denB (M ^ 2) s₂ (r ^ 2) (s ^ 2) = B at *
  have a' : 2 * (M * r * w) ≤ A := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) a)
  have b' : 2 * (M * r * s) ≤ B := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) b)
  have hA : 0 ≤ A := le_trans (by positivity) a'
  calc _ ≤ 16 * (r ^ 2 * s ^ 2 * w ^ 2 * (r ^ 2 + s ^ 2)) *
        (((2 * (M * r * w)) ^ 2 * (2 * (M * r * s)))⁻¹ +
          (2 * (M * r * w) * (2 * (M * r * s)) ^ 2)⁻¹) := by gcongr
    _ = _ := by
        field_simp
        ring

/-- The region of small `Q₁` for the term 11: `s₂ = Q₃²` is at least `(0.45 M)²`. -/
private theorem loopU_decThird (hM : 0 < M) (h1 : 0 ≤ s₁) (h2 : (0.45 * M) ^ 2 ≤ s₂) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < 1 - x - y) : |loopU s₁ s₂ (M ^ 2) x y| ≤ (M ^ 3)⁻¹ *
      (40 / 9 * (mono 3 0 2 (x, y) + mono 1 2 2 (x, y)) +
        800 / 81 * (mono 4 0 1 (x, y) + mono 2 2 1 (x, y))) := by
  have h3 := sq_nonneg M
  have h2' : 0 ≤ s₂ := (sq_nonneg _).trans h2
  refine (abs_loopU_le' h1 h2' h3 hx hy hz).trans ?_
  obtain ⟨a, -, -⟩ := denA_ge h3 h1 h2' hx hy hz
  obtain ⟨-, -, b⟩ := denB_ge h1 h2' hx hy hz
  have b0 : 1 + (0.45 * M) ^ 2 * (y * (1 - x - y)) ≤ denB s₁ s₂ x y := by
    refine le_trans ?_ b
    gcongr
  obtain ⟨r, s, w, hr, hs, hw, rfl, rfl, hz', hm⟩ := exists_roots hx hy hz
  rw [hm, hm, hm, hm, hz']
  rw [hz'] at b0
  generalize denA (M ^ 2) s₁ s₂ (r ^ 2) (s ^ 2) = A at *
  generalize denB s₁ s₂ (r ^ 2) (s ^ 2) = B at *
  have a' : 2 * (M * r * s) ≤ A := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) a)
  have b' : 2 * (0.45 * M * s * w) ≤ B := two_mul_le_of_sq (le_trans (le_of_eq (by ring)) b0)
  have hA : 0 ≤ A := le_trans (by positivity) a'
  calc _ ≤ 16 * (r ^ 2 * s ^ 2 * w ^ 2 * (r ^ 2 + s ^ 2)) *
        (((2 * (M * r * s)) ^ 2 * (2 * (0.45 * M * s * w)))⁻¹ +
          (2 * (M * r * s) * (2 * (0.45 * M * s * w)) ^ 2)⁻¹) := by gcongr
    _ = _ := by
        field_simp
        ring

end bounds

/-! ### The four terms -/

private theorem HasInt.congr {G : ℝ × ℝ → ℝ} {v w : ℝ} (h : HasInt G v) (e : v = w) :
    HasInt G w := e ▸ h

/-- The integrals of the monomials which occur. -/
private theorem mono_values (hD : PartDirichlet) :
    (HasInt (mono 5 5 1) (1 / 180) ∧ HasInt (mono 5 5 3) (1 / 1260) ∧
      HasInt (mono 3 5 5) (1 / 1260) ∧ HasInt (mono 5 3 5) (1 / 1260) ∧
      HasInt (mono 5 3 3) (1 / 360) ∧ HasInt (mono 3 5 3) (1 / 360)) ∧
    (HasInt (mono 2 3 0) (Real.pi / 12) ∧ HasInt (mono 5 2 0) (Real.pi / 24) ∧
      HasInt (mono 3 2 0) (Real.pi / 12) ∧
      HasInt (mono 2 2 3) (Real.pi / 96) ∧ HasInt (mono 3 2 2) (Real.pi / 96) ∧
      HasInt (mono 0 2 5) (Real.pi / 24) ∧ HasInt (mono 2 0 5) (Real.pi / 24) ∧
      HasInt (mono 5 0 2) (Real.pi / 24)) ∧
    HasInt (mono 2 2 1) (Real.pi / 24) ∧ HasInt (mono 2 1 2) (Real.pi / 24) ∧
      HasInt (mono 1 2 2) (Real.pi / 24) ∧ HasInt (mono 0 4 1) (Real.pi / 8) ∧
      HasInt (mono 4 0 1) (Real.pi / 8) ∧ HasInt (mono 0 3 2) (Real.pi / 12) ∧
      HasInt (mono 3 0 2) (Real.pi / 12) := by
  obtain ⟨g, hg⟩ : ∃ g, g = √Real.pi := ⟨_, rfl⟩
  have q : g ^ 2 = Real.pi := by rw [hg, Real.sq_sqrt Real.pi_pos.le]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply HasInt.congr
    first
      | exact hasInt_mono hD _ _ _ 3 rfl
      | exact hasInt_mono hD _ _ _ 4 rfl
      | exact hasInt_mono hD _ _ _ 6 rfl
      | exact hasInt_mono hD _ _ _ 7 rfl
    simp only [halfGamma_zero, halfGamma_one, halfGamma_two, halfGamma_three, halfGamma_four,
      halfGamma_five, Nat.factorial, ← hg]
    try rw [← q]
    push_cast
    ring

/-- The majorant from the bound at small momenta and the two decay bounds. -/
private theorem absBound_loopMaj {Q₁ Q₂ t : ℝ} {i : Fin 12} (hi : loopPow i = 3)
    (hF : AbsBound Q₁ Q₂ t i (loopCap i))
    (hK₁ : Q₂ < Q₁ → AbsBound Q₁ Q₂ t i (loopDecOne i / Q₁ ^ 3))
    (hK₂ : Q₁ ≤ Q₂ → AbsBound Q₁ Q₂ t i (loopDecTwo i / Q₂ ^ 3)) :
    AbsBound Q₁ Q₂ t i (loopMaj Q₁ Q₂ i) := by
  rw [loopMaj, capDecay, hi]
  rcases min_choice (loopCap i)
    ((if Q₁ ≤ Q₂ then loopDecTwo i else loopDecOne i) / max Q₁ Q₂ ^ 3) with h | h <;> rw [h]
  · exact hF
  · split
    · rename_i h12
      rw [max_eq_right h12]
      exact hK₂ h12
    · rename_i h12
      rw [max_eq_left (not_le.1 h12).le]
      exact hK₁ (not_le.1 h12)

private theorem pow_inv_mul_le {M c K : ℝ} (hM : 0 < M) (h : c ≤ K) :
    (M ^ 3)⁻¹ * c ≤ K / M ^ 3 := by
  rw [div_eq_inv_mul]
  gcongr

/-- `PartLoopBound` for the term 9, from the Dirichlet integrals. -/
theorem partLoop_eight_of (hD : PartDirichlet) : PartLoopBound 8 := by
  obtain ⟨⟨c1, -⟩, ⟨d1, -, d2, -⟩, -⟩ := mono_values hD
  have hpi := Real.pi_lt_d2
  refine partLoop_of_absBound 8 (by decide) fun Q₁ Q₂ t h1 h2 ht => ?_
  have hS := (thirdSq_pos h1 h2 ht.1).le
  refine absBound_loopMaj rfl ?_ (fun _ => ?_) fun _ => ?_
  · refine ⟨_, _, c1.mul 32, ?_, fun x y hx hy hz =>
      loopS_cap (sq_nonneg _) (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (0.2 : ℝ)
    norm_num
  · refine ⟨_, _, (d1.mul 16).mul (Q₁ ^ 3)⁻¹, pow_inv_mul_le h1 ?_, fun x y hx hy hz =>
      loopS_decOne h1 (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (4.6 : ℝ)
    linarith
  · refine ⟨_, _, (d2.mul 16).mul (Q₂ ^ 3)⁻¹, pow_inv_mul_le h2 ?_, fun x y hx hy hz => ?_⟩
    · change _ ≤ (4.6 : ℝ)
      linarith
    · change |loopS _ _ _ x y| ≤ _
      rw [loopS_swap, ← mono_swap]
      exact loopS_decOne h2 (sq_nonneg _) hS hy hx (by linarith)

/-- `PartLoopBound` for the term 10, from the Dirichlet integrals. -/
theorem partLoop_nine_of (hD : PartDirichlet) : PartLoopBound 9 := by
  obtain ⟨⟨-, c1, c2, c3, -⟩, ⟨-, d1, -, d2, d3, d4, d5, d6⟩, -⟩ := mono_values hD
  have hpi := Real.pi_lt_d2
  refine partLoop_of_absBound 9 (by decide) fun Q₁ Q₂ t h1 h2 ht => ?_
  have hS := (thirdSq_pos h1 h2 ht.1).le
  refine absBound_loopMaj rfl ?_ (fun _ => ?_) fun _ => ?_
  · refine ⟨_, _, ((c1.add c2).add c3).mul 64, ?_, fun x y hx hy hz =>
      loopT_cap (sq_nonneg _) (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (0.17 : ℝ)
    norm_num
  · refine ⟨_, _, (((d2.add d4).add d5).mul 8).mul (Q₁ ^ 3)⁻¹, pow_inv_mul_le h1 ?_,
      fun x y hx hy hz => loopT_decOne h1 (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (2.6 : ℝ)
    linarith
  · refine ⟨_, _, (((d1.add d3).add d6).mul 8).mul (Q₂ ^ 3)⁻¹, pow_inv_mul_le h2 ?_,
      fun x y hx hy hz => loopT_decTwo h2 (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (2.6 : ℝ)
    linarith

/-- `PartLoopBound` for the term 11, from the Dirichlet integrals. -/
theorem partLoop_ten_of (hD : PartDirichlet) : PartLoopBound 10 := by
  obtain ⟨⟨-, -, -, -, c1, c2⟩, -, d1, d2, d3, d4, d5, d6, d7⟩ := mono_values hD
  have hpi := Real.pi_lt_d2
  refine partLoop_of_absBound 10 (by decide) fun Q₁ Q₂ t h1 h2 ht => ?_
  have hS := (thirdSq_pos h1 h2 ht.1).le
  have e : ∀ x y, |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y 10| =
      |loopU (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y| := fun x y => abs_neg _
  have one := (((d1.add d4).add d2).add d6).mul 2
  refine absBound_loopMaj rfl ?_ (fun _ => ?_) fun _ => ?_
  · refine ⟨_, _, (c1.add c2).mul 32, ?_, fun x y hx hy hz =>
      (e x y).trans_le (loopU_cap (sq_nonneg _) hS (sq_nonneg _) hx hy hz)⟩
    change _ ≤ (0.2 : ℝ)
    norm_num
  · refine ⟨_, _, one.mul (Q₁ ^ 3)⁻¹, pow_inv_mul_le h1 ?_, fun x y hx hy hz =>
      (e x y).trans_le (loopU_decOne h1 hS (sq_nonneg _) hx hy hz)⟩
    change _ ≤ (2.05 : ℝ)
    linarith
  · change AbsBound Q₁ Q₂ t 10 ((11.5 : ℝ) / Q₂ ^ 3)
    rcases le_total Q₁ (0.55 * Q₂) with h | h
    · have hS3 : (0.45 * Q₂) ^ 2 ≤ thirdSq Q₁ Q₂ t := by
        have k1 : 0.45 * Q₂ ≤ Q₂ - Q₁ := by linarith
        have k2 : (0.45 * Q₂) ^ 2 ≤ (Q₂ - Q₁) ^ 2 := by gcongr
        have k3 := mul_pos (mul_pos h1 h2) (by linarith [ht.1] : 0 < t + 1)
        unfold thirdSq
        nlinarith
      refine ⟨_, _, (((d7.add d3).mul (40 / 9)).add ((d5.add d1).mul (800 / 81))).mul (Q₂ ^ 3)⁻¹,
        pow_inv_mul_le h2 (by linarith), fun x y hx hy hz =>
          (e x y).trans_le (loopU_decThird h2 (sq_nonneg _) hS3 hx hy hz)⟩
    · refine ⟨_, _, one.mul (Q₁ ^ 3)⁻¹, ?_, fun x y hx hy hz =>
        (e x y).trans_le (loopU_decOne h1 hS (sq_nonneg _) hx hy hz)⟩
      have k : (0.55 * Q₂) ^ 3 ≤ Q₁ ^ 3 := by gcongr
      calc _ ≤ ((0.55 * Q₂) ^ 3)⁻¹ * (11.5 * 0.55 ^ 3) :=
            mul_le_mul (inv_anti₀ (by positivity) k) (by linarith) (by positivity) (by positivity)
        _ = _ := by field_simp

/-- `PartLoopBound` for the term 12, from the Dirichlet integrals. -/
theorem partLoop_eleven_of (hD : PartDirichlet) : PartLoopBound 11 := by
  obtain ⟨⟨-, -, -, -, c1, c2⟩, -, d1, d2, d3, d4, d5, d6, d7⟩ := mono_values hD
  have hpi := Real.pi_lt_d2
  refine partLoop_of_absBound 11 (by decide) fun Q₁ Q₂ t h1 h2 ht => ?_
  have hS := (thirdSq_pos h1 h2 ht.1).le
  refine absBound_loopMaj rfl ?_ (fun _ => ?_) fun _ => ?_
  · refine ⟨_, _, (c1.add c2).mul 32, ?_, fun x y hx hy hz =>
      loopU_cap (sq_nonneg _) (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (0.2 : ℝ)
    norm_num
  · refine ⟨_, _, ((((d1.add d4).add d2).add d6).mul 2).mul (Q₁ ^ 3)⁻¹, pow_inv_mul_le h1 ?_,
      fun x y hx hy hz => loopU_decOne h1 (sq_nonneg _) hS hx hy hz⟩
    change _ ≤ (2.05 : ℝ)
    linarith
  · refine ⟨_, _, ((((d1.add d5).add d3).add d7).mul 2).mul (Q₂ ^ 3)⁻¹, pow_inv_mul_le h2 ?_,
      fun x y hx hy hz => ?_⟩
    · change _ ≤ (2.05 : ℝ)
      linarith
    · change |loopU _ _ _ x y| ≤ _
      rw [loopU_swap, abs_neg, ← mono_swap 2 2, ← mono_swap 0 4, ← mono_swap 2 1, ← mono_swap 0 3]
      exact loopU_decOne h2 (sq_nonneg _) hS hy hx (by linarith)

/-! ### Without hypothesis -/

/-- **`PartLoopBound` for the term 9.** -/
theorem partLoop_eight : PartLoopBound 8 := partLoop_eight_of partDirichlet

/-- **`PartLoopBound` for the term 10.** -/
theorem partLoop_nine : PartLoopBound 9 := partLoop_nine_of partDirichlet

/-- **`PartLoopBound` for the term 11.** -/
theorem partLoop_ten : PartLoopBound 10 := partLoop_ten_of partDirichlet

/-- **`PartLoopBound` for the term 12.** -/
theorem partLoop_eleven : PartLoopBound 11 := partLoop_eleven_of partDirichlet

end QED.TotalProof.Lbl

end
