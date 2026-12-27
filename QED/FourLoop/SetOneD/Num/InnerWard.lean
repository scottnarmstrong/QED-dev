/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerWeight
public import QED.FourLoop.SetOneD.InnerRatioIntegral
public import QED.FourLoop.SetOneD.InnerBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ward identities of the inner loops with both photons in the dimension `d`

The integrals of the weights of the vertices in the lines of a self-energy with both photons, with
the parameter of the line as a factor, add up to the integral of the part of the weight of the
self-energy that is a derivative of the remaining loop: `crossed_ward` for crossed and `nested_ward`
for nested photons. They hold for `3 < d ≤ 4`, at all positive parameters of the photons. The
differences of the integrands are sums of derivatives in the parameters of the lines, whose
integrals vanish (`slope_integral`).

A weight is a combination of the functions `U ^ (-d / 2) * (M / U ^ 2)`, with the determinant `U`
of the inner loop and polynomials `M` with positive coefficients. Each of these is integrable
(`crossed_mono`, `nested_mono`).
-/

@[expose] public section

open MeasureTheory Set Filter
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Topology

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (crossedDet nestedDet crossed_powers crossedDet_pos
  nestedDet_pos nestedDet_ge nested_powers integrable_of_powers integral_three lastAt crossedShift)

noncomputable section

/-! ### Derivatives in one line -/

/-- The derivative in `r` of `(n₁ r + n₂ r ^ 2) * (p + q r) ^ (-d / 2 - 1)`. -/
def slope (d n₁ n₂ p q r : ℝ) : ℝ := (p + q * r) ^ (-d / 2) *
  (((n₁ + 2 * n₂ * r) * (p + q * r) - (d / 2 + 1) * q * (n₁ * r + n₂ * r ^ 2)) / (p + q * r) ^ 2)

theorem slope_eq (d : ℝ) {n₁ n₂ p q r U : ℝ} (hU : p + q * r = U) : slope d n₁ n₂ p q r =
    U ^ (-d / 2) * (((n₁ + 2 * n₂ * r) * U - (d / 2 + 1) * q * (n₁ * r + n₂ * r ^ 2)) / U ^ 2) := by
  rw [slope, hU]

theorem slope_hasDerivAt (d n₁ n₂ : ℝ) {p q r : ℝ} (h : 0 < p + q * r) :
    HasDerivAt (fun r => (n₁ * r + n₂ * r ^ 2) * (p + q * r) ^ (-d / 2 - 1))
      (slope d n₁ n₂ p q r) r := by
  have h0 : HasDerivAt (fun r => p + q * r) q r := by
    simpa using ((hasDerivAt_id' r).const_mul q).const_add p
  have h1 := h0.rpow_const (p := -d / 2 - 1) (.inl h.ne')
  have h2 : HasDerivAt (fun r => n₁ * r + n₂ * r ^ 2) (n₁ + 2 * n₂ * r) r := by
    refine (((hasDerivAt_id' r).const_mul n₁).add
      (((hasDerivAt_id' r).fun_pow 2).const_mul n₂)).congr_deriv ?_
    simp
    ring
  refine (h2.fun_mul h1).congr_deriv ?_
  simp only [slope, Real.rpow_sub_one h.ne']
  generalize (p + q * r) ^ (-d / 2) = E
  have h' := h.ne'
  generalize p + q * r = U at h' ⊢
  field_simp
  ring

theorem slope_tendsto {d : ℝ} (hd : 2 < d) (n₁ n₂ : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun r => (n₁ * r + n₂ * r ^ 2) * (p + q * r) ^ (-d / 2 - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => p + q * r) atTop atTop :=
    tendsto_atTop_add_const_left _ p (tendsto_id.const_mul_atTop hq)
  have h2 := ((tendsto_rpow_neg_atTop (y := d / 2 - 1) (by linarith)).comp h1).const_mul
    (|n₁| / (p * q) + |n₂| / q ^ 2)
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop 0] with r hr
  have h : 0 < p + q * r := by positivity
  have e : (p + q * r) ^ (-(d / 2 - 1)) = (p + q * r) ^ 2 * (p + q * r) ^ (-d / 2 - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h]
    congr 1
    push_cast
    ring
  have b1 : r ≤ (p + q * r) ^ 2 / (p * q) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hp.le hq.le) hr, sq_nonneg (q * r), sq_nonneg p]
  have b2 : r ^ 2 ≤ (p + q * r) ^ 2 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hp.le hq.le) hr, sq_nonneg p]
  rw [Function.comp_apply, e, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h (-d / 2 - 1)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h.le _)
  calc |n₁ * r + n₂ * r ^ 2| ≤ |n₁| * r + |n₂| * r ^ 2 := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (sq_nonneg r)]
    _ ≤ |n₁| * ((p + q * r) ^ 2 / (p * q)) + |n₂| * ((p + q * r) ^ 2 / q ^ 2) := by gcongr
    _ = _ := by ring

/-- **The integral of a derivative in the line `i` vanishes.** -/
theorem slope_integral {d : ℝ} (hd : 2 < d) (i : Fin 3) {n₁ n₂ p q : ℝ × ℝ → ℝ}
    (hw : IntegrableOn (fun x => slope d (n₁ (lastAt i x).1) (n₂ (lastAt i x).1) (p (lastAt i x).1)
      (q (lastAt i x).1) (lastAt i x).2) (posT 3))
    (hp : ∀ s t, 0 < s → 0 < t → 0 < p (s, t)) (hq : ∀ s t, 0 < s → 0 < t → 0 < q (s, t)) :
    ∫ x in posT 3, slope d (n₁ (lastAt i x).1) (n₂ (lastAt i x).1) (p (lastAt i x).1)
      (q (lastAt i x).1) (lastAt i x).2 = 0 := by
  rw [integral_three i hw (f := fun z => slope d (n₁ z.1) (n₂ z.1) (p z.1) (q z.1) z.2)
    (fun _ => rfl) (P := fun z r => (n₁ z * r + n₂ z * r ^ 2) * (p z + q z * r) ^ (-d / 2 - 1))
    (Q := fun _ _ => 0) (R := fun _ => 0) (fun s t hs ht => ⟨fun r hr => ?_, ?_⟩)
    (fun s _ => ⟨fun r _ => ?_, tendsto_const_nhds⟩) ⟨fun r _ => ?_, tendsto_const_nhds⟩, neg_zero]
  · have h1 := hp s t hs ht
    have h2 := hq s t hs ht
    exact slope_hasDerivAt _ _ _ (by positivity)
  · exact slope_tendsto hd _ _ (hp s t hs ht) (hq s t hs ht)
  · simpa using hasDerivAt_const r (0 : ℝ)
  · simpa using hasDerivAt_const r (0 : ℝ)

section Weights

variable {a b d : ℝ}

/-! ### Integrability -/

@[fun_prop]
theorem crossedDet_measurable (a b : ℝ) : Measurable (crossedDet a b) := by
  unfold crossedDet
  fun_prop

@[fun_prop]
theorem nestedDet_measurable (a b : ℝ) : Measurable (nestedDet a b) := by
  unfold nestedDet
  fun_prop

/-- A power of a product of powers of the single variables. -/
theorem prod_rpow {x c : Fin 3 → ℝ} {p : Fin 3 → ℝ} (h : ∀ i, 0 < x i + c i) (r : ℝ) :
    (∏ i, (x i + c i) ^ p i) ^ r = ∏ i, (x i + c i) ^ (p i * r) := by
  rw [← Real.finsetProd_rpow _ _ fun i _ => Real.rpow_nonneg (h i).le _]
  exact Finset.prod_congr rfl fun i _ => (Real.rpow_mul (h i).le _ _).symm

/-- A function bounded by the power `-d / 2` of the determinant of the crossed photons is
integrable. -/
theorem crossed_dom (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) {w : (Fin 3 → ℝ) → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ posT 3, |w x| ≤ C * crossedDet a b x ^ (-d / 2)) : IntegrableOn w (posT 3) := by
  have hc : 0 < crossedShift a b := by
    unfold crossedShift
    positivity
  have hc' : ∀ i, 0 < ![a, crossedShift a b, b] i := fun i => by
    fin_cases i <;> assumption
  refine integrable_of_powers hw (C := C) (c := ![a, crossedShift a b, b])
    (p := fun i => ![-(4 / 3), -(4 / 3), -(4 / 3)] i * (d / 4)) hc'
    (fun i => by fin_cases i <;> simp <;> linarith) fun x hx => (h x hx).trans ?_
  have hx' : ∀ i, 0 < x i := hx
  have hU := crossedDet_pos ha hb hx
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← prod_rpow fun i => add_pos (hx' i) (hc' i)]
  have e : crossedDet a b x ^ (-d / 2) = ((crossedDet a b x ^ 2)⁻¹) ^ (d / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hU.le, ← Real.rpow_mul hU.le]
    congr 1
    push_cast
    ring
  rw [e]
  exact Real.rpow_le_rpow (by positivity) (crossed_powers ha hb hx).2 (by linarith)

/-- The functions that make up the weights with crossed photons. -/
theorem crossed_mono (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) {M : (Fin 3 → ℝ) → ℝ}
    (hM : Measurable M) (h : ∀ x ∈ posT 3, 0 ≤ M x ∧
      0 ≤ 8 * ((a + b) * crossedDet a b x ^ 2) - a * b * M x) :
    IntegrableOn (fun x => crossedDet a b x ^ (-d / 2) * (M x / crossedDet a b x ^ 2))
      (posT 3) := by
  refine crossed_dom hd ha hb (by fun_prop) (C := 8 * (a + b) / (a * b)) (by positivity)
    fun x hx => ?_
  have hU := crossedDet_pos ha hb hx
  obtain ⟨h1, h2⟩ := h x hx
  rw [abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- A function bounded by powers of the outer lines and of the inner line of the nested photons is
integrable. -/
theorem nested_dom (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) {w : (Fin 3 → ℝ) → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ posT 3,
      |w x| ≤ C * (((a + x 0 + x 2) * (b + x 1)) ^ (-d / 2) * (a + x 0 + x 2)⁻¹)) :
    IntegrableOn w (posT 3) := by
  have hc' : ∀ i, 0 < ![a, b, a] i := fun i => by fin_cases i <;> assumption
  refine integrable_of_powers hw (C := C * a ^ (-(1 - d / 4))) (c := ![a, b, a])
    (p := fun i => ![-(3 / 2), -2, -(3 / 2)] i * (d / 4)) hc'
    (fun i => by fin_cases i <;> simp <;> linarith) fun x hx => (h x hx).trans ?_
  have hx' : ∀ i, 0 < x i := hx
  have h0 := hx' 0
  have h1 := hx' 1
  have h2 := hx' 2
  have hW : 0 < a + x 0 + x 2 := by positivity
  have hY : 0 < b + x 1 := by positivity
  rw [← prod_rpow fun i => add_pos (hx' i) (hc' i), mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have k := Real.rpow_le_rpow (by positivity) (nested_powers ha hb hx) (by linarith : 0 ≤ d / 4)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (Real.rpow_nonneg ha.le _))
  have hW2 : a ≤ a + x 0 + x 2 := by linarith
  generalize a + x 0 + x 2 = W at hW hW2 ⊢
  generalize b + x 1 = Y at hY ⊢
  have e1 : (W * Y) ^ (-d / 2) * W⁻¹ =
      W ^ (-(1 - d / 4)) * ((W ^ 3 * Y ^ 2)⁻¹) ^ (d / 4) := by
    rw [mul_inv, Real.mul_rpow hW.le hY.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast W 3, ← Real.rpow_natCast Y 2, ← Real.rpow_neg hW.le,
      ← Real.rpow_neg hY.le, ← Real.rpow_mul hW.le, ← Real.rpow_mul hY.le, ← mul_assoc,
      ← Real.rpow_add hW, ← Real.rpow_neg_one W, mul_right_comm, ← Real.rpow_add hW]
    congr 2 <;> push_cast <;> ring
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos ha hW2 (by linarith)

/-- The functions that make up the weights with nested photons. -/
theorem nested_mono (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) {M : (Fin 3 → ℝ) → ℝ}
    (hM : Measurable M) (h : ∀ x ∈ posT 3, 0 ≤ M x ∧
      0 ≤ 8 * ((a + b) * ((a + x 0 + x 2) * (b + x 1) ^ 2)) - a * M x) :
    IntegrableOn (fun x => nestedDet a b x ^ (-d / 2) * (M x / nestedDet a b x ^ 2)) (posT 3) := by
  refine nested_dom hd hd4 ha hb (by fun_prop) (C := 8 * (a + b) / a) (by positivity)
    fun x hx => ?_
  have hx' : ∀ i, 0 < x i := hx
  have h0 := hx' 0
  have h1 := hx' 1
  have h2 := hx' 2
  have hU := nestedDet_pos ha hb hx
  have hU' := nestedDet_ge (a := a) hb hx
  obtain ⟨k1, k2⟩ := h x hx
  have hW : 0 < a + x 0 + x 2 := by positivity
  have hY : 0 < b + x 1 := by positivity
  rw [abs_of_nonneg (by positivity), mul_comm, mul_left_comm, mul_comm (_ ^ (-d / 2))]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) hU' (by linarith))
    (by positivity) (by positivity)
  generalize a + x 0 + x 2 = W at hW hU' k2 ⊢
  generalize b + x 1 = Y at hY hU' k2 ⊢
  calc M x / nestedDet a b x ^ 2 ≤ (8 * (a + b) / a * (W * Y ^ 2)) / (W * Y) ^ 2 := by
        refine div_le_div₀ (by positivity) ?_ (by positivity)
          (pow_le_pow_left₀ (by positivity) hU' 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        linarith
    _ = _ := by field_simp

/-- The positivity that `crossed_mono` and `nested_mono` need, for a polynomial with positive
coefficients. -/
macro "mono_pos" : tactic => `(tactic|
  (intro x hx
   have h0 := hx 0
   have h1 := hx 1
   have h2 := hx 2
   try simp only [crossedDet, nestedDet]
   constructor <;> ring_nf <;> positivity))

/-! ### Crossed photons -/

/-- The integrand of the crossed photons that is a derivative in the line `x 0`. -/
def crossedSlope (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope d ((d - 2) ^ 3 / 2 * a) ((d - 2) ^ 3 / 2) ((a + x 1) * (b + x 1 + x 2) - x 1 ^ 2)
      (b + x 1 + x 2) (x 0)

theorem crossedSlope_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    crossedSlope d a b x = crossedDet a b x ^ (-d / 2) * ((((d - 2) ^ 3 / 2 * a + 2 *
        ((d - 2) ^ 3 / 2) * x 0) *
      crossedDet a b x - (d / 2 + 1) * (b + x 1 + x 2) * (((d - 2) ^ 3 / 2 * a) * x 0 +
          ((d - 2) ^ 3 / 2) * x 0 ^ 2)) /
        crossedDet a b x ^ 2) :=
  slope_eq d (by rw [crossedDet]; ring)

/-- The same for the line `x 1` in the middle. -/
def crossedMiddle (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope d (0) ((d - 2) * (d ^ 2 - 10 * d + 8) / 2) ((a + x 0) * (b + x 2)) (a + x 0 + (b + x 2))
      (x 1)

theorem crossedMiddle_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    crossedMiddle d a b x = crossedDet a b x ^ (-d / 2) * (((0 + 2 *
        ((d - 2) * (d ^ 2 - 10 * d + 8) / 2) * x 1) *
      crossedDet a b x - (d / 2 + 1) * (a + x 0 + (b + x 2)) *
          ((0) * x 1 + ((d - 2) * (d ^ 2 - 10 * d + 8) / 2) * x 1 ^ 2)) /
        crossedDet a b x ^ 2) :=
  slope_eq d (by rw [crossedDet]; ring)

/-- The same for the line `x 2`. -/
def crossedEnd (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope d ((d - 2) ^ 3 / 2 * b) ((d - 2) ^ 3 / 2) ((a + x 0 + x 1) * (b + x 1) - x 1 ^ 2)
      (a + x 0 + x 1) (x 2)

theorem crossedEnd_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    crossedEnd d a b x = crossedDet a b x ^ (-d / 2) * ((((d - 2) ^ 3 / 2 * b + 2 *
        ((d - 2) ^ 3 / 2) * x 2) *
      crossedDet a b x - (d / 2 + 1) * (a + x 0 + x 1) * (((d - 2) ^ 3 / 2 * b) * x 2 +
          ((d - 2) ^ 3 / 2) * x 2 ^ 2)) /
        crossedDet a b x ^ 2) :=
  slope_eq d (by rw [crossedDet]; ring)

theorem crossed_first (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 0 * endVertex d a b x) (posT 3) := by
  have m1 := (crossed_mono hd ha hb (M := fun x => x 0 *
    (a * b + a * (x 1 + x 2) + b * x 0 + x 0 * x 1 + x 0 * x 2)) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) / 4) * (d - 2) ^ 3)
  have m2 := (crossed_mono hd ha hb (M := fun x => x 0 * (x 1 * (b + x 2))) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) / 2 * (d ^ 2 - 10 * d + 8))
  refine (m1.add m2).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, endVertex]
  ring

theorem crossed_second (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 1 * midVertex d a b x) (posT 3) := by
  have m1 := (crossed_mono hd ha hb (M := fun x => x 1 *
    (x 1 * (a + b + x 0 + x 2))) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) / 4) * (d ^ 3 - 12 * d ^ 2 + 28 * d - 16))
  have m2 := (crossed_mono hd ha hb (M := fun x => x 1 *
    ((a + x 0) * (b + x 2))) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) / 4 * (6 * d ^ 2 - 36 * d + 32))
  refine (m1.add m2).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, midVertex]
  ring

theorem crossedWave_integrable (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedWave d a b) (posT 3) := by
  have m1 := (crossed_mono hd ha hb (M := fun x => a ^ 2 * (x 1 + x 2) +
    b ^ 2 * (x 0 + x 1) + (a + b) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
    a * b * (a + b + x 0 + x 2)) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) / 2) * (d - 2) ^ 2)
  have m2 := (crossed_mono hd ha hb (M := fun x => a * b * x 1) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) / 2) * (d ^ 2 - 10 * d + 8))
  have m3 := (crossed_mono hd ha hb (M := fun x => x 0 * x 1 * x 2) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) / 2) * (d * (d + 2)))
  refine ((m1.add m2).add m3).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, crossedWave]
  ring

theorem crossedSlope_zero (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedSlope d a b) (posT 3) ∧ ∫ x in posT 3, crossedSlope d a b x = 0 := by
  have m1 := (crossed_mono hd ha hb (M := fun x => (a + 2 * x 0) * crossedDet a b x) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 3 / 2)
  have m2 := (crossed_mono hd ha hb (M := fun x => (b + x 1 + x 2) *
    (a * x 0 + x 0 ^ 2)) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) ^ 3 / 2 * (d / 2 + 1)))
  have h : IntegrableOn (crossedSlope d a b) (posT 3) := by
    refine (m1.add m2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, crossedSlope_eq]
    ring
  refine ⟨h, slope_integral (by linarith) 0 (n₁ := fun _ => (d - 2) ^ 3 / 2 * a)
    (n₂ := fun _ => (d - 2) ^ 3 / 2) (p := fun z => (a + z.1) * (b + z.1 + z.2) - z.1 ^ 2)
        (q := fun z => b + z.1 + z.2) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  have : 0 < a * (b + s + t) + s * (b + t) := by positivity
  linarith

theorem crossedMiddle_zero (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedMiddle d a b) (posT 3) ∧ ∫ x in posT 3, crossedMiddle d a b x = 0 := by
  have m1 := (crossed_mono hd ha hb (M := fun x => x 1 * crossedDet a b x) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) * (d ^ 2 - 10 * d + 8) / 2 * 2)
  have m2 := (crossed_mono hd ha hb (M := fun x => (a + x 0 + (b + x 2)) *
    x 1 ^ 2) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) * (d ^ 2 - 10 * d + 8) / 2 * (d / 2 + 1)))
  have h : IntegrableOn (crossedMiddle d a b) (posT 3) := by
    refine (m1.add m2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, crossedMiddle_eq]
    ring
  refine ⟨h, slope_integral (by linarith) 1 (n₁ := fun _ => 0)
    (n₂ := fun _ => (d - 2) * (d ^ 2 - 10 * d + 8) / 2) (p := fun z => (a + z.1) * (b + z.2))
        (q := fun z => a + z.1 + (b + z.2)) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  positivity

theorem crossedEnd_zero (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedEnd d a b) (posT 3) ∧ ∫ x in posT 3, crossedEnd d a b x = 0 := by
  have m1 := (crossed_mono hd ha hb (M := fun x => (b + 2 * x 2) * crossedDet a b x) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 3 / 2)
  have m2 := (crossed_mono hd ha hb (M := fun x => (a + x 0 + x 1) *
    (b * x 2 + x 2 ^ 2)) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) ^ 3 / 2 * (d / 2 + 1)))
  have h : IntegrableOn (crossedEnd d a b) (posT 3) := by
    refine (m1.add m2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, crossedEnd_eq]
    ring
  refine ⟨h, slope_integral (by linarith) 2 (n₁ := fun _ => (d - 2) ^ 3 / 2 * b)
    (n₂ := fun _ => (d - 2) ^ 3 / 2) (p := fun z => (a + z.1 + z.2) * (b + z.2) - z.2 ^ 2)
        (q := fun z => a + z.1 + z.2) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  have : 0 < (a + s) * (b + t) + t * b := by positivity
  linarith

/-- The crossed self-energy read from the other end. -/
theorem end_reflect (d a b : ℝ) : ∫ x in posT 3, x 2 * endVertex d b a ![x 2, x 1, x 0] =
    ∫ x in posT 3, x 0 * endVertex d b a x := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hp : MeasurePreserving (fun x : Fin 3 → ℝ => x ∘ σ) volume volume :=
    volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (.id volume)
  have he : MeasurableEmbedding (fun x : Fin 3 → ℝ => x ∘ σ) :=
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hs : (fun x : Fin 3 → ℝ => x ∘ σ) ⁻¹' posT 3 = posT 3 :=
    Set.ext fun x => ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  rw [← hp.setIntegral_preimage_emb he, hs]
  refine setIntegral_congr_fun (measurableSet_posT 3) fun x _ => ?_
  have e : x ∘ σ = ![x 2, x 1, x 0] := by
    funext i
    fin_cases i <;> rfl
  simp only [e]
  rfl

/-- **The Ward identity for crossed photons.** -/
theorem crossed_ward (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in posT 3, x 0 * endVertex d a b x) + (∫ x in posT 3, x 1 * midVertex d a b x) +
      (∫ x in posT 3, x 0 * endVertex d b a x) = ∫ x in posT 3, crossedWave d a b x := by
  obtain ⟨s0, z0⟩ := crossedSlope_zero hd ha hb
  obtain ⟨s1, z1⟩ := crossedMiddle_zero hd ha hb
  obtain ⟨s2, z2⟩ := crossedEnd_zero hd ha hb
  have w := crossedWave_integrable hd ha hb
  have f := crossed_first hd ha hb
  have g := crossed_second hd ha hb
  have e : EqOn (fun x : Fin 3 → ℝ => x 2 * endVertex d b a ![x 2, x 1, x 0]) (fun x =>
      crossedWave d a b x + (crossedSlope d a b x + (crossedMiddle d a b x + crossedEnd d a b x)) -
        (x 0 * endVertex d a b x + x 1 * midVertex d a b x)) (posT 3) := by
    intro x hx
    have hU := crossedDet_pos ha hb hx
    have hU' : crossedDet b a ![x 2, x 1, x 0] = crossedDet a b x := by
      simp only [crossedDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    simp only [crossedSlope_eq, crossedMiddle_eq, crossedEnd_eq,
      crossedWave, midVertex, endVertex, hU', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    generalize crossedDet a b x ^ (-d / 2) = E
    have hU0 := hU.ne'
    rw [crossedDet] at hU0 ⊢
    field_simp
    ring
  have h := setIntegral_congr_fun (μ := volume) (measurableSet_posT 3) e
  have i1 := s1.add s2
  have i2 := s0.add i1
  rw [end_reflect] at h
  rw [h]
  have k := integral_sub (w.add i2) (f.add g)
  have k1 := integral_add w i2
  have k2 := integral_add s0 i1
  have k3 := integral_add s1 s2
  have k4 := integral_add f g
  simp only [Pi.add_apply] at k k1 k2 k3 k4
  rw [k, k1, k2, k3, k4, z0, z1, z2]
  ring

/-! ### Nested photons -/

/-- The integrand of the nested photons that is a derivative in the line `x 0`. -/
def nestedSlope (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope d (-((d - 2) ^ 2 * (d - 1)) * b) (0) ((a + x 2) * (b + x 1) + b * x 1) (b + x 1) (x 0)

theorem nestedSlope_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    nestedSlope d a b x = nestedDet a b x ^ (-d / 2) * (((-((d - 2) ^ 2 * (d - 1)) * b + 2 * (0) * x
        0) *
      nestedDet a b x - (d / 2 + 1) * (b + x 1) * ((-((d - 2) ^ 2 * (d - 1)) * b) * x 0 + (0) * x 0
          ^ 2)) /
        nestedDet a b x ^ 2) :=
  slope_eq d (by rw [nestedDet]; ring)

/-- The same for the inner line `x 1`. -/
def nestedMiddle (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope d ((d - 2) ^ 3 / 2 * b) ((d - 2) ^ 3 / 2) ((a + x 0 + x 2) * b) (a + x 0 + x 2 + b) (x 1)

theorem nestedMiddle_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    nestedMiddle d a b x = nestedDet a b x ^ (-d / 2) * ((((d - 2) ^ 3 / 2 * b + 2 *
        ((d - 2) ^ 3 / 2) * x 1) *
      nestedDet a b x - (d / 2 + 1) * (a + x 0 + x 2 + b) * (((d - 2) ^ 3 / 2 * b) * x 1 +
          ((d - 2) ^ 3 / 2) * x 1 ^ 2)) /
        nestedDet a b x ^ 2) :=
  slope_eq d (by rw [nestedDet]; ring)

/-- The same for the line `x 2`. -/
def nestedEnd (d a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope d (-(d - 2) ^ 2 * b) (0) ((a + x 0) * (b + x 1) + b * x 1) (b + x 1) (x 2)

theorem nestedEnd_eq (d a b : ℝ) (x : Fin 3 → ℝ) :
    nestedEnd d a b x = nestedDet a b x ^ (-d / 2) * (((-(d - 2) ^ 2 * b + 2 * (0) * x 2) *
      nestedDet a b x - (d / 2 + 1) * (b + x 1) * ((-(d - 2) ^ 2 * b) * x 2 + (0) * x 2 ^ 2)) /
        nestedDet a b x ^ 2) :=
  slope_eq d (by rw [nestedDet]; ring)

theorem ringDet_nested (a b : ℝ) (x : Fin 3 → ℝ) : ringDet a b (x 0 + x 2) (x 1) =
    nestedDet a b x := by
  rw [ringDet, nestedDet]
  ring

theorem nested_first (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 0 * outerVertex d a b (x 0 + x 2) (x 1)) (posT 3) := by
  have m1 := (nested_mono hd hd4 ha hb (M := fun x => x 0 * (b * (b + x 1))) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 3 * (d + 2) / 4)
  refine (m1).congr (.of_forall fun x => ?_)
  simp only [outerVertex, ringDet_nested]
  ring

theorem nested_second (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 1 * innerVertex d a b (x 0 + x 2) (x 1)) (posT 3) := by
  have m1 := (nested_mono hd hd4 ha hb (M := fun x => x 1 * (a * b +
    (a + b) * x 1 + b * (x 0 + x 2) + (x 0 + x 2) * x 1)) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) ^ 2 / 4) * (d - 2) ^ 2)
  have m2 := (nested_mono hd hd4 ha hb (M := fun x => x 1 * b ^ 2) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) ^ 2 / 4) * (d * (d + 2)))
  refine (m1.add m2).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, innerVertex, ringDet_nested]
  ring

theorem nestedWave_integrable (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedWave d a b) (posT 3) := by
  have m1 := (nested_mono hd hd4 ha hb (M := fun x => a * b * (b + x 1)) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 2 * (d + 2) / 2)
  refine (m1).congr (.of_forall fun x => ?_)
  simp only [nestedWave]
  ring

theorem nestedSlope_zero (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedSlope d a b) (posT 3) ∧ ∫ x in posT 3, nestedSlope d a b x = 0 := by
  have m1 := (nested_mono hd hd4 ha hb (M := fun x => b * nestedDet a b x) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) ^ 2 * (d - 1)))
  have m2 := (nested_mono hd hd4 ha hb (M := fun x => (b + x 1) * (b * x 0)) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 2 * (d - 1) * (d / 2 + 1))
  have h : IntegrableOn (nestedSlope d a b) (posT 3) := by
    refine (m1.add m2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, nestedSlope_eq]
    ring
  refine ⟨h, slope_integral (by linarith) 0 (n₁ := fun _ => -((d - 2) ^ 2 * (d - 1)) * b)
    (n₂ := fun _ => 0) (p := fun z => (a + z.2) * (b + z.1) + b * z.1) (q := fun z => b + z.1) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  positivity

theorem nestedMiddle_zero (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedMiddle d a b) (posT 3) ∧ ∫ x in posT 3, nestedMiddle d a b x = 0 := by
  have m1 := (nested_mono hd hd4 ha hb (M := fun x => (b + 2 * x 1) * nestedDet a b x) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 3 / 2)
  have m2 := (nested_mono hd hd4 ha hb (M := fun x => (a + x 0 + x 2 + b) *
    (b * x 1 + x 1 ^ 2)) (by fun_prop)
    (by mono_pos)).const_mul (-((d - 2) ^ 3 / 2 * (d / 2 + 1)))
  have h : IntegrableOn (nestedMiddle d a b) (posT 3) := by
    refine (m1.add m2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, nestedMiddle_eq]
    ring
  refine ⟨h, slope_integral (by linarith) 1 (n₁ := fun _ => (d - 2) ^ 3 / 2 * b)
    (n₂ := fun _ => (d - 2) ^ 3 / 2) (p := fun z => (a + z.1 + z.2) * b)
        (q := fun z => a + z.1 + z.2 + b) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  positivity

theorem nestedEnd_zero (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedEnd d a b) (posT 3) ∧ ∫ x in posT 3, nestedEnd d a b x = 0 := by
  have m1 := (nested_mono hd hd4 ha hb (M := fun x => b * nestedDet a b x) (by fun_prop)
    (by mono_pos)).const_mul (-(d - 2) ^ 2)
  have m2 := (nested_mono hd hd4 ha hb (M := fun x => (b + x 1) * (b * x 2)) (by fun_prop)
    (by mono_pos)).const_mul ((d - 2) ^ 2 * (d / 2 + 1))
  have h : IntegrableOn (nestedEnd d a b) (posT 3) := by
    refine (m1.add m2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, nestedEnd_eq]
    ring
  refine ⟨h, slope_integral (by linarith) 2 (n₁ := fun _ => -(d - 2) ^ 2 * b)
    (n₂ := fun _ => 0) (p := fun z => (a + z.1) * (b + z.2) + b * z.2) (q := fun z => b + z.2) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  positivity

/-- **The Ward identity for nested photons.** A vertex can be in two outer lines, one before and one
after the line `x 1`; they have equal integrals. -/
theorem nested_ward (hd : 3 < d) (hd4 : d ≤ 4) (ha : 0 < a) (hb : 0 < b) :
    2 * (∫ x in posT 3, x 0 * outerVertex d a b (x 0 + x 2) (x 1)) +
      (∫ x in posT 3, x 1 * innerVertex d a b (x 0 + x 2) (x 1)) =
        ∫ x in posT 3, nestedWave d a b x := by
  obtain ⟨s0, z0⟩ := nestedSlope_zero hd hd4 ha hb
  obtain ⟨s1, z1⟩ := nestedMiddle_zero hd hd4 ha hb
  obtain ⟨s2, z2⟩ := nestedEnd_zero hd hd4 ha hb
  have w := nestedWave_integrable hd hd4 ha hb
  have f := (nested_first hd hd4 ha hb).const_mul 2
  have e : EqOn (fun x : Fin 3 → ℝ => x 1 * innerVertex d a b (x 0 + x 2) (x 1)) (fun x =>
      nestedWave d a b x + (nestedSlope d a b x + (nestedMiddle d a b x + nestedEnd d a b x)) -
        2 * (x 0 * outerVertex d a b (x 0 + x 2) (x 1))) (posT 3) := by
    intro x hx
    have hU := nestedDet_pos ha hb hx
    simp only [nestedSlope_eq, nestedMiddle_eq, nestedEnd_eq,
      nestedWave, outerVertex, innerVertex, ringDet_nested]
    generalize nestedDet a b x ^ (-d / 2) = E
    have hU0 := hU.ne'
    rw [nestedDet] at hU0 ⊢
    field_simp
    ring
  have h := setIntegral_congr_fun (μ := volume) (measurableSet_posT 3) e
  have i1 := s1.add s2
  have i2 := s0.add i1
  rw [h]
  have k := integral_sub (w.add i2) f
  have k1 := integral_add w i2
  have k2 := integral_add s0 i1
  have k3 := integral_add s1 s2
  simp only [Pi.add_apply] at k k1 k2 k3
  rw [k, k1, k2, k3, z0, z1, z2, integral_const_mul]
  ring

end Weights

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
