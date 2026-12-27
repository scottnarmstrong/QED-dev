/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerTerms
public import QED.FourLoop.SetOneD.InnerRatioIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ward identities of the inner loops with both photons

The integrals of the weights of the vertices in the lines of a self-energy with both photons, with
the parameter of the line as a factor, add up to the integral of the part of the weight of the
self-energy that is a derivative of the remaining loop: `crossed_ward` for crossed and `nested_ward`
for nested photons. The differences of the integrands are sums of derivatives in the parameters of
the lines, whose integrals vanish (`slope_integral`). The other theorems are the integrability of
the single weights.
-/

@[expose] public section

open MeasureTheory Set Filter
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Topology

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Derivatives in one line -/

/-- The derivative in `r` of `(n₁ r + n₂ r ^ 2) / (p + q r) ^ 3`. -/
def slope (n₁ n₂ p q r : ℝ) : ℝ :=
  (n₁ + 2 * n₂ * r) / (p + q * r) ^ 3 - 3 * q * (n₁ * r + n₂ * r ^ 2) / (p + q * r) ^ 4

theorem slope_eq {n₁ n₂ p q r U : ℝ} (hU : p + q * r = U) (h : U ≠ 0) : slope n₁ n₂ p q r =
    ((n₁ + 2 * n₂ * r) * U - 3 * q * (n₁ * r + n₂ * r ^ 2)) / U ^ 4 := by
  rw [slope, hU]
  field_simp

theorem slope_hasDerivAt (n₁ n₂ : ℝ) {p q r : ℝ} (h : p + q * r ≠ 0) :
    HasDerivAt (fun r => (n₁ * r + n₂ * r ^ 2) * (p + q * r)⁻¹ ^ 3) (slope n₁ n₂ p q r) r := by
  have h1 := (linear_inv_hasDerivAt h).fun_pow 3
  have h2 : HasDerivAt (fun r => n₁ * r + n₂ * r ^ 2) (n₁ + 2 * n₂ * r) r := by
    refine (((hasDerivAt_id' r).const_mul n₁).add
      (((hasDerivAt_id' r).fun_pow 2).const_mul n₂)).congr_deriv ?_
    simp
    ring
  refine (h2.fun_mul h1).congr_deriv ?_
  rw [slope]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  generalize p + q * r = U at h ⊢
  field_simp
  ring

theorem slope_tendsto (n₁ n₂ : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun r => (n₁ * r + n₂ * r ^ 2) * (p + q * r)⁻¹ ^ 3) atTop (𝓝 0) := by
  refine (cubic_tendsto (p := p) (n₂ / q ^ 2) (n₁ / q - 2 * n₂ * p / q ^ 2)
    (n₂ * p ^ 2 / q ^ 2 - n₁ * p / q) hq).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  have h : 0 < p + q * r := by positivity
  field_simp
  ring

/-- **The integral of a derivative in the line `i` vanishes.** -/
theorem slope_integral (i : Fin 3) {n₁ n₂ p q : ℝ × ℝ → ℝ}
    (hw : IntegrableOn (fun x => slope (n₁ (lastAt i x).1) (n₂ (lastAt i x).1) (p (lastAt i x).1)
      (q (lastAt i x).1) (lastAt i x).2) (posT 3))
    (hp : ∀ s t, 0 < s → 0 < t → 0 < p (s, t)) (hq : ∀ s t, 0 < s → 0 < t → 0 < q (s, t)) :
    ∫ x in posT 3, slope (n₁ (lastAt i x).1) (n₂ (lastAt i x).1) (p (lastAt i x).1)
      (q (lastAt i x).1) (lastAt i x).2 = 0 := by
  rw [integral_three i hw (f := fun z => slope (n₁ z.1) (n₂ z.1) (p z.1) (q z.1) z.2)
    (fun _ => rfl) (P := fun z r => (n₁ z * r + n₂ z * r ^ 2) * (p z + q z * r)⁻¹ ^ 3)
    (Q := fun _ _ => 0) (R := fun _ => 0) (fun s t hs ht => ⟨fun r hr => ?_, ?_⟩)
    (fun s _ => ⟨fun r _ => ?_, tendsto_const_nhds⟩) ⟨fun r _ => ?_, tendsto_const_nhds⟩, neg_zero]
  · have h1 := hp s t hs ht
    have h2 := hq s t hs ht
    exact slope_hasDerivAt _ _ (by positivity)
  · exact slope_tendsto _ _ (hp s t hs ht) (hq s t hs ht)
  · simpa using hasDerivAt_const r (0 : ℝ)
  · simpa using hasDerivAt_const r (0 : ℝ)

section Weights

variable {a b : ℝ}

/-! ### Crossed photons -/

/-- The integrand of the crossed photons that is a derivative in the line `x 0`. -/
def crossedSlope (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope (4 * a) 4 ((a + x 1) * (b + x 1 + x 2) - x 1 ^ 2) (b + x 1 + x 2) (x 0)

/-- The same for the line `x 1` in the middle. -/
def crossedMiddle (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope 0 (-16) ((a + x 0) * (b + x 2)) (a + x 0 + (b + x 2)) (x 1)

/-- The same for the line `x 2`. -/
def crossedEnd (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope (4 * b) 4 ((a + x 0 + x 1) * (b + x 1) - x 1 ^ 2) (a + x 0 + x 1) (x 2)

theorem crossed_first (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 0 * endVertex a b x) (posT 3) := by
  refine crossed_quartic ha hb (by unfold endVertex crossedDet; fun_prop) 8 (by norm_num)
    (N := fun x => x 0 * (-4 * (4 * x 1 * x 2 + x 0 * x 2 + x 0 * x 1 + 4 * b * x 1 + b * x 0 +
      a * x 2 + a * x 1 + a * b))) (fun x _ => by rw [endVertex, ← mul_div_assoc]) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [crossedDet]
  constructor <;> ring_nf <;> positivity

theorem crossed_second (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 1 * midVertex a b x) (posT 3) := by
  refine crossed_quartic ha hb (by unfold midVertex crossedDet; fun_prop) 8 (by norm_num)
    (N := fun x => x 1 * (8 * (2 * x 1 * (a + b + x 0 + x 2) - (a + x 0) * (b + x 2))))
    (fun x _ => by rw [midVertex, ← mul_div_assoc]) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [crossedDet]
  constructor <;> ring_nf <;> positivity

theorem crossedWave_integrable (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedWave a b) (posT 3) := by
  refine crossed_quartic ha hb (by unfold crossedWave crossedDet; fun_prop) 8 (by norm_num)
    (N := fun x => -4 * (6 * x 0 * x 1 * x 2 + (a + b) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
      a ^ 2 * (x 1 + x 2) + b ^ 2 * (x 0 + x 1) + a * b * (x 0 + x 2 - 4 * x 1) +
      a * b * (a + b))) (fun x _ => rfl) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [crossedDet]
  constructor <;> ring_nf <;> positivity

theorem crossedSlope_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    crossedSlope a b x = ((4 * a + 2 * 4 * x 0) * crossedDet a b x -
      3 * (b + x 1 + x 2) * (4 * a * x 0 + 4 * x 0 ^ 2)) / crossedDet a b x ^ 4 :=
  slope_eq (by rw [crossedDet]; ring) (crossedDet_pos ha hb hx).ne'

theorem crossedMiddle_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    crossedMiddle a b x = ((0 + 2 * (-16) * x 1) * crossedDet a b x -
      3 * (a + x 0 + (b + x 2)) * (0 * x 1 + -16 * x 1 ^ 2)) / crossedDet a b x ^ 4 :=
  slope_eq (by rw [crossedDet]; ring) (crossedDet_pos ha hb hx).ne'

theorem crossedEnd_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    crossedEnd a b x = ((4 * b + 2 * 4 * x 2) * crossedDet a b x -
      3 * (a + x 0 + x 1) * (4 * b * x 2 + 4 * x 2 ^ 2)) / crossedDet a b x ^ 4 :=
  slope_eq (by rw [crossedDet]; ring) (crossedDet_pos ha hb hx).ne'

theorem crossedSlope_zero (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedSlope a b) (posT 3) ∧ ∫ x in posT 3, crossedSlope a b x = 0 := by
  have h : IntegrableOn (crossedSlope a b) (posT 3) := by
    refine crossed_quartic ha hb (by unfold crossedSlope slope; fun_prop) 8 (by norm_num)
      (fun x hx => crossedSlope_eq ha hb hx) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [crossedDet]
    constructor <;> ring_nf <;> positivity
  refine ⟨h, slope_integral 0 (n₁ := fun _ => 4 * a) (n₂ := fun _ => 4)
    (p := fun z => (a + z.1) * (b + z.1 + z.2) - z.1 ^ 2) (q := fun z => b + z.1 + z.2) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  have : 0 < a * (b + s + t) + s * (b + t) := by positivity
  linarith

theorem crossedMiddle_zero (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedMiddle a b) (posT 3) ∧ ∫ x in posT 3, crossedMiddle a b x = 0 := by
  have h : IntegrableOn (crossedMiddle a b) (posT 3) := by
    refine crossed_quartic ha hb (by unfold crossedMiddle slope; fun_prop) 8 (by norm_num)
      (fun x hx => crossedMiddle_eq ha hb hx) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [crossedDet]
    constructor <;> ring_nf <;> positivity
  exact ⟨h, slope_integral 1 (n₁ := fun _ => 0) (n₂ := fun _ => -16)
    (p := fun z => (a + z.1) * (b + z.2)) (q := fun z => a + z.1 + (b + z.2)) h
    (fun s t hs ht => by positivity) fun s t hs ht => by positivity⟩

theorem crossedEnd_zero (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedEnd a b) (posT 3) ∧ ∫ x in posT 3, crossedEnd a b x = 0 := by
  have h : IntegrableOn (crossedEnd a b) (posT 3) := by
    refine crossed_quartic ha hb (by unfold crossedEnd slope; fun_prop) 8 (by norm_num)
      (fun x hx => crossedEnd_eq ha hb hx) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [crossedDet]
    constructor <;> ring_nf <;> positivity
  refine ⟨h, slope_integral 2 (n₁ := fun _ => 4 * b) (n₂ := fun _ => 4)
    (p := fun z => (a + z.1 + z.2) * (b + z.2) - z.2 ^ 2) (q := fun z => a + z.1 + z.2) h
    (fun s t hs ht => ?_) fun s t hs ht => by positivity⟩
  have : 0 < (a + s) * (b + t) + t * b := by positivity
  linarith

/-- The crossed self-energy read from the other end. -/
theorem end_reflect (a b : ℝ) : ∫ x in posT 3, x 2 * endVertex b a ![x 2, x 1, x 0] =
    ∫ x in posT 3, x 0 * endVertex b a x := by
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
theorem crossed_ward (ha : 0 < a) (hb : 0 < b) :
    (∫ x in posT 3, x 0 * endVertex a b x) + (∫ x in posT 3, x 1 * midVertex a b x) +
      (∫ x in posT 3, x 0 * endVertex b a x) = ∫ x in posT 3, crossedWave a b x := by
  obtain ⟨s0, z0⟩ := crossedSlope_zero ha hb
  obtain ⟨s1, z1⟩ := crossedMiddle_zero ha hb
  obtain ⟨s2, z2⟩ := crossedEnd_zero ha hb
  have w := crossedWave_integrable ha hb
  have f := crossed_first ha hb
  have g := crossed_second ha hb
  have e : EqOn (fun x : Fin 3 → ℝ => x 2 * endVertex b a ![x 2, x 1, x 0]) (fun x =>
      crossedWave a b x + (crossedSlope a b x + (crossedMiddle a b x + crossedEnd a b x)) -
        (x 0 * endVertex a b x + x 1 * midVertex a b x)) (posT 3) := by
    intro x hx
    have hU := crossedDet_pos ha hb hx
    have hU' : crossedDet b a ![x 2, x 1, x 0] = crossedDet a b x := by
      simp only [crossedDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    simp only [crossedSlope_eq ha hb hx, crossedMiddle_eq ha hb hx, crossedEnd_eq ha hb hx,
      crossedWave, midVertex, endVertex, hU', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, ← add_div,
      ← add_div, ← sub_div]
    congr 1
    rw [crossedDet]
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
def nestedSlope (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope (-12 * b) 0 ((a + x 2) * (b + x 1) + b * x 1) (b + x 1) (x 0)

/-- The same for the inner line `x 1`. -/
def nestedMiddle (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope (4 * b) 4 ((a + x 0 + x 2) * b) (a + x 0 + x 2 + b) (x 1)

/-- The same for the line `x 2`. -/
def nestedEnd (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  slope (-4 * b) 0 ((a + x 0) * (b + x 1) + b * x 1) (b + x 1) (x 2)

theorem nestedSlope_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    nestedSlope a b x = ((-12 * b + 2 * 0 * x 0) * nestedDet a b x -
      3 * (b + x 1) * (-12 * b * x 0 + 0 * x 0 ^ 2)) / nestedDet a b x ^ 4 :=
  slope_eq (by rw [nestedDet]; ring) (nestedDet_pos ha hb hx).ne'

theorem nestedMiddle_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    nestedMiddle a b x = ((4 * b + 2 * 4 * x 1) * nestedDet a b x -
      3 * (a + x 0 + x 2 + b) * (4 * b * x 1 + 4 * x 1 ^ 2)) / nestedDet a b x ^ 4 :=
  slope_eq (by rw [nestedDet]; ring) (nestedDet_pos ha hb hx).ne'

theorem nestedEnd_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    nestedEnd a b x = ((-4 * b + 2 * 0 * x 2) * nestedDet a b x -
      3 * (b + x 1) * (-4 * b * x 2 + 0 * x 2 ^ 2)) / nestedDet a b x ^ 4 :=
  slope_eq (by rw [nestedDet]; ring) (nestedDet_pos ha hb hx).ne'

theorem outerVertex_eq (a b : ℝ) (x : Fin 3 → ℝ) : outerVertex a b (x 0 + x 2) (x 1) =
    12 * b * (b + x 1) / nestedDet a b x ^ 4 := by
  rw [outerVertex, nestedDet]
  congr 2
  ring

theorem innerVertex_eq (a b : ℝ) (x : Fin 3 → ℝ) : innerVertex a b (x 0 + x 2) (x 1) =
    -4 * ((x 0 + x 2) * x 1 + b * (x 0 + x 2) + b * x 1 + 6 * b ^ 2 + a * x 1 + a * b) /
      nestedDet a b x ^ 4 := by
  rw [innerVertex, nestedDet]
  congr 2
  ring

theorem nested_first (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 0 * outerVertex a b (x 0 + x 2) (x 1)) (posT 3) := by
  refine nested_quartic ha hb (by unfold outerVertex; fun_prop) 50 (by norm_num)
    (N := fun x => x 0 * (12 * b * (b + x 1)))
    (fun x _ => by rw [outerVertex_eq, ← mul_div_assoc]) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  constructor <;> ring_nf <;> positivity

theorem nested_second (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => x 1 * innerVertex a b (x 0 + x 2) (x 1)) (posT 3) := by
  refine nested_quartic ha hb (by unfold innerVertex; fun_prop) 50 (by norm_num)
    (N := fun x => x 1 * (-4 * ((x 0 + x 2) * x 1 + b * (x 0 + x 2) + b * x 1 + 6 * b ^ 2 +
      a * x 1 + a * b)))
    (fun x _ => by rw [innerVertex_eq, ← mul_div_assoc]) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  constructor <;> ring_nf <;> positivity

theorem nestedWave_integrable (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedWave a b) (posT 3) := by
  refine nested_quartic ha hb (by unfold nestedWave nestedDet; fun_prop) 50 (by norm_num)
    (N := fun x => 12 * a * b * (b + x 1)) (fun x _ => rfl) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  constructor <;> ring_nf <;> positivity

theorem nestedSlope_zero (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedSlope a b) (posT 3) ∧ ∫ x in posT 3, nestedSlope a b x = 0 := by
  have h : IntegrableOn (nestedSlope a b) (posT 3) := by
    refine nested_quartic ha hb (by unfold nestedSlope slope; fun_prop) 50 (by norm_num)
      (fun x hx => nestedSlope_eq ha hb hx) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [nestedDet]
    constructor <;> ring_nf <;> positivity
  exact ⟨h, slope_integral 0 (n₁ := fun _ => -12 * b) (n₂ := fun _ => 0)
    (p := fun z => (a + z.2) * (b + z.1) + b * z.1) (q := fun z => b + z.1) h
    (fun s t hs ht => by positivity) fun s t hs ht => by positivity⟩

theorem nestedMiddle_zero (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedMiddle a b) (posT 3) ∧ ∫ x in posT 3, nestedMiddle a b x = 0 := by
  have h : IntegrableOn (nestedMiddle a b) (posT 3) := by
    refine nested_quartic ha hb (by unfold nestedMiddle slope; fun_prop) 50 (by norm_num)
      (fun x hx => nestedMiddle_eq ha hb hx) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [nestedDet]
    constructor <;> ring_nf <;> positivity
  exact ⟨h, slope_integral 1 (n₁ := fun _ => 4 * b) (n₂ := fun _ => 4)
    (p := fun z => (a + z.1 + z.2) * b) (q := fun z => a + z.1 + z.2 + b) h
    (fun s t hs ht => by positivity) fun s t hs ht => by positivity⟩

theorem nestedEnd_zero (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedEnd a b) (posT 3) ∧ ∫ x in posT 3, nestedEnd a b x = 0 := by
  have h : IntegrableOn (nestedEnd a b) (posT 3) := by
    refine nested_quartic ha hb (by unfold nestedEnd slope; fun_prop) 50 (by norm_num)
      (fun x hx => nestedEnd_eq ha hb hx) fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [nestedDet]
    constructor <;> ring_nf <;> positivity
  exact ⟨h, slope_integral 2 (n₁ := fun _ => -4 * b) (n₂ := fun _ => 0)
    (p := fun z => (a + z.1) * (b + z.2) + b * z.2) (q := fun z => b + z.2) h
    (fun s t hs ht => by positivity) fun s t hs ht => by positivity⟩

/-- **The Ward identity for nested photons.** A vertex can be in two outer lines, one before and one
after the line `x 1`; they have equal integrals. -/
theorem nested_ward (ha : 0 < a) (hb : 0 < b) :
    2 * (∫ x in posT 3, x 0 * outerVertex a b (x 0 + x 2) (x 1)) +
      (∫ x in posT 3, x 1 * innerVertex a b (x 0 + x 2) (x 1)) =
        ∫ x in posT 3, nestedWave a b x := by
  obtain ⟨s0, z0⟩ := nestedSlope_zero ha hb
  obtain ⟨s1, z1⟩ := nestedMiddle_zero ha hb
  obtain ⟨s2, z2⟩ := nestedEnd_zero ha hb
  have w := nestedWave_integrable ha hb
  have f := (nested_first ha hb).const_mul 2
  have e : EqOn (fun x : Fin 3 → ℝ => x 1 * innerVertex a b (x 0 + x 2) (x 1)) (fun x =>
      nestedWave a b x + (nestedSlope a b x + (nestedMiddle a b x + nestedEnd a b x)) -
        2 * (x 0 * outerVertex a b (x 0 + x 2) (x 1))) (posT 3) := by
    intro x hx
    have hU := nestedDet_pos ha hb hx
    simp only [nestedSlope_eq ha hb hx, nestedMiddle_eq ha hb hx, nestedEnd_eq ha hb hx,
      nestedWave, outerVertex_eq, innerVertex_eq]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, ← add_div,
      ← sub_div]
    congr 1
    rw [nestedDet]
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

end QED.FourLoop.QuenchedLoop.Electron
