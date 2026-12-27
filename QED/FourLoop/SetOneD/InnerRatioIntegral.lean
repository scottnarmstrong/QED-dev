/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerRatio
public import QED.FourLoop.SetOneD.ElectronSchwinger
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integrals of the weights of the inner loops with two photons

* `crossedStatement`, `nestedStatement`: the integrals of `crossedWeight` and `nestedWeight` over
  the parameters of the inner lines, with absolute convergence;
* `tableRatio_eq_massRatio`: the ratio from the subtraction terms is the one of the mass term.

The convergence comes from a bound by a product of powers of the single variables. Then the
integrals are done one variable after the other, each with an explicit primitive.
-/

@[expose] public section

open MeasureTheory Set Filter
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Topology

namespace QED.FourLoop.QuenchedLoop.Electron

/-! ### One variable after the other -/

/-- The half line with Lebesgue measure. -/
noncomputable abbrev half : Measure ℝ := volume.restrict (Ioi 0)

/-- The integral over the last variable with a primitive that vanishes at infinity. -/
theorem integral_last {T : Type} [MeasurableSpace T] {ν : Measure T} [SFinite ν] {f : T × ℝ → ℝ}
    {P : T → ℝ → ℝ} (hf : Integrable f (ν.prod half))
    (hd : ∀ᵐ t ∂ν, (∀ r, 0 ≤ r → HasDerivAt (P t) (f (t, r)) r) ∧ Tendsto (P t) atTop (𝓝 0)) :
    Integrable (fun t => -P t 0) ν ∧ ∫ z, f z ∂(ν.prod half) = ∫ t, -P t 0 ∂ν := by
  have e : (fun t => ∫ r, f (t, r) ∂half) =ᵐ[ν] fun t => -P t 0 := by
    filter_upwards [hd, hf.prod_right_ae] with t ht hi
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r hr => ht.1 r hr) hi ht.2, zero_sub]
  exact ⟨hf.integral_prod_left.congr e, by rw [integral_prod _ hf, integral_congr_ae e]⟩

/-- The three variables with the variable number `i` in the last place. -/
def lastAt (i : Fin 3) (x : Fin 3 → ℝ) : (ℝ × ℝ) × ℝ :=
  ((x (i.succAbove 0), x (i.succAbove 1)), x i)

theorem lastAt_measure (i : Fin 3) : ∃ e : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ, (∀ x, e x = lastAt i x) ∧
    MeasurePreserving e (volume.restrict (posT 3)) ((half.prod half).prod half) := by
  let e := ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)).trans
      MeasurableEquiv.prodComm
  refine ⟨e, fun x => rfl, ?_⟩
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => half) i
  have h2 := (MeasurePreserving.id half).prod (measurePreserving_finTwoArrow half)
  rw [posT_measure]
  exact Measure.measurePreserving_swap.comp (h2.comp h1)

/-- **Three integrals one after the other**, with primitives that vanish at infinity. -/
theorem integral_three (i : Fin 3) {w : (Fin 3 → ℝ) → ℝ} {f : (ℝ × ℝ) × ℝ → ℝ}
    (hw : IntegrableOn w (posT 3)) (e : ∀ x, w x = f (lastAt i x)) {P : ℝ × ℝ → ℝ → ℝ}
    {Q : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (h1 : ∀ s t, 0 < s → 0 < t → (∀ r, 0 ≤ r → HasDerivAt (P (s, t)) (f ((s, t), r)) r) ∧
      Tendsto (P (s, t)) atTop (𝓝 0))
    (h2 : ∀ s, 0 < s → (∀ r, 0 ≤ r → HasDerivAt (Q s) (-P (s, r) 0) r) ∧
      Tendsto (Q s) atTop (𝓝 0))
    (h3 : (∀ r, 0 ≤ r → HasDerivAt R (-Q r 0) r) ∧ Tendsto R atTop (𝓝 0)) :
    ∫ x in posT 3, w x = -R 0 := by
  obtain ⟨E, hE, hm⟩ := lastAt_measure i
  have hwf : w = f ∘ E := funext fun x => by rw [e, Function.comp_apply, hE]
  have i1 : Integrable f ((half.prod half).prod half) := by
    rw [IntegrableOn, hwf] at hw
    exact (hm.integrable_comp_emb E.measurableEmbedding).1 hw
  obtain ⟨i2, e2⟩ := integral_last i1 (P := P) (by
    rw [half, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact h1 p.1 p.2 hp.1 hp.2)
  obtain ⟨i3, e3⟩ := integral_last i2 (P := Q) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using h2 s hs)
  rw [hwf]
  refine (hm.integral_comp E.measurableEmbedding f).trans ?_
  rw [e2, e3, integral_Ioi_of_hasDerivAt_of_tendsto' (fun r hr => h3.1 r hr) i3 h3.2, zero_sub]

/-! ### Integrability -/

/-- A product of powers of the single variables is integrable. -/
theorem powers_integrable {c p : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) (hp : ∀ i, p i < -1) :
    IntegrableOn (fun x : Fin 3 → ℝ => ∏ i, (x i + c i) ^ p i) (posT 3) := by
  rw [IntegrableOn, posT_measure]
  exact Integrable.fintype_prod (f := fun i t => (t + c i) ^ p i) fun i =>
    integrableOn_add_rpow_Ioi_of_lt (hp i) (by linarith [hc i])

theorem integrable_of_powers {w : (Fin 3 → ℝ) → ℝ} (hw : Measurable w) {c p : Fin 3 → ℝ} {C : ℝ}
    (hc : ∀ i, 0 < c i) (hp : ∀ i, p i < -1)
    (h : ∀ x ∈ posT 3, |w x| ≤ C * ∏ i, (x i + c i) ^ p i) : IntegrableOn w (posT 3) := by
  refine ((powers_integrable hc hp).const_mul C).mono' hw.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posT 3)] with x hx using h x hx

/-! ### Reciprocals of linear functions -/

section Linear

variable {p q : ℝ}

theorem linear_inv_hasDerivAt {r : ℝ} (h : p + q * r ≠ 0) :
    HasDerivAt (fun r => (p + q * r)⁻¹) (-q / (p + q * r) ^ 2) r := by
  have h1 : HasDerivAt (fun r => p + q * r) q r := by
    simpa using ((hasDerivAt_id r).const_mul q).const_add p
  exact h1.fun_inv h

theorem linear_inv_tendsto (hq : 0 < q) :
    Tendsto (fun r => (p + q * r)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ p (tendsto_id.const_mul_atTop hq)).inv_tendsto_atTop

/-- The primitive with three powers of a reciprocal. -/
theorem cubic_hasDerivAt (k₁ k₂ k₃ : ℝ) {r : ℝ} (h : p + q * r ≠ 0) :
    HasDerivAt (fun r => k₁ * (p + q * r)⁻¹ + k₂ * (p + q * r)⁻¹ ^ 2 + k₃ * (p + q * r)⁻¹ ^ 3)
      (-q * (k₁ / (p + q * r) ^ 2 + 2 * k₂ / (p + q * r) ^ 3 + 3 * k₃ / (p + q * r) ^ 4)) r := by
  have h1 := linear_inv_hasDerivAt (p := p) (q := q) h
  refine (((h1.const_mul k₁).add ((h1.fun_pow 2).const_mul k₂)).add
    ((h1.fun_pow 3).const_mul k₃)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize p + q * r = U at h ⊢
  field_simp
  ring

theorem cubic_tendsto (k₁ k₂ k₃ : ℝ) (hq : 0 < q) :
    Tendsto (fun r => k₁ * (p + q * r)⁻¹ + k₂ * (p + q * r)⁻¹ ^ 2 + k₃ * (p + q * r)⁻¹ ^ 3)
      atTop (𝓝 0) := by
  have h := linear_inv_tendsto (p := p) hq
  simpa using ((h.const_mul k₁).add ((h.pow 2).const_mul k₂)).add ((h.pow 3).const_mul k₃)

/-- The logarithm of `1 + c / (d + r)`. -/
theorem log_hasDerivAt {c d r : ℝ} (hd : 0 < d + r) (hc : 0 < c + d + r) :
    HasDerivAt (fun r => Real.log (1 + c * (d + r)⁻¹)) (1 / (c + d + r) - 1 / (d + r)) r := by
  have h1 : HasDerivAt (fun r => (d + r)⁻¹) (-1 / (d + r) ^ 2) r :=
    ((hasDerivAt_id r).const_add d).fun_inv hd.ne'
  have h2 : 1 + c * (d + r)⁻¹ = (c + d + r) / (d + r) := by
    field_simp
    ring
  refine (((h1.const_mul c).const_add 1).log (by rw [h2]; positivity)).congr_deriv ?_
  rw [h2]
  field_simp
  ring

theorem shift_inv_tendsto (d : ℝ) : Tendsto (fun r : ℝ => (d + r)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ d tendsto_id).inv_tendsto_atTop

theorem log_tendsto (c d : ℝ) :
    Tendsto (fun r : ℝ => Real.log (1 + c * (d + r)⁻¹)) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => 1 + c * (d + r)⁻¹) atTop (𝓝 1) := by
    simpa using ((shift_inv_tendsto d).const_mul c).const_add 1
  simpa using h.log one_ne_zero

end Linear

/-! ### Nested photons -/

section Nested

variable {a b : ℝ}

theorem nestedWeight_eq (x : Fin 3 → ℝ) : nestedWeight a b x =
    32 * x 1 / (((a + x 2) * (b + x 1) + b * x 1) + (b + x 1) * x 0) ^ 3 +
      12 * a * b * (b + x 1) / (((a + x 2) * (b + x 1) + b * x 1) + (b + x 1) * x 0) ^ 4 := by
  have h : nestedDet a b x = ((a + x 2) * (b + x 1) + b * x 1) + (b + x 1) * x 0 := by
    rw [nestedDet]
    ring
  rw [nestedWeight, h]

/-- The bound by powers of the single variables for the nested photons. -/
theorem nested_powers (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    ((a + x 0 + x 2) ^ 3 * (b + x 1) ^ 2)⁻¹ ≤
      ∏ i, (x i + ![a, b, a] i) ^ (![-(3 / 2), -2, -(3 / 2)] i : ℝ) := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [add_comm b]
  set X := x 0 + a with hX
  set Y := x 1 + b with hY
  set Z := x 2 + a with hZ
  set W := a + x 0 + x 2 with hW
  have hX0 : 0 < X := by positivity
  have hY0 : 0 < Y := by positivity
  have hZ0 : 0 < Z := by positivity
  have hW0 : 0 < W := by positivity
  have b3 : (W ^ 3)⁻¹ ≤ X ^ (-(3 / 2) : ℝ) * Z ^ (-(3 / 2) : ℝ) := by
    have e1 : X * Z ≤ W ^ 2 := by
      have e : W ^ 2 = X * Z + (a * (x 0 + x 2) + x 0 ^ 2 + x 0 * x 2 + x 2 ^ 2) := by
        rw [hX, hZ, hW]
        ring
      rw [e]
      have : 0 ≤ a * (x 0 + x 2) + x 0 ^ 2 + x 0 * x 2 + x 2 ^ 2 := by positivity
      linarith
    rw [← Real.mul_rpow hX0.le hZ0.le, Real.rpow_neg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    calc (X * Z) ^ (3 / 2 : ℝ) ≤ (W ^ 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) e1 (by norm_num)
      _ = W ^ 3 := by
          rw [← Real.rpow_natCast W 2, ← Real.rpow_mul hW0.le, ← Real.rpow_natCast W 3]
          norm_num
  have hY2 : Y ^ (-2 : ℝ) = (Y ^ 2)⁻¹ := by
    rw [Real.rpow_neg hY0.le]
    norm_cast
  rw [hY2, mul_inv]
  calc _ ≤ X ^ (-(3 / 2) : ℝ) * Z ^ (-(3 / 2) : ℝ) * (Y ^ 2)⁻¹ := by gcongr
    _ = _ := by ring

/-- Integrability from a bound by the outer lines and the inner line of the nested photons. -/
theorem nested_dom (ha : 0 < a) (hb : 0 < b) {w : (Fin 3 → ℝ) → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ posT 3, |w x| ≤ C * ((a + x 0 + x 2) ^ 3 * (b + x 1) ^ 2)⁻¹) :
    IntegrableOn w (posT 3) :=
  integrable_of_powers hw (C := C) (c := ![a, b, a]) (p := ![-(3 / 2), -2, -(3 / 2)])
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num) fun x hx =>
      (h x hx).trans (mul_le_mul_of_nonneg_left (nested_powers ha hb hx) hC)

theorem nestedDet_ge (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    (a + x 0 + x 2) * (b + x 1) ≤ nestedDet a b x := by
  have h : 0 < b * x 1 := mul_pos hb (hx 1)
  rw [nestedDet]
  linarith

/-- Integrability of a polynomial over the fourth power of the determinant. -/
theorem nested_quartic (ha : 0 < a) (hb : 0 < b) {w N : (Fin 3 → ℝ) → ℝ} (hw : Measurable w)
    (K : ℝ) (hK : 0 ≤ K) (e : ∀ x ∈ posT 3, w x = N x / nestedDet a b x ^ 4)
    (h : ∀ x ∈ posT 3, 0 ≤ K * ((a + b) * ((a + x 0 + x 2) * (b + x 1) ^ 2)) + a * N x ∧
      0 ≤ K * ((a + b) * ((a + x 0 + x 2) * (b + x 1) ^ 2)) - a * N x) :
    IntegrableOn w (posT 3) := by
  refine nested_dom ha hb hw (C := K * (a + b) / a) (by positivity) fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hU := nestedDet_ge (a := a) hb hx
  have hWY : 0 < (a + x 0 + x 2) * (b + x 1) := by positivity
  have hN : |N x| ≤ K * (a + b) / a * ((a + x 0 + x 2) * (b + x 1) ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
    exact abs_le.2 ⟨by linarith [(h x hx).1], by linarith [(h x hx).2]⟩
  rw [e x hx, abs_div, abs_of_pos (pow_pos (hWY.trans_le hU) 4)]
  calc _ ≤ K * (a + b) / a * ((a + x 0 + x 2) * (b + x 1) ^ 2) /
        ((a + x 0 + x 2) * (b + x 1)) ^ 4 :=
        div_le_div₀ (by positivity) hN (by positivity) (pow_le_pow_left₀ hWY.le hU 4)
    _ = _ := by field_simp

theorem nestedDet_pos (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    0 < nestedDet a b x :=
  (mul_pos (by linarith [hx 0, hx 2]) (by linarith [hx 1])).trans_le (nestedDet_ge hb hx)

theorem nested_integrable (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (nestedWeight a b) (posT 3) := by
  have hm : Measurable (nestedWeight a b) := by
    unfold nestedWeight nestedDet
    fun_prop
  refine nested_quartic ha hb hm 100 (by norm_num)
    (N := fun x => 32 * x 1 * nestedDet a b x + 12 * a * b * (b + x 1)) (fun x hx => ?_)
    fun x hx => ?_
  · have hU := nestedDet_pos ha hb hx
    rw [nestedWeight]
    field_simp
  · have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [nestedDet]
    constructor <;> ring_nf <;> positivity

/-- **The integral of the weight with nested photons.** -/
theorem nestedStatement : NestedStatement := by
  intro a b ha hb
  have hi := nested_integrable ha hb
  refine ⟨hi, ?_⟩
  rw [integral_three 0 hi
    (f := fun z => 32 * z.1.1 / (((a + z.1.2) * (b + z.1.1) + b * z.1.1) + (b + z.1.1) * z.2) ^ 3 +
      12 * a * b * (b + z.1.1) /
        (((a + z.1.2) * (b + z.1.1) + b * z.1.1) + (b + z.1.1) * z.2) ^ 4)
    (fun x => nestedWeight_eq x)
    (P := fun p r => 0 * (((a + p.2) * (b + p.1) + b * p.1) + (b + p.1) * r)⁻¹ +
      -(16 * p.1 / (b + p.1)) * (((a + p.2) * (b + p.1) + b * p.1) + (b + p.1) * r)⁻¹ ^ 2 +
        -(4 * a * b) * (((a + p.2) * (b + p.1) + b * p.1) + (b + p.1) * r)⁻¹ ^ 3)
    (Q := fun s r => -(16 * s / (b + s) ^ 2) * ((a * (b + s) + b * s) + (b + s) * r)⁻¹ +
      -(2 * a * b / (b + s)) * ((a * (b + s) + b * s) + (b + s) * r)⁻¹ ^ 2 +
        0 * ((a * (b + s) + b * s) + (b + s) * r)⁻¹ ^ 3)
    (R := fun r => 18 * a / b ^ 3 * Real.log (1 + b ^ 2 / (a + b) * (a * b / (a + b) + r)⁻¹) -
      16 / b * (b + r)⁻¹ - 2 * a / (b * (a + b)) * (a * b / (a + b) + r)⁻¹) ?_ ?_ ?_]
  · have e : 1 + b ^ 2 / (a + b) * (a * b / (a + b) + 0)⁻¹ = 1 + b / a := by
      rw [add_zero]
      field_simp
    rw [e]
    field_simp
    ring
  · intro s t hs ht
    refine ⟨fun r hr => ?_, cubic_tendsto _ _ _ (by positivity)⟩
    have hU : 0 < ((a + t) * (b + s) + b * s) + (b + s) * r := by positivity
    refine (cubic_hasDerivAt _ _ _ hU.ne').congr_deriv ?_
    field_simp
    ring
  · intro s hs
    refine ⟨fun r hr => ?_, cubic_tendsto _ _ _ (by positivity)⟩
    have hU : 0 < (a * (b + s) + b * s) + (b + s) * r := by positivity
    refine (cubic_hasDerivAt _ _ _ hU.ne').congr_deriv ?_
    have e : ((a + r) * (b + s) + b * s) + (b + s) * 0 = (a * (b + s) + b * s) + (b + s) * r := by
      ring
    simp only [e]
    field_simp
    ring
  · constructor
    · intro r hr
      have hd : 0 < a * b / (a + b) + r := by positivity
      have hc : 0 < b ^ 2 / (a + b) + a * b / (a + b) + r := by positivity
      have hbr : 0 < b + r := by positivity
      have k1 : HasDerivAt (fun r => (b + r)⁻¹) (-1 / (b + r) ^ 2) r :=
        ((hasDerivAt_id r).const_add b).fun_inv hbr.ne'
      have k2 : HasDerivAt (fun r => (a * b / (a + b) + r)⁻¹) (-1 / (a * b / (a + b) + r) ^ 2) r :=
        ((hasDerivAt_id r).const_add _).fun_inv hd.ne'
      refine ((((log_hasDerivAt hd hc).const_mul (18 * a / b ^ 3)).sub
        (k1.const_mul (16 / b))).sub (k2.const_mul (2 * a / (b * (a + b))))).congr_deriv ?_
      have e1 : b ^ 2 / (a + b) + a * b / (a + b) + r = b + r := by
        field_simp
        ring
      have e2 : a * b / (a + b) + r = (a * b + (a + b) * r) / (a + b) := by field_simp
      have e3 : (a * (b + r) + b * r) + (b + r) * 0 = a * b + (a + b) * r := by ring
      have hV : 0 < a * b + (a + b) * r := by positivity
      simp only [e1, e2, e3]
      field_simp
      ring
    · simpa using (((log_tendsto (b ^ 2 / (a + b)) (a * b / (a + b))).const_mul
        (18 * a / b ^ 3)).sub ((shift_inv_tendsto b).const_mul (16 / b))).sub
          ((shift_inv_tendsto (a * b / (a + b))).const_mul (2 * a / (b * (a + b))))

end Nested

/-! ### Crossed photons -/

section Crossed

variable {a b : ℝ}

/-- The weight with crossed photons in powers of its determinant `A B + (A + B) x₁`, where
`A = a + x₀` and `B = b + x₂`. -/
theorem crossedWeight_eq {A B y U : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hy : 0 ≤ y) (hU : U = A * B + (A + B) * y) : crossedWeight a b ![A - a, y, B - b] =
      -(A + B) * (8 / (A + B) ^ 2 / U ^ 2 +
        2 * (2 * (-2 * A ^ 2 + A * a - 5 * A * b - 2 * B ^ 2 - 5 * B * a + B * b) / (A + B) ^ 2) /
          U ^ 3 +
        3 * (8 * A * B * (-(A * B) + A * b + B * a) / (A + B) ^ 2) / U ^ 4) := by
  have h : crossedDet a b ![A - a, y, B - b] = U := by
    simp only [crossedDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hU]
    ring
  have hU0 : 0 < U := by rw [hU]; positivity
  have hy' : y = (U - A * B) / (A + B) := by
    rw [hU]
    field_simp
    ring
  simp only [crossedWeight, h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  clear h hU hy
  subst hy'
  have hS : 0 < A + B := by positivity
  field_simp
  ring

theorem crossedWeight_eq' (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) {U : ℝ}
    (hU : U = (a + x 0) * (b + x 2) + (a + x 0 + (b + x 2)) * x 1) : crossedWeight a b x =
      -(a + x 0 + (b + x 2)) * (8 / (a + x 0 + (b + x 2)) ^ 2 / U ^ 2 +
        2 * (2 * (-2 * (a + x 0) ^ 2 + (a + x 0) * a - 5 * (a + x 0) * b - 2 * (b + x 2) ^ 2 -
          5 * (b + x 2) * a + (b + x 2) * b) / (a + x 0 + (b + x 2)) ^ 2) / U ^ 3 +
        3 * (8 * (a + x 0) * (b + x 2) * (-((a + x 0) * (b + x 2)) + (a + x 0) * b +
          (b + x 2) * a) / (a + x 0 + (b + x 2)) ^ 2) / U ^ 4) := by
  have e : x = ![a + x 0 - a, x 1, b + x 2 - b] := by
    funext i
    fin_cases i <;> simp
  rw [← crossedWeight_eq (add_pos ha (hx 0)) (add_pos hb (hx 2)) (hx 1).le hU, ← e]

/-- The bound of the weight by the second power of the determinant. -/
theorem crossed_abs_le {A B U c : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : a ≤ A) (hB : b ≤ B)
    (hc : 0 < c) (h1 : A * B ≤ 2 * U) (h2 : c * (A + B) ≤ U) :
    |-(A + B) * (8 / (A + B) ^ 2 / U ^ 2 +
        2 * (2 * (-2 * A ^ 2 + A * a - 5 * A * b - 2 * B ^ 2 - 5 * B * a + B * b) / (A + B) ^ 2) /
          U ^ 3 +
        3 * (8 * A * B * (-(A * B) + A * b + B * a) / (A + B) ^ 2) / U ^ 4)| ≤
      (296 / (a + b) + 20 / c) / U ^ 2 := by
  have hA0 : 0 < A := ha.trans_le hA
  have hB0 : 0 < B := hb.trans_le hB
  have hS : 0 < A + B := by positivity
  have hU0 : 0 < U := (mul_pos hc hS).trans_le h2
  have hAB : 0 < A * B := by positivity
  have p1 : A * a ≤ A * A := by gcongr
  have p2 : A * b ≤ A * B := by gcongr
  have p3 : B * a ≤ A * B := by rw [mul_comm A]; gcongr
  have p4 : B * b ≤ B * B := by gcongr
  have q1 : 0 < A * a := by positivity
  have q2 : 0 < A * b := by positivity
  have q3 : 0 < B * a := by positivity
  have q4 : 0 < B * b := by positivity
  have n1 : |-2 * A ^ 2 + A * a - 5 * A * b - 2 * B ^ 2 - 5 * B * a + B * b| ≤
      5 * (A + B) ^ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have n2 : |-(A * B) + A * b + B * a| ≤ 3 * (A * B) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have e : -(A + B) * (8 / (A + B) ^ 2 / U ^ 2 +
        2 * (2 * (-2 * A ^ 2 + A * a - 5 * A * b - 2 * B ^ 2 - 5 * B * a + B * b) / (A + B) ^ 2) /
          U ^ 3 +
        3 * (8 * A * B * (-(A * B) + A * b + B * a) / (A + B) ^ 2) / U ^ 4) =
      -((8 / (A + B) +
        4 * (-2 * A ^ 2 + A * a - 5 * A * b - 2 * B ^ 2 - 5 * B * a + B * b) / ((A + B) * U) +
        24 * (A * B) * (-(A * B) + A * b + B * a) / ((A + B) * U ^ 2)) / U ^ 2) := by
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_of_pos (by positivity : 0 < U ^ 2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hS' : a + b ≤ A + B := add_le_add hA hB
  have t1 : |8 / (A + B)| ≤ 8 / (a + b) := by
    rw [abs_of_pos (by positivity)]
    gcongr
  have t2 : |4 * (-2 * A ^ 2 + A * a - 5 * A * b - 2 * B ^ 2 - 5 * B * a + B * b) /
      ((A + B) * U)| ≤ 20 / c := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by positivity : 0 < (A + B) * U), div_le_div_iff₀ (by positivity) hc]
    calc _ ≤ 4 * (5 * (A + B) ^ 2) * c := by gcongr
      _ = 20 * (A + B) * (c * (A + B)) := by ring
      _ ≤ 20 * (A + B) * U := by gcongr
      _ = _ := by ring
  have t3 : |24 * (A * B) * (-(A * B) + A * b + B * a) / ((A + B) * U ^ 2)| ≤ 288 / (a + b) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 24 * (A * B)),
      abs_of_pos (by positivity : 0 < (A + B) * U ^ 2)]
    calc _ ≤ 24 * (A * B) * (3 * (A * B)) / ((A + B) * U ^ 2) := by gcongr
      _ = 72 * (A * B) ^ 2 / ((A + B) * U ^ 2) := by ring
      _ ≤ 72 * (2 * U) ^ 2 / ((A + B) * U ^ 2) := by gcongr
      _ = 288 / (A + B) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  ring

/-- The constant that is added to the parameter `x 1` of the crossed photons. -/
noncomputable def crossedShift (a b : ℝ) : ℝ := a * b / (2 * (a + b))

/-- The bound by powers of the single variables for the crossed photons. -/
theorem crossed_powers (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    crossedShift a b * (a + x 0 + (b + x 2)) ≤ crossedDet a b x ∧
    (crossedDet a b x ^ 2)⁻¹ ≤ ∏ i, (x i + ![a, crossedShift a b, b] i) ^ (-(4 / 3) : ℝ) := by
  set c := crossedShift a b with hc
  have hc0 : 0 < c := by
    rw [hc, crossedShift]
    positivity
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hdet : crossedDet a b x = (a + x 0) * (b + x 2) + (a + x 0 + (b + x 2)) * x 1 := by
    rw [crossedDet]
    ring
  rw [hdet, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [add_comm (x 0), add_comm (x 2)]
  have hA : a ≤ a + x 0 := by linarith
  have hB : b ≤ b + x 2 := by linarith
  generalize a + x 0 = A at hA ⊢
  generalize b + x 2 = B at hB ⊢
  have hA0 : 0 < A := ha.trans_le hA
  have hB0 : 0 < B := hb.trans_le hB
  have hY0 : 0 < x 1 + c := by positivity
  have hS : c * (A + B) ≤ A * B / 2 := by
    rw [hc, crossedShift, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e1 : a * b * A ≤ a * B * A := by gcongr
    have e2 : b * a * B ≤ b * A * B := by gcongr
    nlinarith
  set U := A * B + (A + B) * x 1 with hU
  have hx1 : 0 < (A + B) * x 1 := by positivity
  have hAB : 0 < A * B := by positivity
  have hU0 : 0 < U := by positivity
  refine ⟨by linarith, ?_⟩
  have hsum : A * B / 2 + (A + B) * (x 1 + c) ≤ U := by
    rw [hU]
    linarith
  have hcube : (A * (x 1 + c) * B) ^ 2 ≤ U ^ 3 := by
    have hp : 0 < A * B / 2 := by positivity
    have hq : 0 < A * (x 1 + c) := by positivity
    have hr : 0 < B * (x 1 + c) := by positivity
    have h3 : 27 * ((A * B / 2) * (A * (x 1 + c)) * (B * (x 1 + c))) ≤
        (A * B / 2 + A * (x 1 + c) + B * (x 1 + c)) ^ 3 := by
      generalize A * B / 2 = p at hp ⊢
      generalize A * (x 1 + c) = q at hq ⊢
      generalize B * (x 1 + c) = r at hr ⊢
      nlinarith [mul_nonneg hp.le (sq_nonneg (q - r)), mul_nonneg hq.le (sq_nonneg (p - r)),
        mul_nonneg hr.le (sq_nonneg (p - q)), mul_nonneg hp.le (sq_nonneg (p - q)),
        mul_nonneg hp.le (sq_nonneg (p - r)), mul_nonneg hq.le (sq_nonneg (q - p)),
        mul_nonneg hq.le (sq_nonneg (q - r)), mul_nonneg hr.le (sq_nonneg (r - p)),
        mul_nonneg hr.le (sq_nonneg (r - q))]
    have h4 : (A * B / 2 + A * (x 1 + c) + B * (x 1 + c)) ^ 3 ≤ U ^ 3 :=
      pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq (by ring)) hsum) 3
    have h5 : 0 ≤ (A * (x 1 + c) * B) ^ 2 := by positivity
    calc (A * (x 1 + c) * B) ^ 2 ≤ 27 / 2 * (A * (x 1 + c) * B) ^ 2 := by linarith
      _ = 27 * ((A * B / 2) * (A * (x 1 + c)) * (B * (x 1 + c))) := by ring
      _ ≤ _ := h3.trans h4
  rw [← Real.mul_rpow hA0.le hY0.le, ← Real.mul_rpow (by positivity) hB0.le,
    Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  have hZ : 0 < A * (x 1 + c) * B := by positivity
  calc (A * (x 1 + c) * B) ^ (4 / 3 : ℝ) = ((A * (x 1 + c) * B) ^ 2) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZ.le]
        norm_num
    _ ≤ (U ^ 3) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    _ = U ^ 2 := by
        rw [← Real.rpow_natCast U 3, ← Real.rpow_mul hU0.le, ← Real.rpow_natCast U 2]
        norm_num

/-- Integrability from a bound by the second power of the determinant of the crossed photons. -/
theorem crossed_dom (ha : 0 < a) (hb : 0 < b) {w : (Fin 3 → ℝ) → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ posT 3, |w x| ≤ C / crossedDet a b x ^ 2) :
    IntegrableOn w (posT 3) := by
  have hc : 0 < crossedShift a b := by
    rw [crossedShift]
    positivity
  refine integrable_of_powers hw (C := C) (c := ![a, crossedShift a b, b])
    (p := fun _ => -(4 / 3)) (fun i => by fin_cases i <;> assumption)
    (fun i => by norm_num) fun x hx => (h x hx).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (crossed_powers ha hb hx).2 hC

theorem crossedDet_pos (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : x ∈ posT 3) :
    0 < crossedDet a b x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  refine lt_of_lt_of_le (?_ : 0 < crossedShift a b * (a + x 0 + (b + x 2)))
    (crossed_powers ha hb hx).1
  unfold crossedShift
  positivity

/-- Integrability of a polynomial over the fourth power of the determinant. -/
theorem crossed_quartic (ha : 0 < a) (hb : 0 < b) {w N : (Fin 3 → ℝ) → ℝ} (hw : Measurable w)
    (K : ℝ) (hK : 0 ≤ K) (e : ∀ x ∈ posT 3, w x = N x / crossedDet a b x ^ 4)
    (h : ∀ x ∈ posT 3, 0 ≤ K * ((a + b) * crossedDet a b x ^ 2) + a * b * N x ∧
      0 ≤ K * ((a + b) * crossedDet a b x ^ 2) - a * b * N x) : IntegrableOn w (posT 3) := by
  refine crossed_dom ha hb hw (C := K * (a + b) / (a * b)) (by positivity) fun x hx => ?_
  have hU := crossedDet_pos ha hb hx
  have hab : 0 < a * b := mul_pos ha hb
  have hN : |N x| ≤ K * (a + b) / (a * b) * crossedDet a b x ^ 2 := by
    have h1 : |N x * (a * b)| ≤ K * (a + b) * crossedDet a b x ^ 2 :=
      abs_le.2 ⟨by linarith [(h x hx).1], by linarith [(h x hx).2]⟩
    rwa [div_mul_eq_mul_div, le_div_iff₀ hab, ← abs_of_pos hab, ← abs_mul]
  rw [e x hx, abs_div, abs_of_pos (pow_pos hU 4)]
  calc _ ≤ K * (a + b) / (a * b) * crossedDet a b x ^ 2 / crossedDet a b x ^ 4 := by gcongr
    _ = _ := by field_simp

theorem crossed_integrable (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (crossedWeight a b) (posT 3) := by
  have hm : Measurable (crossedWeight a b) := by
    unfold crossedWeight crossedDet
    fun_prop
  have hc : 0 < crossedShift a b := by
    rw [crossedShift]
    positivity
  refine crossed_dom ha hb hm (C := 296 / (a + b) + 20 / crossedShift a b) (by positivity)
    fun x hx => ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hU : crossedDet a b x = (a + x 0) * (b + x 2) + (a + x 0 + (b + x 2)) * x 1 := by
    rw [crossedDet]
    ring
  have hp : 0 < (a + x 0) * (b + x 2) := by positivity
  have hq : 0 < (a + x 0 + (b + x 2)) * x 1 := by positivity
  rw [crossedWeight_eq' ha hb hx hU]
  exact crossed_abs_le ha hb (by linarith) (by linarith) hc (by linarith)
    (crossed_powers ha hb hx).1

/-- The derivative of the logarithm that grows. -/
theorem logUp_hasDerivAt (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun r => Real.log (1 + (a + r) / b)) (1 / (a + b + r)) r := by
  have h1 : HasDerivAt (fun r => 1 + (a + r) / b) (1 / b) r :=
    (((hasDerivAt_id r).const_add a).div_const b).const_add 1
  have h2 : 1 + (a + r) / b = (a + b + r) / b := by
    field_simp
    ring
  refine (h1.log (by positivity)).congr_deriv ?_
  rw [h2]
  field_simp

theorem logUp_tendsto (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r => Real.log (1 + (a + r) / b) * (a + r)⁻¹ ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun r => 1 / b * (a + r)⁻¹) atTop (𝓝 0) := by
    simpa using (shift_inv_tendsto a).const_mul (1 / b)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 0] with r hr
    have h1 : 0 ≤ (a + r) / b := by positivity
    exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  · filter_upwards [eventually_ge_atTop 0] with r hr
    have h1 : Real.log (1 + (a + r) / b) ≤ (a + r) / b := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (a + r) / b)
      linarith
    calc _ ≤ (a + r) / b * (a + r)⁻¹ ^ 2 := by gcongr
      _ = _ := by
        have : 0 < a + r := by positivity
        field_simp

/-- **The integral of the weight with crossed photons.** -/
theorem crossedStatement : CrossedStatement := by
  intro a b ha hb
  have hi := crossed_integrable ha hb
  refine ⟨hi, ?_⟩
  rw [integral_three 1 hi (f := fun z => crossedWeight a b ![z.1.1, z.2, z.1.2])
    (fun x => congrArg _ (by funext i; fin_cases i <;> rfl))
    (P := fun p r => 8 / (a + p.1 + (b + p.2)) ^ 2 *
        ((a + p.1) * (b + p.2) + (a + p.1 + (b + p.2)) * r)⁻¹ +
      2 * (-2 * (a + p.1) ^ 2 + (a + p.1) * a - 5 * (a + p.1) * b - 2 * (b + p.2) ^ 2 -
          5 * (b + p.2) * a + (b + p.2) * b) / (a + p.1 + (b + p.2)) ^ 2 *
        ((a + p.1) * (b + p.2) + (a + p.1 + (b + p.2)) * r)⁻¹ ^ 2 +
      8 * (a + p.1) * (b + p.2) * (-((a + p.1) * (b + p.2)) + (a + p.1) * b + (b + p.2) * a) /
          (a + p.1 + (b + p.2)) ^ 2 *
        ((a + p.1) * (b + p.2) + (a + p.1 + (b + p.2)) * r)⁻¹ ^ 3)
    (Q := fun s r => 2 * (4 * (a + s) + 3 * b - 3 * a) / (a + s) ^ 4 *
        Real.log (1 + (a + s) * (b + r)⁻¹) -
      2 * (2 * (a + s) + b - a) / (a + s) ^ 3 * (b + r)⁻¹ -
      4 * (2 * (a + s) + b - a) / (a + s) ^ 3 * (a + s + b + r)⁻¹)
    (R := fun r => 4 * (Real.log (1 + (a + r) / b) * (a + r)⁻¹ ^ 2) +
      2 * (b - a) * (Real.log (1 + (a + r) / b) * (a + r)⁻¹ ^ 2) * (a + r)⁻¹ +
      2 * (a + b) / b ^ 3 * Real.log (1 + b * (a + r)⁻¹) -
      2 * (3 * b + a) / b ^ 2 * (a + r)⁻¹ - 2 * (b - a) / b * (a + r)⁻¹ ^ 2) ?_ ?_ ?_]
  · rw [add_zero, ← div_eq_mul_inv b a]
    field_simp
    ring
  · intro s t hs ht
    refine ⟨fun r hr => ?_, cubic_tendsto _ _ _ (by positivity)⟩
    have hU : 0 < (a + s) * (b + t) + (a + s + (b + t)) * r := by positivity
    refine (cubic_hasDerivAt _ _ _ hU.ne').congr_deriv ?_
    have h := crossedWeight_eq (a := a) (b := b) (A := a + s) (B := b + t)
      (by positivity) (by positivity) hr rfl
    rw [add_sub_cancel_left, add_sub_cancel_left] at h
    exact h.symm
  · intro s hs
    constructor
    · intro r hr
      have hd : 0 < b + r := by positivity
      have hc : 0 < a + s + b + r := by positivity
      have k1 : HasDerivAt (fun r => (b + r)⁻¹) (-1 / (b + r) ^ 2) r :=
        ((hasDerivAt_id r).const_add b).fun_inv hd.ne'
      have k2 : HasDerivAt (fun r => (a + s + b + r)⁻¹) (-1 / (a + s + b + r) ^ 2) r :=
        ((hasDerivAt_id r).const_add _).fun_inv hc.ne'
      refine ((((log_hasDerivAt hd hc).const_mul _).sub (k1.const_mul _)).sub
        (k2.const_mul _)).congr_deriv ?_
      have hA : 0 < a + s := by positivity
      simp only [mul_zero, add_zero]
      have e : a + s + b + r = a + s + (b + r) := by ring
      rw [e]
      generalize a + s = A at hA ⊢
      generalize b + r = B at hd ⊢
      have hS : 0 < A + B := by positivity
      field_simp
      ring
    · simpa using (((log_tendsto (a + s) b).const_mul _).sub
        ((shift_inv_tendsto b).const_mul _)).sub ((shift_inv_tendsto (a + s + b)).const_mul _)
  · constructor
    · intro r hr
      have hA : 0 < a + r := by positivity
      have k1 : HasDerivAt (fun r => (a + r)⁻¹) (-1 / (a + r) ^ 2) r :=
        ((hasDerivAt_id r).const_add a).fun_inv hA.ne'
      have k2 := (logUp_hasDerivAt ha hb hr).fun_mul (k1.fun_pow 2)
      have k3 := log_hasDerivAt (c := b) hA (by positivity)
      refine (((((k2.const_mul 4).add ((k2.const_mul (2 * (b - a))).fun_mul k1)).add
        (k3.const_mul (2 * (a + b) / b ^ 3))).sub (k1.const_mul (2 * (3 * b + a) / b ^ 2))).sub
          ((k1.fun_pow 2).const_mul (2 * (b - a) / b))).congr_deriv ?_
      have e1 : a + b + r = a + r + b := by ring
      have e2 : b + a + r = a + r + b := by ring
      have e3 : a + r + b + 0 = a + r + b := add_zero _
      have e4 : 1 + (a + r) * b⁻¹ = 1 + (a + r) / b := by rw [div_eq_mul_inv]
      simp only [e1, e2, e3, e4, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      generalize Real.log (1 + (a + r) / b) = L
      generalize a + r = A at hA ⊢
      have hS : 0 < A + b := by positivity
      field_simp
      ring
    · have l := logUp_tendsto ha hb
      have i := shift_inv_tendsto a
      simpa using ((((l.const_mul 4).add ((l.const_mul (2 * (b - a))).mul i)).add
        ((log_tendsto b a).const_mul (2 * (a + b) / b ^ 3))).sub
          (i.const_mul (2 * (3 * b + a) / b ^ 2))).sub ((i.pow 2).const_mul (2 * (b - a) / b))

end Crossed

/-- **The ratio from the subtraction terms is the one of the mass term**, for all positive ratios
of the photon parameters. -/
theorem tableRatio_eq_massRatio {r : ℝ} (hr : 0 < r) : tableRatio r = massRatio r :=
  tableRatio_eq crossedStatement nestedStatement hr

end QED.FourLoop.QuenchedLoop.Electron
