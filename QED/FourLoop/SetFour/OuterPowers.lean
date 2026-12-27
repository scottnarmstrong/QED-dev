/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Power counting for two photon momenta and an electron line at rest

The outer integral of the light-by-light groups runs over two four-momenta `k₁, k₃`. The photons
have the momenta `k₁`, `k₃ - k₁`, `k₃`, and the two electron lines have denominators which are small
only near vanishing energy. So a line contributes the factor `restWeight`, which has the power
`-(1 - 4 ε)` of the energy and is near zero momentum only slightly worse than `1 / ‖k‖`.

* `boxWeight`: a product of functions of the four components; it is integrable
  (`integrable_boxWeight`);
* `outerSum`: the sum over the three pairs of photon momenta of the products of two such functions;
* `power_le_outerSum`: the photons, the two lines and the factor `softSize` with any positive
  exponent are bounded by `outerSum`.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.LoopB

/-! ### Integrable functions -/

/-- A function of one component: slightly better than `1 / |t|` at zero and at infinity. -/
noncomputable def axisWeight (ε t : ℝ) : ℝ := |t| ^ (-(1 - ε)) * (1 + |t|) ^ (-(2 * ε))

theorem axisWeight_nonneg (ε t : ℝ) : 0 ≤ axisWeight ε t := by unfold axisWeight; positivity

theorem measurable_axisWeight (ε : ℝ) : Measurable (axisWeight ε) := by
  unfold axisWeight; fun_prop

theorem integrable_axisWeight {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1) : Integrable (axisWeight ε) := by
  have hm := (measurable_axisWeight ε).aestronglyMeasurable (μ := volume)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1 - ε) (by simp) (by simpa) ?_ hm
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (axisWeight_nonneg ε x), one_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by linarith))
  · have hi := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + ε)
      (by simpa using h)).const_mul (2 ^ (1 - ε))
    refine Integrable.mono' hi.integrableOn hm.restrict ?_
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).2 (.of_forall fun x hx => ?_)
    have hx1 : 1 ≤ |x| := by simpa using hx
    rw [Real.norm_of_nonneg (axisWeight_nonneg ε x), Real.norm_eq_abs,
      show -(1 + ε) = -(1 - ε) + -(2 * ε) by ring, Real.rpow_add (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc |x| ^ (-(1 - ε)) ≤ ((1 + |x|) / 2) ^ (-(1 - ε)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 2 ^ (1 - ε) * (1 + |x|) ^ (-(1 - ε)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]

/-- The product over the four components. -/
noncomputable def boxWeight (ε : ℝ) (k : Fin 4 → ℝ) : ℝ := ∏ μ, axisWeight ε (k μ)

theorem boxWeight_nonneg (ε : ℝ) (k : Fin 4 → ℝ) : 0 ≤ boxWeight ε k :=
  Finset.prod_nonneg fun _ _ => axisWeight_nonneg _ _

theorem integrable_boxWeight {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1) : Integrable (boxWeight ε) :=
  Integrable.fintype_prod fun _ => integrable_axisWeight h h'

/-- The sum over the pairs of photon momenta. -/
noncomputable def outerSum (ε : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  boxWeight ε k.1 * boxWeight ε k.2 + boxWeight ε k.1 * boxWeight ε (k.2 - k.1) +
    boxWeight ε (k.2 - k.1) * boxWeight ε k.2

theorem outerSum_nonneg (ε : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : 0 ≤ outerSum ε k := by
  have h := boxWeight_nonneg ε
  exact add_nonneg (add_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _)))
    (mul_nonneg (h _) (h _))

theorem integrable_outerSum {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1) : Integrable (outerSum ε) := by
  have hb := integrable_boxWeight h h'
  have h1 := hb.mul_prod hb
  have hs : Integrable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      boxWeight ε (k.1 - k.2) * boxWeight ε k.2 :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable h1
  have h2 : Integrable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      boxWeight ε k.1 * boxWeight ε (k.2 - k.1) :=
    hs.swap.congr (.of_forall fun k => mul_comm _ _)
  have h3 : Integrable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      boxWeight ε (k.2 - k.1) * boxWeight ε k.2 := by
    refine hs.congr (.of_forall fun k => ?_)
    have e : boxWeight ε (k.1 - k.2) = boxWeight ε (k.2 - k.1) := by
      simp only [boxWeight, axisWeight, Pi.sub_apply, abs_sub_comm]
    simp only [e]
  exact (h1.add h2).add h3

/-! ### Powers of the length -/

/-- The length, cutLength off at one. -/
noncomputable def cutLength (r : ℝ) : ℝ := min 1 r

theorem cutLength_pos {r : ℝ} (h : 0 < r) : 0 < cutLength r := lt_min one_pos h

/-- The bound of one electron line. The exponent of the energy is `-(1 - 4 ε)`. -/
noncomputable def restWeight (ε : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  |k 0| ^ (-(1 - 4 * ε)) * (‖k‖ ^ (-(4 * ε)) * cutLength ‖k‖ ^ (-(4 * ε)))

/-- The powers of the length which `boxWeight` bounds. -/
noncomputable def lengthWeight (ε r : ℝ) : ℝ := r ^ (-(3 + 8 * ε)) * cutLength r ^ (8 * ε)

theorem one_add_le_cut {r : ℝ} (h : 0 < r) : 1 + r ≤ 2 * (r / cutLength r) := by
  rcases le_total r 1 with h1 | h1
  · rw [cutLength, min_eq_right h1, div_self h.ne']; linarith
  · rw [cutLength, min_eq_left h1, div_one]; linarith

theorem le_axisWeight {ε t r : ℝ} (h : 0 < ε) (ht : t ≠ 0) (hr : |t| ≤ r) :
    |t| ^ (-(1 - ε)) * (2 ^ (-(2 * ε)) * (r / cutLength r) ^ (-(2 * ε))) ≤ axisWeight ε t := by
  have ht0 := abs_pos.2 ht
  have hr0 := ht0.trans_le hr
  have hc := cutLength_pos hr0
  rw [axisWeight, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    ((by linarith : 1 + |t| ≤ 1 + r).trans (one_add_le_cut hr0)) (by linarith)

/-- **One momentum**: the energy factor of a line and the power of the length. -/
theorem energy_le_boxWeight {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) {k : Fin 4 → ℝ}
    (hk : ∀ μ, k μ ≠ 0) :
    |k 0| ^ (-(1 - 4 * ε)) * lengthWeight ε ‖k‖ ≤ 2 ^ (8 * ε) * boxWeight ε k := by
  have hle (μ : Fin 4) : |k μ| ≤ ‖k‖ := norm_le_pi_norm k μ
  have hp (μ : Fin 4) : 0 < |k μ| := abs_pos.2 (hk μ)
  have hr : 0 < ‖k‖ := (hp 0).trans_le (hle 0)
  have hc := cutLength_pos hr
  set r := ‖k‖
  set q := 2 ^ (-(2 * ε)) * (r / cutLength r) ^ (-(2 * ε)) with hq
  have hq0 : 0 < q := by positivity
  have h1 (μ : Fin 4) : r ^ (-(1 - ε)) * q ≤ axisWeight ε (k μ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hq0.le) (le_axisWeight h (hk μ) (hle μ))
    exact Real.rpow_le_rpow_of_nonpos (hp μ) (hle μ) (by linarith)
  have h0 : |k 0| ^ (-(1 - 4 * ε)) * (r ^ (-(3 * ε)) * q) ≤ axisWeight ε (k 0) := by
    refine le_trans ?_ (le_axisWeight h (hk 0) (hle 0))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hq0.le
    calc _ ≤ |k 0| ^ (-(1 - 4 * ε)) * |k 0| ^ (-(3 * ε)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (hp 0) (hle 0) (by linarith)) (by positivity)
      _ = _ := by rw [← Real.rpow_add (hp 0)]; ring_nf
  have h2 : |k 0| ^ (-(1 - 4 * ε)) * (r ^ (-(3 * ε)) * q) * (r ^ (-(1 - ε)) * q) ^ 3 ≤
      boxWeight ε k := by
    rw [boxWeight, Fin.prod_univ_succ]
    refine mul_le_mul h0 ?_ (by positivity) (axisWeight_nonneg _ _)
    calc _ = ∏ _j : Fin 3, r ^ (-(1 - ε)) * q := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => h1 j.succ
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity))
  have e : lengthWeight ε r = 2 ^ (8 * ε) * (r ^ (-(3 * ε)) * q * (r ^ (-(1 - ε)) * q) ^ 3) := by
    have hl : ∀ x : ℝ, 0 < x → ∀ y : ℝ, x ^ y = Real.exp (Real.log x * y) :=
      fun x hx y => Real.rpow_def_of_pos hx y
    rw [lengthWeight, hq, hl _ hr, hl _ hc, hl _ two_pos, hl _ two_pos, hl _ hr, hl _ hr,
      hl _ (div_pos hr hc), Real.log_div hr.ne' hc.ne']
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- **The inequality of the powers**, for the smaller length `x` and the larger length `y`. -/
theorem length_le {ε x y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hx : 0 < x) (hxy : x ≤ y) :
    (x ^ 2)⁻¹ * (x ^ (-(4 * ε)) * cutLength x ^ (-(4 * ε))) *
      ((y ^ 4)⁻¹ * (y ^ (-(4 * ε)) * cutLength y ^ (-(4 * ε)))) *
        (cutLength y ^ (16 * ε) * (x / cutLength x) ^ (-(16 * ε))) ≤
      lengthWeight ε x * lengthWeight ε y := by
  have hy := hx.trans_le hxy
  have hcx := cutLength_pos hx
  have hcy := cutLength_pos hy
  have hl : ∀ x : ℝ, 0 < x → ∀ y : ℝ, x ^ y = Real.exp (Real.log x * y) :=
    fun x hx y => Real.rpow_def_of_pos hx y
  have h2 : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by rw [Real.rpow_neg hx.le, Real.rpow_ofNat]
  have h4 : (y ^ 4)⁻¹ = y ^ (-4 : ℝ) := by rw [Real.rpow_neg hy.le, Real.rpow_ofNat]
  have l1 : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have l2 : Real.log (cutLength x) ≤ Real.log (cutLength y) :=
    Real.log_le_log hcx (min_le_min_left _ hxy)
  have l3 : Real.log (cutLength y) ≤ Real.log y := Real.log_le_log hcy (min_le_right _ _)
  rw [lengthWeight, lengthWeight, h2, h4, hl _ hx, hl _ hx, hl _ hx, hl _ hcx, hl _ hcx, hl _ hy,
    hl _ hy, hl _ hy, hl _ hcy, hl _ hcy, hl _ hcy, hl _ (div_pos hx hcx),
    Real.log_div hx.ne' hcx.ne']
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg h.le (sub_nonneg.2 l1), mul_nonneg h.le (sub_nonneg.2 l2),
    mul_nonneg h.le (sub_nonneg.2 l3), mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 l1)]

/-! ### The two momenta -/

/-- The factor of the inner tensor: it vanishes with both photon momenta and decays with the
smallest one. -/
noncomputable def softSize (δ : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  min 1 (‖k.1‖ + ‖k.2‖) ^ δ * (1 + min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) ^ (-δ)

theorem softSize_nonneg (δ : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : 0 ≤ softSize δ k := by
  unfold softSize; positivity

/-- A smaller exponent gives a weaker bound. -/
theorem softSize_le {δ δ' : ℝ} (h : δ' ≤ δ) (h' : 0 < δ') (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    softSize δ k ≤ softSize δ' k := by
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) (min_le_left _ _) h'.le h
  · refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
    have : 0 ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) := by positivity
    linarith

theorem softSize_le_cut {ε s l : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) {k : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hs : 0 < s) (hl : ‖k.1‖ + ‖k.2‖ ≤ 3 * l)
    (hm : s ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) (hl0 : 0 < l) :
    softSize (16 * ε) k ≤ 3 * (cutLength l ^ (16 * ε) * (s / cutLength s) ^ (-(16 * ε))) := by
  have hc := cutLength_pos hl0
  have hcs := cutLength_pos hs
  have h1 : min 1 (‖k.1‖ + ‖k.2‖) ≤ 3 * cutLength l := by
    rw [cutLength, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    exact min_le_min (by norm_num) hl
  have h2 : s / cutLength s ≤ 1 + min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) := by
    refine le_trans ?_ (add_le_add_right hm 1)
    rcases le_total s 1 with h | h
    · rw [cutLength, min_eq_right h, div_self hs.ne']; linarith
    · rw [cutLength, min_eq_left h, div_one]; linarith
  calc _ ≤ (3 * cutLength l) ^ (16 * ε) * (s / cutLength s) ^ (-(16 * ε)) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) h1 (by linarith))
          (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)) (by positivity)
          (by positivity)
    _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hc.le, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (3 : ℝ) ^ (16 * ε) ≤ 3 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one 3

/-- The factor of the length in `restWeight`. -/
noncomputable def lineLength (ε r : ℝ) : ℝ := r ^ (-(4 * ε)) * cutLength r ^ (-(4 * ε))

theorem lineLength_anti {ε x y : ℝ} (h : 0 < ε) (hx : 0 < x) (hxy : x ≤ y) :
    lineLength ε y ≤ lineLength ε x := by
  have hy := hx.trans_le hxy
  have := cutLength_pos hx
  have := cutLength_pos hy
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) ?_ (by positivity)
    (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by assumption) (min_le_min_left _ hxy) (by linarith)

theorem lineLength_nonneg (ε : ℝ) {r : ℝ} (h : 0 ≤ r) : 0 ≤ lineLength ε r := by
  unfold lineLength cutLength; positivity

/-- Two comparable lengths. -/
theorem lineLength_half {ε x y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ 2 * y) : lineLength ε y ≤ 2 * lineLength ε x := by
  have hcx := cutLength_pos hx
  have hcy := cutLength_pos hy
  have hc : cutLength x ≤ 2 * cutLength y := by
    rw [cutLength, cutLength, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min (by norm_num) hxy
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2 * b) :
      b ^ (-(4 * ε)) ≤ 2 ^ (4 * ε) * a ^ (-(4 * ε)) := by
    calc b ^ (-(4 * ε)) ≤ (a / 2) ^ (-(4 * ε)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
          rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]
  calc lineLength ε y ≤ 2 ^ (4 * ε) * x ^ (-(4 * ε)) * (2 ^ (4 * ε) * cutLength x ^ (-(4 * ε))) :=
        mul_le_mul (key hx hy hxy) (key hcx hcy hc) (by positivity) (by positivity)
    _ = 2 ^ (8 * ε) * lineLength ε x := by
        rw [show 8 * ε = 4 * ε + 4 * ε by ring, Real.rpow_add two_pos, lineLength]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (lineLength_nonneg ε hx.le)
        calc (2 : ℝ) ^ (8 * ε) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2

/-- `length_le` with the factor of the tensor. -/
theorem length_soft_le {ε x y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16)
    {k : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hx : 0 < x) (hxy : x ≤ y) (hl : ‖k.1‖ + ‖k.2‖ ≤ 3 * y)
    (hm : x ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) :
    (x ^ 2)⁻¹ * lineLength ε x * ((y ^ 4)⁻¹ * lineLength ε y) * softSize (16 * ε) k ≤
      3 * (lengthWeight ε x * lengthWeight ε y) := by
  have hy := hx.trans_le hxy
  have h1 := lineLength_nonneg ε hx.le
  have h2 := lineLength_nonneg ε hy.le
  calc _ ≤ (x ^ 2)⁻¹ * lineLength ε x * ((y ^ 4)⁻¹ * lineLength ε y) *
        (3 * (cutLength y ^ (16 * ε) * (x / cutLength x) ^ (-(16 * ε)))) :=
        mul_le_mul_of_nonneg_left (softSize_le_cut h h' hx hl hm hy) (by positivity)
    _ = 3 * ((x ^ 2)⁻¹ * lineLength ε x * ((y ^ 4)⁻¹ * lineLength ε y) *
        (cutLength y ^ (16 * ε) * (x / cutLength x) ^ (-(16 * ε)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (length_le h h' hx hxy) (by norm_num)

/-- The energies of the two lines: one of them is replaced by their difference. -/
theorem energy_split {p x z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x ≠ 0) (hz : z ≠ 0)
    (hd : z - x ≠ 0) :
    |x| ^ (-p) * |z| ^ (-p) ≤ 2 * (|z - x| ^ (-p) * (|x| ^ (-p) + |z| ^ (-p))) := by
  have hx0 := abs_pos.2 hx
  have hz0 := abs_pos.2 hz
  have hd0 := abs_pos.2 hd
  have ht : |z - x| ≤ |z| + |x| := abs_sub _ _
  have key {b : ℝ} (hb : 0 < b) (h : |z - x| ≤ 2 * b) : b ^ (-p) ≤ 2 * |z - x| ^ (-p) := by
    calc b ^ (-p) ≤ (|z - x| / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 2 ^ p * |z - x| ^ (-p) := by
          rw [Real.div_rpow hd0.le (by norm_num), Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ p ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
            _ = 2 := Real.rpow_one 2
  have p1 : 0 < |x| ^ (-p) := by positivity
  have p2 : 0 < |z| ^ (-p) := by positivity
  have p3 : 0 < |z - x| ^ (-p) := by positivity
  rcases le_total |x| |z| with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (key hz0 (by linarith)) p1.le, mul_pos p3 p2]
  · nlinarith [mul_le_mul_of_nonneg_right (key hx0 (by linarith)) p2.le, mul_pos p3 p1]

/-- The three photons and the lengths of the lines, if the two lines are the smallest and the
largest or two of comparable size. -/
theorem lengths_le {ε x y b : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) {k : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hx : 0 < x) (hxy : x ≤ y) (hb : 0 < b) (hyb : y ≤ 2 * b) (hl : ‖k.1‖ + ‖k.2‖ ≤ 3 * y)
    (hm : x ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) :
    ((x ^ 2)⁻¹ * (b ^ 2)⁻¹ * (y ^ 2)⁻¹) * (lineLength ε x * lineLength ε y) * softSize (16 * ε) k ≤
      12 * (lengthWeight ε x * lengthWeight ε y) := by
  have hy := hx.trans_le hxy
  have hq := length_soft_le h h' hx hxy hl hm
  have h1 := lineLength_nonneg ε hx.le
  have h2 := lineLength_nonneg ε hy.le
  have hS := softSize_nonneg (16 * ε) k
  have hi : (b ^ 2)⁻¹ ≤ 4 * (y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ ((x ^ 2)⁻¹ * (4 * (y ^ 2)⁻¹) * (y ^ 2)⁻¹) * (lineLength ε x * lineLength ε y) *
        softSize (16 * ε) k := by gcongr
    _ = 4 * ((x ^ 2)⁻¹ * lineLength ε x * ((y ^ 4)⁻¹ * lineLength ε y) *
        softSize (16 * ε) k) := by
        rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring, mul_inv]; ring
    _ ≤ _ := by linarith

/-- The same, if the photon between the two lines is the softest. -/
theorem lengths_middle_le {ε v w b : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16)
    {k : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hb : 0 < b) (hbv : b ≤ v) (hw : 0 < w) (hvw : v ≤ 2 * w)
    (hl : ‖k.1‖ + ‖k.2‖ ≤ 3 * v) (hm : b ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) :
    ((v ^ 2)⁻¹ * (b ^ 2)⁻¹ * (w ^ 2)⁻¹) * (lineLength ε v * lineLength ε w) * softSize (16 * ε) k ≤
      24 * (lengthWeight ε b * lengthWeight ε v) := by
  have hv := hb.trans_le hbv
  have hq := lengths_le h h' hb hbv hw hvw hl hm
  have h1 := lineLength_nonneg ε hv.le
  have h2 := lineLength_nonneg ε hw.le
  have h3 := lineLength_nonneg ε hb.le
  have hS := softSize_nonneg (16 * ε) k
  have hg : lineLength ε v * lineLength ε w ≤ lineLength ε b * (2 * lineLength ε v) :=
    mul_le_mul (lineLength_anti h hb hbv) (lineLength_half h h' hv hw hvw) h2 h3
  calc _ ≤ ((v ^ 2)⁻¹ * (b ^ 2)⁻¹ * (w ^ 2)⁻¹) * (lineLength ε b * (2 * lineLength ε v)) *
        softSize (16 * ε) k := by gcongr
    _ = 2 * (((b ^ 2)⁻¹ * (w ^ 2)⁻¹ * (v ^ 2)⁻¹) * (lineLength ε b * lineLength ε v) *
        softSize (16 * ε) k) := by ring
    _ ≤ _ := by linarith

theorem norm_pos_of_axes {v : Fin 4 → ℝ} (hv : ∀ μ, v μ ≠ 0) : 0 < ‖v‖ :=
  norm_pos_iff.2 fun h0 => hv 0 (by rw [h0]; rfl)

/-- Two bounds of `energy_le_boxWeight` together. -/
theorem energy_pair_le {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) {v w : Fin 4 → ℝ}
    (hv : ∀ μ, v μ ≠ 0) (hw : ∀ μ, w μ ≠ 0) :
    |v 0| ^ (-(1 - 4 * ε)) * |w 0| ^ (-(1 - 4 * ε)) * (lengthWeight ε ‖v‖ * lengthWeight ε ‖w‖) ≤
      2 * (boxWeight ε v * boxWeight ε w) := by
  have hL {r : ℝ} (hr : 0 < r) : 0 ≤ lengthWeight ε r := by
    have := cutLength_pos hr; unfold lengthWeight; positivity
  have hB := boxWeight_nonneg ε
  have hp2 : (2 : ℝ) ^ (8 * ε) * 2 ^ (8 * ε) ≤ 2 := by
    rw [← Real.rpow_add two_pos]
    calc (2 : ℝ) ^ (8 * ε + 8 * ε) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have := mul_le_mul (energy_le_boxWeight h h' hv) (energy_le_boxWeight h h' hw)
    (mul_nonneg (by positivity) (hL (norm_pos_of_axes hw))) (mul_nonneg (by positivity) (hB v))
  calc _ = |v 0| ^ (-(1 - 4 * ε)) * lengthWeight ε ‖v‖ *
        (|w 0| ^ (-(1 - 4 * ε)) * lengthWeight ε ‖w‖) := by ring
    _ ≤ _ := this
    _ = 2 ^ (8 * ε) * 2 ^ (8 * ε) * (boxWeight ε v * boxWeight ε w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp2 (mul_nonneg (hB v) (hB w))

/-- The lengths of the three photons and of the two lines with the factor of the tensor. -/
noncomputable def lengthPart (ε : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  ((‖k.1‖ ^ 2)⁻¹ * (‖k.2 - k.1‖ ^ 2)⁻¹ * (‖k.2‖ ^ 2)⁻¹) *
    (lineLength ε ‖k.1‖ * lineLength ε ‖k.2‖) * softSize (16 * ε) k

theorem lengthPart_nonneg (ε : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : 0 ≤ lengthPart ε k :=
  mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (lineLength_nonneg ε (norm_nonneg _))
    (lineLength_nonneg ε (norm_nonneg _)))) (softSize_nonneg _ k)

private theorem triangle (v w : Fin 4 → ℝ) : ‖w - v‖ ≤ ‖w‖ + ‖v‖ ∧ ‖w‖ ≤ ‖w - v‖ + ‖v‖ ∧
    ‖v‖ ≤ ‖w - v‖ + ‖w‖ := by
  refine ⟨norm_sub_le _ _, by simpa using norm_add_le (w - v) v, ?_⟩
  have := norm_sub_le w (w - v)
  rw [sub_sub_cancel] at this
  linarith

/-- The two lines are independent, or the photon between them is the softest one. -/
theorem lengthPart_le {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) {k : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (ha : 0 < ‖k.1‖) (hb : 0 < ‖k.2 - k.1‖) (hc : 0 < ‖k.2‖) :
    lengthPart ε k ≤ 12 * (lengthWeight ε ‖k.1‖ * lengthWeight ε ‖k.2‖) ∨
      lengthPart ε k ≤ 24 * (lengthWeight ε ‖k.2 - k.1‖ * lengthWeight ε ‖k.1‖) ∧
      lengthPart ε k ≤ 24 * (lengthWeight ε ‖k.2 - k.1‖ * lengthWeight ε ‖k.2‖) := by
  obtain ⟨t1, t2, t3⟩ := triangle k.1 k.2
  have hsw (P : ℝ) (hP : ((‖k.2‖ ^ 2)⁻¹ * (‖k.2 - k.1‖ ^ 2)⁻¹ * (‖k.1‖ ^ 2)⁻¹) *
      (lineLength ε ‖k.2‖ * lineLength ε ‖k.1‖) * softSize (16 * ε) k ≤ P) :
      lengthPart ε k ≤ P := by
    refine le_trans (le_of_eq ?_) hP
    rw [lengthPart]; ring
  rcases le_total ‖k.1‖ ‖k.2‖ with hac | hac
  · by_cases hcase : ‖k.1‖ ≤ ‖k.2 - k.1‖
    · exact .inl (lengths_le h h' ha hac hb (by linarith) (by linarith)
        (le_min le_rfl (le_min hcase hac)))
    · push Not at hcase
      have hm : ‖k.2 - k.1‖ ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) :=
        le_min hcase.le (le_min le_rfl (hcase.le.trans hac))
      exact .inr ⟨lengths_middle_le h h' hb hcase.le hc (by linarith) (by linarith) hm,
        hsw _ (lengths_middle_le h h' hb (hcase.le.trans hac) ha (by linarith) (by linarith) hm)⟩
  · by_cases hcase : ‖k.2‖ ≤ ‖k.2 - k.1‖
    · refine .inl (hsw _ ?_)
      rw [mul_comm (lengthWeight ε ‖k.1‖)]
      exact lengths_le h h' hc hac hb (by linarith) (by linarith)
        (le_min hac (le_min hcase le_rfl))
    · push Not at hcase
      have hm : ‖k.2 - k.1‖ ≤ min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) :=
        le_min (hcase.le.trans hac) (le_min le_rfl hcase.le)
      exact .inr ⟨lengths_middle_le h h' hb (hcase.le.trans hac) hc (by linarith) (by linarith) hm,
        hsw _ (lengths_middle_le h h' hb hcase.le ha (by linarith) (by linarith) hm)⟩

/-- **Power counting**: the photons, the two electron lines and the factor of the tensor. -/
theorem power_le_outerSum {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16)
    {k : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (h1 : ∀ μ, k.1 μ ≠ 0) (h3 : ∀ μ, k.2 μ ≠ 0)
    (h2 : ∀ μ, (k.2 - k.1) μ ≠ 0) :
    (‖k.1‖ ^ 2 * ‖k.2 - k.1‖ ^ 2 * ‖k.2‖ ^ 2)⁻¹ * (restWeight ε k.1 * restWeight ε k.2) *
      softSize (16 * ε) k ≤ 96 * outerSum ε k := by
  have hB := boxWeight_nonneg ε
  have s1 := mul_nonneg (hB k.1) (hB k.2)
  have s2 := mul_nonneg (hB k.1) (hB (k.2 - k.1))
  have s3 := mul_nonneg (hB (k.2 - k.1)) (hB k.2)
  have e : (‖k.1‖ ^ 2 * ‖k.2 - k.1‖ ^ 2 * ‖k.2‖ ^ 2)⁻¹ * (restWeight ε k.1 * restWeight ε k.2) *
      softSize (16 * ε) k =
      |k.1 0| ^ (-(1 - 4 * ε)) * |k.2 0| ^ (-(1 - 4 * ε)) * lengthPart ε k := by
    simp only [restWeight, lengthPart, lineLength, mul_inv]; ring
  have hT := lengthPart_nonneg ε k
  rw [e]
  rcases lengthPart_le h h' (norm_pos_of_axes h1) (norm_pos_of_axes h2) (norm_pos_of_axes h3)
    with hl | ⟨hl1, hl3⟩
  · have hp := energy_pair_le h h' h1 h3
    calc _ ≤ |k.1 0| ^ (-(1 - 4 * ε)) * |k.2 0| ^ (-(1 - 4 * ε)) *
          (12 * (lengthWeight ε ‖k.1‖ * lengthWeight ε ‖k.2‖)) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ 24 * (boxWeight ε k.1 * boxWeight ε k.2) := by linarith
      _ ≤ _ := by unfold outerSum; linarith
  · have hs := energy_split (p := 1 - 4 * ε) (by linarith) (by linarith) (h1 0) (h3 0) (h2 0)
    have p1 := energy_pair_le h h' h2 h1
    have p3 := energy_pair_le h h' h2 h3
    have hd : |k.2 0 - k.1 0| = |(k.2 - k.1) 0| := rfl
    rw [hd] at hs
    have q1 := mul_le_mul_of_nonneg_left hl1
      (by positivity : 0 ≤ |(k.2 - k.1) 0| ^ (-(1 - 4 * ε)) * |k.1 0| ^ (-(1 - 4 * ε)))
    have q3 := mul_le_mul_of_nonneg_left hl3
      (by positivity : 0 ≤ |(k.2 - k.1) 0| ^ (-(1 - 4 * ε)) * |k.2 0| ^ (-(1 - 4 * ε)))
    refine (mul_le_mul_of_nonneg_right hs hT).trans ?_
    unfold outerSum
    linarith

end QED.FourLoop.LoopB

end
