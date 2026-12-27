/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces

/-!
# The pairing of a regulated inner photon with a density

A functional `h ↦ ∫ E h(z)`, whose argument `z` stays away from the negative half line, is known on
all photon factors once it is known on `1 / (z + u)²`. If `F(u)` is its value there, then `F` is
differentiable; on `(b / (z + b) - a / (z + a))² / (z + T)` its value is `innerPairing F' a b T`.
The proof combines the three denominators by Feynman parameters.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open QED.Integration.Feynman (simplexSet simplexPoint simplexComb)

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

/-! ### Three denominators -/

/-- `knots` for a complex function. -/
def knotsC (f : ℝ → ℂ) (x y z : ℝ) : ℂ :=
  ∫ l in simplexSet 2, f (x * simplexPoint l 0 + y * simplexPoint l 1 + z * simplexPoint l 2)

/-- `innerPairing` for a complex function. -/
def pairingC (f : ℝ → ℂ) (a b T : ℝ) : ℂ :=
  -((b : ℂ) ^ 2 * knotsC f b b T - 2 * a * b * knotsC f a b T + (a : ℂ) ^ 2 * knotsC f a a T)

theorem knotsC_ofReal (f : ℝ → ℝ) (x y z : ℝ) :
    knotsC (fun u => (f u : ℂ)) x y z = (knots f x y z : ℂ) := by
  unfold knotsC knots
  exact integral_ofReal

theorem pairingC_ofReal (f : ℝ → ℝ) (a b T : ℝ) :
    pairingC (fun u => (f u : ℂ)) a b T = (innerPairing f a b T : ℂ) := by
  simp only [pairingC, innerPairing, knotsC_ofReal]
  push_cast
  ring

/-- The point of the segment or triangle. -/
def knot (x y z : ℝ) (l : Fin 2 → ℝ) : ℝ :=
  x * simplexPoint l 0 + y * simplexPoint l 1 + z * simplexPoint l 2

theorem continuous_knot (x y z : ℝ) : Continuous (knot x y z) := by
  unfold knot
  have h (i : Fin 3) : Continuous fun l : Fin 2 → ℝ => simplexPoint l i :=
    TwoLoop.VPHalfAtLimit.continuous_simplexPoint_apply i
  exact ((continuous_const.mul (h 0)).add (continuous_const.mul (h 1))).add
    (continuous_const.mul (h 2))

theorem le_knot {m x y z : ℝ} (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) {l : Fin 2 → ℝ}
    (hl : l ∈ simplexSet 2) : m ≤ knot x y z l := by
  obtain ⟨h, h1⟩ := Integration.Feynman.simplexPoint_mem_stdSimplex hl
  rw [Fin.sum_univ_three] at h1
  calc m = m * simplexPoint l 0 + m * simplexPoint l 1 + m * simplexPoint l 2 := by
        rw [← mul_add, ← mul_add, h1, mul_one]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hx (h 0))
        (mul_le_mul_of_nonneg_right hy (h 1))) (mul_le_mul_of_nonneg_right hz (h 2))

theorem comb_eq (z : ℂ) (x y t : ℝ) (l : Fin 2 → ℝ) :
    simplexComb ![z + x, z + y, z + t] l = z + knot x y t l := by
  rw [Integration.Feynman.simplexComb_eq_sum_simplexPoint, Fin.sum_univ_three]
  have h1 : simplexPoint l 0 + simplexPoint l 1 + simplexPoint l 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact TwoLoop.UnitSCCt.sum_simplexPoint l
  have h2 : (simplexPoint l 0 : ℂ) + simplexPoint l 1 + simplexPoint l 2 = 1 := by
    exact_mod_cast h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, knot]
  push_cast
  linear_combination z * h2

/-- Feynman parameters for three factors that a common rotation brings to the lower half plane. -/
theorem three_rotated {w z : ℂ} {x y t : ℝ} (hw : w ≠ 0) (hx : (w * (z + x)).im < 0)
    (hy : (w * (z + y)).im < 0) (ht : (w * (z + t)).im < 0) :
    ((z + x) * (z + y) * (z + t))⁻¹ =
      2 * ∫ l in simplexSet 2, ((z + knot x y t l) ^ 3)⁻¹ := by
  have h := Integration.Feynman.prod_inv_eq_factorial_mul_integral_simplex (m := 2)
    (a := ![w * (z + x), w * (z + y), w * (z + t)]) (by
      intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact ht)
  have hc (l : Fin 2 → ℝ) : simplexComb ![w * (z + x), w * (z + y), w * (z + t)] l =
      w * (z + knot x y t l) := by
    rw [← comb_eq, Integration.Feynman.simplexComb_eq_sum_simplexPoint,
      Integration.Feynman.simplexComb_eq_sum_simplexPoint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> exact mul_left_comm _ _ _
  have hp : (∏ i, (![w * (z + x), w * (z + y), w * (z + t)] i)⁻¹) =
      (w * (z + x))⁻¹ * (w * (z + y))⁻¹ * (w * (z + t))⁻¹ := Fin.prod_univ_three _
  rw [hp] at h
  simp only [hc, mul_pow, mul_inv, integral_const_mul] at h
  have h3 : w ^ 3 * (w ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw)
  have h4 : w ^ 3 * (w⁻¹ * w⁻¹ * w⁻¹) = 1 := by field_simp
  have hf : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h5 := congrArg (fun c => w ^ 3 * c) h
  rw [mul_inv, mul_inv]
  linear_combination h5 - (z + x)⁻¹ * (z + y)⁻¹ * (z + t)⁻¹ * h4 +
    2 * (∫ l in simplexSet 2, ((z + knot x y t l) ^ 3)⁻¹) * h3

/-- Feynman parameters for three denominators, away from the negative half line. -/
theorem three {z : ℂ} {x y t : ℝ} (hz : z.im = 0 → 0 ≤ z.re) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) : ((z + x) * (z + y) * (z + t))⁻¹ =
      2 * ∫ l in simplexSet 2, ((z + knot x y t l) ^ 3)⁻¹ := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · refine three_rotated (w := 1) one_ne_zero ?_ ?_ ?_ <;> simpa using h
  · have h0 := hz h
    refine three_rotated (w := -Complex.I) (by simp) ?_ ?_ ?_ <;> simp <;> linarith
  · refine three_rotated (w := -1) (by simp) ?_ ?_ ?_ <;> simpa using h

/-! ### A functional given by a weight -/

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {E z : Ω → ℂ} {N : Ω → ℝ} {C : ℝ}

/-- The weight `E` decays enough for photon factors of order `z⁻²`, and the argument `z` stays away
from the negative half line. -/
structure Weighs (ν : Measure Ω) (E z : Ω → ℂ) (N : Ω → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ N w
  low : ∀ w (u : ℝ), 0 ≤ u → N w + u ≤ C * ‖z w + (u : ℂ)‖
  int : Integrable (fun w => ‖E w‖ / (1 + N w) ^ 2) ν
  weight : AEStronglyMeasurable E ν
  arg : AEStronglyMeasurable z ν

/-- The functional at `1 / (z + u)²`. -/
def square (ν : Measure Ω) (E z : Ω → ℂ) (u : ℝ) : ℂ := ∫ w, E w * ((z w + u) ^ 2)⁻¹ ∂ν

/-- The derivative of `square` in `u`. -/
def cube (ν : Measure Ω) (E z : Ω → ℂ) (u : ℝ) : ℂ := ∫ w, E w * (-2 * ((z w + u) ^ 3)⁻¹) ∂ν

namespace Weighs

variable (h : Weighs ν E z N C)
include h

theorem ne_zero (w : Ω) {u : ℝ} (hu : 0 < u) : z w + (u : ℂ) ≠ 0 := by
  intro h0
  have := h.low w u hu.le
  rw [h0, norm_zero, mul_zero] at this
  linarith [h.nonneg w]

theorem quadrant (w : Ω) (hi : (z w).im = 0) : 0 ≤ (z w).re := by
  by_contra hn
  push Not at hn
  refine h.ne_zero w (u := -(z w).re) (by linarith) ?_
  apply Complex.ext <;> simp [hi]

/-- The size of a propagator with mass at least `m`. -/
theorem inv_le {m u : ℝ} (hm : 0 < m) (hu : m ≤ u) (w : Ω) :
    ‖(z w + (u : ℂ))⁻¹‖ ≤ C / min 1 m * (1 + N w)⁻¹ := by
  have hu0 := hm.trans_le hu
  have hn := norm_pos_iff.mpr (h.ne_zero w hu0)
  have hN := h.nonneg w
  have hk : 0 < min 1 m := lt_min one_pos hm
  have h1 : min 1 m * (1 + N w) ≤ N w + u := by
    have : min 1 m ≤ 1 := min_le_left _ _
    have : min 1 m ≤ m := min_le_right _ _
    nlinarith
  have h2 := h1.trans (h.low w u hu0.le)
  rw [norm_inv, div_mul_eq_mul_div, inv_eq_one_div, div_le_div_iff₀ hn hk, one_mul,
    ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h2

theorem const_nonneg [Nonempty Ω] : 0 ≤ C := by
  obtain ⟨w⟩ := ‹Nonempty Ω›
  have h1 := h.low w 1 zero_le_one
  by_contra hn
  push Not at hn
  nlinarith [h.nonneg w, norm_nonneg (z w + ((1 : ℝ) : ℂ))]

/-- A photon factor of size `(1 + N)⁻²` is integrable against the weight. -/
theorem bounded {g : Ω → ℂ} {B : ℝ} (hg : AEStronglyMeasurable g ν)
    (hb : ∀ w, ‖g w‖ ≤ B * ((1 + N w)⁻¹) ^ 2) : Integrable (fun w => E w * g w) ν := by
  refine (h.int.const_mul B).mono' (h.weight.mul hg) (Eventually.of_forall fun w => ?_)
  rw [norm_mul]
  calc ‖E w‖ * ‖g w‖ ≤ ‖E w‖ * (B * ((1 + N w)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

theorem measurable_pow (u : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun w => ((z w + (u : ℂ)) ^ n)⁻¹) ν :=
  (((h.arg.aemeasurable.add_const _).pow_const n).inv).aestronglyMeasurable

theorem cube_le {m u : ℝ} (hm : 0 < m) (hu : m ≤ u) (w : Ω) :
    ‖((z w + (u : ℂ)) ^ 3)⁻¹‖ ≤ (C / min 1 m) ^ 3 * ((1 + N w)⁻¹) ^ 2 := by
  have hN := h.nonneg w
  have h1 := h.inv_le hm hu w
  have h2 : (1 + N w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 : 0 ≤ (1 + N w)⁻¹ := by positivity
  have h4 := (norm_nonneg _).trans h1
  have hC : 0 ≤ C / min 1 m := by
    by_contra hn
    push Not at hn
    have : 0 < (1 + N w)⁻¹ := by positivity
    nlinarith
  rw [← inv_pow, norm_pow]
  calc _ ≤ (C / min 1 m * (1 + N w)⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
    _ = (C / min 1 m) ^ 3 * ((1 + N w)⁻¹) ^ 2 * (1 + N w)⁻¹ := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h2

theorem square_int {u : ℝ} (hu : 0 < u) :
    Integrable (fun w => E w * ((z w + (u : ℂ)) ^ 2)⁻¹) ν := by
  refine h.bounded (B := (C / min 1 u) ^ 2) ?_ fun w => ?_
  · exact h.measurable_pow u 2
  · rw [← inv_pow, norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.inv_le hu le_rfl w) 2

/-- **The functional at `1 / (z + u)²` is differentiable in `u`.** -/
theorem hasDerivAt {u : ℝ} (hu : 0 < u) : HasDerivAt (square ν E z) (cube ν E z u) u := by
  have hd (w : Ω) (v : ℝ) (hv : v ∈ Ioi (u / 2)) :
      HasDerivAt (fun v : ℝ => E w * ((z w + (v : ℂ)) ^ 2)⁻¹)
        (E w * (-2 * ((z w + (v : ℂ)) ^ 3)⁻¹)) v := by
    have hv0 : 0 < v := (half_pos hu).trans hv
    have h0 := h.ne_zero w hv0
    have h1 : HasDerivAt (fun v : ℝ => z w + (v : ℂ)) 1 v :=
      (Complex.ofRealCLM.hasDerivAt (x := v)).const_add _
    have h2 := ((h1.pow 2).inv (pow_ne_zero 2 h0)).const_mul (E w)
    refine h2.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    norm_num
    ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (u / 2))
    (bound := fun w => 2 * (C / min 1 (u / 2)) ^ 3 * (‖E w‖ / (1 + N w) ^ 2))
    (F' := fun v w => E w * (-2 * ((z w + (v : ℂ)) ^ 3)⁻¹))
    (Ioi_mem_nhds (half_lt_self hu)) ?_ (h.square_int hu) ?_ ?_ (h.int.const_mul _) ?_).2
  · filter_upwards [Ioi_mem_nhds hu] with v hv
    exact (h.square_int hv).aestronglyMeasurable
  · exact h.weight.mul ((h.measurable_pow u 3).const_mul _)
  · refine Eventually.of_forall fun w v hv => ?_
    have h1 := h.cube_le (half_pos hu) (le_of_lt hv) w
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    calc _ ≤ ‖E w‖ * (2 * ((C / min 1 (u / 2)) ^ 3 * ((1 + N w)⁻¹) ^ 2)) := by gcongr
      _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  · exact Eventually.of_forall fun w v hv => hd w v hv

theorem continuousOn_square : ContinuousOn (square ν E z) (Ioi 0) :=
  fun _ hu => (h.hasDerivAt hu).continuousAt.continuousWithinAt

theorem continuousOn_cube : ContinuousOn (cube ν E z) (Ioi 0) := by
  intro u hu
  have hu : 0 < u := hu
  refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated
    (bound := fun w => 2 * (C / min 1 (u / 2)) ^ 3 * (‖E w‖ / (1 + N w) ^ 2)) ?_ ?_
    (h.int.const_mul _) ?_)
  · exact Eventually.of_forall fun v => h.weight.mul ((h.measurable_pow v 3).const_mul _)
  · filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with v hv
    refine Eventually.of_forall fun w => ?_
    have h1 := h.cube_le (half_pos hu) (le_of_lt hv) w
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    calc _ ≤ ‖E w‖ * (2 * ((C / min 1 (u / 2)) ^ 3 * ((1 + N w)⁻¹) ^ 2)) := by gcongr
      _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  · refine Eventually.of_forall fun w => ?_
    have h0 := h.ne_zero w hu
    have h1 : ContinuousAt (fun v : ℝ => z w + (v : ℂ)) u := by fun_prop
    exact continuousAt_const.mul (continuousAt_const.mul ((h1.pow 3).inv₀ (pow_ne_zero 3 h0)))

/-! ### The pairing -/

/-- Three denominators, paired with the weight. -/
theorem triple [SFinite ν] {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    Integrable (fun w => E w * ((z w + x) * (z w + y) * (z w + t))⁻¹) ν ∧
      ∫ w, E w * ((z w + x) * (z w + y) * (z w + t))⁻¹ ∂ν = -knotsC (cube ν E z) x y t := by
  set m := min x (min y t) with hm
  have h0 : 0 < m := lt_min hx (lt_min hy ht)
  have mx : m ≤ x := min_le_left _ _
  have my : m ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have mt : m ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  let G : Ω × (Fin 2 → ℝ) → ℂ := fun p => E p.1 * (-2 * ((z p.1 + knot x y t p.2) ^ 3)⁻¹)
  have hk : ∀ᵐ p ∂(ν.prod (volume.restrict (simplexSet 2))), p.2 ∈ simplexSet 2 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := volume.restrict (simplexSet 2))).ae
      (ae_restrict_mem (Integration.Feynman.measurableSet_simplexSet 2))
  have hG : Integrable G (ν.prod (volume.restrict (simplexSet 2))) := by
    have hb := (h.int.const_mul (2 * (C / min 1 m) ^ 3)).comp_fst (volume.restrict (simplexSet 2))
    refine hb.mono' ?_ ?_
    · refine h.weight.comp_fst.mul (AEStronglyMeasurable.const_mul ?_ _)
      refine (AEMeasurable.inv (AEMeasurable.pow_const ?_ 3)).aestronglyMeasurable
      refine h.arg.comp_fst.aemeasurable.add ?_
      exact (Complex.measurable_ofReal.comp
        ((continuous_knot x y t).measurable.comp measurable_snd)).aemeasurable
    · filter_upwards [hk] with p hp
      have h1 := h.cube_le h0 (le_knot mx my mt hp) p.1
      simp only [G]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
      calc _ ≤ ‖E p.1‖ * (2 * ((C / min 1 m) ^ 3 * ((1 + N p.1)⁻¹) ^ 2)) := by gcongr
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  have he (w : Ω) : ∫ l in simplexSet 2, G (w, l) =
      -(E w * ((z w + x) * (z w + y) * (z w + t))⁻¹) := by
    simp only [G, integral_const_mul]
    rw [three (h.quadrant w) hx hy ht]
    ring
  have hi := hG.integral_prod_left
  simp only [he] at hi
  refine ⟨by simpa using hi.neg, ?_⟩
  have hs := integral_integral_swap (f := fun w l => G (w, l)) hG
  simp only [he, integral_neg] at hs
  rw [← neg_eq_iff_eq_neg, hs]
  rfl

/-- **The regulated inner photon with one pair of squared mass `T`** is paired by the derivative of
the functional at `1 / (z + u)²`. -/
theorem pairing [SFinite ν] {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Integrable (fun w => E w * ((b / (z w + b) - a / (z w + a)) ^ 2 / (z w + T))) ν ∧
      ∫ w, E w * ((b / (z w + b) - a / (z w + a)) ^ 2 / (z w + T)) ∂ν =
        pairingC (cube ν E z) a b T := by
  obtain ⟨i₁, e₁⟩ := h.triple hb hb hT
  obtain ⟨i₂, e₂⟩ := h.triple ha hb hT
  obtain ⟨i₃, e₃⟩ := h.triple ha ha hT
  have he : (fun w => E w * ((b / (z w + b) - a / (z w + a)) ^ 2 / (z w + T))) = fun w =>
      (b : ℂ) ^ 2 * (E w * ((z w + b) * (z w + b) * (z w + T))⁻¹) -
        2 * a * b * (E w * ((z w + a) * (z w + b) * (z w + T))⁻¹) +
        (a : ℂ) ^ 2 * (E w * ((z w + a) * (z w + a) * (z w + T))⁻¹) := by
    funext w
    have h1 := h.ne_zero w ha
    have h2 := h.ne_zero w hb
    have h3 := h.ne_zero w hT
    field_simp
    ring
  have j₁ := i₁.const_mul ((b : ℂ) ^ 2)
  have j₂ := i₂.const_mul (2 * (a : ℂ) * b)
  have j₃ := i₃.const_mul ((a : ℂ) ^ 2)
  rw [he]
  refine ⟨(j₁.sub j₂).add j₃, ?_⟩
  refine (integral_add (j₁.sub j₂) j₃).trans ?_
  rw [integral_sub' j₁ j₂]
  simp only [integral_const_mul, e₁, e₂, e₃, pairingC]
  ring

end Weighs

/-! ### Linearity of the pairing -/

theorem knotsC_int {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : IntegrableOn (fun l => f (knot x y z l)) (simplexSet 2) :=
  (hf.comp (continuous_knot x y z).continuousOn fun _ hl =>
    (lt_min hx (lt_min hy hz)).trans_le (le_knot (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
        hl)).integrableOn_compact (Integration.Feynman.isCompact_simplexSet 2)

/-- The pairing is linear in the density. -/
theorem pairingC_linear {f g : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (c d : ℂ) {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    pairingC (fun u => c * f u + d * g u) a b T =
      c * pairingC f a b T + d * pairingC g a b T := by
  have hk {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      knotsC (fun u => c * f u + d * g u) x y z = c * knotsC f x y z + d * knotsC g x y z := by
    unfold knotsC
    have h₁ := (knotsC_int hf hx hy hz).const_mul c
    have h₂ := (knotsC_int hg hx hy hz).const_mul d
    exact (integral_add h₁ h₂).trans (by rw [integral_const_mul, integral_const_mul]; rfl)
  simp only [pairingC, hk hb hb hT, hk ha hb hT, hk ha ha hT]
  ring

/-- The pairing only reads the density on the positive half line. -/
theorem pairingC_congr {f g : ℝ → ℂ} (h : ∀ u, 0 < u → f u = g u) {a b T : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hT : 0 < T) : pairingC f a b T = pairingC g a b T := by
  have hk {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : knotsC f x y z = knotsC g x y z :=
    setIntegral_congr_fun (Integration.Feynman.measurableSet_simplexSet 2) fun l hl =>
      h _ ((lt_min hx (lt_min hy hz)).trans_le (le_knot (min_le_left _ _)
        ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) hl))
  simp only [pairingC, hk hb hb hT, hk ha hb hT, hk ha ha hT]

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
