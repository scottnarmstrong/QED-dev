/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkModel
public import QED.FourLoop.LoopB.PathElectron
public import QED.FourLoop.LoopB.PathPos

/-!
# Group IV(b): the lines at real momenta

* `realElec`: the bound `1 / (|v₀| + v²)` of an electron propagator at a real photon momentum `v`;
* `elecWeight_real`: its powers are integrable near zero as far as `ElecWeight` asks;
* `lineBounds_real`, `real_lineBounds`: **the bounds of the single lines at real momenta**, with
  one number for all loop masses near `M`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg

namespace QED.FourLoop.LoopB.Link

/-! ### The bound of the electron -/

/-- The bound of an electron propagator at a real momentum of the photon. -/
noncomputable def realElec (v : Fin 4 → ℝ) : ℝ := (|v 0| + ∑ μ, v μ ^ 2)⁻¹

theorem realElec_nonneg (v : Fin 4 → ℝ) : 0 ≤ realElec v := by
  unfold realElec
  positivity

theorem measurable_realElec : Measurable realElec := by
  unfold realElec
  fun_prop

theorem realElec_large (v : Fin 4 → ℝ) (hv : 1 ≤ ‖v‖) : realElec v ≤ ‖v‖ ^ (-2 : ℤ) := by
  have h1 := sq_norm_le_sum v
  have h2 : 0 < ‖v‖ := by linarith
  rw [zpow_neg, show ‖v‖ ^ (2 : ℤ) = ‖v‖ ^ 2 from zpow_ofNat _ 2]
  exact inv_anti₀ (by positivity) (by linarith [abs_nonneg (v 0)])

/-- The power of each component in the bound near zero. -/
noncomputable def expReal (n : ℕ) : ℝ := (4 - n) / 5

/-- The bound near zero by a product of powers. -/
theorem realElec_le {n : ℕ} (hn : n ≤ 3) {v : Fin 4 → ℝ} (hv : ‖v‖ < 1) (h0 : ∀ μ, v μ ≠ 0) :
    ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * realElec v ≤ 2 * ∏ μ, |v μ| ^ (-expReal n) := by
  set r := ‖fun b : Fin 3 => v b.succ‖ with hr
  set t := |v 0| with ht
  set a := expReal n with ha
  have hrb (b : Fin 3) : |v b.succ| ≤ r := norm_le_pi_norm (fun b : Fin 3 => v b.succ) b
  have hr0 : 0 < r := (abs_pos.2 (h0 (Fin.succ 0))).trans_le (hrb 0)
  have ht0 : 0 < t := abs_pos.2 (h0 0)
  have hrN : r ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b =>
    norm_le_pi_norm v b.succ
  have htN : t ≤ ‖v‖ := norm_le_pi_norm v 0
  have hN : 0 < ‖v‖ := hr0.trans_le hrN
  have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  have ha0 : 0 < a := by rw [ha, expReal]; linarith
  have ha1 : a ≤ 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [ha, expReal]
    linarith
  have hS : r ^ 2 ≤ ∑ μ, v μ ^ 2 := by
    obtain ⟨b, hb⟩ : ∃ b : Fin 3, r ≤ |v b.succ| := by
      by_contra! h
      exact lt_irrefl r ((pi_norm_lt_iff hr0).2 h)
    calc r ^ 2 ≤ |v b.succ| ^ 2 := pow_le_pow_left₀ hr0.le hb 2
      _ = v b.succ ^ 2 := sq_abs _
      _ ≤ _ := Finset.single_le_sum (f := fun μ => v μ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ _)
  set D := t + ∑ μ, v μ ^ 2 with hD
  have hDt : t ≤ D := by nlinarith [sq_nonneg r]
  have hDr : r ^ 2 ≤ D := by linarith
  have hD0 : 0 < D := ht0.trans_le hDt
  -- the weighted mean
  have hDi : D⁻¹ ≤ t ^ (-a) * r ^ (-(2 * (1 - a))) := by
    have e : D⁻¹ = D ^ (-a) * D ^ (-(1 - a)) := by
      rw [← Real.rpow_add hD0, ← Real.rpow_neg_one]
      congr 1
      ring
    have e2 : r ^ (-(2 * (1 - a))) = (r ^ 2) ^ (-(1 - a)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      ring
    rw [e, e2]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ht0 hDt (by linarith))
      (Real.rpow_le_rpow_of_nonpos (by positivity) hDr (by linarith)) (by positivity)
      (by positivity)
  have hprod : t ^ (-a) * r ^ (-(3 * a)) ≤ ∏ μ, |v μ| ^ (-a) := by
    rw [Fin.prod_univ_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : r ^ (-(3 * a)) = ∏ _b : Fin 3, r ^ (-a) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun b _ =>
      Real.rpow_le_rpow_of_nonpos (abs_pos.2 (h0 _)) (hrb b) (by linarith)
  have hr1 : r < 1 := hrN.trans_lt hv
  have ht1 : t < 1 := htN.trans_lt hv
  have hz : ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) = ‖v‖ ^ ((n : ℝ) - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add hN]
    congr 1
    push_cast
    ring
  have he : realElec v = D⁻¹ := rfl
  rw [hz, he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod zero_le_two)
  have hrr (c : ℝ) (hc : c - 2 * (1 - a) = -(3 * a)) :
      r ^ c * (t ^ (-a) * r ^ (-(2 * (1 - a)))) = t ^ (-a) * r ^ (-(3 * a)) := by
    have : r ^ (-(3 * a)) = r ^ c * r ^ (-(2 * (1 - a))) := by
      rw [← Real.rpow_add hr0]
      congr 1
      linarith
    rw [this]
    ring
  rcases Nat.lt_or_ge n 3 with h | h
  · have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    calc _ ≤ r ^ ((n : ℝ) - 2) * (t ^ (-a) * r ^ (-(2 * (1 - a)))) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos hr0 hrN (by linarith)) hDi (by positivity)
            (by positivity)
      _ = t ^ (-a) * r ^ (-(3 * a)) := hrr _ (by rw [ha, expReal]; ring)
      _ ≤ _ := by
          have : 0 ≤ t ^ (-a) * r ^ (-(3 * a)) := by positivity
          linarith
  · obtain rfl : n = 3 := le_antisymm hn h
    have hN1 : ‖v‖ ≤ t + r := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.cases ?_ fun b => ?_)
      · exact le_add_of_nonneg_right hr0.le
      · exact (hrb b).trans (le_add_of_nonneg_left ht0.le)
    have e1 : ‖v‖ ^ (((3 : ℕ) : ℝ) - 2) = ‖v‖ := by
      rw [show (((3 : ℕ) : ℝ) - 2) = 1 by norm_num, Real.rpow_one]
    have h1 : t * D⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hD0).2 hDt
    have h2 : 1 ≤ t ^ (-a) * r ^ (-(3 * a)) := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith))
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith))
    have h3 : r * D⁻¹ ≤ t ^ (-a) * r ^ (-(3 * a)) := by
      rw [← hrr 1 (by rw [ha, expReal]; norm_num), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hDi hr0.le
    rw [e1]
    calc ‖v‖ * D⁻¹ ≤ (t + r) * D⁻¹ := by gcongr
      _ = t * D⁻¹ + r * D⁻¹ := add_mul _ _ _
      _ ≤ _ := by linarith

/-- **The bound of the electron satisfies the conditions of `ElecWeight`.** -/
theorem elecWeight_real : ElecWeight realElec where
  measurable := measurable_realElec
  nonneg := realElec_nonneg
  large := ⟨1, fun v hv => by rw [one_mul]; exact realElec_large v hv⟩
  small n hn θ hθ := by
    have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
      measurable_const
    have hθ2 : (4 - n : ℝ) / 5 < θ := (le_max_right _ _).trans_lt hθ
    have hθ0 : 0 < θ := by
      have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
      linarith
    have hs : ∀ _μ : Fin 4, expReal n * θ⁻¹ < 1 := fun _ => by
      rw [← div_eq_mul_inv, div_lt_one hθ0]
      exact hθ2
    refine Integrable.mono' ((integrableOn_axes hs).const_mul ((2 : ℝ) ^ θ⁻¹)) ?_ ?_
    · have := measurable_realElec
      refine Measurable.aestronglyMeasurable ?_
      fun_prop
    have hne : ∀ᵐ v : Fin 4 → ℝ, ∀ μ, v μ ≠ 0 := ae_all_iff.2 fun μ =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) μ).ae
        (Measure.ae_ne volume 0)
    rw [ae_restrict_iff' hm]
    filter_upwards [hne] with v hv hv1
    have h0 : 0 ≤ ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * realElec v :=
      mul_nonneg (by positivity) (realElec_nonneg v)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    refine (Real.rpow_le_rpow h0 (realElec_le hn hv1 hv) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (Finset.prod_nonneg fun _ _ => by positivity),
      ← Real.finsetProd_rpow _ _ fun _ _ => by positivity]
    congr 1
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _), neg_mul]

/-! ### The lines -/

section Lines

variable {E : Fin 3} {m : ℝ} (h : Fin 12) (x : Point)

theorem ext_coef : ∀ (E : Fin 3) (h : Fin 12), (h.val < 4 ∨ 6 ≤ h.val) → lineCoef E h 4 = 0 := by
  decide

theorem lineShift_real : lineShift E h ((0 : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (spatial x.1)) =
    lineCoef E h 4 := by simp [lineShift]

/-- The components of a line without the external momentum. -/
theorem sum_norm_real (hh : h.val < 4 ∨ 6 ≤ h.val) :
    ∑ μ, ‖lineVal 0 E h x μ‖ ^ 2 = lineSq E h x := by
  rw [sum_norm_lineVal, lineShift_real, ext_coef E h hh, lineSq]
  simp

theorem re_real (hh : h.val < 4 ∨ 6 ≤ h.val) :
    ((formX E m).lineAt (gramAt 0 2 x) (linesX h)).re =
      lineSq E h x + (formX E m).m (linesX h) := by
  rw [re_lineAt, lineShift_real, ext_coef E h hh, lineSq]
  simp

/-- The electron lines at real momenta. -/
theorem electron_real (i : Fin 2) : ‖(formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i))‖ ≥
    (|x.1 (i.castLE (by norm_num)) 0| + ∑ μ, x.1 (i.castLE (by norm_num)) μ ^ 2) / 2 := by
  have hc : ∀ (E : Fin 3) (i : Fin 2), lineCoef E (![4, 5] i) 4 = 1 ∧
      lineCoef E (![4, 5] i) 2 = 0 ∧ ((secX E).var (![4, 5] i : Fin 12)).a = 1 ∧
      ((secX E).var (![4, 5] i : Fin 12)).b = 0 := by decide
  obtain ⟨c4, c2, ca, cb⟩ := hc E i
  have hk : lineMom E (![4, 5] i) x.1 = x.1 (i.castLE (by norm_num)) := by
    have h1 : ∀ (E : Fin 3) (i : Fin 2) (a : Fin 4), lineCoef E (![4, 5] i) a.castSucc =
        if a = i.castLE (by norm_num) then 1 else 0 := by decide
    simp [lineMom, h1]
  have hm : (formX E m).m (linesX (![4, 5] i)) = 1 := by
    have h2 (h : Fin 12) : (formX E m).m (linesX h) =
        ((secX E).var h).a + ((secX E).var h).b * m ^ 2 := rfl
    rw [h2, ca, cb]
    simp
  set v := x.1 (i.castLE (by norm_num)) with hv
  have hre : ((formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i))).re = ∑ μ, v μ ^ 2 := by
    rw [re_lineAt, lineShift_real, c4, c2, hk, hm]
    simp
  have him : ((formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i))).im = -(2 * v 0) := by
    rw [lineAt_eq, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), lineVal_last,
      show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, lineVal_zero, lineShift_real, c4, c2, hk]
    simp only [lineVal_succ, ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.add_im,
      Complex.ofReal_im]
    simp [sq]
    ring
  have h1 := Complex.abs_re_le_norm ((formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i)))
  have h2 := Complex.abs_im_le_norm ((formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i)))
  rw [hre] at h1
  rw [him, abs_neg, abs_mul, abs_two] at h2
  have h3 := le_abs_self (∑ μ, v μ ^ 2)
  have h4 := abs_nonneg (v 0)
  rw [ge_iff_le, div_le_iff₀ two_pos]
  linarith

end Lines

/-- The bounds of the lines at one point, for a loop mass `m > 1 / 2`. -/
theorem lineBounds_real {m : ℝ} (hm : 1 / 2 < m) (E : Fin 3) (x : Point)
    (hx : ∀ h, lineMom E h x.1 ≠ 0) : LineBounds 4 E 0 realElec
      (fun h x => ‖(formX E m).lineAt (gramAt 0 2 x) (linesX h)‖) x := by
  have hm2 : 1 / 4 < m ^ 2 := by nlinarith
  have hs (h : Fin 12) : 0 < lineSq E h x :=
    add_pos_of_pos_of_nonneg (sum_sq_pos (hx h)) (sq_nonneg _)
  have hle (h : Fin 12) := Complex.re_le_norm ((formX E m).lineAt (gramAt 0 2 x) (linesX h))
  have hph (h : Fin 12) (hh : h.val < 4) :
      lineSq E h x ≤ ‖(formX E m).lineAt (gramAt 0 2 x) (linesX h)‖ := by
    have := hle h
    rwa [re_real h x (.inl hh), mass_photon h hh, add_zero] at this
  have hlo (h : Fin 12) (hh : 6 ≤ h.val) :
      lineSq E h x + m ^ 2 ≤ ‖(formX E m).lineAt (gramAt 0 2 x) (linesX h)‖ := by
    have := hle h
    rwa [re_real h x (.inr hh), mass_loop h hh] at this
  have hel (i : Fin 2) (hi : x.1 (i.castLE (by norm_num)) ≠ 0) :
      0 < ‖(formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i))‖ ∧
      ‖(formX E m).lineAt (gramAt 0 2 x) (linesX (![4, 5] i))‖⁻¹ ≤
        4 * realElec (x.1 (i.castLE (by norm_num))) := by
    have h1 := electron_real (E := E) (m := m) x i
    have h2 : 0 < |x.1 (i.castLE (by norm_num)) 0| + ∑ μ, x.1 (i.castLE (by norm_num)) μ ^ 2 :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) (sum_sq_pos hi)
    refine ⟨(half_pos h2).trans_le h1, ?_⟩
    have h3 := inv_anti₀ (half_pos h2) h1
    rw [inv_div] at h3
    refine h3.trans ?_
    rw [realElec, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 h2.le)
  have e : lineMom E 0 x.1 = x.1 0 ∧ lineMom E 2 x.1 = x.1 1 := by
    have h1 : ∀ E : Fin 3, ∀ a : Fin 4, lineCoef E 0 a.castSucc = (if a = 0 then 1 else 0) ∧
        lineCoef E 2 a.castSucc = if a = 1 then 1 else 0 := by decide
    constructor <;> simp [lineMom, h1]
  have h4 := hel 0 (e.1 ▸ hx 0)
  have h5 := hel 1 (e.2 ▸ hx 2)
  refine ⟨fun h hh => ?_, ⟨?_, ?_⟩, fun h hh => ?_, fun h => ?_, fun h hh => ?_, fun h hh => ?_⟩
  · linarith [hph h hh, hs h]
  · rw [e.1]
    exact h4.2
  · rw [e.2]
    exact h5.2
  · linarith [hlo h hh, hs h]
  · rcases lt_or_ge h.val 4 with hh | hh
    · exact (hs h).trans_le (hph h hh)
    · rcases lt_or_ge h.val 6 with hh' | hh'
      · obtain rfl | rfl : h = 4 ∨ h = 5 := by omega
        · exact h4.1
        · exact h5.1
      · linarith [hlo h hh', hs h]
  · rw [sum_norm_real h x (.inl hh)]
    linarith [hs h]
  · rw [sum_norm_real h x (.inr hh)]
    linarith [hs h]

/-- **The bounds of the lines at real momenta**, almost everywhere and near a loop mass
`M > 1 / 2`. -/
theorem real_lineBounds {M : ℝ} (hM : 1 / 2 < M) (E : Fin 3) :
    ∀ᶠ m in 𝓝 M, ∀ᵐ x ∂halfSpace, LineBounds 4 E 0 realElec
      (fun h x => ‖(formX E m).lineAt (gramAt 0 2 x) (linesX h)‖) x := by
  filter_upwards [lt_mem_nhds hM] with m hm
  filter_upwards [ae_halfSpace (ae_all_iff.2 (ae_lineMom_ne_zero E))] with x hx
  exact lineBounds_real hm E x hx.1

end QED.FourLoop.LoopB.Link

end
