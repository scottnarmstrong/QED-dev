/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7LogFiber
import QED.ThreeLoopD.SetDMastersI3FValCoV

/-!
# Transport of the first dotted I7 moment to the bubble chart

The same substitutions used for the constant moment can transport any
measurable density. Applied to the positive and negative parts they also
transport the signed first moment.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable def i7MomentCoords (a b n l : ℝ) : I7PhotonCoords :=
  let r := a + l
  let C := 1 + n
  let w := C * (a * l / r)
  (b, w + b * n, C * (a ^ 2 / r), w)

private noncomputable def i7Transport (g : I7PhotonCoords → ℝ≥0∞) (a b n l : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a / (a + l) ^ 2) * g (i7MomentCoords a b n l)

private theorem measurable_i7Transport {g : I7PhotonCoords → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : I7PhotonCoords => i7Transport g x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold i7Transport
  exact (by fun_prop : Measurable (fun x : I7PhotonCoords =>
    ENNReal.ofReal (x.1 / (x.1 + x.2.2.2) ^ 2))).mul
      (hg.comp (by unfold i7MomentCoords; fun_prop))

private theorem i7_transport_polar {g : I7PhotonCoords → ℝ≥0∞} (hg : Measurable g) (b n : ℝ) :
    (∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, i7Transport g a b n l) =
      ∫⁻ r in Ioi 0, ∫⁻ x in Ioo 0 1, ENNReal.ofReal x *
        g (b, (1 + n) * r * (x * (1 - x)) + b * n, (1 + n) * (r * x ^ 2),
          (1 + n) * r * (x * (1 - x))) := by
  have hm : Measurable (fun p : ℝ × ℝ => i7Transport g p.1 b n p.2) :=
    (measurable_i7Transport hg).comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1, b, n, p.2)))
  rw [QED.ThreeLoopD.i3V_lintegral_polar hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr₀ : 0 < r := hr
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx₀ := hx.1
  unfold i7Transport i7MomentCoords
  dsimp only
  rw [show r * x + r * (1 - x) = r by ring, ← mul_assoc, ← ENNReal.ofReal_mul hr₀.le,
    show r * (r * x / r ^ 2) = x by field_simp,
    show r * x * (r * (1 - x)) / r = r * (x * (1 - x)) by field_simp,
    show (r * x) ^ 2 / r = r * x ^ 2 by field_simp]
  simp only [mul_assoc]

private theorem i7_transport_fixed_b_n {g : I7PhotonCoords → ℝ≥0∞} (hg : Measurable g)
    (b : ℝ) {n : ℝ} (hn : 0 < n) :
    (∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, i7Transport g a b n l) =
      ∫⁻ w in Ioi 0, ∫⁻ u in Ioi 0,
        ENNReal.ofReal (1 / ((1 + n) * (w + u))) * g (b, w + b * n, u, w) := by
  let f (r x : ℝ) :=
    ENNReal.ofReal x * g (b, (1 + n) * r * (x * (1 - x)) + b * n,
      (1 + n) * (r * x ^ 2), (1 + n) * r * (x * (1 - x)))
  have hf : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry
    exact (ENNReal.measurable_ofReal.comp measurable_snd).mul (hg.comp (by fun_prop))
  rw [i7_transport_polar hg b n, lintegral_lintegral_swap (f := f) hf.aemeasurable]
  have hC : 0 < 1 + n := by positivity
  let f' (x w : ℝ) := ENNReal.ofReal (1 / ((1 + n) * (1 - x))) *
    g (b, w + b * n, w * x / (1 - x), w)
  have hf' : Measurable (Function.uncurry f') := by
    unfold f' Function.uncurry
    exact (by fun_prop : Measurable
      (fun p : ℝ × ℝ => ENNReal.ofReal (1 / ((1 + n) * (1 - p.1))))).mul
        (hg.comp (by fun_prop))
  calc
    _ = ∫⁻ x in Ioo 0 1, ∫⁻ w in Ioi 0, f' x w := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hx₀ := hx.1
      have hx₁ := sub_pos.mpr hx.2
      have hk : 0 < ((1 + n) * (x * (1 - x)))⁻¹ := by positivity
      dsimp only
      rw [i7_lintegral_scale_Ioi hk]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro w _
      dsimp only [f, f']
      rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le,
        show ((1 + n) * (x * (1 - x)))⁻¹ * x = 1 / ((1 + n) * (1 - x)) by field_simp,
        show (1 + n) * (((1 + n) * (x * (1 - x)))⁻¹ * w) * (x * (1 - x)) =
          w by field_simp,
        show (1 + n) * (((1 + n) * (x * (1 - x)))⁻¹ * w * x ^ 2) =
          w * x / (1 - x) by field_simp]
    _ = ∫⁻ w in Ioi 0, ∫⁻ x in Ioo 0 1, f' x w := lintegral_lintegral_swap hf'.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro w hw
      have hw₀ : 0 < w := hw
      dsimp only
      rw [i7_lintegral_bubble_ratio hw₀]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu₀ : 0 < u := hu
      have hwu : 0 < w + u := by positivity
      dsimp only [f']
      rw [show 1 - u / (w + u) = w / (w + u) by field_simp; ring,
        show w * (u / (w + u)) / (w / (w + u)) = u by field_simp,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp

private theorem i7_n_map_image {b s : ℝ} (hb : 0 < b) (_hs : 0 < s) :
    (fun w => (s - w) / b) '' Ioo 0 s = Ioo 0 (s / b) := by
  ext n
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨div_pos (sub_pos.mpr hw.2) hb, div_lt_div_of_pos_right (by linarith [hw.1]) hb⟩
  · rintro ⟨hn₀, hn₁⟩
    refine ⟨s - b * n, ⟨?_, by linarith [mul_pos hb hn₀]⟩, ?_⟩
    · have := (lt_div_iff₀ hb).mp hn₁
      linarith
    · dsimp only
      field_simp
      ring

private theorem i7_transport_last_n (g : I7PhotonCoords → ℝ≥0∞)
    {b s u : ℝ} (hb : 0 < b) (hs : 0 < s) (hu : 0 < u) :
    (∫⁻ n in Ioo 0 (s / b),
      ENNReal.ofReal (1 / ((1 + n) * (s - b * n + u))) * g (b, s, u, s - b * n)) =
      ∫⁻ w in Ioo 0 s,
        ENNReal.ofReal (1 / ((b + s - w) * (w + u))) * g (b, s, u, w) := by
  let Y (w : ℝ) := (s - w) / b
  have hi : Y '' Ioo 0 s = Ioo 0 (s / b) := i7_n_map_image hb hs
  have hinj : InjOn Y (Ioo 0 s) := by
    intro w _ w' _ he
    dsimp only [Y] at he
    have := (div_left_inj' hb.ne').mp he
    linarith
  have hd (w : ℝ) (_hw : w ∈ Ioo 0 s) :
      HasDerivWithinAt Y (-(1 / b)) (Ioo 0 s) w := by
    unfold Y
    simpa only [zero_sub, neg_div, Pi.sub_apply, id_eq] using
      (((hasDerivAt_const w s).sub (hasDerivAt_id w)).div_const b).hasDerivWithinAt
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro w hw
  have hw₀ := hw.1
  have hw₁ := sub_pos.mpr hw.2
  have hy : 0 < Y w := div_pos hw₁ hb
  have he : s - b * Y w = w := by dsimp only [Y]; field_simp; ring
  dsimp only
  rw [he, abs_neg, abs_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  dsimp only [Y]
  have hden : 0 < b + s - w := by linarith
  field_simp [hden.ne']
  ring

private theorem i7_transport_fixed_b {g : I7PhotonCoords → ℝ≥0∞} (hg : Measurable g)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ n in Ioi 0, ∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, i7Transport g a b n l) =
      ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0, ∫⁻ w in Ioo 0 s,
        ENNReal.ofReal (1 / ((b + s - w) * (w + u))) * g (b, s, u, w) := by
  let f (n s u : ℝ) :=
    ENNReal.ofReal (1 / ((1 + n) * (s - b * n + u))) * g (b, s, u, s - b * n)
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2) := by
    unfold f
    exact (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (1 / ((1 + p.1.1) * (p.1.2 - b * p.1.1 + p.2))))).mul
        (hg.comp (by fun_prop))
  have hswa : Measurable (Function.uncurry (fun n s => ∫⁻ u in Ioi 0, f n s u)) :=
    hm.lintegral_prod_right'
  calc
    _ = ∫⁻ n in Ioi 0, ∫⁻ s in Ioi (b * n), ∫⁻ u in Ioi 0, f n s u := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro n hn
      dsimp only
      rw [i7_transport_fixed_b_n hg b hn, QED.ThreeLoopD.i3V_lintegral_shift (b * n)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp only [f]
      rw [sub_add_cancel]
    _ = ∫⁻ s in Ioi 0, ∫⁻ n in Ioo 0 (s / b), ∫⁻ u in Ioi 0, f n s u :=
      i7_lintegral_band hb _ hswa
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have he : Measurable (Function.uncurry (fun n u => f n s u)) := by
        unfold f Function.uncurry
        exact (by fun_prop : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (1 / ((1 + p.1) * (s - b * p.1 + p.2))))).mul
            (hg.comp (by fun_prop))
      have he' : (∫⁻ n in Ioo 0 (s / b), ∫⁻ u in Ioi 0, f n s u) =
          ∫⁻ u in Ioi 0, ∫⁻ n in Ioo 0 (s / b), f n s u :=
        lintegral_lintegral_swap he.aemeasurable
      refine he'.trans (setLIntegral_congr_fun measurableSet_Ioi fun _ hu => ?_)
      exact i7_transport_last_n g hb hs hu

private theorem i7_lintegral_photon_order {f : I7PhotonCoords → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in i7PhotonDom, f x) =
      ∫⁻ a in Ioi 0, ∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0, f (a, b, n, l) := by
  unfold i7PhotonDom
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hf.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  have h : Measurable (fun z : ℝ × ℝ × ℝ => f (a, z)) :=
    hf.comp (by fun_prop)
  change (∫⁻ x : ℝ × ℝ × ℝ in Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0), f (a, x)) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun p => f (a, p)) h.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
  have hm : Measurable (fun z : ℝ × ℝ => f (a, b, z)) :=
    hf.comp (by fun_prop)
  change (∫⁻ z : ℝ × ℝ in Ioi 0 ×ˢ Ioi 0, f (a, b, z)) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun p => f (a, b, p)) hm.aemeasurable]

private theorem i7_lintegral_photon_swap {f : I7PhotonCoords → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a in Ioi 0, ∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0, f (a, b, n, l)) =
      ∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, f (a, b, n, l) := by
  have hm₁ : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => f (p.1.1.1, p.1.1.2, p.1.2, p.2)) :=
    hf.comp (by fun_prop)
  have hm₂ : Measurable (fun p : (ℝ × ℝ) × ℝ => ∫⁻ l in Ioi 0, f (p.1.1, p.1.2, p.2, l)) :=
    hm₁.lintegral_prod_right'
  have hb : Measurable (Function.uncurry (fun a b =>
      ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0, f (a, b, n, l))) := hm₂.lintegral_prod_right'
  calc
    _ = ∫⁻ b in Ioo 0 1, ∫⁻ a in Ioi 0, ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0, f (a, b, n, l) :=
      lintegral_lintegral_swap hb.aemeasurable
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
      have hc : Measurable (Function.uncurry (fun a n => ∫⁻ l in Ioi 0, f (a, b, n, l))) :=
        hm₂.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
          Measurable (fun p : ℝ × ℝ => ((p.1, b), p.2)))
      exact lintegral_lintegral_swap hc.aemeasurable

private theorem i7_lintegral_transport {g : I7PhotonCoords → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in i7PhotonDom, i7Transport g x.1 x.2.1 x.2.2.1 x.2.2.2) =
      ∫⁻ b in Ioo 0 1, ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0, ∫⁻ w in Ioo 0 s,
        ENNReal.ofReal (1 / ((b + s - w) * (w + u))) * g (b, s, u, w) := by
  rw [i7_lintegral_photon_order (measurable_i7Transport hg),
    i7_lintegral_photon_swap (measurable_i7Transport hg)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
  exact i7_transport_fixed_b hg hb.1

private theorem measurable_i7BubbleNumerator :
    Measurable (fun x : I7PhotonCoords => i7BubbleNumerator x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hL : Measurable QED.Polylog.Li₂ := by
    unfold QED.Polylog.Li₂
    exact Measurable.tsum fun _ => by fun_prop
  unfold i7BubbleNumerator i7BubbleH
  fun_prop

/-- The signed fiber density in the bubble chart. -/
@[expose] noncomputable def i7FirstFiber (b s u w : ℝ) : ℝ :=
  i7BubbleNumerator b s u w / ((b + s - w) * (w + u))

theorem measurable_i7FirstFiber :
    Measurable (fun x : I7PhotonCoords => i7FirstFiber x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  measurable_i7BubbleNumerator.div (by fun_prop)

/-- Both signs of the first moment are transported to the same chart. -/
theorem i7FirstFiber_transport (c : ℝ) :
    (∫⁻ x in i7PhotonDom, ENNReal.ofReal (c * i7PhotonMoment 1 x.1 x.2.1 x.2.2.1 x.2.2.2)) =
      ∫⁻ b in Ioo 0 1, ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0, ∫⁻ w in Ioo 0 s,
        ENNReal.ofReal (c * i7FirstFiber b s u w) := by
  let g (x : I7PhotonCoords) :=
    ENNReal.ofReal (c * i7BubbleNumerator x.1 x.2.1 x.2.2.1 x.2.2.2)
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_i7BubbleNumerator)
  calc
    _ = ∫⁻ x in i7PhotonDom, i7Transport g x.1 x.2.1 x.2.2.1 x.2.2.2 := by
      have hm : MeasurableSet i7PhotonDom :=
        measurableSet_Ioi.prod (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi))
      refine setLIntegral_congr_fun hm fun x hx => ?_
      rcases hx with ⟨ha, hb, hn, hl⟩
      have ha₀ : 0 < x.1 := ha
      rw [i7PhotonMoment_one_eq_bubble ha hb.1 hn hl]
      unfold i7Transport
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold i7MomentCoords
      dsimp only
      ring
    _ = ∫⁻ b in Ioo 0 1, ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0, ∫⁻ w in Ioo 0 s,
        ENNReal.ofReal (1 / ((b + s - w) * (w + u))) * g (b, s, u, w) :=
      i7_lintegral_transport hg
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro b hb
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s _
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro w hw
      have hP : 0 < (b + s - w) * (w + u) :=
        mul_pos (by linarith [hb.1, hw.2]) (by linarith [hw.1, mem_Ioi.mp hu])
      unfold g i7FirstFiber
      dsimp only
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hP.le)]
      congr 1
      ring

/-- Product domain of the three-dimensional derivative integral. -/
@[expose] def i7FirstDom : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0)

private noncomputable def i7FirstLower (c : ℝ) (x : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ w in Ioo 0 x.2.1, ENNReal.ofReal (c * i7FirstFiber x.1 x.2.1 x.2.2 w)

private theorem measurable_i7FirstLower (c : ℝ) : Measurable (i7FirstLower c) := by
  let S : Set I7PhotonCoords := {x | 0 < x.2.2.2 ∧ x.2.2.2 < x.2.1}
  have hw : Measurable (fun x : I7PhotonCoords => x.2.2.2) := by fun_prop
  have hs : Measurable (fun x : I7PhotonCoords => x.2.1) := by fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hw).inter (measurableSet_lt hw hs)
  have hm₀ : Measurable (fun x : I7PhotonCoords =>
      ENNReal.ofReal (c * i7FirstFiber x.1 x.2.1 x.2.2.1 x.2.2.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_i7FirstFiber)
  have hm := hm₀.indicator hS
  have hh : Measurable (fun x : (ℝ × ℝ × ℝ) × ℝ =>
      S.indicator (fun x => ENNReal.ofReal (c * i7FirstFiber x.1 x.2.1 x.2.2.1 x.2.2.2))
        (x.1.1, x.1.2.1, x.1.2.2, x.2)) := hm.comp (by fun_prop)
  have he := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) hh
  convert he using 1
  funext x
  unfold i7FirstLower
  rw [← lintegral_indicator measurableSet_Ioo]
  congr 1

private theorem i7FirstLower_transport (c : ℝ) :
    (∫⁻ x in i7PhotonDom, ENNReal.ofReal (c * i7PhotonMoment 1 x.1 x.2.1 x.2.2.1 x.2.2.2)) =
      ∫⁻ x in i7FirstDom, i7FirstLower c x := by
  rw [i7FirstFiber_transport]
  unfold i7FirstDom
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (measurable_i7FirstLower c).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
  have h : Measurable (fun z : ℝ × ℝ => i7FirstLower c (b, z)) :=
    (measurable_i7FirstLower c).comp (measurable_const.prodMk measurable_id)
  change _ = ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioi 0, i7FirstLower c (b, p)
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun p => i7FirstLower c (b, p)) h.aemeasurable]
  rfl

private theorem i7FirstLower_diff {x : ℝ × ℝ × ℝ} (hx : x ∈ i7FirstDom) :
    (i7FirstLower 1 x).toReal - (i7FirstLower (-1) x).toReal =
      i7BubbleFirstMoment x.1 x.2.1 x.2.2 := by
  rcases hx with ⟨hb, hs, hu⟩
  obtain ⟨hi, hv⟩ := integral_i7BubbleFirstMoment hb.1 hs hu
  have e := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  rw [hv] at e
  simpa only [i7FirstLower, one_mul, neg_one_mul, i7FirstFiber] using e.symm

private theorem i7FirstLower_finite (c : ℝ) :
    (∫⁻ x in i7FirstDom, i7FirstLower c x) ≠ ∞ := by
  rw [← i7FirstLower_transport c]
  have hi := (integrableOn_i7_moment_photon (by decide : 1 ≤ 1)).const_mul c
  exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.hasFiniteIntegral).ne

/-- The first derivative is a three-dimensional integral of the evaluated bubble fibers. -/
theorem deriv_setEI7F_at_zero_eq_bubble :
    deriv setEI7F 0 = ((∫ x in i7FirstDom, i7BubbleFirstMoment x.1 x.2.1 x.2.2 : ℝ) : ℂ) := by
  have hm := iteratedDeriv_i7DotInt (by decide : 1 ≤ 1)
  rw [iteratedDeriv_one, integral_i7_moment_photon (by decide : 1 ≤ 1)] at hm
  rw [deriv_setEI7F_at_zero_eq_integral, hm]
  congr 1
  have hi := integrableOn_i7_moment_photon (by decide : 1 ≤ 1)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have hp := i7FirstLower_transport 1
  have hn := i7FirstLower_transport (-1)
  simp only [one_mul, neg_one_mul] at hp hn
  rw [hp, hn, ← integral_toReal (measurable_i7FirstLower 1).aemeasurable
      (ae_lt_top (measurable_i7FirstLower 1) (i7FirstLower_finite 1)),
    ← integral_toReal (measurable_i7FirstLower (-1)).aemeasurable
      (ae_lt_top (measurable_i7FirstLower (-1)) (i7FirstLower_finite (-1))),
    ← integral_sub
      (integrable_toReal_of_lintegral_ne_top (measurable_i7FirstLower 1).aemeasurable
        (i7FirstLower_finite 1))
      (integrable_toReal_of_lintegral_ne_top (measurable_i7FirstLower (-1)).aemeasurable
        (i7FirstLower_finite (-1)))]
  exact setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi))
    fun _ hx => i7FirstLower_diff hx

end QED.ThreeLoopE
