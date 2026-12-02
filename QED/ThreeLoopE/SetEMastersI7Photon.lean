/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Gauge
import QED.Polylog.ExtraIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Photon integration for the dotted I7

On the slice b + c = 1 the two Symanzik polynomials are linear in the photon
parameter m. A rational substitution gives a logarithm at order zero and a
dilogarithm on the open unit interval at order one.
-/

public section

open MeasureTheory Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

private theorem i7_photon_poly {a b l m n : ℝ} (hr : a + l ≠ 0) :
    let r := a + l
    let C := 1 + n
    let s := C * (a * l / r) + b * n
    let V := s + b * (1 - b) + C * m
    let B := 1 + C * (a ^ 2 / r)
    i7U a b (1 - b) l m n = r * V ∧
      C * i7F a b (1 - b) l m n = r * (V * B + s ^ 2) := by
  dsimp only
  constructor <;> simp only [i7U, i7F] <;> field_simp <;> ring

private noncomputable def i7PhotonPrimitive (H t : ℝ) : ℝ :=
  -(H * log (1 - t)) + Li₂ t + log t * log (1 - t) - 2 * log (1 - t) ^ 2

private theorem i7_photon_primitive_hasDerivAt (H : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i7PhotonPrimitive H) ((H - log t + 4 * log (1 - t)) / (1 - t)) t := by
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have hlog := hasDerivAt_log ht.1.ne'
  have hlog₁ : HasDerivAt (fun t : ℝ => log (1 - t)) (-(1 - t)⁻¹) t := by
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
      (hasDerivAt_log h₁.ne').comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
  have hLi := hasDerivAt_Li₂' ht
  have h := (((hlog₁.const_mul H).neg.add hLi).add (hlog.mul hlog₁)).sub
    ((hlog₁.pow 2).const_mul 2)
  convert h using 1
  · funext x
    simp only [i7PhotonPrimitive, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
      Pi.pow_apply]
  · simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [ht.1.ne', h₁.ne']
    ring

private theorem i7_photon_primitive_tendsto_zero (H : ℝ) :
    Tendsto (i7PhotonPrimitive H) (𝓝[>] 0) (𝓝 0) := by
  unfold i7PhotonPrimitive
  simpa using
    (((tendsto_log_one_sub_zero.const_mul H).neg.add tendsto_Li₂_zero_right).add
      tendsto_log_mul_log_one_sub_zero).sub ((tendsto_log_one_sub_zero.pow 2).const_mul 2)

private theorem i7_photon_unit_moments (H : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo 0 q, (1 - t)⁻¹) = -log (1 - q) ∧
      (∫ t in Ioo 0 q, (H - log t + 4 * log (1 - t)) / (1 - t)) = i7PhotonPrimitive H q := by
  have hlog₁ (x : ℝ) (hx : x ≤ q) :
      HasDerivAt (fun t : ℝ => log (1 - t)) (-(1 - x)⁻¹) x := by
    have hh : 0 < 1 - x := sub_pos.mpr (hx.trans_lt hq.2)
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
      (hasDerivAt_log hh.ne').comp x ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
  have hne : ∀ t ∈ uIcc 0 q, 1 - t ≠ 0 := by
    rw [uIcc_of_le hq.1.le]
    exact fun t ht => (sub_pos.mpr (ht.2.trans_lt hq.2)).ne'
  have hc : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (uIcc 0 q) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  have hc' : ContinuousOn (fun t : ℝ => H + 4 * log (1 - t)) (uIcc 0 q) :=
    continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log hne))
  have hint : IntervalIntegrable (fun t => (H - log t + 4 * log (1 - t)) / (1 - t))
      volume 0 q := by
    have h := (hc'.intervalIntegrable.sub intervalIntegral.intervalIntegrable_log')
    have h := h.mul_continuousOn hc
    refine h.congr_uIoo fun t _ => ?_
    rw [div_eq_mul_inv]
    ring
  have he (f : ℝ → ℝ) : (∫ t in Ioo 0 q, f t) = ∫ t in 0..q, f t := by
    rw [intervalIntegral.integral_of_le hq.1.le,
      setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) q =ᵐ[volume] Ioc 0 q)]
  constructor
  · rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -(fun t : ℝ => log (1 - t)))
      (fun x hx => by
        rw [uIcc_of_le hq.1.le] at hx
        simpa only [neg_neg] using (hlog₁ x hx.2).neg) hc.intervalIntegrable]
    simp [Pi.neg_apply]
  · rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hq.1
      (fun t ht => i7_photon_primitive_hasDerivAt H ⟨ht.1, ht.2.trans hq.2⟩) hint
      (i7_photon_primitive_tendsto_zero H)]
    · ring
    · exact (i7_photon_primitive_hasDerivAt H hq).continuousAt.continuousWithinAt

private theorem i7_photon_map_image {B C V S : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hV : 0 < V) (hS : 0 < S) :
    (fun m => S / (B * (V + C * m) + S)) '' Ioi 0 = Ioo 0 (S / (B * V + S)) := by
  ext q
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm0 : 0 < m := hm
    exact ⟨by positivity, div_lt_div_of_pos_left hS (by positivity)
      (by nlinarith [mul_pos (mul_pos hB hC) hm0])⟩
  · rintro ⟨hq0, hq1⟩
    have hq : q ≠ 0 := hq0.ne'
    have hq' := (lt_div_iff₀ (by positivity : 0 < B * V + S)).mp hq1
    refine ⟨(S / q - S - B * V) / (B * C), ?_, ?_⟩
    · apply div_pos _ (by positivity)
      have := (lt_div_iff₀ hq0).2 (show (S + B * V) * q < S by linarith)
      linarith
    · dsimp only
      rw [show B * (V + C * ((S / q - S - B * V) / (B * C))) + S = S / q by
        field_simp; ring]
      field_simp

private theorem i7_photon_map_inj {B C V S : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hV : 0 < V) (hS : 0 < S) :
    InjOn (fun m => S / (B * (V + C * m) + S)) (Ioi 0) := by
  intro m hm m' hm' h
  have hm0 : 0 < m := hm
  have hm'0 : 0 < m' := hm'
  have h₁ : 0 < B * (V + C * m) + S := by positivity
  have h₂ : 0 < B * (V + C * m') + S := by positivity
  have h₃ := (div_eq_div_iff h₁.ne' h₂.ne').mp h
  have h₄ := mul_left_cancel₀ hS.ne' h₃
  have h₅ := add_right_cancel h₄
  have h₆ := mul_left_cancel₀ hB.ne' h₅
  have h₇ := add_left_cancel h₆
  exact (mul_left_cancel₀ hC.ne' h₇).symm

private theorem i7_photon_map_deriv {B C V S m : ℝ} (h : B * (V + C * m) + S ≠ 0) :
    HasDerivAt (fun m => S / (B * (V + C * m) + S))
      (-(S * B * C) / (B * (V + C * m) + S) ^ 2) m := by
  have hd := (((((hasDerivAt_id m).const_mul C).const_add V).const_mul B).add_const S)
  convert (hasDerivAt_const m S).div hd h using 1
  · rfl
  · simp only [id_eq, mul_one, zero_mul, zero_sub, neg_div]
    ring

/-- The moment density after integrating the parameter m on the b + c = 1 slice. -/
@[expose] noncomputable def i7PhotonMoment (k : ℕ) (a b n l : ℝ) : ℝ :=
  let r := a + l
  let C := 1 + n
  let s := C * (a * l / r) + b * n
  let V := s + b * (1 - b)
  let B := 1 + C * (a ^ 2 / r)
  let q := s ^ 2 / (B * V + s ^ 2)
  let H := log r + 3 * log C + log (s ^ 2) - 4 * log B
  a / (r ^ 2 * s ^ 2) *
    if k = 0 then -log (1 - q)
    else -(H * log (1 - q)) + Li₂ q + log q * log (1 - q) - 2 * log (1 - q) ^ 2

/-- Exact evaluation of the photon integral for both moments. -/
theorem integral_i7_photon_moment {k : ℕ} (hk : k ≤ 1) {a b n l : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo (0 : ℝ) 1) (hn : 0 < n) (hl : 0 < l) :
    (∫ m in Ioi 0, i7ParamMoment k a b (1 - b) l m n) = i7PhotonMoment k a b n l := by
  let r := a + l
  let C := 1 + n
  let s := C * (a * l / r) + b * n
  let V := s + b * (1 - b)
  let B := 1 + C * (a ^ 2 / r)
  let S := s ^ 2
  let q := S / (B * V + S)
  let H := log r + 3 * log C + log S - 4 * log B
  let t (m : ℝ) := S / (B * (V + C * m) + S)
  let t' (m : ℝ) := -(S * B * C) / (B * (V + C * m) + S) ^ 2
  have hb₀ : 0 < b := hb.1
  have hb₁ : 0 < 1 - b := sub_pos.mpr hb.2
  have hr : 0 < r := by dsimp [r]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp only [q]; positivity, ?_⟩
    exact (div_lt_one (by positivity)).2 (by linarith [mul_pos hB hV])
  have himg : t '' Ioi 0 = Ioo 0 q := i7_photon_map_image hB hC hV hS
  have hinj : InjOn t (Ioi 0) := i7_photon_map_inj hB hC hV hS
  have hderiv (m : ℝ) (hm : m ∈ Ioi 0) :
      HasDerivWithinAt t (t' m) (Ioi 0) m := by
    have hm₀ : 0 < m := hm
    exact (i7_photon_map_deriv (by positivity)).hasDerivWithinAt
  have hpoint (m : ℝ) (hm : m ∈ Ioi 0) :
      i7ParamMoment k a b (1 - b) l m n =
        a / (r ^ 2 * S) *
          (|t' m| * ((H - log (t m) + 4 * log (1 - t m)) ^ k / (1 - t m))) := by
    have hm₀ : 0 < m := hm
    let W := V + C * m
    let A := B * W + S
    have hW : 0 < W := by dsimp only [W]; positivity
    have hA : 0 < A := by dsimp only [A]; positivity
    have ht₁ : 1 - t m = B * W / A := by
      change 1 - S / A = B * W / A
      field_simp
      exact add_sub_cancel_right _ _
    obtain ⟨hu, hf⟩ := i7_photon_poly (a := a) (b := b) (l := l) (m := m) (n := n) hr.ne'
    change i7U a b (1 - b) l m n = r * W at hu
    change C * i7F a b (1 - b) l m n = r * (W * B + S) at hf
    have hf' : i7F a b (1 - b) l m n = r * A / C := by
      rw [eq_div_iff hC.ne', mul_comm _ C, hf, mul_comm W B]
    have hlog : 4 * log (r * W) - 3 * log (r * A / C) =
        H - log (t m) + 4 * log (1 - t m) := by
      change _ = _ - log (S / A) + _
      rw [ht₁, log_mul hr.ne' hW.ne', log_div (by positivity) hC.ne',
        log_mul hr.ne' hA.ne', log_div hS.ne' hA.ne', log_div (by positivity) hA.ne',
        log_mul hB.ne' hW.ne']
      dsimp only [H]
      ring
    have ht' : |t' m| = S * B * C / A ^ 2 := by
      change |-(S * B * C) / A ^ 2| = _
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    rw [i7ParamMoment, hu, hf', hlog, ht', ht₁]
    field_simp
  calc
    _ = ∫ m in Ioi 0, a / (r ^ 2 * S) *
          (|t' m| * ((H - log (t m) + 4 * log (1 - t m)) ^ k / (1 - t m))) :=
      setIntegral_congr_fun measurableSet_Ioi hpoint
    _ = a / (r ^ 2 * S) * ∫ v in Ioo 0 q, (H - log v + 4 * log (1 - v)) ^ k / (1 - v) := by
      rw [integral_const_mul, ← himg,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
      rfl
    _ = _ := by
      obtain ⟨h0, h1⟩ := i7_photon_unit_moments H hq
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp only [pow_zero, one_div, h0, i7PhotonMoment]
        rfl
      · simp only [pow_one, h1, i7PhotonMoment, Nat.one_ne_zero, ite_false]
        rfl

abbrev I7PhotonCoords := ℝ × ℝ × ℝ × ℝ

private def i7PhotonCoordsEquiv : (I7PhotonCoords × ℝ) ≃ᵐ I4Coords :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr
      MeasurableEquiv.prodAssoc)))

private theorem i7PhotonCoordsEquiv_apply (x : I7PhotonCoords) (y : ℝ) :
    i7PhotonCoordsEquiv (x, y) = (x.1, x.2.1, x.2.2.1, x.2.2.2, y) := rfl

private theorem measurePreserving_i7PhotonCoordsEquiv : MeasurePreserving i7PhotonCoordsEquiv := by
  unfold i7PhotonCoordsEquiv
  exact ((MeasurePreserving.id volume).prod
    (((MeasurePreserving.id volume).prod volume_preserving_prodAssoc).comp
      volume_preserving_prodAssoc)).comp volume_preserving_prodAssoc

/-- Domain in the four remaining parameters, in order (a, b, n, l). -/
@[expose] def i7PhotonDom : Set I7PhotonCoords := Ioi 0 ×ˢ (Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0))

private theorem i7GaugeDom_preimage_photon :
    i7PhotonCoordsEquiv ⁻¹' i7GaugeDom = i7PhotonDom ×ˢ Ioi 0 := by
  ext x
  change (0 < x.1.1 ∧ x.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.1.2.2.1 ∧
      0 < x.1.2.2.2 ∧ 0 < x.2) ↔
    (0 < x.1.1 ∧ x.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.1.2.2.1 ∧ 0 < x.1.2.2.2) ∧ 0 < x.2
  tauto

private theorem i7PhotonDom_measurable : MeasurableSet i7PhotonDom :=
  measurableSet_Ioi.prod (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi))

private theorem i7Photon_fubini_integrable {k : ℕ} (hk : k ≤ 1) :
    IntegrableOn (i7GaugeMoment k ∘ i7PhotonCoordsEquiv) (i7PhotonDom ×ˢ Ioi 0) := by
  rw [← i7GaugeDom_preimage_photon,
    measurePreserving_i7PhotonCoordsEquiv.integrableOn_comp_preimage
      i7PhotonCoordsEquiv.measurableEmbedding]
  exact integrableOn_i7_moment_gauge hk

/-- The first two moments reduce to four-dimensional real integrals. -/
theorem integral_i7_moment_photon {k : ℕ} (hk : k ≤ 1) :
    (∫ x in i4Dom, i7LogWeight x ^ k * i7Density x) =
      ∫ x in i7PhotonDom, i7PhotonMoment k x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [integral_i7_moment_gauge k, ← measurePreserving_i7PhotonCoordsEquiv.setIntegral_preimage_emb
    i7PhotonCoordsEquiv.measurableEmbedding, i7GaugeDom_preimage_photon]
  have hi := i7Photon_fubini_integrable hk
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod (fun p => i7GaugeMoment k (i7PhotonCoordsEquiv p)) hi]
  refine setIntegral_congr_fun i7PhotonDom_measurable fun x hx => ?_
  rcases hx with ⟨ha, hb, hn, hl⟩
  simp only [i7PhotonCoordsEquiv_apply, i7GaugeMoment]
  exact integral_i7_photon_moment hk ha hb hn hl

/-- The four-dimensional densities for the first two moments are integrable. -/
theorem integrableOn_i7_moment_photon {k : ℕ} (hk : k ≤ 1) :
    IntegrableOn (fun x => i7PhotonMoment k x.1 x.2.1 x.2.2.1 x.2.2.2) i7PhotonDom := by
  have hi := i7Photon_fubini_integrable hk
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  refine hi.integral_prod_left.congr ?_
  refine ae_restrict_of_forall_mem i7PhotonDom_measurable fun x hx => ?_
  rcases hx with ⟨ha, hb, hn, hl⟩
  simp only [Function.comp_apply, i7PhotonCoordsEquiv_apply, i7GaugeMoment]
  exact integral_i7_photon_moment hk ha hb hn hl

end QED.ThreeLoopE
