/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxTransport
import QED.Polylog.ParamHPLLog

/-!
# Transport at the right end of the signed slice of master I15

For a convergent word, only the deletion of its head can expose a leading pole.
When that happens, the upper-limit term and the first contact have equal
coefficients at the endpoint. Their difference vanishes against the tail.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog.HPL

namespace QED.ThreeLoopD

private theorem i15Hx4_den_one_ne {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) : 1 + i15Hx4Offset u a ≠ 0 := by
  have hv := sub_pos.2 hu.2
  cases a with
  | one => exact (ha rfl).elim
  | zero => simp [i15Hx4Offset]
  | pos => exact (add_pos zero_lt_one (div_pos hu.1 hv)).ne'
  | neg =>
    have h := (one_lt_inv₀ hv).2 (by linarith [hu.1])
    exact (show 1 + -(1 - u)⁻¹ < 0 by linarith).ne

private theorem tendsto_i15Hx4_one_sub_word {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : List I15Hx4Letter) :
    Tendsto (fun x => (1 - x) * i15Hx4Word u w x) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := i15Hx4Word_right_bound hu.1 (by norm_num : (0 : ℝ) < 1 / 2) w
  have hcont : ContinuousAt (fun x : ℝ => (1 - x) ^ (1 / 2 : ℝ)) 1 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num))
  have hl : Tendsto (fun x : ℝ => C * (1 - x) ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).const_mul C
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
  have hp := sub_pos.2 hx.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  calc (1 - x) * |i15Hx4Word u w x| ≤ (1 - x) * (C * (1 - x) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hc u ⟨le_rfl, hu.2.le⟩ x ⟨hx.1.le, hx.2⟩) hp.le
    _ = _ := by
      rw [mul_left_comm, ← rpow_one_add' hp.le (by norm_num)]
      norm_num

private theorem i15Hx4_first_contact_at_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) :
    i15Hx4Contact u a .one = i15Hx4OffsetD u a * i15Hx4Kernel u a 1 := by
  rw [i15Hx4Kernel_eq_inv a hu]
  simp only [i15Hx4Contact, i15Hx4OffsetD, i15Hx4Offset, zero_sub]
  change -i15Hx4OffsetD u a / (-1 - i15Hx4Offset u a) =
    i15Hx4OffsetD u a * (1 + i15Hx4Offset u a)⁻¹
  rw [show -1 - i15Hx4Offset u a = -(1 + i15Hx4Offset u a) by ring, neg_div_neg_eq,
    div_eq_mul_inv]

private theorem tendsto_i15Hx4_first_deletion {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) (w : List I15Hx4Letter) :
    Tendsto (fun x => (i15Hx4OffsetD u a * i15Hx4Kernel u a x - i15Hx4Right u a w) *
      i15Hx4Word u w x) (𝓝[<] 1)
      (𝓝 ((i15Hx4OffsetD u a * i15Hx4Kernel u a 1 - i15Hx4Right u a w) *
        i15Hx4Word u w 1)) := by
  have hne := i15Hx4_den_one_ne hu a ha
  have hc : ContinuousAt (fun x : ℝ => (x + i15Hx4Offset u a)⁻¹) 1 :=
    (continuousAt_id.add continuousAt_const).inv₀ hne
  have hk : Tendsto (fun x => i15Hx4Kernel u a x) (𝓝[<] 1) (𝓝 (i15Hx4Kernel u a 1)) := by
    simp_rw [i15Hx4Kernel_eq_inv a hu]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hw : w.head? = some .one
  · have he : i15Hx4Right u a w = i15Hx4OffsetD u a * i15Hx4Kernel u a 1 := by
      cases w with
      | nil => simp at hw
      | cons b v =>
        have hb : b = .one := by simpa using hw
        subst b
        exact i15Hx4_first_contact_at_one hu a
    rw [he, sub_self, zero_mul]
    have hl := (hk.const_mul (i15Hx4OffsetD u a * (1 + i15Hx4Offset u a)⁻¹)).mul
      (tendsto_i15Hx4_one_sub_word hu w)
    rw [mul_zero] at hl
    have hc' : ContinuousAt (fun x : ℝ => x + i15Hx4Offset u a) 1 :=
      continuousAt_id.add continuousAt_const
    refine hl.congr' ((hc'.eventually_ne hne).filter_mono nhdsWithin_le_nhds |>.mono
      fun x hz => ?_)
    dsimp only
    simp only [i15Hx4Kernel_eq_inv a hu]
    field_simp [hne, hz]
    ring
  · exact ((hk.const_mul (i15Hx4OffsetD u a)).sub tendsto_const_nhds).mul
      (tendsto_i15Hx4Word_one ⟨hu.1, hu.2.le⟩ hw)

private theorem tendsto_i15Hx4Eval_endpoint_prepend {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) (L : List (ℝ × List I15Hx4Letter)) :
    Tendsto (i15Hx4Eval (i15Hx4Word u) (L.map fun cw => (cw.1, a :: cw.2)))
      (𝓝[<] 1) (𝓝 (i15Hx4Eval (i15Hx4Word u) (L.map fun cw => (cw.1, a :: cw.2)) 1)) := by
  have he (x : ℝ) :
      i15Hx4Eval (i15Hx4Word u) (L.map fun cw => (cw.1, a :: cw.2)) x =
        (L.map fun cw => cw.1 * i15Hx4Word u (a :: cw.2) x).sum := by
    simp only [i15Hx4Eval, List.map_map, Function.comp_def]
  rw [funext he]
  exact tendsto_list_sum (l := L) (x := 𝓝[<] (1 : ℝ))
    (f := fun cw x => cw.1 * i15Hx4Word u (a :: cw.2) x)
    (a := fun cw => cw.1 * i15Hx4Word u (a :: cw.2) 1)
    (fun cw _ => (tendsto_i15Hx4Word_one ⟨hu.1, hu.2.le⟩
      (show (a :: cw.2).head? ≠ some .one by simpa using ha)).const_mul cw.1)

private theorem i15Hx4WordRate_endpoint {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) (w : List I15Hx4Letter) :
    i15Hx4WordRate u (a :: w) 1 =
      i15Hx4Eval (i15Hx4Word u)
        (i15Hx4Deletions u (i15Hx4OffsetD u a * i15Hx4Kernel u a 1) (a :: w)) 1 := by
  have hl := (tendsto_i15Hx4_first_deletion hu a ha w).add
    (tendsto_i15Hx4Eval_endpoint_prepend hu a ha (i15Hx4Deletions u (i15Hx4Right u a w) w))
  have hr := tendsto_i15Hx4WordRate_one ⟨hu.1, hu.2.le⟩
    (show (a :: w).head? ≠ some .one by simpa using ha)
  refine tendsto_nhds_unique hr (hl.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [i15Hx4WordRate_eq_transport hu hx]
  simp only [i15Hx4Deletions, i15Hx4Eval, List.map_cons, List.sum_cons]
  ring

/-- Deletion transport for convergent signed endpoints, with the first-contact cancellation. -/
theorem hasDerivAt_i15Hx4Word_endpoint {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) (w : List I15Hx4Letter) :
    HasDerivAt (fun v => i15Hx4Word v (a :: w) 1)
      (i15Hx4Eval (i15Hx4Word u)
        (i15Hx4Deletions u (i15Hx4OffsetD u a * i15Hx4Kernel u a 1) (a :: w)) 1) u := by
  rw [← i15Hx4WordRate_endpoint hu a ha w]
  exact hasDerivAt_i15Hx4Word_param (a :: w) hu ⟨zero_lt_one, le_rfl⟩
    (Or.inr (by simpa using ha))

end QED.ThreeLoopD
