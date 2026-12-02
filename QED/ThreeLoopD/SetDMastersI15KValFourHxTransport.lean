/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxKernel
import QED.Polylog.ParamHPL
import QED.Polylog.ParamHPLLog

/-!
# Transport on the open signed slice of master I15

The parameter derivative of an iterated integral is expressed by deleting each
letter in turn. Its coefficient is the difference of the two neighboring
contact coefficients, including the terms at the two limits of integration.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- The contribution before negation from the lower limit of a moving kernel. -/
@[expose] noncomputable def i15Hx4Lower (u : ℝ) (a : I15Hx4Letter) : ℝ :=
  i15Hx4OffsetD u a / i15Hx4Offset u a

/-- The contact to the right of a letter, using the lower limit at the last letter. -/
@[expose] noncomputable def i15Hx4Right (u : ℝ) (a : I15Hx4Letter) :
    List I15Hx4Letter → ℝ
  | [] => i15Hx4Lower u a
  | b :: _ => i15Hx4Contact u a b

/-- The deletion sum with an incoming coefficient on the first letter. -/
@[expose] noncomputable def i15Hx4Deletions (u p : ℝ) :
    List I15Hx4Letter → List (ℝ × List I15Hx4Letter)
  | [] => []
  | a :: w =>
      (p - i15Hx4Right u a w, w) ::
        (i15Hx4Deletions u (i15Hx4Right u a w) w).map (fun cw => (cw.1, a :: cw.2))

private theorem i15Hx4_offset_ne {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) : x + i15Hx4Offset u a ≠ 0 := by
  have h := sub_pos.2 hu.2
  obtain ⟨hp, hm⟩ := i15Hx4_den_ge hu.2.le ⟨hx.1.le, hx.2.le⟩
  cases a with
  | zero => simpa [i15Hx4Offset] using hx.1.ne'
  | one => exact (sub_neg.2 hx.2).ne
  | pos => exact (add_pos hx.1 (div_pos hu.1 h)).ne'
  | neg =>
    rw [i15Hx4Offset, show x + -(1 - u)⁻¹ = -(1 - (1 - u) * x) / (1 - u) by
      field_simp [h.ne']; ring]
    exact div_ne_zero (neg_ne_zero.2 (hu.1.trans_le hm).ne') h.ne'

private theorem i15Hx4_offsets_injective {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (i15Hx4Offset u) := by
  have hv := sub_pos.2 hu.2
  have ha : 0 < u / (1 - u) := div_pos hu.1 hv
  have hb : (1 - u)⁻¹ > 1 := (one_lt_inv₀ hv).2 (by linarith [hu.1])
  intro a b hab
  cases a <;> cases b <;> simp only [i15Hx4Offset] at hab <;> first | rfl | linarith

private theorem i15Hx4_contact_mul {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a b : I15Hx4Letter) :
    i15Hx4Contact u a b * (i15Hx4Kernel u a x - i15Hx4Kernel u b x) =
      (i15Hx4OffsetD u b - i15Hx4OffsetD u a) *
        (i15Hx4Kernel u a x * i15Hx4Kernel u b x) := by
  by_cases hab : a = b
  · subst b
    simp
  have hab' : i15Hx4Offset u b - i15Hx4Offset u a ≠ 0 :=
    sub_ne_zero.2 (fun h => hab (i15Hx4_offsets_injective hu h).symm)
  simp only [i15Hx4Contact, i15Hx4Kernel_eq_inv _ hu]
  field_simp [hab', i15Hx4_offset_ne hu hx a, i15Hx4_offset_ne hu hx b]
  ring

private theorem hasDerivAt_i15Hx4_boundary {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) :
    HasDerivAt (fun t => i15Hx4OffsetD u a * i15Hx4Kernel u a t) (i15Hx4KernelD u a x) x := by
  have h := (sub_pos.2 hu.2).ne'
  obtain ⟨hp, hm⟩ := i15Hx4_den_ge hu.2.le ⟨hx.1.le, hx.2.le⟩
  have he (v : ℝ) : HasDerivAt (fun t : ℝ => u + (1 - u) * t) (1 - u) v := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id v).const_mul (1 - u)).const_add u
  have hf (v : ℝ) : HasDerivAt (fun t : ℝ => 1 - (1 - u) * t) (-(1 - u)) v := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id v).const_mul (1 - u)).const_sub 1
  cases a with
  | zero => simpa only [i15Hx4OffsetD, i15Hx4KernelD, zero_mul] using hasDerivAt_const x (0 : ℝ)
  | one => simpa only [i15Hx4OffsetD, i15Hx4KernelD, zero_mul] using hasDerivAt_const x (0 : ℝ)
  | pos =>
    simp only [i15Hx4OffsetD, i15Hx4Kernel, i15Hx4KernelD]
    refine (((hasDerivAt_const x (1 - u)).div (he x) (hu.1.trans_le hp).ne').const_mul
      ((1 - u) ^ 2)⁻¹).congr_deriv ?_
    field_simp [h, (hu.1.trans_le hp).ne']
    ring
  | neg =>
    simp only [i15Hx4OffsetD, i15Hx4Kernel, i15Hx4KernelD]
    refine (((hasDerivAt_const x (-(1 - u))).div (hf x) (hu.1.trans_le hm).ne').const_mul
      (-((1 - u) ^ 2)⁻¹)).congr_deriv ?_
    field_simp [h, (hu.1.trans_le hm).ne']
    ring

private theorem hasDerivAt_i15Hx4Eval_prepend {u x : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) (L : List (ℝ × List I15Hx4Letter)) :
    HasDerivAt (i15Hx4Eval (i15Hx4Word u) (L.map fun cw => (cw.1, a :: cw.2)))
      (i15Hx4Kernel u a x * i15Hx4Eval (i15Hx4Word u) L x) x := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ => 0) (i15Hx4Kernel u a x * 0) x
    rw [mul_zero]
    exact hasDerivAt_const x 0
  | cons cw L ih =>
    simp only [i15Hx4Eval, List.map_cons, List.sum_cons] at ih ⊢
    convert ((hasDerivAt_i15Hx4Word_cons hu hx a cw.2).const_mul cw.1).add ih using 1
    · rfl
    · ring

private theorem i15Hx4Eval_deletions_shift (u x p : ℝ) (a : I15Hx4Letter)
    (w : List I15Hx4Letter) :
    i15Hx4Eval (i15Hx4Word u) (i15Hx4Deletions u p (a :: w)) x =
      p * i15Hx4Word u w x +
        i15Hx4Eval (i15Hx4Word u) (i15Hx4Deletions u 0 (a :: w)) x := by
  simp only [i15Hx4Deletions, i15Hx4Eval, List.map_cons, List.sum_cons]
  ring

/-- The differential equation satisfied by the transport expression in the slice coordinate. -/
private theorem hasDerivAt_i15Hx4_transport {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) (w : List I15Hx4Letter) :
    HasDerivAt
      (fun t => i15Hx4OffsetD u a * i15Hx4Kernel u a t * i15Hx4Word u w t +
        i15Hx4Eval (i15Hx4Word u) (i15Hx4Deletions u 0 (a :: w)) t)
      (i15Hx4KernelD u a x * i15Hx4Word u w x + i15Hx4Kernel u a x *
        (match w with
          | [] => 0
          | b :: v => i15Hx4OffsetD u b * i15Hx4Kernel u b x * i15Hx4Word u v x +
              i15Hx4Eval (i15Hx4Word u) (i15Hx4Deletions u 0 (b :: v)) x)) x := by
  have hb := hasDerivAt_i15Hx4_boundary hu hx a
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  cases w with
  | nil =>
    have h := hb.add_const (-i15Hx4Lower u a)
    simpa only [i15Hx4Word, i15Hx4Deletions, i15Hx4Right, i15Hx4Eval, List.map_nil,
      List.map_cons, List.sum_nil, List.sum_cons, mul_one, add_zero, zero_sub, mul_zero,
      zero_add] using h
  | cons b v =>
    let c := i15Hx4Contact u a b
    have hg := hasDerivAt_i15Hx4Word_cons hu' hx b v
    have hl := hasDerivAt_i15Hx4Eval_prepend hu' hx a (i15Hx4Deletions u c (b :: v))
    have h := ((hb.mul hg).add (hg.const_mul (0 - c))).add hl
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · change _ + ((0 - c) * i15Hx4Word u (b :: v) t + _) =
        _ + (0 - c) * i15Hx4Word u (b :: v) t + _
      exact (add_assoc _ _ _).symm
    · rw [i15Hx4Eval_deletions_shift]
      have hc := i15Hx4_contact_mul hu hx a b
      change c * _ = _ at hc
      linear_combination i15Hx4Word u v x * hc

private def i15Hx4ZeroWord (w : List I15Hx4Letter) : Bool := w.all (· == .zero)

private noncomputable def i15Hx4ZeroCoeff (L : List (ℝ × List I15Hx4Letter)) : ℝ :=
  (L.map fun cw => if i15Hx4ZeroWord cw.2 then cw.1 else 0).sum

private theorem i15Hx4_deletion_length (u p : ℝ) (a : I15Hx4Letter) (w : List I15Hx4Letter)
    (cw : ℝ × List I15Hx4Letter) (h : cw ∈ i15Hx4Deletions u p (a :: w)) :
    cw.2.length = w.length := by
  induction w generalizing a p cw with
  | nil =>
    have he : cw = (p - i15Hx4Right u a [], []) := by simpa [i15Hx4Deletions] using h
    rw [he]
  | cons b v ih =>
    rw [i15Hx4Deletions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨dw, hdw, rfl⟩
    · rfl
    · simp only [List.length_cons]
      rw [ih _ b dw hdw]

private theorem i15Hx4_contact_zero_left (u : ℝ) (b : I15Hx4Letter) :
    i15Hx4Contact u .zero b = i15Hx4Lower u b := by
  cases b <;> simp [i15Hx4Contact, i15Hx4Lower, i15Hx4OffsetD, i15Hx4Offset]

private theorem i15Hx4_contact_zero_right (u : ℝ) (a : I15Hx4Letter) :
    i15Hx4Contact u a .zero = i15Hx4Lower u a := by
  cases a <;> simp [i15Hx4Contact, i15Hx4Lower, i15Hx4OffsetD, i15Hx4Offset, neg_div_neg_eq]

private theorem i15Hx4ZeroCoeff_prepend (a : I15Hx4Letter)
    (L : List (ℝ × List I15Hx4Letter)) :
    i15Hx4ZeroCoeff (L.map fun cw => (cw.1, a :: cw.2)) =
      if a = .zero then i15Hx4ZeroCoeff L else 0 := by
  by_cases ha : a = .zero
  · subst a
    simp [i15Hx4ZeroCoeff, i15Hx4ZeroWord, List.map_map, Function.comp_def]
  · induction L with
    | nil => simp [i15Hx4ZeroCoeff, ha]
    | cons cw L ih =>
      simpa [i15Hx4ZeroCoeff, i15Hx4ZeroWord, ha] using ih

private theorem i15Hx4ZeroCoeff_deletions (u : ℝ)
    (a : I15Hx4Letter) (w : List I15Hx4Letter) (p : ℝ) :
    i15Hx4ZeroCoeff (i15Hx4Deletions u p (a :: w)) =
      if i15Hx4ZeroWord w then p - i15Hx4Lower u a else 0 := by
  induction w generalizing a p with
  | nil => simp [i15Hx4Deletions, i15Hx4Right, i15Hx4ZeroCoeff, i15Hx4ZeroWord]
  | cons b v ih =>
    have he : i15Hx4ZeroCoeff (i15Hx4Deletions u p (a :: b :: v)) =
        (if i15Hx4ZeroWord (b :: v) then p - i15Hx4Contact u a b else 0) +
          i15Hx4ZeroCoeff ((i15Hx4Deletions u (i15Hx4Contact u a b) (b :: v)).map
            (fun cw => (cw.1, a :: cw.2))) := rfl
    rw [he, i15Hx4ZeroCoeff_prepend, ih]
    by_cases ha : a = .zero
    · subst a
      simp only [i15Hx4_contact_zero_left u, sub_self, ite_self, ↓reduceIte, add_zero]
      by_cases hw : i15Hx4ZeroWord (b :: v) = true
      · have hb : b = .zero := (show b = .zero ∧ _ by simpa [i15Hx4ZeroWord] using hw).1
        subst b
        simp
      · simp [hw]
    · simp only [ha, ↓reduceIte, add_zero]
      by_cases hw : i15Hx4ZeroWord (b :: v) = true
      · have hb : b = .zero := (show b = .zero ∧ _ by simpa [i15Hx4ZeroWord] using hw).1
        simp [hb, i15Hx4_contact_zero_right]
      · simp [hw]

private theorem i15Hx4Word_zeroWord {u x : ℝ} {w : List I15Hx4Letter}
    (hw : i15Hx4ZeroWord w = true) :
    i15Hx4Word u w x = log x ^ w.length / (w.length.factorial : ℝ) := by
  cases w with
  | nil => simp [i15Hx4Word]
  | cons a w =>
    have hz : (a :: w).all (· == .zero) = true := hw
    simp only [i15Hx4Word, hz, ↓reduceIte, List.length_cons]

private noncomputable def i15Hx4WithoutZeros (u : ℝ) (w : List I15Hx4Letter) (x : ℝ) : ℝ :=
  if i15Hx4ZeroWord w then 0 else i15Hx4Word u w x

private theorem i15Hx4Eval_split_zero (u x : ℝ) (n : ℕ) (L : List (ℝ × List I15Hx4Letter))
    (hL : ∀ cw ∈ L, cw.2.length = n) :
    i15Hx4Eval (i15Hx4Word u) L x =
      i15Hx4ZeroCoeff L * (log x ^ n / (n.factorial : ℝ)) +
        i15Hx4Eval (i15Hx4WithoutZeros u) L x := by
  induction L with
  | nil => simp [i15Hx4Eval, i15Hx4ZeroCoeff]
  | cons cw L ih =>
    have he := hL cw (List.mem_cons_self ..)
    simp only [i15Hx4Eval, i15Hx4ZeroCoeff, List.map_cons, List.sum_cons]
    have ht := ih (fun dw hdw => hL dw (List.mem_cons_of_mem _ hdw))
    unfold i15Hx4Eval i15Hx4ZeroCoeff at ht
    rw [ht]
    by_cases hz : i15Hx4ZeroWord cw.2 = true
    · simp only [i15Hx4WithoutZeros, hz, ↓reduceIte, i15Hx4Word_zeroWord hz, he]
      ring
    · simp only [i15Hx4WithoutZeros, ite_eq_right hz]
      ring

private theorem tendsto_i15Hx4Eval_without_zeros {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (L : List (ℝ × List I15Hx4Letter)) :
    Tendsto (i15Hx4Eval (i15Hx4WithoutZeros u) L) (𝓝[>] 0) (𝓝 0) := by
  induction L with
  | nil => exact tendsto_const_nhds
  | cons cw L ih =>
    have hw : Tendsto (i15Hx4WithoutZeros u cw.2) (𝓝[>] 0) (𝓝 0) := by
      by_cases hz : i15Hx4ZeroWord cw.2 = true
      · unfold i15Hx4WithoutZeros
        simp_rw [ite_eq_left hz]
        exact tendsto_const_nhds
      · unfold i15Hx4WithoutZeros
        simp_rw [ite_eq_right hz]
        exact tendsto_i15Hx4Word_zero hu hz
    change Tendsto (fun x => cw.1 * i15Hx4WithoutZeros u cw.2 x +
      i15Hx4Eval (i15Hx4WithoutZeros u) L x) (𝓝[>] 0) (𝓝 0)
    simpa only [mul_zero, zero_add] using (hw.const_mul cw.1).add ih

private theorem tendsto_i15Hx4_boundary_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (w : List I15Hx4Letter) :
    Tendsto (fun x =>
      (i15Hx4OffsetD u a * i15Hx4Kernel u a x -
        if i15Hx4ZeroWord w then i15Hx4Lower u a else 0) * i15Hx4Word u w x)
      (𝓝[>] 0) (𝓝 0) := by
  have hm (b : I15Hx4Letter) (hb : i15Hx4Offset u b ≠ 0) :
      Tendsto (fun x : ℝ => (x + i15Hx4Offset u b)⁻¹) (𝓝[>] 0)
        (𝓝 (i15Hx4Offset u b)⁻¹) := by
    have hc : ContinuousAt (fun x : ℝ => x + i15Hx4Offset u b) 0 :=
      continuousAt_id.add continuousAt_const
    have ht := (hc.inv₀ (by simpa only [zero_add] using hb)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun x : ℝ => (x + i15Hx4Offset u b)⁻¹) (𝓝[>] 0)
      (𝓝 ((0 + i15Hx4Offset u b)⁻¹)) at ht
    simpa only [zero_add] using ht
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hcase (b : I15Hx4Letter) (hb : i15Hx4Offset u b ≠ 0) :
      Tendsto (fun x =>
        (i15Hx4OffsetD u b * i15Hx4Kernel u b x -
          if i15Hx4ZeroWord w then i15Hx4Lower u b else 0) * i15Hx4Word u w x)
        (𝓝[>] 0) (𝓝 0) := by
    by_cases hz : i15Hx4ZeroWord w = true
    · have hlog := QED.Polylog.ParamHPL.tendsto_mul_of_abs_le_logs (C := 0)
        (D := 1) (f := fun x => log x ^ w.length) le_rfl zero_le_one w.length
        (fun x _ => by
          simp only [abs_pow, zero_add, one_mul]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) _)
      have hs := ((hm b hb).const_mul
        (-(i15Hx4OffsetD u b / i15Hx4Offset u b) / (w.length.factorial : ℝ))).mul hlog
      rw [mul_zero] at hs
      refine hs.congr' (hev.mono fun x hx => ?_)
      dsimp only
      rw [i15Hx4Kernel_eq_inv b hu, i15Hx4Word_zeroWord hz]
      simp only [hz, ↓reduceIte, i15Hx4Lower]
      field_simp [hb, i15Hx4_offset_ne hu hx b]
      ring
    · have hs := ((hm b hb).const_mul (i15Hx4OffsetD u b)).mul
        (tendsto_i15Hx4Word_zero ⟨hu.1, hu.2.le⟩ hz)
      rw [mul_zero] at hs
      exact hs.congr' (hev.mono fun x _ => by
        simp only [ite_eq_right hz, sub_zero, i15Hx4Kernel_eq_inv b hu])
  cases a with
  | zero =>
    simp only [i15Hx4OffsetD, i15Hx4Lower, zero_div, ite_self, zero_mul, sub_zero]
    exact tendsto_const_nhds
  | one =>
    simp only [i15Hx4OffsetD, i15Hx4Lower, zero_div, ite_self, zero_mul, sub_zero]
    exact tendsto_const_nhds
  | pos => exact hcase .pos (div_pos hu.1 (sub_pos.2 hu.2)).ne'
  | neg => exact hcase .neg (neg_ne_zero.2 (inv_pos.2 (sub_pos.2 hu.2)).ne')

private theorem tendsto_i15Hx4_transport_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (w : List I15Hx4Letter) :
    Tendsto
      (fun x => i15Hx4OffsetD u a * i15Hx4Kernel u a x * i15Hx4Word u w x +
        i15Hx4Eval (i15Hx4Word u) (i15Hx4Deletions u 0 (a :: w)) x)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_i15Hx4_boundary_zero hu a w).add
    (tendsto_i15Hx4Eval_without_zeros ⟨hu.1, hu.2.le⟩ (i15Hx4Deletions u 0 (a :: w)))
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [i15Hx4Eval_split_zero u x w.length _ (i15Hx4_deletion_length u 0 a w),
    i15Hx4ZeroCoeff_deletions]
  by_cases hz : i15Hx4ZeroWord w = true
  · simp only [hz, ↓reduceIte, zero_sub, i15Hx4Word_zeroWord hz]
    ring
  · simp only [ite_eq_right hz, zero_mul, zero_add, sub_zero]

/-- The parameter rate is the transport sum at any interior slice point. -/
theorem i15Hx4WordRate_eq_transport {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) (w : List I15Hx4Letter) :
    i15Hx4WordRate u (a :: w) x =
      i15Hx4OffsetD u a * i15Hx4Kernel u a x * i15Hx4Word u w x +
        i15Hx4Eval (i15Hx4Word u) (i15Hx4Deletions u 0 (a :: w)) x := by
  induction w generalizing a x with
  | nil =>
    refine QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
      (fun t ht => hasDerivAt_i15Hx4WordRate_cons ⟨hu.1, hu.2.le⟩ ht a [])
      (fun t ht => hasDerivAt_i15Hx4_transport hu ht a [])
      (tendsto_i15Hx4WordRate_zero ⟨hu.1, hu.2.le⟩ _)
      (tendsto_i15Hx4_transport_zero hu a []) hx
  | cons b v ih =>
    refine QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
      (fun t ht => hasDerivAt_i15Hx4WordRate_cons ⟨hu.1, hu.2.le⟩ ht a (b :: v))
      (fun t ht => ?_) (tendsto_i15Hx4WordRate_zero ⟨hu.1, hu.2.le⟩ _)
      (tendsto_i15Hx4_transport_zero hu a (b :: v)) hx
    rw [ih ht b]
    exact hasDerivAt_i15Hx4_transport hu ht a (b :: v)

end QED.ThreeLoopD
