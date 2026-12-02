/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLOne
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evaluation of the deletion rule at one

For a convergent word the only potentially divergent deletion is the suffix
beginning with the pole at one. Its coefficient vanishes at the endpoint.
The real HPL growth estimates show that the product tends to zero.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

theorem tendsto_iterated_one {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) (hw : ∀ u, w ≠ .one :: u) :
    Tendsto (iterated s w) (𝓝[<] 1) (𝓝 (iterated s w 1)) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    have ha : a ≠ .one := fun h => hw w (by rw [h])
    by_cases hz : AllZero ((a :: w).map shadow)
    · rw [show iterated s (a :: w) = _ from funext (iterated_of_allZero hz s)]
      have hn : a.shadow ≠ Letter.one := by
        have h' : AllZero (a.shadow :: w.map shadow) := hz
        rw [(allZero_cons.1 h').1]
        decide
      exact Filter.tendsto_ofReal_iff.2 (tendsto_hpl_one hn (w.map shadow))
    · rw [iterated_cons_of_not_allZero hz]
      have hi := intervalIntegrable_iterated_cons_one hs ha hz
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
        (by rw [uIcc_of_le zero_le_one]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hi)
      rw [uIcc_of_le zero_le_one] at hc
      exact (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)

private theorem boundary_at_one (s : ℝ) (a : I5C2Pole) :
    boundary s a 1 = edge s a .one := by
  simp only [boundary, kernel, edge, show speed s .one = 0 from rfl,
    show position s .one = 1 from rfl, Complex.ofReal_one, sub_zero, div_eq_mul_inv]
  rw [show position s a - 1 = -(1 - position s a) by ring, inv_neg, neg_mul, mul_neg]

private theorem continuousAt_kernel_one {s : ℝ} (hs : s ∈ Ioo 0 1) {a : I5C2Pole}
    (ha : a ≠ .one) : ContinuousAt (kernel s a) 1 := by
  unfold kernel
  refine (Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀ ?_
  change ((1 : ℝ) : ℂ) - position s a ≠ 0
  rw [Complex.ofReal_one]
  exact sub_ne_zero.mpr (position_ne_one hs ha).symm

private theorem tendsto_boundary_one {s : ℝ} (hs : s ∈ Ioo 0 1) {a : I5C2Pole}
    (ha : a ≠ .one) :
    Tendsto (boundary s a) (𝓝[<] 1) (𝓝 (boundary s a 1)) :=
  ((continuousAt_kernel_one hs ha).const_mul _).tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_one_sub_mul_iterated {s : ℝ} (hs : s ∈ Ioo 0 1) (w : List I5C2Pole) :
    Tendsto (fun x : ℝ => ((1 - x : ℝ) : ℂ) * iterated s w x) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, -, h⟩ := abs_hpl_le_one_sub_rpow (w.map shadow) (ε := 1 / 2) (by norm_num)
  let A := normFactor s ^ w.length * C
  have ht : Tendsto (fun x : ℝ => A * (1 - x) ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => (1 - x) ^ (1 / 2 : ℝ)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (by right; norm_num)
    simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))).const_mul A
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 := sub_pos.mpr hx.2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx1.le]
  have hb : ‖iterated s w x‖ ≤ A * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    refine (norm_iterated_le hs ⟨hx0, hx.2⟩ w).trans ?_
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x ⟨hx.1.le, hx.2⟩)
      (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (normFactor_ge_two hs)) _)
  calc
    _ ≤ (1 - x) * (A * (1 - x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hb hx1.le
    _ = _ := by
      rw [mul_left_comm, mul_comm (1 - x), ← Real.rpow_add_one hx1.ne']
      norm_num

private theorem tendsto_boundary_sub_mul_iterated {s : ℝ} (hs : s ∈ Ioo 0 1)
    {a : I5C2Pole} (ha : a ≠ .one) (w : List I5C2Pole) :
    Tendsto (fun x => (boundary s a x - boundary s a 1) * iterated s w x)
      (𝓝[<] 1) (𝓝 0) := by
  have hK : Tendsto (kernel s a) (𝓝[<] 1) (𝓝 (kernel s a 1)) :=
    (continuousAt_kernel_one hs ha).tendsto.mono_left nhdsWithin_le_nhds
  have ht := (hK.const_mul (-speed s a * kernel s a 1)).mul (tendsto_one_sub_mul_iterated hs w)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have h0 := sub_position_ne_zero hs hx a
  have h1 : (1 : ℂ) - position s a ≠ 0 := sub_ne_zero.mpr (position_ne_one hs ha).symm
  unfold boundary kernel
  rw [Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp
  ring

private theorem tendsto_evalDeletions_prefix_one {s : ℝ} (hs : s ∈ Ioo 0 1)
    {a : I5C2Pole} (ha : a ≠ .one) (L : List (ℂ × List I5C2Pole)) :
    let M := L.map (fun p => (p.1, a :: p.2))
    Tendsto (evalDeletions s M) (𝓝[<] 1) (𝓝 (evalDeletions s M 1)) := by
  have ht' := tendsto_list_sum (l := L) (f := fun p x => p.1 * iterated s (a :: p.2) x)
    (a := fun p => p.1 * iterated s (a :: p.2) 1) (x := 𝓝[<] (1 : ℝ)) fun p _ =>
      (tendsto_iterated_one hs _ (fun u he => ha (List.cons.inj he).1)).const_mul p.1
  change Tendsto (fun x => (List.map (fun p => p.1 * iterated s p.2 x)
    (L.map (fun p => (p.1, a :: p.2)))).sum) _ _
  simpa only [evalDeletions, List.map_map, Function.comp_def] using ht'

theorem iteratedOneDerivative_singleton {s : ℝ} (hs : s ∈ Ioo 0 1)
    {a : I5C2Pole} (ha : a ≠ .one) :
    iteratedOneDerivative s [a] = boundary s a 1 - edge s a .zero := by
  have ht : Tendsto (deletionDerivative s [a]) (𝓝[<] 1)
      (𝓝 (boundary s a 1 - edge s a .zero)) := by
    apply ((tendsto_boundary_one hs ha).sub_const (edge s a .zero)).congr'
    filter_upwards [] with x
    simp [deletionDerivative, edgeDeletions, evalDeletions, sub_eq_add_neg]
  exact tendsto_nhds_unique
    (tendsto_deletionDerivative_one _ hs (fun w h => ha (List.cons.inj h).1)) ht

theorem iteratedOneDerivative_cons_cons {s : ℝ} (hs : s ∈ Ioo 0 1)
    {a b : I5C2Pole} (ha : a ≠ .one) (w : List I5C2Pole) :
    iteratedOneDerivative s (a :: b :: w) =
      (boundary s a 1 - edge s a b) * iterated s (b :: w) 1 +
      evalDeletions s ((edge s a b, a :: w) ::
        (edgeDeletions s (b :: w)).map (fun p => (p.1, a :: p.2))) 1 := by
  have hfirst : Tendsto (fun x => (boundary s a x - edge s a b) * iterated s (b :: w) x)
      (𝓝[<] 1) (𝓝 ((boundary s a 1 - edge s a b) * iterated s (b :: w) 1)) := by
    by_cases hb : b = .one
    · subst b
      rw [← boundary_at_one, sub_self, zero_mul]
      exact tendsto_boundary_sub_mul_iterated hs ha _
    · exact ((tendsto_boundary_one hs ha).sub_const (edge s a b)).mul
        (tendsto_iterated_one hs _ (fun u he => hb (List.cons.inj he).1))
  have hrest := tendsto_evalDeletions_prefix_one hs ha
    ((edge s a b, w) :: edgeDeletions s (b :: w))
  simp only [List.map_cons] at hrest
  have h := hfirst.add hrest
  have he : (fun x => (boundary s a x - edge s a b) * iterated s (b :: w) x +
      evalDeletions s ((edge s a b, a :: w) ::
        (edgeDeletions s (b :: w)).map (fun p => (p.1, a :: p.2))) x) =ᶠ[𝓝[<] 1]
          deletionDerivative s (a :: b :: w) := by
    filter_upwards [] with x
    simp only [deletionDerivative, edgeDeletions, evalDeletions, List.map_cons, List.sum_cons]
    ring
  have ht := h.congr' he
  exact tendsto_nhds_unique
    (tendsto_deletionDerivative_one _ hs (fun u h => ha (List.cons.inj h).1)) ht

end QED.ThreeLoopD.I5C2Pole
