/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLAboveLow
import QED.Polylog.ExtraIntegrals
import QED.Polylog.HPLShuffle

/-!
# Weight-three endpoint values of the pole above one

The coalescing words of the outer-integral calculation have weight at most
three. The cancellation in the HPL with initial ones gives a finite limit
for the combinations needed at parameter one.
-/

public section

open Set Filter Topology
open QED.Polylog HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- The weight-three endpoint constant. -/
@[expose] noncomputable def i5ZetaThree : ℂ := (zeta3 : ℂ)

/-- The finite combination of the weight-three word with initial ones. -/
@[expose] noncomputable def i5HplSq110Reg (s : ℝ) : ℂ :=
  i5HplSq [.one, .one, .zero] s + i5ZetaTwo * i5HplSq [.one] s

private theorem i5HplSq_pureZero_tendsto {w : List Letter} (hw : AllZero w) (hn : w ≠ []) :
    Tendsto (i5HplSq w) (𝓝[<] 1) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    tendsto_i5HplSq_of_limit (tendsto_hpl_allZero_one hw hn)

private theorem i5HplSq010_tendsto :
    Tendsto (i5HplSq [.zero, .one, .zero]) (𝓝[<] 1) (𝓝 (-2 * i5ZetaThree)) := by
  have ht := tendsto_hpl_one (a := Letter.zero) (by decide) [.one, .zero]
  rw [hpl_zero_one_zero_at_one] at ht
  simpa [i5ZetaThree] using tendsto_i5HplSq_of_limit ht

private theorem i5HplSq100_tendsto :
    Tendsto (i5HplSq [.one, .zero, .zero]) (𝓝[<] 1) (𝓝 i5ZetaThree) := by
  have hl : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := tendsto_log_one
  have hD := tendsto_Li_one_left (k := 2) (by norm_num)
  have hT := tendsto_Li_one_left (k := 3) (by norm_num)
  rw [Li_three_one] at hT
  have hL : Tendsto (fun x => Real.log x ^ 2 * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have hh := hl.mul tendsto_log_mul_log_one_sub_one
    rw [mul_zero] at hh
    exact hh.congr' (.of_forall fun _ => by ring)
  have h := (hL.neg.div_const 2).sub (hl.mul hD) |>.add hT
  simp only [neg_zero, zero_div, zero_mul, sub_zero, zero_add] at h
  have ht : Tendsto (hpl [.one, .zero, .zero]) (𝓝[<] 1) (𝓝 zeta3) := by
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [hpl_one_zero_zero hx]
    ring
  exact tendsto_i5HplSq_of_limit ht

private theorem i5HplSq110Reg_tendsto :
    Tendsto i5HplSq110Reg (𝓝[<] 1) (𝓝 i5ZetaThree) := by
  have h0 := tendsto_hpl_one (a := Letter.zero) (by decide) [.one, .one]
  rw [hpl_zero_one_one_at_one] at h0
  have h := (tendsto_log_mul_log_one_sub_sq_one.div_const 2).add
    tendsto_log_one_sub_mul_Li₂_sub_one |>.add h0
  simp only [zero_div, add_zero, zero_add] at h
  have ht : Tendsto (fun x => hpl [.one, .one, .zero] x +
      Real.pi ^ 2 / 6 * hpl [.one] x) (𝓝[<] 1) (𝓝 zeta3) := by
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [hpl_one_one_zero hx, hpl_one hx, Li_two]
    ring
  have hh := Filter.tendsto_ofReal_iff.2 (ht.comp tendsto_i5Sq_param_one)
  change Tendsto (fun s => i5HplSq [.one, .one, .zero] s +
    i5ZetaTwo * i5HplSq [.one] s) (𝓝[<] 1) (𝓝 i5ZetaThree)
  simpa only [Function.comp_def, Complex.ofReal_add, Complex.ofReal_mul,
    i5HplSq, i5ZetaTwo, i5ZetaThree] using hh

private theorem hasDerivAt_i5HplSq110Reg {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt i5HplSq110Reg (i5RadialOne s * (i5HplSq [.one, .zero] s + i5ZetaTwo)) s := by
  have h := (hasDerivAt_i5HplSq_one hs [.one, .zero]).add
    ((hasDerivAt_i5HplSq_one hs []).const_mul i5ZetaTwo)
  rw [i5HplSq_nil, mul_one] at h
  exact h.congr_deriv (by ring)

private theorem iterated_zero_aboveOne_bound {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun y => iterated y [.zero, .one] 1) 0 s := by
  have h := hasDerivAt_iterated_param_one [.zero, .one] hs (by simp_all)
  rw [iteratedOneDerivative_cons_cons hs (by decide)] at h
  simpa only [boundary_zero_pole, edge_zero_one, sub_self, zero_mul, zero_add, edgeDeletions,
    List.map_cons, List.map_nil, evalDeletions, List.sum_cons, List.sum_nil,
    edge_one_zero, neg_zero] using h

/-- The fixed convergent word with one pole of each kind. -/
theorem iterated_zero_fixedOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.zero, .one] 1 = -i5ZetaTwo := by
  have hf : ∀ t ∈ Ioo (0 : ℝ) 1, iterated t [.zero, .one] 1 = iterated s [.zero, .one] 1 :=
    fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (iterated_zero_aboveOne_bound hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (iterated_zero_aboveOne_bound hz).deriv) ht hs
  have ht := tendsto_iterated_param_zero (w := [.zero, .one]) (by simp [Escapes])
    (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) (by simp)
  have he : collapsedHPL [.zero, .one] 1 = -i5ZetaTwo := by
    simp [collapsedHPL, collapseSign, shadow, hpl_zero_one_at_one, i5ZetaTwo]
  rw [he] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using (hf t ht).symm

theorem iterated_aboveOne_aboveOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .aboveOne] 1 = i5HplSq [.zero, .zero] s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes]))
    (i5HplSq_pureZero_tendsto (by decide) (by decide)) hs
  intro x hx
  have hi := hasDerivAt_iterated_param_one [.aboveOne, .aboveOne] hx (by simp_all)
  rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
  simp only [boundary_aboveOne_at_one hx, edge_self, sub_zero, edgeDeletions,
    edge_aboveOne_zero hx, List.map_cons, List.map_nil, evalDeletions, List.sum_cons,
    List.sum_nil, zero_mul, zero_add, add_zero, iterated_aboveOne_one hx] at hi
  exact ⟨_, hi.congr_deriv (by ring), hasDerivAt_i5HplSq_zero hx [.zero]⟩

theorem iterated_aboveOne_aboveOne_aboveOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .aboveOne, .aboveOne] 1 = i5HplSq [.zero, .zero, .zero] s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes]))
    (i5HplSq_pureZero_tendsto (by decide) (by decide)) hs
  intro x hx
  have hi := hasDerivAt_iterated_param_one [.aboveOne, .aboveOne, .aboveOne] hx (by simp_all)
  rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
  simp only [boundary_aboveOne_at_one hx, edge_self, sub_zero, edgeDeletions, neg_zero,
    edge_aboveOne_zero hx, List.map_cons, List.map_nil, evalDeletions, List.sum_cons,
    List.sum_nil, zero_mul, zero_add, add_zero, iterated_aboveOne_aboveOne_one hx] at hi
  exact ⟨_, hi.congr_deriv (by ring), hasDerivAt_i5HplSq_zero hx [.zero, .zero]⟩

theorem iterated_aboveOne_one_aboveOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .one, .aboveOne] 1 =
      2 * i5ZetaThree + i5ZetaTwo * i5HplSq [.zero] s +
        i5HplSq [.zero, .zero, .zero] s + i5HplSq [.zero, .one, .zero] s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .one, .aboveOne] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
    have e : edge x .one .aboveOne = i5RadialZero x + i5RadialOne x := by
      rw [edge_symm, edge_aboveOne_one hx]
    simp only [boundary_aboveOne_at_one hx, edge_aboveOne_one hx, sub_self, edgeDeletions, e,
      edge_aboveOne_zero hx, List.map_cons, List.map_nil, evalDeletions, List.sum_cons,
      List.sum_nil, zero_mul, zero_add, add_zero, iterated_aboveOne_aboveOne_one hx,
      iterated_aboveOne_fixedOne_one hx] at hi
    have h0 := (hasDerivAt_i5HplSq_zero hx []).const_mul i5ZetaTwo |>.const_add (2 * i5ZetaThree)
    have h1 := hasDerivAt_i5HplSq_zero hx [.zero, .zero]
    have h2 := hasDerivAt_i5HplSq_zero hx [.one, .zero]
    refine ⟨_, hi, ((h0.add h1).add h2).congr_deriv ?_⟩
    rw [i5HplSq_nil]
    ring
  · have h0 := (i5HplSq_pureZero_tendsto (w := [.zero]) (by decide) (by decide)).const_mul
      i5ZetaTwo |>.const_add (2 * i5ZetaThree)
    have h1 := i5HplSq_pureZero_tendsto (w := [.zero, .zero, .zero]) (by decide) (by decide)
    have h := (h0.add h1).add i5HplSq010_tendsto
    have he : 2 * i5ZetaThree + i5ZetaTwo * 0 + 0 + -2 * i5ZetaThree = 0 := by ring
    rwa [he] at h

theorem iterated_aboveOne_aboveOne_fixedOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .aboveOne, .one] 1 =
      -i5ZetaThree + i5HplSq [.zero, .zero, .zero] s + i5HplSq [.one, .zero, .zero] s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .aboveOne, .one] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
    simp only [boundary_aboveOne_at_one hx, edge_self, sub_zero, edgeDeletions,
      edge_aboveOne_one hx, edge_one_zero, neg_zero, List.map_cons, List.map_nil,
      evalDeletions, List.sum_cons, List.sum_nil, zero_mul, zero_add, add_zero,
      iterated_aboveOne_aboveOne_one hx] at hi
    have h0 := (hasDerivAt_i5HplSq_zero hx [.zero, .zero]).const_add (-i5ZetaThree)
    have h1 := hasDerivAt_i5HplSq_one hx [.zero, .zero]
    exact ⟨_, hi, (h0.add h1).congr_deriv (by ring)⟩
  · have h0 := (i5HplSq_pureZero_tendsto (w := [.zero, .zero, .zero]) (by decide)
      (by decide)).const_add (-i5ZetaThree)
    simpa only [add_zero, neg_add_cancel] using
      h0.add i5HplSq100_tendsto

theorem iterated_aboveOne_one_zero_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .one, .zero] 1 =
      i5ZetaThree + i5ZetaTwo * i5HplSq [.zero] s +
        i5HplSq [.zero, .one, .zero] s + i5HplSq110Reg s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .one, .zero] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
    simp only [boundary_aboveOne_at_one hx, edge_aboveOne_one hx, sub_self, edgeDeletions,
      edge_one_zero, edge_self, neg_zero, List.map_cons, List.map_nil, evalDeletions,
      List.sum_cons, List.sum_nil, zero_mul, zero_add, add_zero,
      iterated_aboveOne_zero_one hx] at hi
    have h0 := (hasDerivAt_i5HplSq_zero hx []).const_mul i5ZetaTwo |>.const_add i5ZetaThree
    have h1 := hasDerivAt_i5HplSq_zero hx [.one, .zero]
    refine ⟨_, hi, ((h0.add h1).add (hasDerivAt_i5HplSq110Reg hx)).congr_deriv ?_⟩
    rw [i5HplSq_nil]
    ring
  · have h0 := (i5HplSq_pureZero_tendsto (w := [.zero]) (by decide) (by decide)).const_mul
      i5ZetaTwo |>.const_add i5ZetaThree
    have h := (h0.add i5HplSq010_tendsto).add i5HplSq110Reg_tendsto
    have he : i5ZetaThree + i5ZetaTwo * 0 + -2 * i5ZetaThree + i5ZetaThree = 0 := by ring
    rwa [he] at h

theorem iterated_aboveOne_zero_fixedOne_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .zero, .one] 1 =
      -2 * i5ZetaThree - i5ZetaTwo * i5HplSq [.zero] s +
        i5HplSq [.one, .zero, .zero] s + i5HplSq110Reg s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .zero, .one] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
    simp only [boundary_aboveOne_at_one hx, edge_aboveOne_zero hx, add_sub_cancel_right,
      iterated_zero_fixedOne_one hx, edgeDeletions, edge_zero_one, edge_one_zero, neg_zero,
      List.map_cons, List.map_nil, evalDeletions, List.sum_cons, List.sum_nil, zero_mul,
      add_zero, iterated_aboveOne_fixedOne_one hx] at hi
    have h0 := ((hasDerivAt_i5HplSq_zero hx []).const_mul i5ZetaTwo)
      |>.const_sub (-2 * i5ZetaThree)
    have h1 := hasDerivAt_i5HplSq_one hx [.zero, .zero]
    refine ⟨_, hi, ((h0.add h1).add (hasDerivAt_i5HplSq110Reg hx)).congr_deriv ?_⟩
    rw [i5HplSq_nil]
    ring
  · have h0 := (i5HplSq_pureZero_tendsto (w := [.zero]) (by decide) (by decide)).const_mul
      i5ZetaTwo
    have h : Tendsto (fun x => (-2 * i5ZetaThree) - (i5ZetaTwo * i5HplSq [.zero] x))
        (𝓝[<] 1) (𝓝 ((-2 * i5ZetaThree) - i5ZetaTwo * 0)) := h0.const_sub _
    have ht := (h.add i5HplSq100_tendsto).add i5HplSq110Reg_tendsto
    have he : -2 * i5ZetaThree - i5ZetaTwo * 0 + i5ZetaThree + i5ZetaThree = 0 := by ring
    rwa [he] at ht

theorem iterated_aboveOne_one_one_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iterated s [.aboveOne, .one, .one] 1 =
      i5ZetaTwo * i5HplSq [.zero] s + i5HplSq [.zero, .zero, .zero] s +
      i5HplSq [.one, .zero, .zero] s + i5HplSq [.zero, .one, .zero] s + i5HplSq110Reg s := by
  apply eq_of_deriv_eq_of_tendsto_param_one _
    (tendsto_iterated_aboveOne_param_one (by simp [Escapes])) ?_ hs
  · intro x hx
    have hi := hasDerivAt_iterated_param_one [.aboveOne, .one, .one] hx (by simp_all)
    rw [iteratedOneDerivative_cons_cons hx (by decide)] at hi
    simp only [boundary_aboveOne_at_one hx, edge_aboveOne_one hx, sub_self,
      edgeDeletions, edge_one_zero, edge_self, neg_zero, List.map_cons, List.map_nil,
      evalDeletions, List.sum_cons, List.sum_nil, zero_mul, zero_add, add_zero,
      iterated_aboveOne_fixedOne_one hx] at hi
    have h0 := (hasDerivAt_i5HplSq_zero hx []).const_mul i5ZetaTwo
    have h1 := hasDerivAt_i5HplSq_zero hx [.zero, .zero]
    have h2 := hasDerivAt_i5HplSq_one hx [.zero, .zero]
    have h3 := hasDerivAt_i5HplSq_zero hx [.one, .zero]
    refine ⟨_, hi, ((((h0.add h1).add h2).add h3).add
      (hasDerivAt_i5HplSq110Reg hx)).congr_deriv ?_⟩
    rw [i5HplSq_nil]
    ring
  · have h0 := (i5HplSq_pureZero_tendsto (w := [.zero]) (by decide) (by decide)).const_mul
      i5ZetaTwo
    have h1 := i5HplSq_pureZero_tendsto (w := [.zero, .zero, .zero]) (by decide) (by decide)
    have h := (((h0.add h1).add i5HplSq100_tendsto).add i5HplSq010_tendsto)
      |>.add i5HplSq110Reg_tendsto
    have he : i5ZetaTwo * 0 + 0 + i5ZetaThree + -2 * i5ZetaThree + i5ZetaThree = 0 := by ring
    rwa [he] at h

end QED.ThreeLoopD.I5C2Pole
