/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRight
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRat
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Set (d), master I₁₂: endpoint polynomials for regular rational terms

When a rational term has no pole at an endpoint, its scalar factor
can be replaced by its endpoint value. The product error vanishes
even for the HPLs with logarithmic growth.
-/

public section

open Set Real Filter
open scoped Topology

namespace QED.ThreeLoopD

open QED.Polylog QED.Polylog.HPL Letter

/-- Scalar factor of a rational HPL term. -/
@[expose] noncomputable def I12HSBadHplTerm.scalar (m : I12HSBadHplTerm) (x : ℝ) : ℝ :=
  m.constant * (x ^ m.xPower * (1 - x) ^ m.oneSubPower * (1 + x) ^ m.oneAddPower)

private theorem i12HSBad_scalar_diff (m : I12HSBadHplTerm) (x : ℝ)
    (hx : x ≠ 0 ∨ 0 ≤ m.xPower) (hy : 1 - x ≠ 0 ∨ 0 ≤ m.oneSubPower)
    (hz : 1 + x ≠ 0 ∨ 0 ≤ m.oneAddPower) : DifferentiableAt ℝ m.scalar x := by
  have dx := hasDerivAt_zpow m.xPower x hx
  have dy := (hasDerivAt_zpow m.oneSubPower (1 - x) hy).comp x
    ((hasDerivAt_id' x).const_sub 1)
  have dz := (hasDerivAt_zpow m.oneAddPower (1 + x) hz).comp x
    ((hasDerivAt_id' x).const_add 1)
  exact ((((dx.mul dy).mul dz).const_mul m.constant).differentiableAt)

private theorem i12HSBad_regular_scalar_error {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    {C : ℝ} (hg : ∀ᶠ t : ℝ in 𝓝[>] 0, |g t| ≤ C * t ^ (-(1 / 2) : ℝ)) :
    Tendsto (fun t => (f t - f 0) * g t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB, h⟩ := hf.isBigO_sub.exists_nonneg
  have hL : Tendsto (fun t : ℝ => (B * C) * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pow_zero, mul_one, mul_zero] using
      (i12HSBad_tendsto_rpow_mul_logpow (1 / 2) (by norm_num) 0).const_mul (B * C)
  refine squeeze_zero_norm' ?_ hL
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f t - f 0‖ ≤ B * ‖t - 0‖ :=
    h.bound.filter_mono nhdsWithin_le_nhds
  filter_upwards [hb, hg, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t ht ht' hpos
  have hpos' : 0 < t := hpos
  simp only [sub_zero, Real.norm_of_nonneg hpos'.le] at ht
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ (B * t) * (C * t ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul ht ht' (abs_nonneg _) (mul_nonneg hB hpos'.le)
    _ = _ := by
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one t]
      rw [mul_mul_mul_comm, ← Real.rpow_add hpos']
      norm_num

/-- The left-endpoint polynomial for a term with regular scalar factor. -/
@[expose] noncomputable def I12HSBadHplTerm.leftPoly (m : I12HSBadHplTerm) (x : ℝ) : ℝ :=
  m.scalar 0 * (if AllZero m.word then log x ^ m.word.length / m.word.length.factorial else 0)

/-- The right-endpoint polynomial for a term with regular scalar factor. -/
@[expose] noncomputable def I12HSBadHplTerm.rightPoly (m : I12HSBadHplTerm) (x : ℝ) : ℝ :=
  m.scalar 1 * i12HSBadHplRightPoly m.word x

theorem I12HSBadHplTerm.tendsto_leftPoly (m : I12HSBadHplTerm) (hx : 0 ≤ m.xPower) :
    Tendsto (fun x => m.eval x - m.leftPoly x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := abs_hpl_le_rpow_neg m.word (δ := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num)
  have hd := i12HSBad_scalar_diff m 0 (Or.inr hx) (Or.inl (by norm_num)) (Or.inl (by norm_num))
  have h1 := i12HSBad_regular_scalar_error hd (C := C) (g := hpl m.word) (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact hC t ⟨ht.1, ht.2.le⟩)
  by_cases hw : AllZero m.word
  · have he (x : ℝ) : m.eval x - m.leftPoly x = (m.scalar x - m.scalar 0) * hpl m.word x := by
      change m.scalar x * hpl m.word x - m.leftPoly x = _
      rw [I12HSBadHplTerm.leftPoly, ite_eq_left hw, ← hpl_of_allZero hw x, sub_mul]
    exact h1.congr fun x => (he x).symm
  · have h2 := (tendsto_hpl_zero hw).const_mul (m.scalar 0)
    have H := h1.add h2
    rw [mul_zero, add_zero] at H
    apply H.congr
    intro x
    simp only [I12HSBadHplTerm.leftPoly, hw, ite_false, mul_zero, sub_zero, sub_mul,
      sub_add_cancel, I12HSBadHplTerm.eval, I12HSBadHplTerm.scalar]

theorem I12HSBadHplTerm.tendsto_rightPoly (m : I12HSBadHplTerm)
    (hx : 0 ≤ m.oneSubPower) :
    Tendsto (fun x => m.eval x - m.rightPoly x) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := abs_hpl_le_one_sub_rpow m.word (ε := 1 / 2) (by norm_num)
  have hd := i12HSBad_scalar_diff m 1 (Or.inl (by norm_num)) (Or.inr hx) (Or.inl (by norm_num))
  have hd' : DifferentiableAt ℝ (fun t => m.scalar (1 - t)) 0 := by
    have hc : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id' 0).const_sub 1
    have hda : DifferentiableAt ℝ m.scalar (1 - (0 : ℝ)) := by simpa using hd
    exact hda.comp 0 hc.differentiableAt
  have h1 := i12HSBad_regular_scalar_error hd' (C := C) (g := fun t => hpl m.word (1 - t)) (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht' := hC (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [sub_sub_cancel] at ht')
  have h1' : Tendsto (fun x => (m.scalar x - m.scalar 1) * hpl m.word x) (𝓝[<] 1) (𝓝 0) := by
    refine (h1.comp tendsto_one_sub_nhdsLT_one).congr fun x => ?_
    simp only [Function.comp_apply, sub_zero, sub_sub_cancel]
  have h2 := (i12HSBad_hpl_right_poly_error m.word).const_mul (m.scalar 1)
  have H := h1'.add h2
  rw [mul_zero, add_zero] at H
  apply H.congr
  intro x
  change _ = m.scalar x * hpl m.word x - m.rightPoly x
  unfold I12HSBadHplTerm.rightPoly
  ring


/-- The sum of the left-endpoint polynomials of regular terms. -/
@[expose] noncomputable def i12HSBadHplLeftReg (ms : List I12HSBadHplTerm) (x : ℝ) : ℝ :=
  (ms.map (·.leftPoly x)).sum

/-- The sum of the right-endpoint polynomials of regular terms. -/
@[expose] noncomputable def i12HSBadHplRightReg (ms : List I12HSBadHplTerm) (x : ℝ) : ℝ :=
  (ms.map (·.rightPoly x)).sum

private theorem i12HSBad_sum_poly_error {l : Filter ℝ} (ms : List I12HSBadHplTerm)
    (P : I12HSBadHplTerm → ℝ → ℝ)
    (h : ∀ m ∈ ms, Tendsto (fun x => m.eval x - P m x) l (𝓝 0)) :
    Tendsto (fun x => i12HSBadHplEval ms x - (ms.map (P · x)).sum) l (𝓝 0) := by
  induction ms with
  | nil => simpa [i12HSBadHplEval] using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | cons m ms ih =>
    have H := (h m List.mem_cons_self).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [add_zero] at H
    exact H.congr fun x => by
      simp only [i12HSBadHplEval, List.map_cons, List.sum_cons]
      ring

theorem i12HSBad_hpl_left_regular_error (ms : List I12HSBadHplTerm)
    (h : ∀ m ∈ ms, 0 ≤ m.xPower) :
    Tendsto (fun x => i12HSBadHplEval ms x - i12HSBadHplLeftReg ms x) (𝓝[>] 0) (𝓝 0) :=
  i12HSBad_sum_poly_error ms I12HSBadHplTerm.leftPoly fun m hm => m.tendsto_leftPoly (h m hm)

theorem i12HSBad_hpl_right_regular_error (ms : List I12HSBadHplTerm)
    (h : ∀ m ∈ ms, 0 ≤ m.oneSubPower) :
    Tendsto (fun x => i12HSBadHplEval ms x - i12HSBadHplRightReg ms x) (𝓝[<] 1) (𝓝 0) :=
  i12HSBad_sum_poly_error ms I12HSBadHplTerm.rightPoly fun m hm => m.tendsto_rightPoly (h m hm)

end QED.ThreeLoopD
