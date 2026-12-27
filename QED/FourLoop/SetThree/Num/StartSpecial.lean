/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartValues
public import QED.FourLoop.SetThree.Num.System.Key

/-!
# The masters that are no single labels are bounded near `d = 4`

Each combination `special i` is the real part of a one-loop factor times a two-loop factor. The
one-loop factor is a tadpole, a difference quotient of two tadpoles, or the integral with the
massive photon and the electron. The two-loop factor is `1`, `omegaOf` or `sigmaOf`, up to the
square of a gamma function. All factors are bounded for `d → 4`, locally uniformly in `T > 0`, so
the seven combinations have no pole (`special_poles`). Two of them have known limits
(`tendsto_special_one`, `tendsto_special_four`).
-/

@[expose] public section

open Filter Topology Set Asymptotics
open QED.DimReg QED.DimReg.GaussCert QED.ThreeLoopD QED.ThreeLoopE QED.Polylog
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.LineCont QED.DimReg.LineCont.FacetPole

namespace QED.FourLoop.SetThree.Num

noncomputable section

/-- The difference quotient of the tadpoles of the photon and of the electron. -/
def tadL (d T : ℝ) : ℝ := tadG d * ((T * (1 / T) ^ (3 - d / 2) - 1) / (4 * (d - 4)))

/-- The integral with the massive photon and the electron to the powers 1 and 2, divided by `2`. -/
def bubB (d T : ℝ) : ℂ := oneLoop.value d T 135 / 2

/-- The two-loop factor in `omegaOf`. -/
def facW (d : ℝ) : ℂ := (tadG d : ℂ) ^ 2 * omegaOf (epsOf d)

/-- The two-loop factor in `sigmaOf`. -/
def facS (d : ℝ) : ℂ := (tadG d : ℂ) ^ 2 * sigmaOf (epsOf d)

/-! ### The combinations as products -/

/-- What is known about the labels near `d = 4`. -/
theorem labels_near : ∀ᶠ d in toFour, ∀ T, 0 < T →
    (epsOf d ≠ 0 ∧ epsOf d - 1 ≠ 0 ∧ 1 - 4 * epsOf d ≠ 0) ∧
    prob.value d T 1745475770230 = tadG d / 2 *
      ((tadG d : ℂ) ^ 2 * (epsOf d * (epsOf d - 1) * setDMasterI16 (epsOf d))) ∧
    prob.value d T 1745493726822 = tadG d / 2 * (2 * (tadG d : ℂ) ^ 2 * betaOf (epsOf d)) ∧
    prob.value d T 1745525249638 = tadG d / 2 * ((tadG d : ℂ) ^ 2 / 4) ∧
    prob.value d T 1745475757945 = ((1 / T) ^ (3 - d / 2) : ℝ) * (tadG d / 2) *
      ((tadG d : ℂ) ^ 2 * (epsOf d * (epsOf d - 1) * setDMasterI16 (epsOf d))) ∧
    prob.value d T 1745493714537 = ((1 / T) ^ (3 - d / 2) : ℝ) * (tadG d / 2) *
      (2 * (tadG d : ℂ) ^ 2 * betaOf (epsOf d)) ∧
    prob.value d T 1745525237353 = ((1 / T) ^ (3 - d / 2) : ℝ) * (tadG d / 2) *
      ((tadG d : ℂ) ^ 2 / 4) ∧
    prob.value d T 1745475766135 = 2 * bubB d T *
      ((tadG d : ℂ) ^ 2 * (epsOf d * (epsOf d - 1) * setDMasterI16 (epsOf d))) ∧
    prob.value d T 1745493722727 = 2 * bubB d T * (2 * (tadG d : ℂ) ^ 2 * betaOf (epsOf d)) ∧
    prob.value d T 1745525245543 = 2 * bubB d T * ((tadG d : ℂ) ^ 2 / 4) := by
  filter_upwards [value_s0, value_s3_eq, value_tt, toFour_dims,
    tendsto_epsOf.eventually eventually_den] with d h1 h2 h3 h4 h5 T hT
  have hd := irr_of_dims h4
  have h0 : 0 < d := by linarith [h4.1]
  have hb : oneLoop.value d T 135 = 2 * bubB d T := by rw [bubB]; ring
  refine ⟨h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [value25_one_o hd h0 hT, value_one_three hd hT, h1 T hT]; push_cast; rfl
  · rw [value25_one_s hd h0 hT, value_one_three hd hT, h2 T hT]; push_cast; rfl
  · rw [value25_one_u hd h0 hT, value_one_three hd hT, h3 T hT]; push_cast; rfl
  · rw [value25_l_o hd h0 hT, value_photon hd hT, h1 T hT]; push_cast; rfl
  · rw [value25_l_s hd h0 hT, value_photon hd hT, h2 T hT]; push_cast; rfl
  · rw [value25_l_u hd h0 hT, value_photon hd hT, h3 T hT]; push_cast; rfl
  · rw [value25_b_o hd h0 hT, hb, h1 T hT]
  · rw [value25_b_s hd h0 hT, hb, h2 T hT]
  · rw [value25_b_u hd h0 hT, hb, h3 T hT]

theorem eps_eq (d : ℝ) : ((d - 4 : ℝ) : ℂ) = -2 * epsOf d := by
  simp only [epsOf]
  push_cast
  ring

theorem tadL_cast (d T : ℝ) : (tadL d T : ℂ) =
    tadG d * ((T * ((1 / T) ^ (3 - d / 2) : ℝ) - 1) / (4 * (-2 * epsOf d))) := by
  rw [tadL, ← eps_eq]
  push_cast
  ring

/-- **The seven combinations are products.** -/
theorem special_eq : ∀ᶠ d in toFour, ∀ T, 0 < T →
    (System.special 0).val prob d T = ((tadL d T : ℂ) * (tadG d : ℂ) ^ 2).re ∧
    (System.special 1).val prob d T = ((tadG d : ℂ) * facW d).re ∧
    (System.special 2).val prob d T = ((tadL d T : ℂ) * facW d).re ∧
    (System.special 3).val prob d T = (bubB d T * facW d).re ∧
    (System.special 4).val prob d T = ((tadG d : ℂ) * facS d).re ∧
    (System.special 5).val prob d T = ((tadL d T : ℂ) * facS d).re ∧
    (System.special 6).val prob d T = (bubB d T * facS d).re := by
  filter_upwards [labels_near] with d h T hT
  obtain ⟨⟨h1, h2, h3⟩, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h T hT
  have hd := eps_eq d
  have h6 : 1 + 2 * (-2 * epsOf d) = 1 - 4 * epsOf d := by ring
  have h4 : 1 - epsOf d * 4 ≠ 0 := by rwa [mul_comm (epsOf d)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [System.special, Matrix.cons_val, Comb.val, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, labelVal, k1, k2, k3, k4, k5, k6, k7, k8, k9,
      ← Complex.re_ofReal_mul, ← Complex.add_re, facW, facS, tadL_cast, sigmaOf, omegaOf] <;>
    refine congrArg Complex.re ?_ <;>
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, hd, h6] <;>
    clear hd h6 k1 k2 k3 k4 k5 k6 k7 k8 k9 h <;>
    generalize (((1 / T) ^ (3 - d / 2) : ℝ) : ℂ) = X <;>
    generalize setDMasterI16 (epsOf d) = m <;>
    generalize betaOf (epsOf d) = b <;>
    generalize bubB d T = B <;>
    generalize (tadG d : ℂ) = g <;>
    generalize epsOf d = ε at h1 h2 h3 h4 ⊢ <;>
    field_simp <;>
    ring

/-! ### Bounds -/

section Bounds
variable {T₀ : ℝ}

theorem tadG_tendsto : Tendsto tadG toFour (𝓝 1) := by
  have h : ContinuousAt tadG 4 := by
    refine ContinuousAt.comp (f := fun d : ℝ => 3 - d / 2) (g := Real.Gamma)
      (Real.differentiableAt_Gamma fun m => ?_).continuousAt (by fun_prop)
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have h1 := h.tendsto
  rw [show tadG 4 = 1 by rw [tadG]; norm_num] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem tadG_tendsto' : Tendsto (fun d => (tadG d : ℂ)) toFour (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp tadG_tendsto
  rw [Complex.ofReal_one] at h
  exact h

theorem facW_tendsto : Tendsto facW toFour (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
  have h := (tadG_tendsto'.pow 2).mul (tendsto_omegaOf.comp tendsto_epsOf)
  rw [one_pow, one_mul] at h
  exact h

theorem facS_tendsto : Tendsto facS toFour
    (𝓝 (3 / 8 * (zeta3 : ℂ) - (Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 4)) := by
  have h := (tadG_tendsto'.pow 2).mul (tendsto_sigmaOf.comp tendsto_epsOf)
  rw [one_pow, one_mul] at h
  exact h

theorem isBigO_fst {f : ℝ → ℂ} {c : ℂ} (h : Tendsto f toFour (𝓝 c)) :
    (fun p : ℝ × ℝ => f p.1) =O[toFour ×ˢ 𝓝 T₀] fun _ => (1 : ℝ) :=
  (h.comp tendsto_fst).isBigO_one ℝ

/-- The bubble is bounded. -/
theorem bubB_isBigO (h0 : 0 < T₀) :
    (fun p : ℝ × ℝ => bubB p.1 p.2) =O[toFour ×ˢ 𝓝 T₀] fun _ => (1 : ℝ) := by
  have h := oneOk0.famsOn.isBigO_value (κ := 135) (p := 0)
    (T := [(state oneRows0 (linePow 2 135) 0, 0, 0)]) (by decide +kernel)
    (l := toFour) nhdsWithin_le_nhds (toFour_dims.mono fun d hd => irr_of_dims hd) h0
  simp only [pow_zero] at h
  have h1 : (fun p : ℝ × ℝ => oneLoop.value p.1 p.2 135) =O[toFour ×ˢ 𝓝 T₀]
      fun _ => (1 : ℝ) := h.trans (isBigO_of_le _ fun _ => by simp)
  exact (h1.const_mul_left (1 / 2)).congr_left fun p => by rw [bubB]; ring

/-- The difference quotient of the tadpoles is bounded. -/
theorem tadL_isBigO (h0 : 0 < T₀) :
    (fun p : ℝ × ℝ => (tadL p.1 p.2 : ℂ)) =O[toFour ×ˢ 𝓝 T₀] fun _ => (1 : ℝ) := by
  have hl : Tendsto (fun p : ℝ × ℝ => Real.log p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 (Real.log T₀)) :=
    (Real.continuousAt_log h0.ne').tendsto.comp tendsto_snd
  have hx : Tendsto (fun p : ℝ × ℝ => (p.1 - 4) / 2 * Real.log p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 0) := by
    simpa using ((tendsto_sub_four T₀).div_const 2).mul hl
  have h1 : (fun p : ℝ × ℝ => (p.2 * (1 / p.2) ^ (3 - p.1 / 2) - 1) / (4 * (p.1 - 4)))
      =O[toFour ×ˢ 𝓝 T₀] fun p => Real.log p.2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [toFour_pos T₀, tendsto_snd.eventually (lt_mem_nhds h0),
      hx.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with p h2 h3 h4
    have h5 : p.2 * (1 / p.2) ^ (3 - p.1 / 2) = Real.exp ((p.1 - 4) / 2 * Real.log p.2) := by
      rw [one_div, Real.inv_rpow h3.le, ← Real.rpow_neg h3.le]
      nth_rw 1 [← Real.rpow_one p.2]
      rw [← Real.rpow_add h3, Real.rpow_def_of_pos h3]
      congr 1
      ring
    have h6 : |(p.1 - 4) / 2 * Real.log p.2| ≤ 1 := by
      rwa [Real.dist_eq, sub_zero] at h4
    have h7 := Real.abs_exp_sub_one_le h6
    rw [h5, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (a := 4 * (p.1 - 4))
      (by linarith), div_le_iff₀ (by linarith)]
    refine h7.trans ?_
    rw [abs_mul, abs_of_pos (a := (p.1 - 4) / 2) (by linarith)]
    nlinarith [mul_nonneg (abs_nonneg (Real.log p.2)) h2.le]
  have h2 := ((tadG_tendsto.comp tendsto_fst).isBigO_one ℝ).mul (h1.trans (hl.isBigO_one ℝ))
  simp only [mul_one] at h2
  exact IsBigO.of_norm_left (h2.norm_left.congr_left fun p => by
    rw [Complex.norm_real]; rfl)

/-- A real part of a bounded product has no pole. -/
theorem bigO_zero {f : ℝ → ℝ → ℝ} {X : ℝ → ℝ → ℂ} {Y : ℝ → ℂ} {c : ℂ}
    (hf : ∀ᶠ d in toFour, ∀ T, 0 < T → f d T = (X d T * Y d).re)
    (hX : ∀ T₀, 0 < T₀ → (fun p : ℝ × ℝ => X p.1 p.2) =O[toFour ×ˢ 𝓝 T₀] fun _ => (1 : ℝ))
    (hY : Tendsto Y toFour (𝓝 c)) : BigO ∅ 0 f := by
  intro T₀ h0 _
  obtain ⟨K, hK⟩ := ((hX T₀ h0).mul (isBigO_fst hY)).bound
  refine ⟨K, ?_⟩
  filter_upwards [hK, hf.prod_mk (lt_mem_nhds h0)] with p h1 h2
  rw [h2.1 p.2 h2.2, zpow_zero, mul_one]
  exact (Complex.abs_re_le_norm _).trans (by simpa using h1)

end Bounds

/-- **The seven combinations have no pole at `d = 4`.** -/
theorem special_poles : MixedPoles prob ((List.ofFn System.special).map (·, 0)) := by
  have hg (T₀ : ℝ) (_ : 0 < T₀) : (fun p : ℝ × ℝ => (tadG p.1 : ℂ)) =O[toFour ×ˢ 𝓝 T₀]
      fun _ => (1 : ℝ) := isBigO_fst tadG_tendsto'
  have key (i : Fin 7) : BigO ∅ 0 fun d T => (System.special i).val prob d T := by
    have h := special_eq
    fin_cases i
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).1) (fun _ => tadL_isBigO)
        (tadG_tendsto'.pow 2)
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).2.1) hg facW_tendsto
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).2.2.1) (fun _ => tadL_isBigO) facW_tendsto
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).2.2.2.1) (fun _ => bubB_isBigO)
        facW_tendsto
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).2.2.2.2.1) hg facS_tendsto
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).2.2.2.2.2.1) (fun _ => tadL_isBigO)
        facS_tendsto
    · exact bigO_zero (h.mono fun d h T hT => (h T hT).2.2.2.2.2.2) (fun _ => bubB_isBigO)
        facS_tendsto
  intro u hu
  obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hu
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hE
  simpa using key i

/-- The same for the list of the numbers `0` to `6`. -/
theorem special_poles' :
    MixedPoles prob ((List.finRange 7).map fun j => (System.special j, 0)) := by
  have h := special_poles
  rwa [List.ofFn_eq_map, List.map_map] at h

/-! ### Two limits -/

theorem tendsto_of_eq {f : ℝ → ℝ → ℝ} {Y : ℝ → ℂ} {c : ℝ}
    (hf : ∀ᶠ d in toFour, ∀ T, 0 < T → f d T = (Y d).re) (hY : Tendsto Y toFour (𝓝 (c : ℂ)))
    {T₀ : ℝ} (h0 : 0 < T₀) :
    Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 c) := by
  have h := ((Complex.continuous_re.tendsto _).comp hY).comp (tendsto_fst (g := 𝓝 T₀))
  rw [Complex.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [hf.prod_mk (lt_mem_nhds h0)] with p h2
  exact (h2.1 p.2 h2.2).symm

/-- The master in the place of the constant tends to `1`. -/
theorem tendsto_unit {T₀ : ℝ} (h0 : 0 < T₀) :
    Tendsto (fun p : ℝ × ℝ => Comb.val [(fun _ _ => 8, 1745525249638)] prob p.1 p.2)
      (toFour ×ˢ 𝓝 T₀) (𝓝 1) := by
  refine tendsto_of_eq (f := fun d T => Comb.val [(fun _ _ => 8, 1745525249638)] prob d T)
    (Y := fun d => (tadG d : ℂ) ^ 3) ?_ (by have h := tadG_tendsto'.pow 3; rwa [one_pow] at h) h0
  filter_upwards [labels_near] with d h T hT
  obtain ⟨-, -, -, h3, -⟩ := h T hT
  simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    labelVal, h3, ← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

/-- **The limit of `w`.** -/
theorem tendsto_special_one {T₀ : ℝ} (h0 : 0 < T₀) :
    Tendsto (fun p : ℝ × ℝ => (System.special 1).val prob p.1 p.2) (toFour ×ˢ 𝓝 T₀)
      (𝓝 (Real.pi ^ 2 / 6)) :=
  tendsto_of_eq (f := fun d T => (System.special 1).val prob d T)
    (special_eq.mono fun d h T hT => (h T hT).2.1)
    (by simpa using tadG_tendsto'.mul facW_tendsto) h0

/-- **The limit of `s`.** -/
theorem tendsto_special_four {T₀ : ℝ} (h0 : 0 < T₀) :
    Tendsto (fun p : ℝ × ℝ => (System.special 4).val prob p.1 p.2) (toFour ×ˢ 𝓝 T₀)
      (𝓝 (3 / 8 * zeta3 - Real.pi ^ 2 * Real.log 2 / 4)) :=
  tendsto_of_eq (f := fun d T => (System.special 4).val prob d T)
    (special_eq.mono fun d h T hT => (h T hT).2.2.2.2.1)
    (by simpa using tadG_tendsto'.mul facS_tendsto) h0

end

end QED.FourLoop.SetThree.Num

end
