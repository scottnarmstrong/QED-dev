/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundEllipse

/-!
# The bounds in the angular variable

`edgeBound`: the statement `EdgeBound` of the contract for the ellipses with parameters `√3.2` and
`2`, as soon as the constant is at least `10¹⁹`.
-/

@[expose] public section

open Complex Set

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The continuation of `edge x r`. -/
noncomputable def edgeC (M r : ℝ) (y : ℂ) : ℂ :=
  2 * y * weightedC M r (1 - y ^ 2) (y * (2 - y ^ 2) ^ (1 / 2 : ℂ) * rootC r (1 - y ^ 2))

/-- The conditions on the variable `y`: the angular variable `1 - y²` is admissible, and `y` is
bounded by the upper end of the interval. -/
structure EdgeVariable (M t : ℝ) (y : ℂ) : Prop where
  /-- The angular variable. -/
  angle : EdgeAngle M (1 - y ^ 2)
  /-- The bound of the modulus. -/
  norm_le : ‖y‖ ≤ 6 / 5 * t

variable {M t : ℝ} {y : ℂ}

theorem EdgeVariable.root_pos (h : EdgeVariable M t y) {r : ℝ} (h₀ : 0 < r) (h₁ : r ≤ 1) :
    0 < (2 - y ^ 2).re ∧ 0 < (2 - r * (1 - (1 - y ^ 2)) : ℂ).re ∧
      0 < (2 + r * (1 + (1 - y ^ 2)) : ℂ).re := by
  have a := h.angle.re_ge
  have b := h.angle.re_le
  rw [sub_re, one_re] at a b
  have c := mul_le_mul_of_nonneg_left a h₀.le
  have d := mul_le_mul_of_nonneg_left b h₀.le
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_re, re_ofNat]; linarith
  · rw [sub_re, re_ofNat, re_ofReal_mul, sub_re, sub_re, one_re]; linarith
  · rw [add_re, re_ofNat, re_ofReal_mul, add_re, sub_re, one_re]; linarith

theorem EdgeVariable.differentiableAt (h : EdgeVariable M t y) (hM : 0 < M) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) : DifferentiableAt ℂ (edgeC M r) y := by
  obtain ⟨p₁, p₂, p₃⟩ := h.root_pos h₀ h₁
  have w : DifferentiableAt ℂ (fun y : ℂ ↦ 1 - y ^ 2) y := by fun_prop
  have s₁ : DifferentiableAt ℂ (fun y : ℂ ↦ (2 - y ^ 2) ^ (1 / 2 : ℂ)) y :=
    DifferentiableAt.cpow (by fun_prop) (by fun_prop) (Or.inl p₁)
  have s₂ : DifferentiableAt ℂ (fun y : ℂ ↦ rootC r (1 - y ^ 2)) y :=
    DifferentiableAt.comp y (g := fun v : ℂ × ℂ ↦ rootC v.1 v.2)
      (f := fun y : ℂ ↦ ((r : ℂ), 1 - y ^ 2)) (differentiableAt_rootC p₂ p₃)
      ((differentiableAt_const _).prodMk w)
  have s := (differentiableAt_fun_id.mul s₁).mul s₂
  have k := DifferentiableAt.comp y
    (g := fun v : (ℂ × ℂ × ℂ) × ℂ ↦ weightedC v.1.1 v.1.2.1 v.1.2.2 v.2)
    (f := fun y : ℂ ↦ (((M : ℂ), (r : ℂ), 1 - y ^ 2),
      y * (2 - y ^ 2) ^ (1 / 2 : ℂ) * rootC r (1 - y ^ 2)))
    (differentiableAt_weightedC (edge_regular hM h.angle h₀ h₁) _)
    (((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk w)).prodMk s)
  have l : DifferentiableAt ℂ (fun y : ℂ ↦ 2 * y) y := by fun_prop
  exact l.mul k

theorem EdgeVariable.bound (h : EdgeVariable M t y) (hM : 0 < M) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) : ‖edgeC M r y‖ ≤
      10 ^ 19 * growth M ^ 2 * min 1 M ^ 4 * t ^ 2 / (1 + r ^ 2 * M ^ 2) := by
  have ht : 0 ≤ 6 / 5 * t := (norm_nonneg y).trans h.norm_le
  have hw := h.angle.norm_le
  have rn : ‖(r : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg h₀.le]
  have n₁ : ‖2 - y ^ 2‖ ≤ 27 / 10 := by
    have : (2 : ℂ) - y ^ 2 = 1 + (1 - y ^ 2) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  have n₂ : ‖2 - (r : ℂ) * (1 - (1 - y ^ 2))‖ ≤ 47 / 10 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ofNat, norm_mul]
    have := norm_sub_le (1 : ℂ) (1 - y ^ 2)
    rw [norm_one] at this
    calc _ ≤ 2 + 1 * (27 / 10 : ℝ) := by gcongr; linarith
      _ = _ := by norm_num
  have n₃ : ‖2 + (r : ℂ) * (1 + (1 - y ^ 2))‖ ≤ 47 / 10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_ofNat, norm_mul]
    have := norm_add_le (1 : ℂ) (1 - y ^ 2)
    rw [norm_one] at this
    calc _ ≤ 2 + 1 * (27 / 10 : ℝ) := by gcongr; linarith
      _ = _ := by norm_num
  have hs : ‖y * (2 - y ^ 2) ^ (1 / 2 : ℂ) * rootC r (1 - y ^ 2)‖ ≤ 2 * (24 / 5 * t) := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_cpow_half_sq, ← norm_pow (rootC _ _), rootC_sq,
      norm_mul]
    calc _ ≤ (6 / 5 * t) ^ 2 * (27 / 10) * (47 / 10 * (47 / 10)) := by
          gcongr
          exact h.norm_le
      _ ≤ _ := by linarith [sq_nonneg t]
  have k := edge_bound hM h.angle h₀ h₁ hs
  rw [edgeC, norm_mul, norm_mul, norm_ofNat]
  have hG := one_le_growth (M : ℂ)
  have hm : 0 ≤ min 1 M := le_min zero_le_one hM.le
  calc _ ≤ 2 * (6 / 5 * t) * (edgeConst * (2 * (24 / 5 * t)) * growth M ^ 2 * min 1 M ^ 4 /
        (1 + r ^ 2 * M ^ 2)) := by
        gcongr
        exact h.norm_le
    _ = 2 * (6 / 5) * edgeConst * (2 * (24 / 5)) * growth M ^ 2 * min 1 M ^ 4 * t ^ 2 /
        (1 + r ^ 2 * M ^ 2) := by ring
    _ ≤ _ := by
        gcongr ?_ * _ * _ * _ / _
        rw [edgeConst]
        norm_num

/-- The continuation is linear in the root, so it is even in `y`. -/
theorem weightedC_smul (M r w s a : ℂ) : weightedC M r w (a * s) = a * weightedC M r w s := by
  rw [weightedC, weightedC]
  ring

theorem edgeC_neg (M r : ℝ) (y : ℂ) : edgeC M r (-y) = edgeC M r y := by
  have e : -y * (2 - y ^ 2) ^ (1 / 2 : ℂ) * rootC r (1 - y ^ 2) =
      -1 * (y * (2 - y ^ 2) ^ (1 / 2 : ℂ) * rootC r (1 - y ^ 2)) := by ring
  rw [edgeC, edgeC, neg_pow_two, e, weightedC_smul]
  ring

/-- The values on the unit interval. -/
theorem edgeC_ofReal {x r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    edgeC (Real.exp x) r y = (edge x r y : ℂ) := by
  have y2 : y ^ 2 < 1 := pow_lt_one₀ hy.1.le hy.2 two_ne_zero
  have y0 : 0 < y ^ 2 := pow_pos hy.1 2
  have hw : 1 - y ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e₁ : (1 : ℂ) - (y : ℂ) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have e₂ : (2 : ℂ) - (y : ℂ) ^ 2 = ((2 - y ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have s := root_areaFactor (q := y * √(2 - y ^ 2)) ⟨hr.1.le, hr.2.le⟩ ⟨hw.1.le, hw.2.le⟩
    (mul_nonneg hy.1.le (Real.sqrt_nonneg _)) (by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring)
  rw [edgeC, e₂, ofReal_cpow_half (by linarith), e₁, ← ofReal_mul, s, weightedC_ofReal hr hw, edge]
  push_cast
  rfl

/-! ### The three intervals -/

theorem edgeVariable_of {M t p q : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {y : ℂ} (hp : y.re = p * t)
    (hq : y.im = q * t) (h₁ : p ^ 2 - q ^ 2 ≤ 29 / 20)
    (h₃ : 2 * ((q ^ 2 - p ^ 2) * t ^ 2) ≤ √(1 + M ^ 2 / 4) - 1)
    (h₃' : q ^ 2 - p ^ 2 ≤ 9 / 20) (h₄ : 4 * (p ^ 2 * q ^ 2) ≤ 289 / 400)
    (h₅ : p ^ 2 + q ^ 2 ≤ 36 / 25) : EdgeVariable M t y := by
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  have t0 : 0 < t ^ 2 := pow_pos ht 2
  have re : (1 - y ^ 2).re = 1 - (p ^ 2 - q ^ 2) * t ^ 2 := by
    rw [sub_re, one_re, pow_two, mul_re, hp, hq]
    ring
  have im : (1 - y ^ 2).im = -(2 * (p * q) * t ^ 2) := by
    rw [sub_im, one_im, pow_two, mul_im, hp, hq]
    ring
  have m₁ := mul_le_mul_of_nonneg_right h₁ t0.le
  have m₂ := mul_le_mul_of_nonneg_right h₃' t0.le
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [re]; linarith
  · rw [re]; linarith
  · rw [re]; linarith
  · rw [im, abs_neg, abs_mul, abs_of_pos t0]
    have a : |2 * (p * q)| ≤ 17 / 20 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      have : (2 * (p * q)) ^ 2 = 4 * (p ^ 2 * q ^ 2) := by ring
      rw [this]
      norm_num
      linarith
    calc _ ≤ 17 / 20 * (1 : ℝ) := by gcongr
      _ = _ := mul_one _
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [← normSq_eq_norm_sq, normSq_apply, hp, hq]
    have := mul_le_mul_of_nonneg_right h₅ t0.le
    linarith

/-- The interval `[t/5, t]`. -/
theorem edgeVariable_step {M t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {y : ℂ}
    (hy : y ∈ ellipse (t / 5) t 2) : EdgeVariable M t y := by
  obtain ⟨p, hp⟩ : ∃ p, p = y.re / t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y.im / t := ⟨_, rfl⟩
  have hp' : y.re = p * t := by rw [hp]; field_simp
  have hq' : y.im = q * t := by rw [hq]; field_simp
  have k := ellipse_axes (by linarith) (ellipse_mem hy)
  rw [hp', hq'] at k
  have t4 : 0 < t ^ 4 := pow_pos ht 4
  have k' : (p - 3 / 5) ^ 2 * 36 + q ^ 2 * 100 ≤ 9 := by
    refine le_of_mul_le_mul_right ?_ t4
    norm_num at k
    linarith
  have p₁ : p ≤ 11 / 10 := by nlinarith [sq_nonneg q]
  have p₂ : 1 / 10 ≤ p := by nlinarith [sq_nonneg q]
  have q₁ : q ^ 2 ≤ 9 / 100 := by nlinarith [sq_nonneg (p - 3 / 5)]
  have d : q ^ 2 ≤ p ^ 2 := by nlinarith [sq_nonneg (p - 27 / 170)]
  have p2 : p ^ 2 ≤ 121 / 100 := by nlinarith
  have t2 : 0 < t ^ 2 := pow_pos ht 2
  refine edgeVariable_of ht ht₁ hp' hq' (by nlinarith [sq_nonneg q]) ?_ (by linarith)
    ?_ (by linarith)
  · have a : (q ^ 2 - p ^ 2) * t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) t2.le
    have b : 1 ≤ √(1 + M ^ 2 / 4) := Real.one_le_sqrt.2 (by linarith [sq_nonneg M])
    linarith
  · have := mul_le_mul p2 q₁ (sq_nonneg q) (by norm_num)
    linarith

/-- The interval `[0, t]` for `t ≤ 4 M / 5`. -/
theorem edgeVariable_last {M t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 5 * t ≤ 4 * M) {y : ℂ}
    (hy : y ∈ ellipse 0 t 2) : EdgeVariable M t y := by
  obtain ⟨p, hp⟩ : ∃ p, p = y.re / t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y.im / t := ⟨_, rfl⟩
  have hp' : y.re = p * t := by rw [hp]; field_simp
  have hq' : y.im = q * t := by rw [hq]; field_simp
  have k := ellipse_axes (by linarith) (ellipse_mem hy)
  rw [hp', hq'] at k
  have t4 : 0 < t ^ 4 := pow_pos ht 4
  have k' : (p - 1 / 2) ^ 2 * 576 + q ^ 2 * 1600 ≤ 225 := by
    refine le_of_mul_le_mul_right ?_ t4
    norm_num at k
    linarith
  have p₁ : p ≤ 9 / 8 := by nlinarith [sq_nonneg q]
  have p₂ : -(1 / 8) ≤ p := by nlinarith [sq_nonneg q]
  have q₁ : q ^ 2 ≤ 9 / 64 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have d : q ^ 2 - p ^ 2 ≤ 3 / 40 := by nlinarith [sq_nonneg (p - 9 / 68)]
  have p2 : p ^ 2 ≤ 81 / 64 := by nlinarith
  have t2 : 0 < t ^ 2 := pow_pos ht 2
  have t2' : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  refine edgeVariable_of ht ht₁ hp' hq' (by linarith [sq_nonneg q]) ?_ (by linarith)
    ?_ (by linarith)
  · have a : (q ^ 2 - p ^ 2) * t ^ 2 ≤ 3 / 40 * t ^ 2 := by gcongr
    have b : 1 + 3 / 20 * t ^ 2 ≤ √(1 + M ^ 2 / 4) := by
      refine Real.le_sqrt_of_sq_le ?_
      have c : (5 * t) ^ 2 ≤ (4 * M) ^ 2 := by gcongr
      have d : t ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := by gcongr
      linarith
    linarith
  · have := mul_le_mul p2 q₁ (sq_nonneg q) (by norm_num)
    linarith

/-- The doubled interval `[-1, 1]` for `M ≥ 4`. -/
theorem edgeVariable_full {M : ℝ} (hM : 4 ≤ M) {y : ℂ} (hy : y ∈ ellipse (-1) 1 √(16 / 5)) :
    EdgeVariable M 1 y := by
  have s0 : 0 < √(16 / 5 : ℝ) := by positivity
  have k := ellipse_axes (by positivity) (ellipse_mem hy)
  have A2 : ((1 - (-1)) / 2 * ((√(16 / 5) + (√(16 / 5))⁻¹) / 2) : ℝ) ^ 2 = 441 / 320 := by
    have : (√(16 / 5) : ℝ) ^ 2 = 16 / 5 := Real.sq_sqrt (by norm_num)
    have e : ((1 - (-1)) / 2 * ((√(16 / 5) + (√(16 / 5))⁻¹) / 2) : ℝ) ^ 2 =
        ((√(16 / 5) : ℝ) ^ 2 + 2 + ((√(16 / 5) : ℝ) ^ 2)⁻¹) / 4 := by
      field_simp
      ring
    rw [e, this]
    norm_num
  rw [A2] at k
  have k' : y.re ^ 2 * 121 + y.im ^ 2 * 441 ≤ 53361 / 320 := by
    norm_num at k
    linarith
  refine edgeVariable_of (p := y.re) (q := y.im) one_pos le_rfl (mul_one _).symm (mul_one _).symm
    ?_ ?_ ?_ ?_ ?_
  · linarith [sq_nonneg y.im]
  · have b : 2 ≤ √(1 + M ^ 2 / 4) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith [sq_nonneg y.re]
  · linarith [sq_nonneg y.re]
  · nlinarith [sq_nonneg (y.re ^ 2 * 121 - y.im ^ 2 * 441), sq_nonneg y.re, sq_nonneg y.im]
  · linarith [sq_nonneg y.im]

/-- One continuation from a set of admissible variables. -/
theorem continuesTo_edge {x r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {S : Set ℝ} {K : Set ℂ}
    (hK : IsClosed K) (hy : ∀ y ∈ K, EdgeVariable (Real.exp x) t y) {f : ℝ → ℝ}
    (hf : ∀ y ∈ S, edgeC (Real.exp x) r y = (f y : ℂ)) (c : BoundData)
    (hc : 10 ^ 19 ≤ c.edgeConst) : ContinuesTo f S K (edgeMajorant c x r t) := by
  have hM := Real.exp_pos x
  refine ⟨edgeC (Real.exp x) r, diffContOnCl_interior hK fun y h ↦
    (hy y h).differentiableAt hM hr.1 hr.2.le, hf, fun y h ↦
    ((hy y h).bound hM hr.1 hr.2.le).trans ?_⟩
  have hm : 0 ≤ min 1 (Real.exp x) := le_min zero_le_one hM.le
  have e : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [growth_exp, edgeMajorant, e]
  gcongr

/-- **The bounds in the angular variable.** -/
theorem edgeBound (c : BoundData) (h₁ : c.fullEllipse = √(16 / 5)) (h₂ : c.panelEllipse = 2)
    (hc : 10 ^ 19 ≤ c.edgeConst) : EdgeBound c := by
  intro x r hr
  rw [h₁, h₂]
  refine ⟨fun hM ↦ ?_, fun t ht ht₁ ↦ ⟨?_, fun htM ↦ ?_⟩⟩
  · refine continuesTo_edge hr (isClosed_ellipse _ _ _) (fun y hy ↦ edgeVariable_full hM hy) ?_ c hc
    intro y hy
    rcases lt_trichotomy y 0 with h | h | h
    · rw [abs_of_neg h, ← edgeC_ofReal hr ⟨by linarith, by linarith [hy.1]⟩, ofReal_neg, edgeC_neg]
    · rw [h]
      simp [edgeC, edge]
    · rw [abs_of_pos h, edgeC_ofReal hr ⟨h, hy.2⟩]
  · refine continuesTo_edge hr (isClosed_ellipse _ _ _) (fun y hy ↦ edgeVariable_step ht ht₁ hy)
      (fun y hy ↦ edgeC_ofReal hr ⟨by linarith [hy.1], hy.2.trans_le ht₁⟩) c hc
  · exact continuesTo_edge hr (isClosed_ellipse _ _ _) (fun y hy ↦ edgeVariable_last ht ht₁ htM hy)
      (fun y hy ↦ edgeC_ofReal hr ⟨hy.1, hy.2.trans_le ht₁⟩) c hc

end QED.FourLoop.SetFourA.Num.Bound
