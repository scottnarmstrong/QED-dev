/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.NumEndFar
public import QED.FourLoop.SetOneC.NumEndZero

/-!
# Group I(c), decimals: a calculus of expansions with one logarithm

`Far m a a' b b' c c' f` states that, as `L → ∞`,
`f L = (a + a' log L) / L ^ m + (b + b' log L) / L ^ (m + 1) + (c + c' log L) / L ^ (m + 2)` up to
`O(log L / L ^ (m + 3))`. `Pure u v w g` states `g L = u + v / L + w / L ^ 2` up to `O(1 / L ^ 3)`.
The rules for sums, products with a pure expansion and shifts are proved here, and
`primitive_decay` integrates an estimate of a derivative from infinity.
-/

@[expose] public section

open Set Real Filter Topology Asymptotics

namespace QED.FourLoop.DressedLoop.Num.Expand

noncomputable section

/-! ### Powers -/

theorem log_big : ∀ᶠ L : ℝ in atTop, 1 ≤ log L :=
  tendsto_log_atTop.eventually_ge_atTop 1

/-- Terms of higher order. -/
theorem term_small (a b : ℝ) {m n : ℕ} (h : m ≤ n) :
    (fun L : ℝ => (a + b * log L) / L ^ n) =O[atTop] fun L => log L / L ^ m := by
  refine IsBigO.of_bound (|a| + |b|) ?_
  filter_upwards [log_big, eventually_ge_atTop 1] with L h1 h2
  have h0 : 0 < L := by linarith
  rw [norm_eq_abs, norm_eq_abs, abs_div, abs_div, abs_of_pos (pow_pos h0 n),
    abs_of_pos (pow_pos h0 m), abs_of_pos (by linarith : 0 < log L), mul_div_assoc']
  have h3 : |a + b * log L| ≤ (|a| + |b|) * log L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < log L), add_mul]
    nlinarith [abs_nonneg a]
  have h4 : L ^ m ≤ L ^ n := pow_le_pow_right₀ h2 h
  gcongr

/-- An expansion with three terms and one logarithm. -/
def tail (m : ℕ) (a a' b b' c c' L : ℝ) : ℝ :=
  (a + a' * log L) / L ^ m + (b + b' * log L) / L ^ (m + 1) + (c + c' * log L) / L ^ (m + 2)

/-- `f` has the expansion `tail` up to `O(log L / L ^ (m + 3))`. -/
def Far (m : ℕ) (a a' b b' c c' : ℝ) (f : ℝ → ℝ) : Prop :=
  (fun L => f L - tail m a a' b b' c c' L) =O[atTop] fun L => log L / L ^ (m + 3)

/-- `g` has the expansion `u + v / L + w / L ^ 2` up to `O(1 / L ^ 3)`. -/
def Pure (u v w : ℝ) (g : ℝ → ℝ) : Prop :=
  (fun L => g L - (u + v / L + w / L ^ 2)) =O[atTop] fun L : ℝ => 1 / L ^ 3

variable {m : ℕ} {a a' b b' c c' d d' e e' p p' u v w k : ℝ} {f g : ℝ → ℝ}

theorem Far.to (h : Far m a a' b b' c c' f) (he : ∀ᶠ L in atTop, g L = f L) (h₁ : d = a)
    (h₂ : d' = a') (h₃ : e = b) (h₄ : e' = b') (h₅ : p = c) (h₆ : p' = c') :
    Far m d d' e e' p p' g := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  refine IsBigO.congr' h ?_ EventuallyEq.rfl
  filter_upwards [he] with L hL
  rw [hL]

theorem Far.add (h : Far m a a' b b' c c' f) (h' : Far m d d' e e' p p' g) :
    Far m (a + d) (a' + d') (b + e) (b' + e') (c + p) (c' + p') fun L => f L + g L := by
  refine (IsBigO.add h h').congr_left fun L => ?_
  simp only [tail]
  ring

theorem Far.smul (k : ℝ) (h : Far m a a' b b' c c' f) :
    Far m (k * a) (k * a') (k * b) (k * b') (k * c) (k * c') fun L => k * f L := by
  refine (IsBigO.const_mul_left h k).congr_left fun L => ?_
  simp only [tail]
  ring

/-- An expansion that starts one order later. -/
theorem Far.pad (h : Far (m + 1) a a' b b' c c' f) : Far m 0 0 a a' b b' f := by
  have h1 : (fun L : ℝ => log L / L ^ (m + 1 + 3)) =O[atTop] fun L => log L / L ^ (m + 3) := by
    simpa using term_small 0 1 (show m + 3 ≤ m + 1 + 3 by omega)
  refine ((IsBigO.trans h h1).add (term_small c c' (show m + 3 ≤ m + 1 + 2 by omega))).congr_left
    fun L => ?_
  simp only [tail, show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega]
  ring

theorem Far.mulL (h : Far (m + 1) a a' b b' c c' f) :
    Far m a a' b b' c c' fun L => L * f L := by
  have h1 := (isBigO_refl (fun L : ℝ => L) atTop).mul h
  refine h1.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [tail, pow_add]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [pow_add]
    field_simp

theorem Far.divL (n : ℕ) (h : Far m a a' b b' c c' f) :
    Far (m + n) a a' b b' c c' fun L => f L / L ^ n := by
  have h1 := IsBigO.mul h (isBigO_refl (fun L : ℝ => 1 / L ^ n) atTop)
  refine h1.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [tail, show m + n + 1 = m + 1 + n by omega, show m + n + 2 = m + 2 + n by omega,
      pow_add _ _ n]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [show m + n + 3 = m + 3 + n by omega, pow_add _ _ n]
    field_simp

theorem Far.isBigO (h : Far m a a' b b' c c' f) : f =O[atTop] fun L => log L / L ^ m := by
  have h1 : (fun L : ℝ => log L / L ^ (m + 3)) =O[atTop] fun L => log L / L ^ m := by
    simpa using term_small 0 1 (show m ≤ m + 3 by omega)
  refine ((IsBigO.trans h h1).add (((term_small a a' le_rfl).add
    (term_small b b' (show m ≤ m + 1 by omega))).add
      (term_small c c' (show m ≤ m + 2 by omega)))).congr_left fun L => ?_
  simp only [tail]
  ring

/-- A constant. -/
theorem far_const (x : ℝ) : Far 0 x 0 0 0 0 0 fun _ => x := by
  refine (isBigO_zero _ _).congr_left fun L => ?_
  simp [tail]

/-- Change by a term of the order of the remainder. -/
theorem Far.change (h : Far m a a' b b' c c' f)
    (h' : (fun L => g L - f L) =O[atTop] fun L => log L / L ^ (m + 3)) :
    Far m a a' b b' c c' g := by
  refine (h'.add h).congr_left fun L => ?_
  ring

/-! ### Pure expansions -/

theorem inv_pow_bound {n : ℕ} (h : 3 ≤ n) (x : ℝ) :
    (fun L : ℝ => x / L ^ n) =O[atTop] fun L : ℝ => 1 / L ^ 3 := by
  refine IsBigO.of_bound |x| ?_
  filter_upwards [eventually_ge_atTop 1] with L h2
  have h0 : 0 < L := by linarith
  rw [norm_eq_abs, norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 n),
    abs_of_pos (by positivity : 0 < 1 / L ^ 3), mul_one_div]
  have := pow_le_pow_right₀ h2 h
  gcongr

theorem Pure.bounded (h : Pure u v w g) : g =O[atTop] fun _ => (1 : ℝ) := by
  have h1 : Tendsto (fun L : ℝ => u + v / L + w / L ^ 2) atTop (𝓝 (u + 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  have h2 : Tendsto (fun L : ℝ => 1 / L ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop three_ne_zero)
  refine ((IsBigO.trans h (h2.isBigO_one ℝ)).add (h1.isBigO_one ℝ)).congr_left fun L => ?_
  ring

theorem Far.mul (h : Far m a a' b b' c c' f) (h' : Pure u v w g) :
    Far m (a * u) (a' * u) (b * u + a * v) (b' * u + a' * v) (c * u + b * v + a * w)
      (c' * u + b' * v + a' * w) fun L => f L * g L := by
  have h1 := IsBigO.mul h h'.bounded
  have hT : (fun L => tail m a a' b b' c c' L) =O[atTop] fun L => log L / L ^ m := by
    refine Far.isBigO (a := a) (a' := a') (b := b) (b' := b') (c := c) (c' := c') ?_
    refine (isBigO_zero _ _).congr_left fun L => ?_
    simp
  have h2 := IsBigO.mul hT h'
  have h3 : (fun L => log L / L ^ (m + 3) * (1 : ℝ)) = fun L => log L / L ^ (m + 3) := by
    simp only [mul_one]
  rw [h3] at h1
  have h4 : (fun L : ℝ => log L / L ^ m * (1 / L ^ 3)) =O[atTop] fun L => log L / L ^ (m + 3) := by
    refine (isBigO_refl _ _).congr_left fun L => ?_
    rw [pow_add, mul_one_div, div_div]
  have h5 := (term_small (c * v + b * w) (c' * v + b' * w) (le_refl (m + 3))).add
    (term_small (c * w) (c' * w) (show m + 3 ≤ m + 4 by omega))
  refine ((h1.add (h2.trans h4)).add h5).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [tail, pow_add]
  field_simp
  ring

/-- The inverse of `1 + α / L + β / L ^ 2`. -/
theorem pure_inv (α β : ℝ) :
    Pure 1 (-α) (α ^ 2 - β) fun L => (1 + α / L + β / L ^ 2)⁻¹ := by
  have h1 : Tendsto (fun L : ℝ => 1 + α / L + β / L ^ 2) atTop (𝓝 (1 + 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  have h2 := (h1.inv₀ (by norm_num)).isBigO_one ℝ
  have h3 := (inv_pow_bound le_rfl (-(α ^ 3) + 2 * α * β)).add
    (inv_pow_bound (show 3 ≤ 4 by norm_num) (-(β * (α ^ 2 - β))))
  refine (h2.mul h3).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, h1.eventually_ne (by norm_num : (1 : ℝ) + 0 + 0 ≠ 0)]
      with L hL hne
    generalize hx : 1 + α / L + β / L ^ 2 = x at hne
    have hx' : x * L ^ 2 = L ^ 2 + α * L + β := by rw [← hx]; field_simp
    field_simp
    linear_combination (L ^ 2 - α * L + (α ^ 2 - β)) * hx'
  · filter_upwards with L
    rw [one_mul]

/-- The inverse of a square root. -/
theorem pure_sqrt : Pure 1 (-2) 6 fun L => (√(1 + 4 / L))⁻¹ := by
  refine IsBigO.of_bound 100 ?_
  filter_upwards [eventually_ge_atTop 100] with L h1
  have h0 : 0 < L := by linarith
  have hx0 : 0 < 1 + 4 / L := by positivity
  have hy0 : 0 < (√(1 + 4 / L))⁻¹ := inv_pos.2 (sqrt_pos.2 hx0)
  have hy : (√(1 + 4 / L))⁻¹ ^ 2 * (L + 4) = L := by
    rw [inv_pow, sq_sqrt hx0.le]
    field_simp
  generalize (√(1 + 4 / L))⁻¹ = y at hy0 hy
  have ht0 : 0 < 1 / L := by positivity
  have ht : 1 / L ≤ 1 / 100 := by gcongr
  have ey : y ^ 2 * (1 + 4 * (1 / L)) = 1 := by field_simp; linarith
  have e1 : 1 + -2 / L + 6 / L ^ 2 = 1 - 2 * (1 / L) + 6 * (1 / L) ^ 2 := by ring
  have e2 : 1 / L ^ 3 = (1 / L) ^ 3 := by ring
  rw [e1, e2, norm_eq_abs, norm_eq_abs, abs_of_pos (pow_pos ht0 3)]
  generalize 1 / L = t at ht0 ht ey
  have hy1 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hp : 1 / 2 ≤ 1 - 2 * t + 6 * t ^ 2 := by nlinarith
  have e3 : (y - (1 - 2 * t + 6 * t ^ 2)) * (y + (1 - 2 * t + 6 * t ^ 2)) =
      -(y ^ 2 * (t ^ 3 * (40 - 60 * t + 144 * t ^ 2))) := by
    linear_combination (1 - 2 * t + 6 * t ^ 2) ^ 2 * ey
  have hc : 0 ≤ 40 - 60 * t + 144 * t ^ 2 := by nlinarith
  have hc' : 40 - 60 * t + 144 * t ^ 2 ≤ 50 := by nlinarith
  have h4 : |y - (1 - 2 * t + 6 * t ^ 2)| * (1 / 2) ≤ t ^ 3 * 50 := by
    calc _ ≤ |y - (1 - 2 * t + 6 * t ^ 2)| * |y + (1 - 2 * t + 6 * t ^ 2)| := by
          gcongr
          rw [abs_of_pos (by linarith)]
          linarith
      _ = y ^ 2 * (t ^ 3 * (40 - 60 * t + 144 * t ^ 2)) := by
          rw [← abs_mul, e3, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ 1 * (t ^ 3 * 50) :=
          mul_le_mul hy1 (mul_le_mul_of_nonneg_left hc' (by positivity)) (by positivity) one_pos.le
      _ = _ := one_mul _
  linarith

/-! ### Integration from infinity -/

theorem log_div_cube_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => log x / x ^ 3) ((1 - 3 * log x) / x ^ 4) x := by
  refine ((hasDerivAt_log hx.ne').div (hasDerivAt_pow 3 x) (pow_pos hx 3).ne').congr_deriv ?_
  field_simp
  push_cast
  ring

theorem log_div_cube_tendsto : Tendsto (fun x : ℝ => log x / x ^ 3) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (r := 3) (by norm_num)).tendsto_div_nhds_zero

/-- One side of `primitive_decay`. -/
theorem primitive_ge {D δ : ℝ → ℝ} {C x₀ : ℝ} (hx₀ : 0 < x₀) (hC : 0 ≤ C)
    (hl : ∀ x, x₀ ≤ x → 1 ≤ log x) (hd : ∀ x, x₀ ≤ x → HasDerivAt D (δ x) x)
    (hb : ∀ x, x₀ ≤ x → |δ x| ≤ C * (log x / x ^ 4)) (h0 : Tendsto D atTop (𝓝 0)) {x : ℝ}
    (hx : x₀ ≤ x) : -(C * (log x / x ^ 3)) ≤ D x := by
  have hG : ∀ y, x₀ ≤ y → HasDerivAt (fun y => D y + C * (log y / y ^ 3))
      (δ y + C * ((1 - 3 * log y) / y ^ 4)) y := fun y hy =>
    (hd y hy).add ((log_div_cube_deriv (hx₀.trans_le hy)).const_mul C)
  have hanti : AntitoneOn (fun y => D y + C * (log y / y ^ 3)) (Ici x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      (fun y hy => (hG y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hG y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have hy' : x₀ ≤ y := interior_subset hy
    have hy0 := hx₀.trans_le hy'
    rw [(hG y hy').deriv]
    have h1 := (le_abs_self _).trans (hb y hy')
    have h2 : C * (log y / y ^ 4) + C * ((1 - 3 * log y) / y ^ 4) =
        -(C * ((2 * log y - 1) / y ^ 4)) := by ring
    have h3 : 0 ≤ C * ((2 * log y - 1) / y ^ 4) :=
      mul_nonneg hC (div_nonneg (by linarith [hl y hy']) (by positivity))
    linarith
  have hlim : Tendsto (fun y => D y + C * (log y / y ^ 3)) atTop (𝓝 0) := by
    simpa using h0.add (log_div_cube_tendsto.const_mul C)
  have h := le_of_tendsto hlim (b := D x + C * (log x / x ^ 3)) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hanti hx (hx.trans hy) hy)
  linarith

/-- **A function that tends to `0` is estimated by its derivative.** -/
theorem primitive_decay {D δ : ℝ → ℝ} (hd : ∀ᶠ x in atTop, HasDerivAt D (δ x) x)
    (hb : δ =O[atTop] fun x => log x / x ^ 4) (h0 : Tendsto D atTop (𝓝 0)) :
    D =O[atTop] fun x => log x / x ^ 3 := by
  obtain ⟨C, hC, hb⟩ := hb.exists_pos
  obtain ⟨x₀, h⟩ := eventually_atTop.1 ((hd.and hb.bound).and (log_big.and (eventually_gt_atTop 0)))
  have hx₀ := (h x₀ le_rfl).2.2
  have hb' : ∀ x, x₀ ≤ x → |δ x| ≤ C * (log x / x ^ 4) := fun x hx => by
    have h1 := (h x hx).1.2
    have h2 := (h x hx).2
    have h3 : 0 ≤ log x / x ^ 4 := div_nonneg (by linarith) (by positivity)
    rwa [norm_eq_abs, norm_eq_abs, abs_of_nonneg h3] at h1
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have h2 := (h x hx).2
  have h3 : 0 ≤ log x / x ^ 3 := div_nonneg (by linarith) (pow_pos h2.2 3).le
  have h4 := primitive_ge hx₀ hC.le (fun x hx => (h x hx).2.1) (fun x hx => (h x hx).1.1) hb' h0 hx
  have h5 := primitive_ge (D := fun x => -D x) (δ := fun x => -δ x) hx₀ hC.le
    (fun x hx => (h x hx).2.1) (fun x hx => (h x hx).1.1.neg)
    (fun x hx => by rw [abs_neg]; exact hb' x hx) (by simpa using h0.neg) hx
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg h3]
  exact abs_le.2 ⟨h4, by linarith⟩

end

end QED.FourLoop.DressedLoop.Num.Expand

end
