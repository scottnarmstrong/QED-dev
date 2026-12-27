/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.NumBoundTail

/-!
# Group I(c), decimals: the outer integrands

For `0 ≤ K ≤ κ` and `L > 0` each of the fourteen integrands of `NumBoundDefs` is bounded by a
constant times `(1 + L) ^ (-3 / 2)`; the constant depends on `κ` only, and contains the factor `K`
wherever `N`, `F` or `A` occurs (`bound_e`, ..., `bound_sg`). Hence the integrands are integrable
on `(0, ∞)` (`integrable_e`, ..., `integrable_sg`), and `outer_le` bounds each outer function by
twice the constant. For `xx` one needs `0 < K`, since `loopJ 0 = 0` in Lean.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L κ : ℝ}

/-! ### The weight -/

/-- The weight `(1 + L) ^ (-3 / 4)`. -/
def half (L : ℝ) : ℝ := (1 + L) ^ (-(3 / 4) : ℝ)

theorem half_pos' (hL : 0 < L) : 0 < half L := rpow_pos_of_pos (by linarith) _

theorem half_sq (hL : 0 < L) : half L * half L = (1 + L) ^ (-(3 / 2) : ℝ) := by
  rw [half, ← rpow_add (by linarith)]
  norm_num

theorem half_le_one (hL : 0 < L) : half L ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

theorem inv_le_half (hL : 0 < L) : 1 / (L + 4) ≤ half L := by
  have h : 1 / (1 + L) ≤ half L := by
    rw [half, one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans h

theorem log_le_half (hL : 0 < L) : (1 + log (1 + L)) / (1 + L) ≤ 5 * half L := by
  have h0 : 0 < 1 + L := by linarith
  have h1 : log (1 + L) ≤ (1 + L) ^ (1 / 4 : ℝ) / (1 / 4) := log_le_rpow_div h0.le (by norm_num)
  have h2 : 1 ≤ (1 + L) ^ (1 / 4 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have h3 : half L = (1 + L) ^ (1 / 4 : ℝ) / (1 + L) := by
    rw [half, ← rpow_sub_one h0.ne']
    norm_num
  rw [h3, mul_div_assoc']
  gcongr
  linarith

theorem loopJ_le_half (hL : 0 < L) : loopJ L ≤ 30 * half L := by
  calc loopJ L ≤ 6 * ((1 + log (1 + L)) / (1 + L)) := (loopJ_le hL).trans_eq (by ring)
    _ ≤ 6 * (5 * half L) := by
      gcongr
      exact log_le_half hL
    _ = _ := by ring

theorem weight_facts : IntegrableOn (fun L : ℝ => (1 + L) ^ (-(3 / 2) : ℝ)) (Ioi 0) ∧
    ∫ L in Ioi (0 : ℝ), (1 + L) ^ (-(3 / 2) : ℝ) = 2 := by
  have hd : ∀ L ∈ Ici (0 : ℝ), HasDerivAt (fun L : ℝ => -2 * (1 + L) ^ (-(1 / 2) : ℝ))
      ((1 + L) ^ (-(3 / 2) : ℝ)) L := by
    intro L hL
    have h0 : 0 < 1 + L := by
      have : (0 : ℝ) ≤ L := hL
      linarith
    have h1 : HasDerivAt (fun L : ℝ => 1 + L) 1 L := (hasDerivAt_id L).const_add 1
    refine ((h1.rpow_const (p := -(1 / 2)) (Or.inl h0.ne')).const_mul (-2)).congr_deriv ?_
    norm_num
    ring
  have ht : Tendsto (fun L : ℝ => -2 * (1 + L) ^ (-(1 / 2) : ℝ)) atTop (𝓝 (-2 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul _
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun L hL => by
    have : (0 : ℝ) < L := hL
    exact rpow_nonneg (by linarith) _) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  norm_num

/-- Integrability on `(0, ∞)` from continuity and the weight. -/
theorem integrable_of_weight {g : ℝ → ℝ} {C : ℝ} (hg : ContinuousOn g (Ioi 0))
    (h : ∀ L, 0 < L → |g L| ≤ C * (1 + L) ^ (-(3 / 2) : ℝ)) : IntegrableOn g (Ioi 0) :=
  (weight_facts.1.const_mul C).mono' (hg.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h))

/-- **An outer function is at most twice the constant of its integrand.** -/
theorem outer_le {g : ℝ → ℝ} {C : ℝ}
    (h : ∀ L, 0 < L → |g L| ≤ C * (1 + L) ^ (-(3 / 2) : ℝ)) :
    |∫ L in Ioi (0 : ℝ), g L| ≤ 2 * C := by
  refine (norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0)) (f := g)
    (weight_facts.1.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h))).trans ?_
  rw [integral_const_mul, weight_facts.2]
  exact le_of_eq (by ring)

/-! ### The inner functions in terms of the weight -/

theorem E_half (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    0 ≤ funE K L ∧ funE K L ≤ 15 * ratio κ * half L := by
  have ha := ratio_pos hK
  have hj := loopJ_pos hL
  refine ⟨(funE_bound hK hL).1, (funE_bound hK hL).2.trans ?_⟩
  calc _ ≤ ratio κ / 2 * (30 * half L) := by
        have := ratio_mono h
        have := loopJ_le_half hL
        have := ha.trans_le (ratio_mono h)
        gcongr
    _ = _ := by ring

/-- `N` is at most `L / (4 + L)` times the weight. -/
theorem N_half' (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    0 ≤ funN K L ∧ funN K L ≤ 60 * ratio κ * K * half L * (L / (L + 4)) := by
  have ha := ratio_pos hK
  have hj := loopJ_pos hL
  refine ⟨(funN_bound hK hL).1, (funN_bound hK hL).2.trans ?_⟩
  calc _ ≤ 2 * ratio κ * K * (L / (4 + L)) * (30 * half L) := by
        have := ratio_mono h
        have := loopJ_le_half hL
        have := ha.trans_le (ratio_mono h)
        gcongr
    _ = _ := by rw [add_comm 4 L]; ring

theorem N_half (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    0 ≤ funN K L ∧ funN K L ≤ 60 * ratio κ * K * half L := by
  have ha := ratio_pos (hK.trans h)
  have hh := half_pos' hL
  refine ⟨(funN_bound hK hL).1, (N_half' hK h hL).2.trans ?_⟩
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))

theorem F_half (hK : 0 ≤ K) (hL : 0 < L) :
    0 ≤ funF K L ∧ funF K L ≤ 60 * K * half L * L := by
  refine ⟨(funF_bound hK hL).1, (funF_bound hK hL).2.trans ?_⟩
  calc _ ≤ 2 * K * L * (30 * half L) := by
        have := loopJ_le_half hL
        gcongr
    _ = _ := by ring

theorem Q_half (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    0 ≤ funQ K L ∧ funQ K L ≤ 5 / 2 * ratio κ ^ 3 / (L + 4) ^ 2 := by
  have ha := ratio_pos hK
  refine ⟨(funQ_bound hK hL).1, (funQ_bound hK hL).2.trans ?_⟩
  have := ratio_mono h
  rw [add_comm 4 L]
  gcongr

theorem A_half (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    0 ≤ funA K L ∧ funA K L ≤ 45 * ratio κ ^ 2 * K * half L := by
  have ha := ratio_pos hK
  refine ⟨(funA_bound hK hL).1, (funA_bound hK hL).2.trans ?_⟩
  have h1 := log_le_half hL
  have h2 := ratio_mono h
  have h3 : 0 ≤ log (1 + L) := log_nonneg (by linarith)
  calc _ ≤ 9 * ratio κ ^ 2 * K * (5 * half L) := by gcongr
    _ = _ := by ring

/-- A product of two factors below multiples of `half L`. -/
theorem prod_half {x y a b : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a * half L)
    (hyb : y ≤ b * half L) : |x * y| ≤ a * b * (1 + L) ^ (-(3 / 2) : ℝ) := by
  rw [abs_of_nonneg (mul_nonneg hx hy), ← half_sq hL]
  calc x * y ≤ a * half L * (b * half L) := mul_le_mul hxa hyb hy (hx.trans hxa)
    _ = _ := by ring

theorem inv_half (hL : 0 < L) : 1 / (L + 4) ≤ 1 * half L := by
  rw [one_mul]
  exact inv_le_half hL

/-- Division by `L + 4` does not increase the absolute value. -/
theorem div_le_bound {x C : ℝ} (hL : 0 < L) (h : |x| ≤ C) : |x / (L + 4)| ≤ C := by
  rw [abs_div, abs_of_pos (by linarith : 0 < L + 4)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans h

/-! ### The fourteen integrands -/

theorem bound_e (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funE K L / (L + 4)| ≤ 15 * ratio κ * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have := prod_half hL (E_half hK h hL).1 (by positivity) (E_half hK h hL).2 (inv_half hL)
  rwa [mul_one_div, mul_one] at this

theorem bound_n1 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funN K L / (L + 4)| ≤ 60 * ratio κ * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have := prod_half hL (N_half hK h hL).1 (by positivity) (N_half hK h hL).2 (inv_half hL)
  rwa [mul_one_div, mul_one] at this

theorem bound_n2 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funN K L / (L + 4) ^ 2| ≤ 60 * ratio κ * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have := div_le_bound hL (bound_n1 hK h hL)
  rwa [div_div, ← pow_two] at this

theorem bound_nl (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funN K L / L| ≤ 60 * ratio κ * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have ha := ratio_pos (hK.trans h)
  have hh := half_pos' hL
  obtain ⟨h0, h1⟩ := N_half' hK h hL
  rw [abs_of_nonneg (by positivity), ← half_sq hL]
  calc _ ≤ 60 * ratio κ * K * half L * (L / (L + 4)) / L := by gcongr
    _ = 60 * ratio κ * K * half L * (1 / (L + 4)) := by field_simp
    _ ≤ 60 * ratio κ * K * half L * half L := by
      gcongr
      exact inv_le_half hL
    _ = _ := by ring

theorem bound_u0 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funE K L * loopJ L| ≤ 450 * ratio κ * (1 + L) ^ (-(3 / 2) : ℝ) := by
  refine (prod_half hL (E_half hK h hL).1 (loopJ_pos hL).le (E_half hK h hL).2
    (loopJ_le_half hL)).trans_eq ?_
  ring

theorem bound_u1 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funE K L * loopJ L / (L + 4)| ≤ 450 * ratio κ * (1 + L) ^ (-(3 / 2) : ℝ) :=
  div_le_bound hL (bound_u0 hK h hL)

theorem bound_v0 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funN K L * loopJ L| ≤ 1800 * ratio κ * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  refine (prod_half hL (N_half hK h hL).1 (loopJ_pos hL).le (N_half hK h hL).2
    (loopJ_le_half hL)).trans_eq ?_
  ring

theorem bound_v1 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funN K L * loopJ L / (L + 4)| ≤ 1800 * ratio κ * K * (1 + L) ^ (-(3 / 2) : ℝ) :=
  div_le_bound hL (bound_v0 hK h hL)

theorem bound_f (hK : 0 ≤ K) (hL : 0 < L) :
    |funF K L * loopJ L / (L + 4)| ≤ 1800 * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have hh := half_pos' hL
  obtain ⟨h0, h1⟩ := F_half hK hL
  have h2 : funF K L / (L + 4) ≤ 60 * K * half L := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    gcongr
    linarith
  have := prod_half hL (div_nonneg h0 (by linarith)) (loopJ_pos hL).le h2 (loopJ_le_half hL)
  rw [div_mul_eq_mul_div] at this
  exact this.trans_eq (by ring)

theorem bound_ql (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funQ K L * loopJ L * L| ≤ 75 * ratio κ ^ 3 * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have ha := ratio_pos (hK.trans h)
  obtain ⟨h0, h1⟩ := Q_half hK h hL
  have h2 : funQ K L * L ≤ 5 / 2 * ratio κ ^ 3 * half L := by
    calc _ ≤ 5 / 2 * ratio κ ^ 3 / (L + 4) ^ 2 * (L + 4) := by
          gcongr
          linarith
      _ = 5 / 2 * ratio κ ^ 3 * (1 / (L + 4)) := by field_simp
      _ ≤ _ := by
          gcongr
          exact inv_le_half hL
  have := prod_half hL (mul_nonneg h0 hL.le) (loopJ_pos hL).le h2 (loopJ_le_half hL)
  rw [mul_right_comm] at this
  exact this.trans_eq (by ring)

theorem bound_q0 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funQ K L * loopJ L| ≤ 75 * ratio κ ^ 3 * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have ha := ratio_pos (hK.trans h)
  obtain ⟨h0, h1⟩ := Q_half hK h hL
  have h2 : funQ K L ≤ 5 / 2 * ratio κ ^ 3 * half L := by
    calc _ ≤ 5 / 2 * ratio κ ^ 3 / (L + 4) ^ 2 := h1
      _ ≤ 5 / 2 * ratio κ ^ 3 / (L + 4) := by
          gcongr
          exact le_self_pow₀ (by linarith) (by norm_num)
      _ = 5 / 2 * ratio κ ^ 3 * (1 / (L + 4)) := by ring
      _ ≤ _ := by
          gcongr
          exact inv_le_half hL
  exact (prod_half hL h0 (loopJ_pos hL).le h2 (loopJ_le_half hL)).trans_eq (by ring)

theorem bound_xx (hK : 0 < K) (h : K ≤ κ) (hL : 0 < L) :
    |(funQ K L * L ^ 2 - loopJ K / 2) * loopJ L| ≤
      900 * tailConst κ * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have hj := loopJ_pos hL
  have hc := tailConst_pos (hK.le.trans h)
  have h1 : |funQ K L * L ^ 2 - loopJ K / 2| ≤ tailConst κ * 30 * half L := by
    calc _ ≤ tailConst K * loopJ L := funQ_sub hK hL
      _ ≤ tailConst κ * (30 * half L) := by
        have := tailConst_mono hK.le h
        have := loopJ_le_half hL
        gcongr
      _ = _ := by ring
  have := prod_half hL (abs_nonneg _) hj.le h1 (loopJ_le_half hL)
  rw [abs_mul, abs_abs, ← abs_mul] at this
  exact this.trans_eq (by ring)

theorem bound_b0 (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funA K L * loopJ L| ≤ 1350 * ratio κ ^ 2 * K * (1 + L) ^ (-(3 / 2) : ℝ) :=
  (prod_half hL (A_half hK h hL).1 (loopJ_pos hL).le (A_half hK h hL).2
    (loopJ_le_half hL)).trans_eq (by ring)

theorem bound_sg (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funA K L * (1 + loopJ L) / (L + 4)| ≤
      90 * ratio κ ^ 2 * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have h1 := loopJ_pos hL
  have h2 := loopJ_le_one hL
  have h3 : (1 + loopJ L) / (L + 4) ≤ 2 * half L := by
    calc _ ≤ 2 / (L + 4) := by gcongr; linarith
      _ = 2 * (1 / (L + 4)) := by ring
      _ ≤ _ := by
        gcongr
        exact inv_le_half hL
  have := prod_half hL (A_half hK h hL).1 (by positivity) (A_half hK h hL).2 h3
  rw [mul_div_assoc'] at this
  exact this.trans_eq (by ring)

/-- The difference `E - J(L) / 2`; it has the factor `K`. -/
theorem bound_zero (hK : 0 ≤ K) (h : K ≤ κ) (hL : 0 < L) :
    |funE K L - loopJ L / 2| ≤
      15 * ratio κ * (2 + κ / 4) * K * (1 + L) ^ (-(3 / 2) : ℝ) := by
  have ha := ratio_pos hK
  have hb := ratio_mono h
  have hκ := hK.trans h
  have hj := loopJ_pos hL
  have hc := ha.trans_le hb
  have hw : 0 ≤ (1 + L) ^ (-(3 / 2) : ℝ) := rpow_nonneg (by linarith) _
  have h1 : loopJ L / (4 + L) ≤ 30 * (1 + L) ^ (-(3 / 2) : ℝ) := by
    have := prod_half hL hj.le (by positivity) (loopJ_le_half hL) (inv_half hL)
    rw [mul_one_div, mul_one, add_comm L 4] at this
    exact (le_abs_self _).trans this
  calc _ ≤ ratio K * K * (2 + K / 4) / 2 * (loopJ L / (4 + L)) := funE_sub hK hL
    _ ≤ ratio κ * K * (2 + κ / 4) / 2 * (30 * (1 + L) ^ (-(3 / 2) : ℝ)) := by gcongr
    _ = _ := by ring

/-! ### Continuity in `L` and integrability -/

/-- A function continuous on the quadrant is continuous in `L > 0`. -/
theorem slice {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) quadrant)
    (hK : 0 ≤ K) : ContinuousOn (f K) (Ioi 0) :=
  hf.comp (f := fun L : ℝ => (K, L)) (by fun_prop) fun _ hL => ⟨hK, le_of_lt hL⟩

theorem add_four_ne : ∀ L ∈ Ioi (0 : ℝ), L + 4 ≠ 0 := fun L hL => by
  have : (0 : ℝ) < L := hL
  positivity

theorem cont_four : ContinuousOn (fun L : ℝ => L + 4) (Ioi 0) := by fun_prop

theorem integrable_e (hK : 0 ≤ K) : IntegrableOn (fun L => funE K L / (L + 4)) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funE hK).div cont_four add_four_ne)
    fun _ hL => bound_e hK le_rfl hL

theorem integrable_zero (hK : 0 ≤ K) :
    IntegrableOn (fun L => funE K L - loopJ L / 2) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funE hK).sub (continuousOn_loopJ.div_const _))
    fun _ hL => bound_zero hK le_rfl hL

theorem integrable_n2 (hK : 0 ≤ K) : IntegrableOn (fun L => funN K L / (L + 4) ^ 2) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funN hK).div (cont_four.pow 2)
    fun L hL => pow_ne_zero 2 (add_four_ne L hL)) fun _ hL => bound_n2 hK le_rfl hL

theorem integrable_n1 (hK : 0 ≤ K) : IntegrableOn (fun L => funN K L / (L + 4)) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funN hK).div cont_four add_four_ne)
    fun _ hL => bound_n1 hK le_rfl hL

theorem integrable_nl (hK : 0 ≤ K) : IntegrableOn (fun L => funN K L / L) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funN hK).div continuousOn_id fun _ hL => ne_of_gt hL)
    fun _ hL => bound_nl hK le_rfl hL

theorem integrable_u0 (hK : 0 ≤ K) : IntegrableOn (fun L => funE K L * loopJ L) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funE hK).mul continuousOn_loopJ)
    fun _ hL => bound_u0 hK le_rfl hL

theorem integrable_u1 (hK : 0 ≤ K) :
    IntegrableOn (fun L => funE K L * loopJ L / (L + 4)) (Ioi 0) :=
  integrable_of_weight (((slice continuousOn_funE hK).mul continuousOn_loopJ).div cont_four
    add_four_ne) fun _ hL => bound_u1 hK le_rfl hL

theorem integrable_v0 (hK : 0 ≤ K) : IntegrableOn (fun L => funN K L * loopJ L) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funN hK).mul continuousOn_loopJ)
    fun _ hL => bound_v0 hK le_rfl hL

theorem integrable_v1 (hK : 0 ≤ K) :
    IntegrableOn (fun L => funN K L * loopJ L / (L + 4)) (Ioi 0) :=
  integrable_of_weight (((slice continuousOn_funN hK).mul continuousOn_loopJ).div cont_four
    add_four_ne) fun _ hL => bound_v1 hK le_rfl hL

theorem integrable_f (hK : 0 ≤ K) :
    IntegrableOn (fun L => funF K L * loopJ L / (L + 4)) (Ioi 0) :=
  integrable_of_weight (((slice continuousOn_funF hK).mul continuousOn_loopJ).div cont_four
    add_four_ne) fun _ hL => bound_f hK hL

theorem integrable_ql (hK : 0 ≤ K) : IntegrableOn (fun L => funQ K L * loopJ L * L) (Ioi 0) :=
  integrable_of_weight (((slice continuousOn_funQ hK).mul continuousOn_loopJ).mul continuousOn_id)
    fun _ hL => bound_ql hK le_rfl hL

theorem integrable_xx (hK : 0 < K) :
    IntegrableOn (fun L => (funQ K L * L ^ 2 - loopJ K / 2) * loopJ L) (Ioi 0) :=
  integrable_of_weight ((((slice continuousOn_funQ hK.le).mul (continuousOn_id.pow 2)).sub
    continuousOn_const).mul continuousOn_loopJ) fun _ hL => bound_xx hK le_rfl hL

theorem integrable_q0 (hK : 0 ≤ K) : IntegrableOn (fun L => funQ K L * loopJ L) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funQ hK).mul continuousOn_loopJ)
    fun _ hL => bound_q0 hK le_rfl hL

theorem integrable_b0 (hK : 0 ≤ K) : IntegrableOn (fun L => funA K L * loopJ L) (Ioi 0) :=
  integrable_of_weight ((slice continuousOn_funA hK).mul continuousOn_loopJ)
    fun _ hL => bound_b0 hK le_rfl hL

theorem integrable_sg (hK : 0 ≤ K) :
    IntegrableOn (fun L => funA K L * (1 + loopJ L) / (L + 4)) (Ioi 0) :=
  integrable_of_weight (((slice continuousOn_funA hK).mul
    (continuousOn_const.add continuousOn_loopJ)).div cont_four add_four_ne)
    fun _ hL => bound_sg hK le_rfl hL

end

end QED.FourLoop.DressedLoop.Num.Bound

end
