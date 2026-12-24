/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Image
public import QED.Polylog.FinitePartEval
public import QED.Polylog.WordExpansionClass
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Words in five letters as functions of `g`, with `y = g / (1 + g)`

The substitution `y = g / (1 + g)` maps `(0, ∞)` to `(0, 1)`, with `1 - y = 1 / (1 + g)` and
`dg / g = dy / (y (1 - y))`. As functions of `g` the words `hpl4 w y` have logarithmic expansions at
`0` and at `∞`. Since `log (1 - y) = -log (1 + g)`, the constant term at `∞` is the value of the
word at `y = 1` with the regularization `H(1; 1) = 0`; it is called `hpl4Reg w`.

## Main results

* `QED.Polylog.HPL4.wexpE_hpl4`: the words are in the class of expansions at both ends.
* `QED.Polylog.HPL4.hpl4Reg_spec`, `QED.Polylog.HPL4.hpl4Reg_eq_one`: the regularized value, which
  is `hpl4 w 1` for a word that does not start with `1`.
* `QED.Polylog.HPL4.hpl4Reg_mul`: the regularized values satisfy the shuffle product.
* `QED.Polylog.HPL4.hasFP_hpl4`: `hpl4Reg (d :: w)` is the finite part over `g` of the form
  `f_d(y) hpl4 w y dy`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog

/-- A continuous function that tends to `a` at `-∞` and to `b` at `∞`, at the rates of the logistic
function, is in the class of expansions. -/
theorem wexpE_of_logistic {φ : ℝ → ℝ} (hc : Continuous φ) {a b C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ X, |φ X - a| ≤ C * (exp X / (1 + exp X)))
    (h1 : ∀ X, |φ X - b| ≤ C * (1 + exp X)⁻¹) : WexpE φ := by
  have hp (q : ℝ) : WexpPoly 0 fun _ _ => q := by
    simpa using WexpPoly.mono (a := 0) 0 (fun _ => q) measurable_const |q| fun Y _ => by simp
  refine ⟨hc.measurable.comp measurable_fst, fun _ _ => hc, ⟨_, hp a, 1, one_pos, ?_⟩,
    ⟨_, hp b, 1, one_pos, ?_⟩⟩
  · refine fun ε h2 h3 => ⟨C, hC, fun X Y _ => (h0 X).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    have he := exp_pos X
    rw [zero_mul, add_zero, one_mul]
    rcases le_total 0 X with hX | hX
    · exact ((div_le_one (by positivity)).2 (by linarith)).trans (one_le_exp (by positivity))
    · exact (div_le_self he.le (by linarith)).trans (exp_le_exp.2 (by nlinarith))
  · refine fun ε h2 h3 => ⟨C, hC, fun X Y _ => (h1 X).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    have he := exp_pos X
    rw [zero_mul, add_zero]
    rcases le_total 0 X with hX | hX
    · refine (inv_anti₀ he (by linarith)).trans ?_
      rw [← exp_neg]
      exact exp_le_exp.2 (by nlinarith)
    · exact (inv_le_one_of_one_le₀ (by linarith)).trans (one_le_exp (by nlinarith))

/-- A function of the class has a finite logarithmic expansion at `∞`. -/
theorem WexpE.reg_atTop {h : ℝ → ℝ} (hh : WexpE h) :
    ∃ c, MwordReg atTop (fun x => h (log x)) c := by
  obtain ⟨-, Q, -, e, he, k⟩ := hh.expansion
  obtain ⟨C, -, k⟩ := k (e / 2) (half_pos he) (half_lt_self he)
  refine ⟨_, Q, rfl, mword_remainder_atTop (δ := e / 2) (A := C) (half_pos he) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  refine (k (log x) 0 le_rfl).trans (le_of_eq ?_)
  rw [rpow_def_of_pos hx]
  ring_nf

/-- A function of the class, in the coordinate `x = exp X`, is of class E. -/
theorem WexpE.classE {h : ℝ → ℝ} (hh : WexpE h) : ClassE fun x => h (log x) := by
  obtain ⟨P, Q, ⟨e, he, k⟩, e', he', k'⟩ := hh.expansion
  obtain ⟨C, hC, k⟩ := k (e / 2) (half_pos he) (half_lt_self he)
  obtain ⟨C', hC', k'⟩ := k' (e' / 2) (half_pos he') (half_lt_self he')
  have hc : Continuous h := WexpFam.cont hh 0 le_rfl
  refine classE_iff.2 ⟨by simpa using hc.aestronglyMeasurable, min (e / 2) (e' / 2),
    lt_min (half_pos he) (half_pos he'), max C C', P, Q, fun s => ?_⟩
  simp only [log_exp]
  have hm1 := min_le_left (e / 2) (e' / 2)
  have hm2 := min_le_right (e / 2) (e' / 2)
  by_cases hs : s < 0
  · rw [logTailR, ite_eq_left hs]
    refine (k s 0 le_rfl).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (hC.trans (le_max_left _ _)))
    rw [abs_of_neg hs]
    nlinarith
  · rw [logTailR, ite_eq_right hs]
    refine (k' s 0 le_rfl).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (hC.trans (le_max_left _ _)))
    rw [abs_of_nonneg (not_lt.1 hs)]
    nlinarith [not_lt.1 hs]

namespace HPL4

open Letter4

/-! ### The substitution -/

/-- `y = g / (1 + g)`. -/
noncomputable def gy (g : ℝ) : ℝ := g / (1 + g)

theorem gy_mem {g : ℝ} (hg : 0 < g) : gy g ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hg (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem one_sub_gy {g : ℝ} (hg : 0 < g) : 1 - gy g = (1 + g)⁻¹ := by
  have : 1 + g ≠ 0 := by positivity
  rw [gy]
  field_simp
  ring

theorem hasDerivAt_gy {g : ℝ} (hg : 0 < g) : HasDerivAt gy (gy g * (1 - gy g) / g) g := by
  have h1 : 1 + g ≠ 0 := by positivity
  have h := (hasDerivAt_id' g).div ((hasDerivAt_const g (1 : ℝ)).add (hasDerivAt_id' g)) h1
  refine h.congr_deriv ?_
  rw [one_sub_gy hg, gy]
  simp only [Pi.add_apply]
  field_simp
  ring

/-- The kernel of a letter for the measure `dg / g`. -/
noncomputable def gKernel (d : Letter4) (g : ℝ) : ℝ := gy g * (1 - gy g) * d.kernel (gy g)

theorem hasDerivAt_hpl4_gy (d : Letter4) (w : List Letter4) {g : ℝ} (hg : 0 < g) :
    HasDerivAt (fun g => hpl4 (d :: w) (gy g)) (gKernel d g * hpl4 w (gy g) / g) g := by
  have h : HasDerivAt (fun g => hpl4 (d :: w) (gy g)) _ g :=
    HasDerivAt.comp (h₂ := hpl4 (d :: w)) (h := gy) g (hpl4_hasDerivAt d w (gy_mem hg))
      (hasDerivAt_gy hg)
  refine h.congr_deriv ?_
  rw [gKernel]
  ring

/-! ### Class membership -/

theorem continuous_gy_exp : Continuous fun X => gy (exp X) := by
  unfold gy
  exact continuous_exp.div (continuous_const.add continuous_exp) fun X => by positivity

theorem wexpE_gy_comp {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioo 0 1)) {a b C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ y ∈ Ioo (0 : ℝ) 1, |φ y - a| ≤ C * y)
    (h1 : ∀ y ∈ Ioo (0 : ℝ) 1, |φ y - b| ≤ C * (1 - y)) : WexpE fun X => φ (gy (exp X)) := by
  refine wexpE_of_logistic (b := b) (hc.comp_continuous continuous_gy_exp fun X => gy_mem (exp_pos X)) hC
    (fun X => h0 _ (gy_mem (exp_pos X))) fun X => ?_
  rw [← one_sub_gy (exp_pos X)]
  exact h1 _ (gy_mem (exp_pos X))

theorem wexpE_gy : WexpE fun X => gy (exp X) :=
  wexpE_gy_comp (φ := fun y => y) (a := 0) (b := 1) continuousOn_id zero_le_one
    (fun y hy => by rw [sub_zero, one_mul, abs_of_pos hy.1])
    fun y hy => by rw [one_mul, abs_sub_comm, abs_of_pos (sub_pos.2 hy.2)]

theorem wexpE_one_sub_gy : WexpE fun X => 1 - gy (exp X) :=
  wexpE_gy_comp (φ := fun y => 1 - y) (a := 1) (b := 0) (by fun_prop) zero_le_one
    (fun y hy => by rw [one_mul, sub_sub_cancel_left, abs_neg, abs_of_pos hy.1])
    fun y hy => by rw [one_mul, sub_zero, abs_of_pos (sub_pos.2 hy.2)]

theorem wexpE_inv_one_add : WexpE fun X => (1 + gy (exp X))⁻¹ := by
  refine wexpE_gy_comp (φ := fun y => (1 + y)⁻¹) (a := 1) (b := 1 / 2) (C := 1) ?_ zero_le_one
    (fun y hy => ?_) fun y hy => ?_
  · exact (continuousOn_const.add continuousOn_id).inv₀ fun y hy =>
      (by linarith [hy.1] : (0 : ℝ) < 1 + y).ne'
  · have := hy.1
    rw [show (1 + y)⁻¹ - 1 = -(y / (1 + y)) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity), one_mul]
    exact div_le_self hy.1.le (by linarith)
  · have h1 := hy.1
    have h2 := sub_pos.2 hy.2
    rw [show (1 + y)⁻¹ - 1 / 2 = (1 - y) / (2 * (1 + y)) by field_simp; ring,
      abs_of_pos (by positivity), one_mul]
    exact div_le_self h2.le (by linarith)

theorem wexpE_inv_one_add_sq : WexpE fun X => (1 + gy (exp X) ^ 2)⁻¹ := by
  refine wexpE_gy_comp (φ := fun y => (1 + y ^ 2)⁻¹) (a := 1) (b := 1 / 2) (C := 1) ?_ zero_le_one
    (fun y hy => ?_) fun y hy => ?_
  · exact (continuousOn_const.add (continuousOn_id.pow 2)).inv₀ fun y _ =>
      (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
  · have h1 := hy.1
    rw [show (1 + y ^ 2)⁻¹ - 1 = -(y ^ 2 / (1 + y ^ 2)) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity), one_mul]
    exact (div_le_self (by positivity) (by nlinarith)).trans (by nlinarith [hy.2])
  · have h1 := hy.1
    have h2 := sub_pos.2 hy.2
    rw [show (1 + y ^ 2)⁻¹ - 1 / 2 = (1 - y) * ((1 + y) / (2 * (1 + y ^ 2))) by field_simp; ring,
      abs_of_pos (by positivity), one_mul]
    refine mul_le_of_le_one_right h2.le ((div_le_one (by positivity)).2 ?_)
    nlinarith [sq_nonneg (y - 1)]

theorem wexpE_gKernel (d : Letter4) : WexpE fun X => gKernel d (exp X) := by
  have hy (X : ℝ) := gy_mem (exp_pos X)
  cases d
  · convert wexpE_one_sub_gy using 2 with X
    rw [gKernel, kernel_zero]
    field_simp [(hy X).1.ne']
  · convert wexpE_gy using 2 with X
    rw [gKernel, kernel_one, mul_assoc, mul_inv_cancel₀ (sub_pos.2 (hy X).2).ne', mul_one]
  · exact (wexpE_gy.mul wexpE_one_sub_gy).mul wexpE_inv_one_add
  · exact (wexpE_gy.mul wexpE_one_sub_gy).mul wexpE_inv_one_add_sq
  · exact (wexpE_gy.mul wexpE_one_sub_gy).mul (wexpE_gy.mul wexpE_inv_one_add_sq)

/-- The regularized value at `g = 0` is `0` for a nonempty word. -/
theorem hpl4_gy_reg_zero (w : List Letter4) :
    MwordReg (𝓝[>] 0) (fun g => hpl4 w (gy g)) (if w = [] then 1 else 0) := by
  by_cases hz : MwordZeros zero w
  · have hl : MwordReg (𝓝[>] 0) (fun g => log (gy g)) 0 := by
      refine mwordReg_of_le_zero (A := 1) (g := log) one_pos ?_ (mwordReg_log _)
      filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
      rw [gy, log_div hg.ne' (by positivity), sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (log_nonneg (by linarith)), rpow_one, one_mul]
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + g)]
    have h := (hl.pow w.length).const_mul ((w.length.factorial : ℝ)⁻¹)
    have e : (w.length.factorial : ℝ)⁻¹ * 0 ^ w.length = if w = [] then 1 else 0 := by
      cases w <;> simp
    rw [e] at h
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [hpl4, mwordK_of_zeros hz]
    ring
  · have hne : w ≠ [] := by rintro rfl; exact hz (mwordZeros_nil _)
    rw [ite_eq_right hne]
    obtain ⟨C, hC, h⟩ := mwordK_local_bound (w := w) (fun a _ => good_kernel a)
      (by norm_num : (1 / 2 : ℝ) < 1) (ε := 1 / 4) (by norm_num) le_rfl
    refine mwordReg_of_le_zero (A := C) (g := fun _ => 0) (by norm_num : (0 : ℝ) < 1 / 4) ?_
      (mwordReg_const _ 0)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g hg
    have h1 : gy g ≤ g := div_le_self hg.1.le (by linarith [hg.1])
    rw [sub_zero]
    refine ((h _ ⟨(gy_mem hg.1).1, h1.trans hg.2.le⟩).2 hz).trans ?_
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (gy_mem hg.1).1.le h1 (by norm_num)) hC

/-- **The words have expansions at both ends** in the coordinate `X = log g`. -/
theorem wexpE_hpl4 : ∀ w : List Letter4, WexpE fun X => hpl4 w (gy (exp X))
  | [] => by simpa using WexpE.const 1
  | d :: w => by
    obtain ⟨H, h1, h2, h3⟩ := ((wexpE_gKernel d).mul (wexpE_hpl4 w)).prim
    convert h1 using 2 with X
    have h4 (B : ℝ) : ∀ y ∈ Ioo 0 B, HasDerivAt (fun x => H (log x))
        (gKernel d y * hpl4 w (gy y) / y) y := fun y hy => by
      have h := (h2 (log y)).comp y (hasDerivAt_log hy.1.ne')
      rwa [exp_log hy.1, ← div_eq_mul_inv] at h
    have h5 := mword_eq_of_deriv (B := exp X + 1) (fun y hy => hasDerivAt_hpl4_gy d w hy.1)
      (h4 _) (by simpa using hpl4_gy_reg_zero (d :: w)) h3 ⟨exp_pos X, by linarith⟩
    simpa using h5

theorem classE_hpl4 (w : List Letter4) : ClassE fun g => hpl4 w (gy g) :=
  (wexpE_hpl4 w).classE.congr fun x hx => by rw [exp_log hx]

theorem classE_gKernel (d : Letter4) : ClassE (gKernel d) :=
  (wexpE_gKernel d).classE.congr fun x hx => by rw [exp_log hx]

/-! ### The regularized value at `1` -/

theorem exists_hpl4_reg (w : List Letter4) : ∃ c, MwordReg atTop (fun g => hpl4 w (gy g)) c := by
  obtain ⟨c, h⟩ := (wexpE_hpl4 w).reg_atTop
  refine ⟨c, h.congr ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [exp_log hx]

/-- The regularized value of a word at `1`: the constant term of `hpl4 w (g / (1 + g))` as a
polynomial in `log g` at `∞`, equivalently in `log (1 - y)`. -/
noncomputable def hpl4Reg (w : List Letter4) : ℝ := (exists_hpl4_reg w).choose

theorem hpl4Reg_spec (w : List Letter4) : MwordReg atTop (fun g => hpl4 w (gy g)) (hpl4Reg w) :=
  (exists_hpl4_reg w).choose_spec

theorem tendsto_gy_atTop : Tendsto gy atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun g : ℝ => 1 - (1 + g)⁻¹) atTop (𝓝 (1 - 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with g hg
    rw [← one_sub_gy hg, sub_sub_cancel]
  · filter_upwards [eventually_gt_atTop 0] with g hg using (gy_mem hg).2

/-- The regularized value is the ordinary one for a word that does not start with `1`. -/
theorem hpl4Reg_eq_one {w : List Letter4} (hw : w.head? ≠ some one) : hpl4Reg w = hpl4 w 1 :=
  ((hpl4Reg_spec w).eq_of_tendsto_atTop
    ((tendsto_hpl4_of_head_ne_one hw).comp tendsto_gy_atTop)).symm

@[simp] theorem hpl4Reg_nil : hpl4Reg [] = 1 := by
  rw [hpl4Reg_eq_one (by simp), hpl4_nil]

theorem hpl4Reg_zero : hpl4Reg [zero] = 0 := by
  rw [hpl4Reg_eq_one (by simp), hpl4, mwordK_of_zeros (by simp)]
  simp

/-- `H(1; y) = log (1 + g)`. -/
theorem hpl4_one_gy {g : ℝ} (hg : 0 < g) : hpl4 [one] (gy g) = log (1 + g) := by
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => -log (1 - y))
      (one.kernel y * hpl4 [] y) y := by
    intro y hy
    have h := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).log
      (sub_pos.2 hy.2).ne').neg
    refine h.congr_deriv ?_
    rw [kernel_one, hpl4_nil]
    simp only [Pi.sub_apply]
    ring
  have h2 : Tendsto (fun y : ℝ => -log (1 - y)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun y : ℝ => -log (1 - y)) 0 :=
      ((continuousAt_const.sub continuousAt_id).log (by simp)).neg
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  rw [eq_hpl4_cons_of_hasDerivAt (by simp) h1 h2 _ (gy_mem hg), one_sub_gy hg, log_inv, neg_neg]

theorem mwordReg_log_one_add : MwordReg atTop (fun g => log (1 + g)) 0 := by
  have h : MwordReg atTop (fun g : ℝ => log (1 + g) - log g) 0 := by
    refine ⟨0, Polynomial.coeff_zero 0, fun n => ?_⟩
    simp only [Polynomial.eval_zero, sub_zero]
    refine mword_remainder_atTop (A := 1) (δ := 1) one_pos ?_ n
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← log_div (by positivity) hx.ne', abs_of_nonneg
      (log_nonneg ((one_le_div hx).2 (by linarith))), rpow_neg_one, one_mul]
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  simpa using h.add (mwordReg_log atTop)

theorem hpl4Reg_one : hpl4Reg [one] = 0 := by
  refine (hpl4Reg_spec [one]).unique_atTop (mwordReg_log_one_add.congr ?_)
  filter_upwards [eventually_gt_atTop 0] with g hg using (hpl4_one_gy hg).symm

/-- **The shuffle product of the regularized values.** -/
theorem hpl4Reg_mul (u v : List Letter4) :
    hpl4Reg u * hpl4Reg v = ((shuffle u v).map hpl4Reg).sum := by
  refine ((hpl4Reg_spec u).mul (hpl4Reg_spec v)).unique_atTop
    ((mwordReg_sum (shuffle u v) fun w _ => hpl4Reg_spec w).congr ?_)
  filter_upwards [eventually_gt_atTop 0] with g hg
  exact (mwordK_mul u v (fun c _ => good_kernel c) (fun c _ => good_kernel c) _ (gy_mem hg)).symm

/-- **Finite part of a word with a simple kernel.** -/
theorem hasFP_hpl4 (d : Letter4) (w : List Letter4) :
    HasFP (fun g => gKernel d g * hpl4 w (gy g)) (hpl4Reg (d :: w)) := by
  have h := hasFP_of_primitive (fun g hg => hasDerivAt_hpl4_gy d w hg)
    ((classE_gKernel d).mul (classE_hpl4 w)).fpable (hpl4_gy_reg_zero (d :: w))
    (hpl4Reg_spec (d :: w))
  simpa using h

end HPL4

end QED.Polylog

end
