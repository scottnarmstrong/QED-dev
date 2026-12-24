/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jCTable
public import QED.ThreeLoopE.SetEEngineSound
public import QED.ThreeLoopE.SetEOneBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rainbow block is a block of the letter engine

`Rainbow.block`: at positive photon parameters and `0 ≤ d` the functions of the rainbow block have
the derivatives of `Rainbow.table`, and every polynomial in them is integrable against the weight.
The exponent `phi` is at least the sum of the electron parameters minus that of the photon
parameters, so convergence is that of an exponential.
-/

public section

open MeasureTheory Set Real QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine.Rainbow

open OneBlock CPoly

/-! ### The functions -/

/-- `u`, the inverse of the denominator of the inner loop. -/
@[expose] noncomputable def uF (b q : ℝ) : ℝ := (b + q)⁻¹

/-- `x`, the share of the electron line in the inner loop. -/
@[expose] noncomputable def xF (b q : ℝ) : ℝ := q * uF b q

/-- `v`, the inverse of the denominator of the outer loop. -/
@[expose] noncomputable def vF (a b p q : ℝ) : ℝ := (a + p + b * xF b q)⁻¹

/-- `y`, the mean of the outer electron line. -/
@[expose] noncomputable def yF (a b p q : ℝ) : ℝ := (p + b * xF b q) * vF a b p q

/-- The exponent. -/
@[expose] noncomputable def phi (a b p q : ℝ) : ℝ :=
  (p + q) * yF a b p q + q * (xF b q * (1 - yF a b p q))

/-- The first Symanzik polynomial. -/
@[expose] noncomputable def sym (a b p q : ℝ) : ℝ := (a + p) * (b + q) + b * q

/-- The weight. -/
@[expose] noncomputable def wt (d a b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  sym a b (x 0) (x 1) ^ (-(d / 2)) * exp (-phi a b (x 0) (x 1))

/-- The atoms `d / 2, p, q, u, v`. -/
@[expose] noncomputable def at' (d a b : ℝ) : ℕ → (Fin 2 → ℝ) → ℝ
  | 0, _ => d / 2
  | 1, x => x 0
  | 2, x => x 1
  | 3, x => uF b (x 1)
  | 4, x => vF a b (x 0) (x 1)
  | _, _ => 0

variable {d a b p q : ℝ}

theorem sym_pos (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : 0 < sym a b p q := by
  unfold sym; positivity

/-- All functions as quotients by the Symanzik polynomial. -/
theorem vF_eq (hb : 0 < b) (hq : 0 < q) : vF a b p q = (b + q) / sym a b p q := by
  have h : b + q ≠ 0 := (add_pos hb hq).ne'
  rw [vF, xF, uF, sym, inv_eq_one_div, ← mul_div_mul_right 1 _ h]
  congr 1 <;> field_simp

theorem yF_eq (hb : 0 < b) (hq : 0 < q) :
    yF a b p q = (p * (b + q) + b * q) / sym a b p q := by
  have h : b + q ≠ 0 := (add_pos hb hq).ne'
  rw [yF, vF_eq hb hq, xF, uF, ← mul_div_assoc]
  congr 1; field_simp

theorem phi_eq (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : phi a b p q =
    ((p + q) * (p * (b + q) + b * q) + a * q ^ 2) / sym a b p q := by
  have h : b + q ≠ 0 := (add_pos hb hq).ne'
  have hS := (sym_pos ha hb hp hq).ne'
  rw [phi, yF_eq hb hq, xF, uF, eq_div_iff hS]
  field_simp
  unfold sym
  ring

/-- **The exponent grows linearly.** -/
theorem le_phi (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    p + q - (a + b) ≤ phi a b p q := by
  rw [phi_eq ha hb hp hq, le_div_iff₀ (sym_pos ha hb hp hq), sym]
  nlinarith [mul_pos ha hb, mul_pos ha hp, mul_pos ha hq, mul_pos hb hp, mul_pos hb hq,
    mul_pos hp hq, mul_pos (mul_pos ha hb) hp, mul_pos (mul_pos ha hb) hq,
    mul_pos (mul_pos ha hb) ha, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos ha ha) hp,
    mul_pos (mul_pos ha ha) hq, mul_pos (mul_pos hb hb) hp, mul_pos (mul_pos hb hb) hq,
    mul_pos (mul_pos ha hp) hq, mul_pos (mul_pos hb hp) hq]

/-! ### Derivatives -/

theorem hasDerivAt_phi_p (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun t => phi a b t q) (2 * yF a b p q - yF a b p q ^ 2) p := by
  have hS := (sym_pos ha hb hp hq).ne'
  have h1 : HasDerivAt (fun t => ((t + q) * (t * (b + q) + b * q) + a * q ^ 2) / sym a b t q)
      (((1 * (p * (b + q) + b * q) + (p + q) * (1 * (b + q))) * sym a b p q -
        ((p + q) * (p * (b + q) + b * q) + a * q ^ 2) * (1 * (b + q))) / sym a b p q ^ 2) p :=
    ((((hasDerivAt_id' p).add_const q).fun_mul (((hasDerivAt_id' p).mul_const _).add_const
      _)).add_const _).fun_div ((((hasDerivAt_id' p).const_add a).mul_const _).add_const _) hS
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hp] with t ht using phi_eq ha hb ht hq
  · rw [yF_eq hb hq]
    field_simp
    unfold sym
    ring

theorem hasDerivAt_phi_q (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun t => phi a b p t) (2 * (yF a b p q + xF b q * (1 - yF a b p q)) -
      (yF a b p q + xF b q * (1 - yF a b p q)) ^ 2) q := by
  have hS := (sym_pos ha hb hp hq).ne'
  have h : b + q ≠ 0 := (add_pos hb hq).ne'
  have h1 : HasDerivAt (fun t => ((p + t) * (p * (b + t) + b * t) + a * t ^ 2) / sym a b p t)
      (((1 * (p * (b + q) + b * q) + (p + q) * (p * 1 + b * 1) + a * (2 * q)) * sym a b p q -
        ((p + q) * (p * (b + q) + b * q) + a * q ^ 2) * ((a + p) * 1 + b * 1)) /
          sym a b p q ^ 2) q := by
    refine ((((hasDerivAt_id' q).const_add p).fun_mul ((((hasDerivAt_id' q).const_add
      b).const_mul p).fun_add ((hasDerivAt_id' q).const_mul b))).fun_add
        (((hasDerivAt_pow 2 q).const_mul a).congr_deriv (by simp))).fun_div
      ((((hasDerivAt_id' q).const_add b).const_mul (a + p)).fun_add
        ((hasDerivAt_id' q).const_mul b)) hS
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hq] with t ht using phi_eq ha hb hp ht
  · have e : yF a b p q + xF b q * (1 - yF a b p q) = (p * (b + q) + (a + b) * q) /
        sym a b p q := by
      rw [yF_eq hb hq, xF, uF]; field_simp; unfold sym; ring
    rw [e]
    field_simp
    unfold sym
    ring

theorem hasDerivAt_uF (hb : 0 < b) (hq : 0 < q) : HasDerivAt (uF b) (-uF b q ^ 2) q := by
  refine (((hasDerivAt_id' q).const_add b).fun_inv (add_pos hb hq).ne').congr_deriv ?_
  simp [uF, div_eq_mul_inv]

theorem hasDerivAt_vF_p (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun t => vF a b t q) (-vF a b p q ^ 2) p := by
  have h : a + p + b * xF b q ≠ 0 := by unfold xF uF; positivity
  refine ((((hasDerivAt_id' p).const_add a).add_const _).fun_inv h).congr_deriv ?_
  simp [vF, div_eq_mul_inv]

theorem hasDerivAt_vF_q (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun t => vF a b p t) (-(1 - xF b q) ^ 2 * vF a b p q ^ 2) q := by
  have h : a + p + b * xF b q ≠ 0 := by unfold xF uF; positivity
  have hB : b + q ≠ 0 := (add_pos hb hq).ne'
  refine (((((hasDerivAt_id' q).fun_mul (hasDerivAt_uF hb hq)).const_mul b).const_add
    (a + p)).fun_inv h).congr_deriv ?_
  have e : b * (1 * uF b q + q * -uF b q ^ 2) = (1 - xF b q) ^ 2 := by
    unfold xF uF; field_simp; ring
  rw [e, vF, inv_pow, ← div_eq_mul_inv]
  rfl

theorem hasDerivAt_symW (r : ℝ) {S : ℝ → ℝ} {S' t : ℝ} (h : 0 < S t) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun t => S t ^ (-r)) (-(r * (S' / S t)) * S t ^ (-r)) t := by
  refine (hS.rpow_const (.inl h.ne')).congr_deriv ?_
  rw [rpow_sub_one h.ne']; ring

/-! ### Convergence -/

theorem uF_bd (hb : 0 < b) (hq : 0 < q) : 0 ≤ uF b q ∧ uF b q ≤ b⁻¹ :=
  ⟨by unfold uF; positivity, inv_anti₀ hb (by linarith)⟩

theorem vF_bd (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ vF a b p q ∧ vF a b p q ≤ a⁻¹ := by
  have h : 0 ≤ b * xF b q := by unfold xF uF; positivity
  exact ⟨by unfold vF; positivity, inv_anti₀ ha (by linarith)⟩

theorem continuousOn_uF (hb : 0 < b) :
    ContinuousOn (fun x : Fin 2 → ℝ => uF b (x 1)) (orth (Fin 2)) := by
  unfold uF
  exact ContinuousOn.inv₀ (by fun_prop) fun x hx => (add_pos hb (mem_orth.1 hx 1)).ne'

theorem continuousOn_vF (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x : Fin 2 → ℝ => vF a b (x 0) (x 1)) (orth (Fin 2)) := by
  have h := continuousOn_uF hb
  unfold vF xF
  refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
  have h0 := mem_orth.1 hx 0; have h1 := mem_orth.1 hx 1
  unfold uF; positivity

theorem continuousOn_wt (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (wt d a b) (orth (Fin 2)) := by
  have h1 := continuousOn_uF hb
  have h2 := continuousOn_vF ha hb
  refine ContinuousOn.mul (ContinuousOn.rpow_const (by unfold sym; fun_prop) fun x hx =>
    .inl (sym_pos ha hb (mem_orth.1 hx 0) (mem_orth.1 hx 1)).ne') (ContinuousOn.rexp ?_)
  unfold phi yF xF
  fun_prop

/-- **Convergence**: every polynomial in the atoms is integrable against the weight. -/
theorem integrableOn_wt (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) (P : CPoly) :
    IntegrableOn (fun x => (P.eval fun j => at' d a b j x) * wt d a b x) (orth (Fin 2)) := by
  obtain ⟨hc, C, N, hC⟩ := eval_induction
    (fun f : (Fin 2 → ℝ) → ℝ => ContinuousOn f (orth (Fin 2)) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin 2), |f x| ≤ C * (1 + (x 0 + x 1)) ^ N)
    (fun c => ⟨continuousOn_const, |c|, 0, fun x _ => by simp⟩)
    (fun f g ⟨hf, C, N, h⟩ ⟨hg, D, M, k⟩ => ⟨hf.add hg, |C| + |D|, N + M, fun x hx => by
      have h1 : 1 ≤ 1 + (x 0 + x 1) := by linarith [mem_orth.1 hx 0, mem_orth.1 hx 1]
      calc |f x + g x| ≤ C * (1 + (x 0 + x 1)) ^ N + D * (1 + (x 0 + x 1)) ^ M :=
            (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))
        _ ≤ |C| * (1 + (x 0 + x 1)) ^ (N + M) + |D| * (1 + (x 0 + x 1)) ^ (N + M) := by
            gcongr
            all_goals first | exact le_abs_self _ | omega
        _ = _ := by ring⟩)
    (fun f g ⟨hf, C, N, h⟩ ⟨hg, D, M, k⟩ => ⟨hf.mul hg, C * D, N + M, fun x hx => by
      rw [abs_mul]
      refine (mul_le_mul (h x hx) (k x hx) (abs_nonneg _)
        ((abs_nonneg _).trans (h x hx))).trans_eq (by ring)⟩)
    (v := fun x j => at' d a b j x) (fun i => by
    rcases i with _ | _ | _ | _ | _ | j
    · exact ⟨continuousOn_const, |d / 2|, 0, fun x _ => by simp [at']⟩
    · refine ⟨by unfold at'; fun_prop, 1, 1, fun x hx => ?_⟩
      have h0 := mem_orth.1 hx 0; have h1 := mem_orth.1 hx 1
      simp only [at', abs_of_pos h0]; linarith
    · refine ⟨by unfold at'; fun_prop, 1, 1, fun x hx => ?_⟩
      have h0 := mem_orth.1 hx 0; have h1 := mem_orth.1 hx 1
      simp only [at', abs_of_pos h1]; linarith
    · refine ⟨continuousOn_uF hb, b⁻¹, 0, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := uF_bd hb (mem_orth.1 hx 1)
      simpa [at', abs_of_nonneg h1] using h2
    · refine ⟨continuousOn_vF ha hb, a⁻¹, 0, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := vF_bd ha hb (mem_orth.1 hx 0) (mem_orth.1 hx 1)
      simpa [at', abs_of_nonneg h1] using h2
    · exact ⟨continuousOn_const, 0, 0, fun x _ => by simp [at']⟩) P
  set K : ℝ := |C| * (2 ^ N * N.factorial * exp (1 / 2)) * ((a * b) ^ (-(d / 2)) * exp (a + b))
  have hp := integrableOn_prod (n := 2) (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0)
  refine Integrable.mono' (hp.const_mul K) (ContinuousOn.aestronglyMeasurable
    (hc.mul (continuousOn_wt ha hb)) measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have hS := sym_pos ha hb h0 h1
  have e1 : (1 + (x 0 + x 1)) ^ N ≤
      2 ^ N * N.factorial * (exp (1 / 2) * exp ((x 0 + x 1) / 2)) := by
    have := pow_div_factorial_le_exp (x := (1 + (x 0 + x 1)) / 2) (by linarith) N
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at this
    rw [← exp_add, ← add_div]
    linarith
  have e2 : wt d a b x ≤ (a * b) ^ (-(d / 2)) * (exp (a + b) * exp (-(x 0 + x 1))) := by
    rw [wt, ← exp_add]
    refine mul_le_mul (rpow_le_rpow_of_nonpos (mul_pos ha hb) ?_ (by linarith))
      (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
    · unfold sym; nlinarith [mul_pos ha h1, mul_pos h0 hb, mul_pos h0 h1, mul_pos hb h1]
    · linarith [le_phi ha hb h0 h1]
  have hW : 0 ≤ wt d a b x := by unfold wt; positivity
  have e3 : ∏ i, exp (-(1 / 2) * x i) = exp ((x 0 + x 1) / 2) * exp (-(x 0 + x 1)) := by
    rw [Fin.prod_univ_two, ← exp_add, ← exp_add]; ring_nf
  rw [norm_mul, norm_eq_abs, norm_of_nonneg hW, e3]
  calc _ ≤ (|C| * (2 ^ N * N.factorial * (exp (1 / 2) * exp ((x 0 + x 1) / 2)))) *
        ((a * b) ^ (-(d / 2)) * (exp (a + b) * exp (-(x 0 + x 1)))) := by
        refine mul_le_mul ((hC x hx).trans ?_) e2 hW (by positivity)
        exact mul_le_mul (le_abs_self C) e1 (by positivity) (abs_nonneg C)
    _ = _ := by simp only [K]; ring

/-! ### The block -/

theorem deriv_atom {x : Fin 2 → ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ orth (Fin 2)) (k : Fin 2)
    (i : ℕ) : HasDerivAt (fun t => at' d a b i (Function.update x k t))
      ((x k)⁻¹ * (datom k i).eval fun j => at' d a b j x) (x k) := by
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have n0 := h0.ne'
  have n1 := h1.ne'
  fin_cases k <;> rcases i with _ | _ | _ | _ | _ | j <;>
    simp only [at', datom, Fin.zero_eta, Fin.mk_one, Function.update_self, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Function.update_of_ne, eval_nil, mul_zero, eval_cons,
      Mono.eval, pow_zero, pow_one, one_mul, mul_one, add_zero, Int.cast_one, Int.cast_neg]
  all_goals first
    | exact hasDerivAt_const _ _
    | exact (hasDerivAt_id' _).congr_deriv (by field_simp)
    | exact (hasDerivAt_uF hb h1).congr_deriv (by field_simp)
    | exact (hasDerivAt_vF_p ha hb h0 h1).congr_deriv (by field_simp)
    | exact (hasDerivAt_vF_q ha hb h0 h1).congr_deriv (by unfold xF; field_simp; push_cast; ring)

theorem deriv_wt {x : Fin 2 → ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ orth (Fin 2)) (k : Fin 2) :
    HasDerivAt (fun t => wt d a b (Function.update x k t))
      ((x k)⁻¹ * ((dlog k).eval fun j => at' d a b j x) * wt d a b x) (x k) := by
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have n0 := h0.ne'
  have n1 := h1.ne'
  have hS := sym_pos ha hb h0 h1
  have hB : b + x 1 ≠ 0 := (add_pos hb h1).ne'
  have eb : b * xF b (x 1) = x 1 * (1 - x 1 * uF b (x 1)) := by unfold xF uF; field_simp; ring
  fin_cases k
  · have h := (hasDerivAt_symW (S := fun t => sym a b t (x 1)) (d / 2) hS
      ((((hasDerivAt_id' (x 0)).const_add a).mul_const (b + x 1)).add_const (b * x 1))).fun_mul
        (hasDerivAt_phi_p ha hb h0 h1).fun_neg.exp
    simp only [wt, Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne]
    refine h.congr_deriv ?_
    have e : 1 * (b + x 1) / sym a b (x 0) (x 1) = vF a b (x 0) (x 1) := by
      rw [vF_eq hb h1, one_mul]
    simp only [dlog, dlogP, yP, eval_smul, eval_add, eval_mul, eval_sub, eval_nil, eval_cons,
      Mono.eval, at', e, yF, eb]
    field_simp
    push_cast
    ring
  · have h := (hasDerivAt_symW (d / 2) hS (((((hasDerivAt_id' (x 1)).const_add b).const_mul
      (a + x 0))).fun_add ((hasDerivAt_id' (x 1)).const_mul b))).fun_mul
        (hasDerivAt_phi_q ha hb h0 h1).fun_neg.exp
    simp only [wt, Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    refine h.congr_deriv ?_
    have e : ((a + x 0) * 1 + b * 1) / sym a b (x 0) (x 1) =
        uF b (x 1) + (1 - xF b (x 1)) ^ 2 * vF a b (x 0) (x 1) := by
      rw [vF_eq hb h1, xF, uF]; field_simp; unfold sym; ring
    simp only [dlog, dlogP, tP, xP, yP, eval_smul, eval_add, eval_mul, eval_sub, eval_nil,
      eval_cons, Mono.eval, at', e, yF, eb]
    simp only [xF]
    field_simp
    push_cast
    ring

/-- **The rainbow block** at the photon parameters `a` (outer) and `b` (inner). -/
@[expose] noncomputable def block (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) : Block table where
  atom := at' d a b
  w := wt d a b
  deriv_atom _ hx := deriv_atom ha hb hx
  deriv_w _ hx := deriv_wt ha hb hx
  integrable := integrableOn_wt hd ha hb
  rels_zero _ _ r hr := absurd hr List.not_mem_nil
  atom_const i hi x _ y _ := by obtain rfl := List.mem_singleton.1 hi; rfl

end QED.ThreeLoopE.Engine.Rainbow
