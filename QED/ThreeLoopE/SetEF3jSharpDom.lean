/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpSplit
import QED.ThreeLoopE.SetEF3jSharpPoint
import QED.ThreeLoopE.SetEF3jSharpChkA
import QED.ThreeLoopE.SetEF3jSharpChkB
import QED.ThreeLoopE.SetEF3jSharpChkQ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The domination theorem for f3j with sharp damping

* `jSharp_sub_jSub_dominated`: the change from the pilot damping to the sharp damping is bounded by
  one integrable function for all complex `d` with `‖d - 4‖ ≤ 1 / 50`.
* `jSharp_dominated`: the density of f3j with sharp damping is dominated near dimension four.
-/

public section

open MeasureTheory Set Metric

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert SetESep

/-- Domination over the orthant for `‖d - 4‖ ≤ 1 / 50`. -/
private abbrev Dm (J : ℂ → (Fin 6 → ℝ) → ℂ) : Prop :=
  SepDom volume jdOrth (closedBall (4 : ℂ) (1 / 50)) J

private theorem mem4 {d : ℂ} (h : d ∈ closedBall (4 : ℂ) (1 / 50)) : ‖d - 4‖ ≤ 1 / 50 := by
  rwa [mem_closedBall, dist_eq_norm] at h

private theorem Dm.cont {J : ℂ → (Fin 6 → ℝ) → ℂ} (h : Dm J) {c : ℂ → ℂ}
    (hc : ContinuousOn c (closedBall 4 (1 / 50))) : Dm fun d α => c d * J d α := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (4 : ℂ) (1 / 50)).exists_bound_of_continuousOn hc
  exact h.coeff hC

private theorem Dm.of_le {J : ℂ → (Fin 6 → ℝ) → ℂ} {g : (Fin 6 → ℝ) → ℝ}
    (hg : IntegrableOn g jdOrth) (C : ℝ) (h : ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α : Fin 6 → ℝ,
      (∀ i, 0 < α i) → ‖J d α‖ ≤ C * g α) : Dm J :=
  ⟨fun α => C * g α, hg.const_mul C, fun d hd α hα => h d (mem4 hd) α (mem_jdOrth.1 hα)⟩

/-- Domination of a numerator from that of its labels. -/
private theorem Dm.eval {l : LinComb} {p : List ℤ × Poly → Bool} (hl : l.all p = true)
    (J : List ℤ → ℂ → (Fin 6 → ℝ) → ℂ) (h : ∀ x, p x = true → Dm (J x.1)) :
    Dm fun d α => LinComb.eval (fun ν => J ν d α) d l := by
  induction l with
  | nil => simpa only [LinComb.eval_nil] using SepDom.zero
  | cons x l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    simp only [LinComb.eval_cons]
    exact ((h x hl.1).cont (continuous_polyEval x.2).continuousOn).add (ih hl.2)

private theorem eval_lin (J J' : List ℤ → ℂ) (d K K' : ℂ) (l : LinComb) :
    K * LinComb.eval J d l - K' * LinComb.eval J' d l =
      LinComb.eval (fun ν => K * J ν - K' * J' ν) d l := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [LinComb.eval_cons, ← ih]; ring

private theorem lab_nat {i j a₀ : ℤ} (h0 : 0 ≤ a₀) {x : List ℤ × Poly}
    (h : jsLab i j a₀ x = true) : ∃ k a c b : ℕ, x.1 = [i, j, k, a, c, b] ∧ a₀ ≤ a ∧
      (k = 0 ∧ 2 ≤ c ∨ k = 1) := by
  unfold jsLab at h
  split at h
  · rename_i i' j' k a c b e
    simp only [Bool.and_eq_true, Bool.or_eq_true, jpPos_iff, jp_sub_eq, Poly.int_add_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h1 := eq_zero_of_intIsZero h1; have h2 := eq_zero_of_intIsZero h2
    have h5 : k = 0 ∧ 0 < c + -1 ∨ k + -1 = 0 ∧ 0 < c + 1 :=
      h5.imp (fun h => ⟨eq_zero_of_intIsZero h.1, h.2⟩) fun h => ⟨eq_zero_of_intIsZero h.1, h.2⟩
    refine ⟨k.toNat, a.toNat, c.toNat, b.toNat, ?_, by omega, by omega⟩
    rw [e]
    congr <;> omega
  · simp at h

variable {α : Fin 6 → ℝ} {d : ℂ}

/-! ### Factors of the blocks -/

private theorem jsV_blk (h : ∀ i, 0 < α i) (i : Bool) {a : ℕ} (ha : i = false → 1 ≤ a) :
    α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * ((jV α)⁻¹ ^ i.toNat * (α 5 / jV α) ^ a) *
      |jsEA i α| ≤ jsB (α 2) (α 5) := by
  have hV := jdV_pos h
  have h5 := h 5
  have t0 := jdTwo_nonneg hV
  have x0 := div_pos h5 hV
  have x1 : α 5 / jV α ≤ 1 := (div_le_one hV).2 (by unfold jV; linarith [h 2])
  cases i
  · refine le_trans ?_ (jsOne_x (h 2) h5)
    have : (α 5 / jV α) ^ a ≤ α 5 / jV α := pow_le_of_le_one x0.le x1 (by have := ha rfl; omega)
    simp only [jsEA, Bool.cond_false, Bool.toNat_false, pow_zero, one_mul, Real.abs_exp]
    change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (α 5 / jV α) * Real.exp (-(α 5 ^ 2 / jV α))
    gcongr
  · refine le_trans ?_ (jsOne_u (h 2) h5)
    have : (α 5 / jV α) ^ a ≤ 1 := pow_le_one₀ x0.le x1
    simp only [jsEA, Bool.cond_true, Bool.toNat_true, pow_one]
    change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (jV α)⁻¹ *
      |Real.exp (-α 2) - Real.exp (-(α 5 ^ 2 / jV α))|
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) this) (by positivity)

private theorem cpow3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (e : ℂ) :
    ((x * y * z : ℝ) : ℂ) ^ e = (x : ℂ) ^ e * (y : ℂ) ^ e * (z : ℂ) ^ e := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos hx hy).le hz.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.le]

/-- The outer block at `t = 0`. -/
private theorem outer (h : ∀ i, 0 < α i) (hd : ‖d - 4‖ ≤ 1 / 50) {k c : ℕ}
    (hk : k = 0 ∧ 2 ≤ c ∨ k = 1) : α 3 ^ 2 * ‖((α 0 + α 3 : ℝ) : ℂ) ^ (-d / 2)‖ *
      ((α 0 + α 3)⁻¹ ^ k * (α 3 / (α 0 + α 3)) ^ c) * jsET 0 0 α ≤ jsH (α 0) (α 3) := by
  have h3 := h 3; have h0 := h 0
  refine le_trans ?_ (jsH_bound h0 h3 hk)
  have e : jsET 0 0 α = Real.exp (-(α 3 ^ 2 / (α 0 + α 3))) := by simp [jsET, jdC, jdT]
  rw [e]
  calc _ ≤ α 3 ^ 2 * ((α 0 + α 3)⁻¹ ^ 2 * jdTwo (α 0 + α 3)) *
        ((α 0 + α 3)⁻¹ ^ k * (α 3 / (α 0 + α 3)) ^ c) * Real.exp (-(α 3 ^ 2 / (α 0 + α 3))) := by
        gcongr; exact jsPow_le (add_pos h0 h3) hd
    _ = _ := by ring

/-- One label at `t = 0`, as a product over the blocks. -/
private theorem ker_lab (h : ∀ i, 0 < α i) {s : ℝ} (hs : 0 ≤ s) (E E' : ℝ) (i j k a c b : ℕ) :
    jsKer d s 0 (E * jsET 0 0 α * E') α * jpJ s 0 α [i, j, k, a, c, b] =
      ((α 3 ^ 2 * ((α 0 + α 3)⁻¹ ^ k * (α 3 / (α 0 + α 3)) ^ c) * jsET 0 0 α : ℝ) : ℂ) *
        ((α 0 + α 3 : ℝ) : ℂ) ^ (-d / 2) *
      (((α 5 * ((jV α)⁻¹ ^ i * (α 5 / jV α) ^ a) : ℝ) : ℂ) * (jV α : ℂ) ^ (-d / 2) *
        (((α 4 ^ 2 * ((jdW s α)⁻¹ ^ j * (jdB s α / jdW s α) ^ b) * (E * E') : ℝ) : ℂ) *
          (jdW s α : ℂ) ^ (-d / 2))) := by
  have eT : jdT s 0 α = α 0 + α 3 := by simp [jdT, jdC]
  have eC : jdC s 0 α = α 3 := by simp [jdC]
  rw [jsKer, jpJ, jdMon, eT, eC, cpow3 (jdV_pos h) (jdW_pos h hs) (add_pos (h 0) (h 3)), jdPre]
  simp only [zpow_natCast, zpow_zero]
  push_cast; ring

/-- The bound of one label at `t = 0` from a bound of the two inner blocks. -/
private theorem lab_le (h : ∀ i, 0 < α i) (hd : ‖d - 4‖ ≤ 1 / 50) {s : ℝ} (hs : 0 ≤ s) {E E' B : ℝ}
    {i j k a c b : ℕ} (hk : k = 0 ∧ 2 ≤ c ∨ k = 1)
    (hB : α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * ((jV α)⁻¹ ^ i * (α 5 / jV α) ^ a) *
      (α 4 ^ 2 * ((jdW s α)⁻¹ ^ 2 * jdTwo (jdW s α)) *
        ((jdW s α)⁻¹ ^ j * (jdB s α / jdW s α) ^ b)) * |E * E'| ≤ B) :
    ‖jsKer d s 0 (E * jsET 0 0 α * E') α * jpJ s 0 α [i, j, k, a, c, b]‖ ≤
      B * jsH (α 0) (α 3) := by
  have hV := jdV_pos h; have hW := jdW_pos h hs; have hB' := jdB_pos h hs
  have h0 := h 0; have h3 := h 3; have h4 := h 4; have h5 := h 5
  have T0 : 0 < jsET 0 0 α := Real.exp_pos _
  have t1 := jdTwo_nonneg hV; have t2 := jdTwo_nonneg hW
  rw [ker_lab h hs]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_comm]
  refine mul_le_mul (le_trans ?_ hB) (le_trans (le_of_eq ?_) (outer h hd hk)) (by positivity)
    (le_trans (by positivity) hB)
  · rw [abs_of_pos h5, abs_of_nonneg (by positivity : 0 ≤ (jV α)⁻¹ ^ i),
      abs_of_nonneg (by positivity : 0 ≤ (α 5 / jV α) ^ a),
      abs_of_nonneg (by positivity : 0 ≤ (jdW s α)⁻¹ ^ j),
      abs_of_nonneg (by positivity : 0 ≤ (jdB s α / jdW s α) ^ b),
      abs_of_nonneg (by positivity : 0 ≤ α 4 ^ 2), abs_mul]
    calc _ = α 5 * ‖(jV α : ℂ) ^ (-d / 2)‖ * ((jV α)⁻¹ ^ i * (α 5 / jV α) ^ a) *
          (α 4 ^ 2 * ‖(jdW s α : ℂ) ^ (-d / 2)‖ *
            ((jdW s α)⁻¹ ^ j * (jdB s α / jdW s α) ^ b)) * (|E| * |E'|) := by ring
      _ ≤ _ := by gcongr <;> [exact jsPow_le hV hd; exact jsPow_le hW hd]
  · rw [abs_of_pos T0, abs_of_nonneg (by positivity : 0 ≤ (α 0 + α 3)⁻¹ ^ k),
      abs_of_nonneg (by positivity : 0 ≤ (α 3 / (α 0 + α 3)) ^ c),
      abs_of_nonneg (by positivity : 0 ≤ α 3 ^ 2)]
    ring

private theorem low_s (α : Fin 6 → ℝ) : jdW 0 α = α 1 + α 4 ∧
    jsEW 0 α = Real.exp (-(α 4 ^ 2 / (α 1 + α 4))) ∧ jsET 1 0 α = jsET 0 0 α ∧
    jdB 1 α = α 4 + α 2 * α 5 / (α 2 + α 5) ∧
    jdW 1 α = α 1 + (α 4 + α 2 * α 5 / (α 2 + α 5)) := by
  simp [jdW, jdB, jsEW, jsET, jdC, jdT, jdDel, jV]

private theorem yb (h : ∀ i, 0 < α i) {s : ℝ} (hs : 0 ≤ s) (b : ℕ) :
    0 ≤ (jdB s α / jdW s α) ^ b ∧ (jdB s α / jdW s α) ^ b ≤ 1 := by
  have h1 := jdB_pos h hs; have h2 := jdW_pos h hs
  exact ⟨by positivity, pow_le_one₀ (by positivity)
    ((div_le_one h2).2 (by unfold jdW; linarith [h 1]))⟩

private theorem xa (h : ∀ i, 0 < α i) (a : ℕ) : 0 ≤ (α 5 / jV α) ^ a ∧ (α 5 / jV α) ^ a ≤ 1 := by
  have hV := jdV_pos h; have h5 := h 5
  exact ⟨by positivity, pow_le_one₀ (by positivity)
    ((div_le_one hV).2 (by unfold jV; linarith [h 2]))⟩

/-- Two factors at most one are left out. -/
private theorem drop {A P X B Q Y E : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hE : 0 ≤ E) (hX : 0 ≤ X ∧ X ≤ 1) (hY : 0 ≤ Y ∧ Y ≤ 1) :
    A * (P * X) * (B * (Q * Y)) * E ≤ A * P * (B * Q) * E := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ ?_ ?_) hE
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hP hX.2) hA
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hQ hY.2) hB
  · exact mul_nonneg hB (mul_nonneg hQ hY.1)
  · positivity

/-! ### The terms with `P` -/

private theorem dom_prod (i : Bool) {l : LinComb}
    (hl : l.all (jsLab (i.toNat : ℤ) 2 (bif i then 0 else 1)) = true) : Dm (jsProdT i l) := by
  refine (Dm.eval hl (fun ν d α => jsKer d 0 0 (jsEA i α * (Real.exp (-α 1) - jsEW 0 α) *
    jsET 0 0 α * 1) α * jpJ 0 0 α ν - 0 * jpJ 0 0 α ν) fun x hx => ?_).mono fun d _ α _ => by
      rw [← eval_lin, jsProdT, jsKL, mul_one, zero_mul, sub_zero]; rfl
  obtain ⟨k, a, c, b, e, ha, hk⟩ := lab_nat (by cases i <;> simp) hx
  refine Dm.of_le (jsProd_integrable le_rfl) 1 fun d hd α h => ?_
  have v := jsV_blk h i (a := a) fun e => by subst e; simpa using ha
  have w := jsOne_w (h 1) (h 4)
  obtain ⟨y0, y1⟩ := yb h le_rfl b
  obtain ⟨eW, eE, -⟩ := low_s α
  have t2 := jdTwo_nonneg (jdW_pos h (le_refl (0 : ℝ))); have h4 := h 4
  rw [e, zero_mul, sub_zero, one_mul, jdB_zero]
  refine lab_le (i := i.toNat) (j := 2) h hd le_rfl hk ?_
  rw [← eE, ← eW] at w
  refine le_trans (le_of_eq ?_) (mul_le_mul v (le_trans (mul_le_of_le_one_right
    (by have := jdW_pos h (le_refl (0 : ℝ)); positivity) y1) w)
    (by have := jdW_pos h (le_refl (0 : ℝ)); positivity) (jsB_nonneg (h 2) (h 5)))
  rw [mul_one, abs_mul]; ring

private theorem dom_Pv : Dm (jsPv jsQ0) := by
  have hl := jsLab_Q
  simp only [Bool.and_eq_true] at hl
  refine (Dm.eval hl.1.2.1 (fun ν d α => jsKer d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) -
    jsEA false α * jsEW 1 α) * jsET 0 0 α * (α 2 / jV α) ^ 2) α * jpJ 1 0 α ν - 0 * jpJ 0 0 α ν)
    fun x hx => ?_).mono fun d _ α _ => by
      rw [← eval_lin, jsPv, jsKL, (low_s α).2.2.1, zero_mul, sub_zero]; rfl
  obtain ⟨k, a, c, b, e, -, hk⟩ := lab_nat le_rfl hx
  refine Dm.of_le (jsProd_integrable zero_le_one) 2 fun d hd α h => ?_
  have v := jsTwo_v (h 2) (h 5) (h 1) (h 4)
  obtain ⟨-, -, -, eB, eW⟩ := low_s α
  have hV := jdV_pos h; have hW := jdW_pos h zero_le_one
  have t1 := jdTwo_nonneg hV; have t2 := jdTwo_nonneg hW
  have h4 := h 4; have h5 := h 5
  rw [e, zero_mul, sub_zero]
  refine (lab_le (i := 0) (j := 3) h hd zero_le_one hk (B := 2 * (jsB (α 2) (α 5) *
    jsB (α 1) (jdB 1 α))) ?_).trans_eq (by ring)
  rw [← eB] at v
  refine le_trans ?_ v
  change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (α 2 / jV α) ^ 2 * (α 4 ^ 2 *
    ((jdW 1 α)⁻¹ ^ 5 * jdTwo (jdW 1 α) *
      |Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α|))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (α 2 / jV α) ^ 2)]
  have G0 := abs_nonneg (Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α)
  generalize |Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α| = G at G0 ⊢
  exact (drop (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xa h a) (yb h zero_le_one b)).trans_eq (by ring)

private theorem dom_Pu : Dm (jsPu jsQ1) := by
  have hl := jsLab_Q
  simp only [Bool.and_eq_true] at hl
  refine (Dm.eval hl.1.1 (fun ν d α => jsKer d 1 0 (jsEA true α * Real.exp (-α 1) * jsET 0 0 α * 1)
    α * jpJ 1 0 α ν + (jsKer d 1 0 (jsEA false α * (Real.exp (-α 1) - jsEW 1 α) * jsET 0 0 α * 1)
      α * jpJ 1 0 α ν - jsKer d 0 0 (jsEA false α * (Real.exp (-α 1) - jsEW 0 α) * jsET 0 0 α * 1)
      α * jpJ 0 0 α ν)) fun x hx => ?_).mono fun d _ α _ => le_of_eq ?_
  swap
  · have := eval_lin (jpJ 1 0 α) (jpJ 0 0 α) d (jsKer d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) -
      jsEA false α * jsEW 1 α) * jsET 1 0 α) α) (jsKer d 0 0 (jsEA false α * (Real.exp (-α 1) -
        jsEW 0 α) * jsET 0 0 α) α) jsQ1
    rw [jsPu, jsProdT, jsKL, jsKL, jpEv, jpEv, this]
    congr 2
    funext ν
    rw [(low_s α).2.2.1]
    simp only [jsKer, jsEA, Bool.cond_true, Bool.cond_false]
    push_cast; ring
  obtain ⟨k, a, c, b, e, -, hk⟩ := lab_nat le_rfl hx
  rw [e]
  refine SepDom.add (Dm.of_le (jsProd_integrable zero_le_one) 1 fun d hd α h => ?_)
    (Dm.of_le (jsProd_integrable le_rfl) (2 * (5 + b)) fun d hd α h => ?_)
  · have v := jsTwo_u (h 2) (h 5) (h 1) (h 4)
    obtain ⟨-, -, -, eB, eW⟩ := low_s α
    have hV := jdV_pos h; have hW := jdW_pos h zero_le_one
    have t1 := jdTwo_nonneg hV; have t2 := jdTwo_nonneg hW
    have h4 := h 4; have h5 := h 5
    rw [one_mul]
    refine lab_le (i := 1) (j := 2) h hd zero_le_one hk ?_
    rw [← eB] at v
    refine le_trans ?_ v
    change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (jV α)⁻¹ * |jsEA true α| * (α 4 ^ 2 *
      ((jdW 1 α)⁻¹ ^ 4 * jdTwo (jdW 1 α) * Real.exp (-α 1)))
    rw [mul_one, abs_mul, Real.abs_exp]
    exact (drop (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (xa h a) (yb h zero_le_one b)).trans_eq (by ring)
  · have v := jsTwo_d hd b (h 2) (h 5) (h 1) (h 4)
    obtain ⟨eW0, eE0, -, eB, eW⟩ := low_s α
    have hV := jdV_pos h; have h4 := h 4; have h5 := h 5; have h0 := h 0; have h3 := h 3
    have t1 := jdTwo_nonneg hV
    obtain ⟨x0, x1⟩ := xa h a
    have T0 : 0 < jsET 0 0 α := Real.exp_pos _
    have A0 : 0 < jsEA false α := Real.exp_pos _
    have k1 := ker_lab (d := d) h zero_le_one (jsEA false α * (Real.exp (-α 1) - jsEW 1 α)) 1
      1 2 k a c b
    have k0 := ker_lab (d := d) h le_rfl (jsEA false α * (Real.exp (-α 1) - jsEW 0 α)) 1 1 2 k a c b
    simp only [Nat.cast_one, Nat.cast_ofNat] at k1 k0
    rw [k1, k0]
    have m1 : jsMu d b (α 1) (jdB 1 α) = (jdW 1 α : ℂ) ^ (-d / 2) * (((jdW 1 α)⁻¹ ^ 2 *
      (jdB 1 α / jdW 1 α) ^ b * (Real.exp (-α 1) - jsEW 1 α) : ℝ) : ℂ) := rfl
    have m0 : jsMu d b (α 1) (jdB 0 α) = (jdW 0 α : ℂ) ^ (-d / 2) * (((jdW 0 α)⁻¹ ^ 2 *
      (jdB 0 α / jdW 0 α) ^ b * (Real.exp (-α 1) - jsEW 0 α) : ℝ) : ℂ) := rfl
    rw [← eB] at v
    have o := outer h hd hk
    have split : ∀ T V : ℂ, ∀ r₁ r₂ : ℝ, (r₁ : ℂ) * T * ((r₂ : ℂ) * V * (((α 4 ^ 2 *
        ((jdW 1 α)⁻¹ ^ 2 * (jdB 1 α / jdW 1 α) ^ b) * (jsEA false α * (Real.exp (-α 1) - jsEW 1 α) *
          1) : ℝ) : ℂ) * (jdW 1 α : ℂ) ^ (-d / 2))) - (r₁ : ℂ) * T * ((r₂ : ℂ) * V *
        (((α 4 ^ 2 * ((jdW 0 α)⁻¹ ^ 2 * (jdB 0 α / jdW 0 α) ^ b) * (jsEA false α *
          (Real.exp (-α 1) - jsEW 0 α) * 1) : ℝ) : ℂ) * (jdW 0 α : ℂ) ^ (-d / 2))) =
        (((r₂ * jsEA false α : ℝ) : ℂ) * V * ((α 4 ^ 2 : ℝ) : ℂ) *
          (jsMu d b (α 1) (jdB 1 α) - jsMu d b (α 1) (jdB 0 α))) * ((r₁ : ℂ) * T) := by
      intro T V r₁ r₂
      rw [m1, m0]; push_cast; ring
    rw [split]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_assoc (2 * (5 + (b : ℝ)))]
    refine mul_le_mul ?_ (le_trans (le_of_eq ?_) o) (by positivity) (by
      have := jsB_nonneg (h 2) (h 5); have := jsB_nonneg (h 1) (jdB_pos h (le_refl (0 : ℝ)))
      positivity)
    · rw [jdB_zero]
      refine le_trans ?_ v
      change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (jV α)⁻¹ * jsEA false α * _
      rw [abs_of_pos h5, abs_of_pos A0, abs_of_nonneg (by positivity : 0 ≤ (jV α)⁻¹ ^ 1),
        abs_of_nonneg x0, abs_of_nonneg (by positivity : 0 ≤ α 4 ^ 2)]
      refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul x1
        (jsPow_le hV hd) (norm_nonneg _) zero_le_one) (by positivity : 0 ≤ α 5 * (jV α)⁻¹ *
          jsEA false α * α 4 ^ 2 * ‖jsMu d b (α 1) (jdB 1 α) - jsMu d b (α 1) (α 4)‖)).trans
            (le_of_eq (by ring)))
    · rw [abs_of_pos T0, abs_of_nonneg (by positivity : 0 ≤ (α 0 + α 3)⁻¹ ^ k),
        abs_of_nonneg (by positivity : 0 ≤ (α 3 / (α 0 + α 3)) ^ c),
        abs_of_nonneg (by positivity : 0 ≤ α 3 ^ 2)]
      ring

/-! ### The reduced graph -/

private theorem jsV_nat {i : Bool} {m : JMon} (h : jsV i m = true) : ∃ a : ℕ,
    m.i = (i.toNat : ℤ) ∧ m.a = a ∧ m.a' = 0 ∧ (i = false → 1 ≤ a) := by
  simp only [jsV, Bool.and_eq_true, jpPos_iff, Poly.int_add_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := eq_zero_of_intIsZero h1
  rw [jp_sub_eq] at h1
  cases i <;> simp only [Bool.cond_true, Bool.cond_false] at h1 h2 <;>
    exact ⟨m.a.toNat, by simp; omega, by omega, eq_zero_of_intIsZero h3, by simp; try omega⟩

/-- The factor of the contracted block, relative to the frozen lines. -/
private noncomputable def blk (i : Bool) (m : JMon) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  2 ^ (d / 2) * ((2 ^ m.i * 2 ^ m.a * Real.exp (1 / 2) *
    (α 5 * ((jV α)⁻¹ ^ m.i * (α 5 / jV α) ^ m.a) * jsEA i α) : ℝ) : ℂ) * (jV α : ℂ) ^ (-d / 2)

private theorem low_factor (h : ∀ i, 0 < α i) (i : Bool) {m : JMon} (h1 : m.a' = 0) (h2 : m.n = 0)
    {t : ℝ} (ht : 0 ≤ t) : jsKer d 0 t (jsEA i α * jsEW 0 α * jsET 0 t α) α *
      (jdMon m 0 t α : ℂ) = blk i m d α * ((jdPre (jsFr α) : ℂ) * jdK d m 0 t (jsFr α)) := by
  have hf := jsFr_pos h
  have eB : jdB 0 (jsFr α) = jdB 0 α := by rw [jdB_zero, jdB_zero]; rfl
  have eW : jdW 0 (jsFr α) = jdW 0 α := by rw [jdW, eB]; rfl
  have eC := jdC_zero_fr t α
  have eT : jdT 0 t (jsFr α) = jdT 0 t α := by rw [jdT, eC]; rfl
  have eV : jV (jsFr α) = 2 := by norm_num [jV, jsFr]
  have hW := jdW_pos h (le_refl (0 : ℝ)); have hT := jdT_pos h le_rfl ht
  have two : (2 : ℂ) ^ (d / 2) * (2 : ℂ) ^ (-d / 2) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_div, add_neg_cancel, Complex.cpow_zero]
  have eE : Real.exp (-jdPhi 0 t (jsFr α)) = (Real.exp (1 / 2))⁻¹ * (jsEW 0 α * jsET 0 t α) := by
    rw [jdPhi, eB, eW, eC, eT, eV, jsEW, jsET, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp [jsFr]; ring
  have p2 (n : ℤ) : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_zpow]; norm_num
  have eM : 2 ^ m.i * 2 ^ m.a * jdMon m 0 t (jsFr α) * ((jV α)⁻¹ ^ m.i * (α 5 / jV α) ^ m.a) =
      jdMon m 0 t α := by
    have e5 : jsFr α 5 = 1 := rfl
    have e1 : jsFr α 1 = α 1 := rfl
    rw [jdMon, jdMon, eB, eW, eC, eT, eV, h1, e5, e1, one_div]
    simp only [zpow_zero, mul_one]
    linear_combination ((jdW 0 α)⁻¹ ^ m.j * (jdT 0 t α)⁻¹ ^ m.k * ((jdB 0 α / jdW 0 α) ^ m.b *
      (α 1 / jdW 0 α) ^ m.b') * (jdC 0 t α / jdT 0 t α) ^ m.c * (jV α)⁻¹ ^ m.i *
        (α 5 / jV α) ^ m.a) * (2 ^ m.i * 2⁻¹ ^ m.i * p2 m.a + p2 m.i)
  have eP : jdPre α = jdPre (jsFr α) * α 5 := by simp [jdPre, jsFr]
  have e0 : Real.exp (1 / 2) * (Real.exp (1 / 2))⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  rw [jsKer, blk, jdK, jdKer_eq d le_rfl ht hf, eW, eT, eV, eE, h2, cpow3 (jdV_pos h) hW hT,
    cpow3 two_pos hW hT, ← eM, eP]
  have e0' : (Real.exp (1 / 2) : ℂ) * ((Real.exp (1 / 2) : ℝ) : ℂ)⁻¹ = 1 := by exact_mod_cast e0
  generalize Real.exp (1 / 2) = E at *
  push_cast
  generalize (2 : ℂ) ^ (d / 2) = c1 at *
  generalize (2 : ℂ) ^ (-d / 2) = c2 at *
  linear_combination (-(jdPre (jsFr α) * α 5 * (jV α : ℂ) ^ (-d / 2) * (jdW 0 α : ℂ) ^ (-d / 2) *
    (jdT 0 t α : ℂ) ^ (-d / 2) * (jsEA i α * jsEW 0 α * jsET 0 t α) * (2 ^ m.i * 2 ^ m.a *
      jdMon m 0 t (jsFr α) * ((jV α : ℂ)⁻¹ ^ m.i * (α 5 / jV α : ℂ) ^ m.a)))) *
        (c1 * c2 * e0' + two)

private theorem blk_le (h : ∀ i, 0 < α i) (hd : ‖d - 4‖ ≤ 1 / 50) (i : Bool) {m : JMon}
    (hm : jsV i m = true) : ‖blk i m d α‖ ≤
      8 * (2 ^ m.i * 2 ^ m.a * Real.exp (1 / 2)) * jsB (α 2) (α 5) := by
  obtain ⟨a, e1, e2, -, ha⟩ := jsV_nat hm
  have v := jsV_blk h i ha
  have hV := jdV_pos h; have h5 := h 5
  have c : ‖(2 : ℂ) ^ (d / 2)‖ ≤ 8 := by
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    have e : (d / 2).re ≤ (3 : ℕ) := by have := (abs_le.1 h1).2; simp; linarith
    have := Complex.norm_cpow_eq_rpow_re_of_pos two_pos (d / 2)
    rw [Complex.ofReal_ofNat] at this
    rw [this]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two e).trans_eq ?_
    rw [Real.rpow_natCast]; norm_num
  rw [blk, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, e1, e2, ← mul_assoc, abs_mul,
    abs_of_nonneg (by positivity)]
  simp only [zpow_natCast]
  calc _ = 2 ^ i.toNat * 2 ^ a * Real.exp (1 / 2) * (α 5 * ((jV α)⁻¹ ^ i.toNat *
        (α 5 / jV α) ^ a) * |jsEA i α|) * (‖(2 : ℂ) ^ (d / 2)‖ * ‖(jV α : ℂ) ^ (-d / 2)‖) := by ring
    _ ≤ 2 ^ i.toNat * 2 ^ a * Real.exp (1 / 2) * (α 5 * ((jV α)⁻¹ ^ i.toNat *
        (α 5 / jV α) ^ a) * |jsEA i α|) * (8 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul c (jsPow_le hV hd) (norm_nonneg _) (by norm_num))
          (by positivity)
    _ = 8 * (2 ^ i.toNat * 2 ^ a * Real.exp (1 / 2)) * (α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) *
        ((jV α)⁻¹ ^ i.toNat * (α 5 / jV α) ^ a) * |jsEA i α|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

/-- One monomial of the reduced graph at `t = 1`. -/
private theorem dom_at {i : Bool} {m : JMon} (hm : jsV i m = true) (hj : jsOk false m = true) :
    Dm fun d α => blk i m d α * ((jdPre (jsFr α) : ℂ) * jdK d m 0 1 (jsFr α)) := by
  obtain ⟨g, hg, b⟩ := jsLow_dom measurable_jsB (fun _ _ => jsB_nonneg) jdI_jsB hj
  refine Dm.of_le hg (8 * (2 ^ m.i * 2 ^ m.a * Real.exp (1 / 2))) fun d hd α h => ?_
  have hf := jsFr_pos h
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jdPre_pos hf).le, jdK_le_zero]
  refine (mul_le_mul_of_nonneg_right (blk_le h hd i hm) (jsLowP_nonneg d m false hf)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b d hd α (mem_jdOrth.2 h)) (by positivity)

/-- One monomial of the difference between `t = 1` and `t = 0`. -/
private theorem dom_dt {i : Bool} {m : JMon} (hn : m.n = 0) (hm : jsV i m = true)
    (hj : (jpDt m).all (jsOk true) = true) : Dm fun d α => blk i m d α *
      ((jdPre (jsFr α) : ℂ) * (jdK d m 0 1 (jsFr α) - jdK d m 0 0 (jsFr α))) := by
  rw [List.all_eq_true] at hj
  have D (m' : JMon) (h : m' ∈ jpDt m) : Dm fun d α =>
      ((jsB (α 2) (α 5) * jsLowP d m' true (jsFr α) : ℝ) : ℂ) := by
    obtain ⟨g, hg, b⟩ := jsLow_dom measurable_jsB (fun _ _ => jsB_nonneg) jdI_jsB (hj m' h)
    refine ⟨g, hg, fun d hd α hα => ?_⟩
    have h := mem_jdOrth.1 hα
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (jsB_nonneg (h 2) (h 5))
      (jsLowP_nonneg _ _ _ (jsFr_pos h)))]
    exact b d (mem4 hd) α hα
  have D4 : Dm fun d α => ((‖(m.c : ℂ)‖ : ℝ) : ℂ) * ((jsB (α 2) (α 5) *
      jsLowP d (m.mul ⟨0, -1, 1, 0, 0, 1, 1, -1, 0⟩) true (jsFr α) : ℝ) : ℂ) := by
    cases hc : intIsZero m.c
    · exact (D _ (by simp [jpDt, hc])).cont continuousOn_const
    · simpa [eq_zero_of_intIsZero hc] using SepDom.zero
  have D1 := (D (m.mul ⟨0, -1, 1, 0, 0, 1, 1, 0, 0⟩) (by simp [jpDt])).cont
    (c := fun d => ((‖-(d / 2) - m.k - m.c‖ : ℝ) : ℂ)) (by fun_prop)
  have D2 := (D (m.mul ⟨0, -1, 0, 0, 0, 1, 1, 1, 0⟩) (by simp [jpDt])).cont (c := fun _ => 2)
    continuousOn_const
  have D3 := D (m.mul ⟨0, -1, 0, 0, 0, 1, 1, 2, 0⟩) (by simp [jpDt])
  refine (Dm.cont (((D1.add D4).add D2).add D3) (c := fun _ =>
    ((8 * (2 ^ m.i * 2 ^ m.a * Real.exp (1 / 2)) : ℝ) : ℂ)) continuousOn_const).mono
      fun d hd α hα => ?_
  have h := mem_jdOrth.1 hα; have hf := jsFr_pos h
  have k := jdK_diff_t_zero d m hn hf
  simp only [jdDt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg,
    Complex.norm_ofNat, norm_one, one_mul, add_zero] at k
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jdPre_pos hf).le]
  refine (mul_le_mul (blk_le h (mem4 hd) i hm) k (by have := (jdPre_pos hf).le; positivity)
    (mul_nonneg (by positivity) (jsB_nonneg (h 2) (h 5)))).trans ?_
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

private theorem kl_split {f : JMon → Bool} {l : LinComb} (hc : jpChk f l = true) {d : ℂ} {t : ℝ}
    (ht : 0 ≤ t) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) (i : Bool)
    (hf : ∀ m, f m = true → jsV i m = true) :
    jsKL d 0 t (jsEA i α * jsEW 0 α * jsET 0 t α) l α = ((jpSplit l).map fun p =>
      Poly.eval d p.1 * (blk i p.2 d α * ((jdPre (jsFr α) : ℂ) * jdK d p.2 0 t (jsFr α)))).sum := by
  obtain ⟨e, hp⟩ := jpChk_sound (d := d) (s := 0) (t := t) hc h le_rfl
  have e' : jpEv d 0 t α l =
      ((jpSplit l).map fun p => Poly.eval d p.1 * (jdMon p.2 0 t α : ℂ)).sum := by
    refine mul_right_cancel₀ (Complex.exp_ne_zero _ : jdKer d 0 t α ≠ 0) (e.trans ?_)
    rw [jpG, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hq => ?_)
    rw [jdK, (hp p hq).1, pow_zero, one_mul, mul_assoc]; rfl
  rw [jsKL, e', ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p hq => ?_)
  obtain ⟨-, -, -, h1, -⟩ := jsV_nat (hf _ (hp p hq).2)
  rw [mul_left_comm, low_factor h i h1 (hp p hq).1 ht]

private theorem dom_lowDiff (i : Bool) {X : JForest → LinComb}
    (ha : jpChk (fun m => jsV i m && jsOk false m) (jsSd X) = true)
    (hb : jpChk (fun m => jsV i m && (jpDt m).all (jsOk true)) (jsSb X) = true) :
    Dm (jsLowDiff i X) := by
  have o : ∀ j : Fin 6, 0 < (fun _ : Fin 6 => (1 : ℝ)) j := fun _ => one_pos
  have pa := (jpChk_sound (d := 4) (s := 1) (t := 1) ha o zero_le_one).2
  have pb := (jpChk_sound (d := 4) (s := 1) (t := 1) hb o zero_le_one).2
  simp only [Bool.and_eq_true] at pa pb
  refine ((SepDom.list (jpSplit (jsSd X)) _ fun p hp => (dom_at (pa p hp).2.1 (pa p hp).2.2).cont
    (continuous_polyEval p.1).continuousOn).add (SepDom.list (jpSplit (jsSb X)) _ fun p hp =>
      (dom_dt (pb p hp).1 (pb p hp).2.1 (pb p hp).2.2).cont
        (continuous_polyEval p.1).continuousOn)).mono fun d _ α hα => le_of_eq (congrArg _ ?_)
  have h := mem_jdOrth.1 hα
  have k1 := kl_split ha (d := d) zero_le_one h i fun m hm => (Bool.and_eq_true _ _ ▸ hm).1
  have k2 := kl_split hb (d := d) zero_le_one h i fun m hm => (Bool.and_eq_true _ _ ▸ hm).1
  have k3 := kl_split hb (d := d) le_rfl h i fun m hm => (Bool.and_eq_true _ _ ▸ hm).1
  have S (L : List (Poly × JMon)) (f g : Poly × JMon → ℂ) :
      (L.map fun p => f p - g p).sum = (L.map f).sum - (L.map g).sum := by
    induction L with
    | nil => simp
    | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simp only [mul_sub, S]
  rw [← k1, ← k2, ← k3, jsLowDiff, jsKL, jsKL, jsKL, jsKL, jsSd, jsEv_sum]
  simp
  ring

/-- **The change from the pilot damping to the sharp damping is dominated**, for all complex `d`
with `‖d - 4‖ ≤ 1 / 50`. -/
theorem jSharp_sub_jSub_dominated : SepDom volume jdOrth (closedBall (4 : ℂ) (1 / 50))
    fun d α => jSharp d α - jSub d α := by
  have hl := jsLab_Q
  simp only [Bool.and_eq_true] at hl
  have den : ∀ d ∈ closedBall (4 : ℂ) (1 / 50), (d + 2) * (d - 1) ≠ 0 := by
    intro d hd h0
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans (mem4 hd)
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    have := (abs_le.1 h1).1
    rcases mul_eq_zero.1 h0 with h | h <;> · have := congrArg Complex.re h; simp at this; linarith
  have c1 : ContinuousOn (fun d : ℂ => -(d - 1) * (d - 2) / (8 * ((d + 2) * (d - 1))))
      (closedBall 4 (1 / 50)) := ContinuousOn.div (by fun_prop) (by fun_prop) fun d hd =>
    mul_ne_zero (by norm_num) (den d hd)
  have c2 : ContinuousOn (fun d : ℂ => -(d - 1) * (d - 2) / 8) (closedBall 4 (1 / 50)) := by
    fun_prop
  have c3 : ContinuousOn (fun d : ℂ => -(-(d - 1) * (d - 2) / 4)) (closedBall 4 (1 / 50)) := by
    fun_prop
  have m1 : ContinuousOn (fun _ : ℂ => (-1 : ℂ)) (closedBall 4 (1 / 50)) := continuousOn_const
  have t1 := ((dom_prod false hl.2.1).add (dom_prod false hl.1.2.2)).add
    ((dom_lowDiff false jsChk_a1 jsChk_b1).cont m1)
  have t2 := (dom_prod true hl.2.2).add ((dom_lowDiff true jsChk_a2 jsChk_b2).cont m1)
  refine (((Dm.cont t1 c1).add (Dm.cont t2 c2)).add
    (Dm.cont (dom_Pv.add dom_Pu) c3)).mono fun d hd α hα =>
    le_of_eq ?_
  rw [jSharp_sub_eq (den d hd) (mem_jdOrth.1 hα)]
  congr 1; ring

/-- **The density of f3j with sharp damping is dominated near dimension four.** -/
theorem jSharp_dominated : ∃ δ > (0 : ℝ), ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g {α | ∀ i, 0 < α i} ∧
      ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖jSharp d α‖ ≤ g α := by
  obtain ⟨δ, hδ, g, hg, b⟩ := jSub_dominated
  obtain ⟨g', hg', b'⟩ := jSharp_sub_jSub_dominated
  have eO : jdOrth = {α : Fin 6 → ℝ | ∀ i, 0 < α i} := by ext; exact mem_jdOrth
  refine ⟨min δ (1 / 50), by positivity, fun α => g α + g' α, hg.add (eO ▸ hg'),
    fun d hd α h => ?_⟩
  rw [← add_sub_cancel (jSub d α) (jSharp d α)]
  refine (norm_add_le _ _).trans (add_le_add (b d (hd.trans_le (min_le_left _ _)) α h) (b' d ?_ α
    (mem_jdOrth.2 h)))
  rw [mem_closedBall, dist_eq_norm]
  exact hd.le.trans (min_le_right _ _)

end QED.ThreeLoopE.SetEF3j
