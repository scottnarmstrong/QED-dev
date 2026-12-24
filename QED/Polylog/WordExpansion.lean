/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionClass
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Words with moving positive letters: expansions along finitely many rays

Coordinates: `X = log x`, `Y = -log y ≥ 0`. `WexpMem M f` says that on `Y ≥ 0` the function `f` is a
finite sum of terms `Y ^ k h (X + m Y)` with `m ∈ M` and `h` in the one-variable class `WexpE`, and
of terms of class `WexpFam a` with `a < 0`. The term with `m` lives at the scale `x ∼ y ^ m`.

The class is closed under products and under the regularized primitive in `X`. A letter `c` of
exponent `m` (`WexpLetter m c`: `c = γ y ^ m (1 + O(y ^ δ))`, `γ > 0`, and `c` is bounded below by a
multiple of `y ^ m`) has its kernel in the class. So every word in such letters and in the letter
`0`, of any length, is in the class (`wexp_word`).
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

/-- Finite sums of ray terms with slopes in `M`, up to terms that are uniformly small in `y`. -/
inductive WexpMem (M : Set ℝ) : (ℝ → ℝ → ℝ) → Prop
  | ray (k : ℕ) {m : ℝ} (hm : m ∈ M) {h : ℝ → ℝ} (hh : WexpE h) :
      WexpMem M fun X Y => Y ^ k * h (X + m * Y)
  | small {a : ℝ} (ha : a < 0) {s : ℝ → ℝ → ℝ} (hs : WexpFam a s) : WexpMem M s
  | add {f g : ℝ → ℝ → ℝ} (hf : WexpMem M f) (hg : WexpMem M g) :
      WexpMem M fun X Y => f X Y + g X Y
  | congr {f g : ℝ → ℝ → ℝ} (hf : WexpMem M f) (hfg : ∀ X Y, 0 ≤ Y → f X Y = g X Y) :
      WexpMem M g

/-- Polynomials in `X` with coefficients that grow more slowly than every exponential in `Y`. -/
def WexpTame (f : ℝ → ℝ → ℝ) : Prop := ∀ b, 0 < b → WexpPoly b f

namespace WexpTame

variable {f g : ℝ → ℝ → ℝ}

theorem mul (hf : WexpTame f) (hg : WexpTame g) : WexpTame fun X Y => f X Y * g X Y :=
  fun b hb => by simpa using (hf (b / 2) (half_pos hb)).mul (hg (b / 2) (half_pos hb))

theorem pow_right (k : ℕ) : WexpTame fun _ Y => Y ^ k := fun b hb => by
  obtain ⟨C, _, h⟩ := wexp_pow_le k hb
  simpa using WexpPoly.mono (a := b) 0 (fun Y => Y ^ k) (measurable_id.pow_const k) C fun Y hY => by
    simpa [abs_of_nonneg hY] using h Y

theorem const (c : ℝ) : WexpTame fun _ _ => c := fun b hb => by
  simpa using WexpPoly.mono (a := b) 0 (fun _ => c) measurable_const |c| fun Y hY =>
    le_mul_of_one_le_right (abs_nonneg c) (one_le_exp (by positivity))

theorem left : WexpTame fun X _ => X := fun b hb => by
  simpa using WexpPoly.mono (a := b) 1 (fun _ => 1) measurable_const 1 fun Y hY => by
    simpa using one_le_exp (mul_nonneg hb.le hY)

theorem ray (P : Polynomial ℝ) (m : ℝ) : WexpTame fun X Y => P.eval (X + m * Y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact fun b hb => by simpa using (hp b hb).add (hq b hb)
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    refine (const c).mul ?_
    induction n with
    | zero => simpa using const 1
    | succ n ih =>
      simp only [pow_succ]
      refine ih.mul fun b hb => (left b hb).add ?_
      simpa using ((const m).mul (pow_right 1)) b hb

end WexpTame

/-- A ray term is in the uniform class at every positive exponent. -/
theorem wexpFam_ray {h : ℝ → ℝ} (hh : WexpE h) (k : ℕ) (m : ℝ) {a : ℝ} (ha : 0 < a) :
    WexpFam a fun X Y => Y ^ k * h (X + m * Y) := by
  have h2 := half_pos ha
  obtain ⟨P, Q, h3, h4⟩ := hh.expansion
  have h5 : WexpFam (a / 2) fun X Y => h (X + m * Y) := by
    have h6 : Continuous h := WexpFam.cont hh 0 le_rfl
    exact ⟨h6.measurable.comp (measurable_fst.add (measurable_const.mul measurable_snd)),
      fun Y _ => by fun_prop, ⟨_, WexpTame.ray P m _ h2, h3.shift (.inl rfl) m h2⟩,
      ⟨_, WexpTame.ray Q m _ h2, h4.shift (.inr rfl) m h2⟩⟩
  simpa using (WexpFam.of_poly (WexpTame.pow_right k _ h2)).mul h5

namespace WexpMem

variable {M : Set ℝ} {f g : ℝ → ℝ → ℝ} {m m' : ℝ} {h h' : ℝ → ℝ}

theorem ray' (k : ℕ) (hm : m ∈ M) (hh : WexpE h) :
    WexpMem M fun X Y => h (X + m * Y) * Y ^ k :=
  (WexpMem.ray k hm hh).congr fun _ _ _ => mul_comm _ _

/-- Polynomials along another direction are absorbed by a ray term. -/
theorem ray_poly (P : Polynomial ℝ) (hm : m ∈ M) (hh : WexpE h) (k : ℕ) (c : ℝ) :
    WexpMem M fun X Y => Y ^ k * h (X + m * Y) * P.eval (X + m * Y + c * Y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr fun X Y _ => by rw [Polynomial.eval_add]; ring
  | monomial n q =>
    simp only [Polynomial.eval_monomial]
    induction n generalizing h k with
    | zero => exact (ray k hm (hh.mul (.const q))).congr fun X Y _ => by ring
    | succ n ih =>
      refine ((ih (hh.mul .id) k).add (ih (hh.mul (.const c)) (k + 1))).congr fun X Y _ => ?_
      ring

theorem mul_const (hf : WexpMem M f) (q : ℝ) : WexpMem M fun X Y => q * f X Y := by
  induction hf with
  | ray k hm hh => exact (ray k hm ((WexpE.const q).mul hh)).congr fun X Y _ => by ring
  | small ha hs =>
    have h1 := hs.mul (WexpE.const q)
    rw [add_zero] at h1
    exact (small ha h1).congr fun X Y _ => by ring
  | add _ _ h1 h2 => exact (h1.add h2).congr fun X Y _ => by ring
  | congr _ hfg h1 => exact h1.congr fun X Y hY => by rw [hfg X Y hY]

theorem sub (hf : WexpMem M f) (hg : WexpMem M g) : WexpMem M fun X Y => f X Y - g X Y :=
  (hf.add (hg.mul_const (-1))).congr fun X Y _ => by ring

theorem const (h0 : 0 ∈ M) (q : ℝ) : WexpMem M fun _ _ => q :=
  (ray 0 h0 (.const q)).congr fun X Y _ => by simp

/-- Functions of `Y` alone: polynomials. -/
theorem poly_right (h0 : 0 ∈ M) (P : Polynomial ℝ) (k : ℕ) (m : ℝ) :
    WexpMem M fun _ Y => Y ^ k * P.eval (m * Y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr fun X Y _ => by rw [Polynomial.eval_add]; ring
  | monomial n q =>
    exact (ray (k + n) h0 (.const (q * m ^ n))).congr fun X Y _ => by
      rw [Polynomial.eval_monomial]; ring

/-- The product of the two one-sided remainders at scales `y ^ m ≪ y ^ m'` is small. -/
theorem rate_cross {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (hlt : m' < m)
    (h1 : WexpRate (-1) 0 fun X _ => h X) (h2 : WexpRate 1 0 fun X _ => h' X) :
    ∃ a₀ < 0, ∀ a, a₀ ≤ a → WexpRate ς a fun X Y => h (X + m * Y) * h' (X + m' * Y) := by
  obtain ⟨e, he, h1⟩ := h1
  obtain ⟨e', he', h2⟩ := h2
  have hd : 0 < m - m' := sub_pos.2 hlt
  set ε₁ := min e e' / 2 with hε₁
  have hm := lt_min he he'
  have h3 : 0 < ε₁ := half_pos hm
  have h4 : 2 * ε₁ ≤ e := by have := min_le_left e e'; linarith
  have h5 : 2 * ε₁ ≤ e' := by have := min_le_right e e'; linarith
  refine ⟨-(ε₁ * (m - m') / 2), by linarith [mul_pos h3 hd], fun a ha =>
    ⟨min ε₁ (ε₁ * (m - m') / 2 / (|m| + 1)), lt_min h3 (by positivity), fun ε k1 k2 => ?_⟩⟩
  have k3 : ε < ε₁ := k2.trans_le (min_le_left _ _)
  have k4 : ε * (|m| + 1) < ε₁ * (m - m') / 2 :=
    (lt_div_iff₀ (by positivity)).1 (k2.trans_le (min_le_right _ _))
  have hς' : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have k5 : |ς * ε| = ε := by rw [abs_mul, hς', one_mul, abs_of_pos k1]
  obtain ⟨k6, k7⟩ := abs_le.1 k5.le
  obtain ⟨C, hC, h1⟩ := h1 (ε₁ - ς * ε) (by linarith) (by linarith)
  obtain ⟨C', hC', h2⟩ := h2 ε₁ h3 (by linarith)
  refine ⟨C * C', by positivity, fun X Y hY => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (h1 (X + m * Y) 0 le_rfl) (h2 (X + m' * Y) 0 le_rfl) (abs_nonneg _)
    (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have k8 : ς * ε * m ≤ ε * |m| := by
    calc
      _ ≤ |ς * ε * m| := le_abs_self _
      _ = _ := by rw [abs_mul, k5]
  have k9 : (ς * ε * m - ε₁ * (m - m')) * Y ≤ a * Y :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg m]) hY
  linarith

/-- Two scales decouple, up to a term that is small. -/
theorem ray_mul_ray (hm : m ∈ M) (hm' : m' ∈ M) (hlt : m' < m) (hh : WexpE h) (hh' : WexpE h')
    (k k' : ℕ) :
    WexpMem M fun X Y => (Y ^ k * h (X + m * Y)) * (Y ^ k' * h' (X + m' * Y)) := by
  obtain ⟨P, Q, _, h2⟩ := hh.expansion
  obtain ⟨P', Q', h1', _⟩ := hh'.expansion
  have t1 := ray_poly P' hm hh (k + k') (m' - m)
  have t2 := ray_poly Q hm' hh' (k + k') (m - m')
  have t3 := ray_poly P' hm (WexpE.poly Q) (k + k') (m' - m)
  obtain ⟨a, ha, r1⟩ := rate_cross (.inl rfl) hlt h2 h1'
  obtain ⟨a', ha', r2⟩ := rate_cross (.inr rfl) hlt h2 h1'
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt ha ha')
  have hc : Continuous h := WexpFam.cont hh 0 le_rfl
  have hc' : Continuous h' := WexpFam.cont hh' 0 le_rfl
  have hQ := Q.continuous
  have hP' := P'.continuous
  have t4 : WexpFam b fun X Y =>
      (h (X + m * Y) - Q.eval (X + m * Y)) * (h' (X + m' * Y) - P'.eval (X + m' * Y)) := by
    refine ⟨Continuous.measurable (by fun_prop), fun Y _ => by fun_prop, ⟨_, .zero, ?_⟩,
      ⟨_, .zero, ?_⟩⟩
    · simpa using r1 b ((le_max_left _ _).trans hb.le)
    · simpa using r2 b ((le_max_right _ _).trans hb.le)
  have t5 := (WexpFam.of_poly (WexpTame.pow_right (k + k') (-b / 2) (by linarith))).mul t4
  refine (((t1.add t2).sub t3).add (small (by linarith) t5)).congr fun X Y _ => ?_
  rw [show X + m * Y + (m' - m) * Y = X + m' * Y by ring,
    show X + m' * Y + (m - m') * Y = X + m * Y by ring]
  ring

/-- **Closure under products.** -/
theorem mul (hf : WexpMem M f) (hg : WexpMem M g) : WexpMem M fun X Y => f X Y * g X Y := by
  induction hf with
  | @ray k m hm h hh =>
    induction hg with
    | @ray k' m' hm' h' hh' =>
      rcases lt_trichotomy m m' with hlt | rfl | hlt
      · exact (ray_mul_ray hm' hm hlt hh' hh k' k).congr fun X Y _ => by ring
      · exact (ray (k + k') hm (hh.mul hh')).congr fun X Y _ => by ring
      · exact ray_mul_ray hm hm' hlt hh hh' k k'
    | @small a ha s hs =>
      exact small (by linarith) ((wexpFam_ray hh k m (a := -a / 2) (by linarith)).mul hs)
    | add _ _ h1 h2 => exact (h1.add h2).congr fun X Y _ => by ring
    | congr _ hfg h1 => exact h1.congr fun X Y hY => by rw [hfg X Y hY]
  | @small a ha s hs =>
    induction hg with
    | @ray k' m' hm' h' hh' =>
      exact small (by linarith) (hs.mul (wexpFam_ray hh' k' m' (a := -a / 2) (by linarith)))
    | small ha' hs' => exact small (by linarith) (hs.mul hs')
    | add _ _ h1 h2 => exact (h1.add h2).congr fun X Y _ => by ring
    | congr _ hfg h1 => exact h1.congr fun X Y hY => by rw [hfg X Y hY]
  | add _ _ h1 h2 => exact (h1.add h2).congr fun X Y _ => by ring
  | congr _ hfg h1 => exact h1.congr fun X Y hY => by rw [hfg X Y hY]

theorem list_sum (h0 : 0 ∈ M) {β : Type*} (L : List β) {F : β → ℝ → ℝ → ℝ}
    (h : ∀ q ∈ L, WexpMem M (F q)) : WexpMem M fun X Y => (L.map fun q => F q X Y).sum := by
  induction L with
  | nil => simpa using const h0 0
  | cons q L ih =>
    simpa using (h q List.mem_cons_self).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem _root_.QED.Polylog.mwordReg_eval_log (P : Polynomial ℝ) :
    MwordReg (𝓝[>] 0) (fun x => P.eval (log x)) (P.coeff 0) := ⟨P, rfl, fun n => by simp⟩

/-- **Closure under the regularized primitive.** -/
theorem prim (h0 : 0 ∈ M) (hf : WexpMem M f) : ∃ G, WexpMem M G ∧ WexpPrim G f := by
  induction hf with
  | @ray k m hm h hh =>
    obtain ⟨H, h1, h2, _⟩ := hh.prim
    obtain ⟨P, _, h3, _⟩ := h1.expansion
    refine ⟨_, (ray k hm h1).sub (poly_right h0 P k m), fun Y hY => ⟨fun X => ?_, ?_⟩⟩
    · exact (((h2 (X + m * Y)).comp_add_const X (m * Y)).const_mul (Y ^ k)).sub_const _
    · obtain ⟨e, he, h3⟩ := h3
      obtain ⟨C, hC, h3⟩ := h3 _ (half_pos he) (half_lt_self he)
      have r1 := wexp_reg_of_rate (e := fun X => H (X + m * Y) - P.eval (X + m * Y))
        (C := C * exp (e / 2 * (m * Y))) (half_pos he) fun X => by
          refine (h3 (X + m * Y) 0 le_rfl).trans (le_of_eq ?_)
          rw [← wexp_split]
          ring_nf
      have r2 := mwordReg_eval_log (P.comp (.X + .C (m * Y)))
      rw [Polynomial.coeff_zero_eq_eval_zero] at r2
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add] at r2
      have r3 := ((r1.add r2).sub (mwordReg_const _ (P.eval (m * Y)))).const_mul (Y ^ k)
      simp only [zero_add, sub_self, mul_zero] at r3
      exact r3.congr (Eventually.of_forall fun x => by ring)
  | small ha hs =>
    obtain ⟨G, h1, h2⟩ := hs.prim
    exact ⟨G, small ha h1, h2⟩
  | add _ _ h1 h2 =>
    obtain ⟨F, h1, h3⟩ := h1
    obtain ⟨G, h2, h4⟩ := h2
    exact ⟨_, h1.add h2, fun Y hY => ⟨fun X => ((h3 Y hY).1 X).add ((h4 Y hY).1 X), by
      simpa using (h3 Y hY).2.add (h4 Y hY).2⟩⟩
  | congr _ hfg h1 =>
    obtain ⟨G, h1, h2⟩ := h1
    exact ⟨G, h1, fun Y hY => ⟨fun X => hfg X Y hY ▸ (h2 Y hY).1 X, (h2 Y hY).2⟩⟩

/-- The restriction to `y = 1`. -/
theorem restrict (hf : WexpMem M f) : WexpE fun X => f X 0 := by
  induction hf with
  | @ray k m hm h hh => simpa [mul_comm] using hh.mul (.const ((0 : ℝ) ^ k))
  | small _ hs => exact .of_fam hs
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => simpa only [hfg _ 0 le_rfl] using h1

/-- Functions of `y` alone. -/
theorem right_var (h0 : 0 ∈ M) (hh : WexpE h) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    WexpMem M fun _ Y => h (ς * Y) := by
  obtain ⟨P, Q, ⟨e, he, h1⟩, e', he', h2⟩ := hh.expansion
  obtain ⟨R, ε, hε, C, hR⟩ : ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∃ C : ℝ, ∀ Y, 0 ≤ Y →
      |h (ς * Y) - R.eval (ς * Y)| ≤ C * exp (-ε * Y) := by
    rcases hς with rfl | rfl
    · obtain ⟨C, _, h2⟩ := h2 _ (half_pos he') (half_lt_self he')
      exact ⟨Q, _, half_pos he', C, fun Y _ => by simpa using h2 (1 * Y) 0 le_rfl⟩
    · obtain ⟨C, _, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
      exact ⟨P, _, half_pos he, C, fun Y _ => by simpa using h1 (-1 * Y) 0 le_rfl⟩
  have hc : Continuous h := WexpFam.cont hh 0 le_rfl
  have hR' := R.continuous
  refine ((poly_right h0 R 0 ς).add (small (neg_lt_zero.2 hε) (.of_poly (.mono 0
    (fun Y => h (ς * Y) - R.eval (ς * Y)) (Continuous.measurable (by fun_prop)) C hR)))).congr
    fun X Y _ => by ring

end WexpMem

/-! ### Letters and words -/

/-- The letter `c` behaves like `γ y ^ m` with a power rate, and is bounded below by a multiple of
`y ^ m`, for all `0 < y ≤ 1`; here `y = exp (-Y)`. -/
def WexpLetter (m : ℝ) (c : ℝ → ℝ) : Prop :=
  Measurable c ∧ ∃ γ μ C δ : ℝ, 0 < γ ∧ 0 < μ ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ Y, 0 ≤ Y →
    μ * exp (-(m * Y)) ≤ c Y ∧ |c Y - γ * exp (-(m * Y))| ≤ C * exp (-(m * Y) - δ * Y)

theorem WexpLetter.pos {m : ℝ} {c : ℝ → ℝ} (h : WexpLetter m c) {Y : ℝ} (hY : 0 ≤ Y) : 0 < c Y := by
  obtain ⟨_, γ, μ, C, δ, _, hμ, _, _, h⟩ := h
  exact (mul_pos hμ (exp_pos _)).trans_le (h Y hY).1

/-- The letter `1`. -/
theorem wexpLetter_one : WexpLetter 0 fun _ => 1 :=
  ⟨measurable_const, 1, 1, 0, 1, one_pos, one_pos, le_rfl, one_pos, fun Y _ => by simp⟩

/-- `min (u, 1 / u)` at `u = exp T` is below both exponentials of rate at most one. -/
theorem wexp_min_le {ς ε T : ℝ} (hς : ς = 1 ∨ ς = -1) (h0 : 0 < ε) (h1 : ε < 1) :
    min (exp T) (exp (-T)) ≤ exp (ς * ε * T) := by
  rcases le_total T 0 with h | h
  · refine (min_le_left _ _).trans (exp_le_exp.2 ?_)
    rcases hς with rfl | rfl <;> nlinarith
  · refine (min_le_right _ _).trans (exp_le_exp.2 ?_)
    rcases hς with rfl | rfl <;> nlinarith

/-- The kernel of a constant letter. -/
theorem wexpE_kernel {γ : ℝ} (hγ : 0 < γ) : WexpE fun T => exp T * (exp T + γ)⁻¹ := by
  have hc : Continuous fun T => exp T * (exp T + γ)⁻¹ :=
    continuous_exp.mul (Continuous.inv₀ (by fun_prop) fun T => by positivity)
  have one : WexpPoly 0 fun _ _ => 1 := by
    simpa using WexpPoly.mono (a := 0) 0 (fun _ => 1) measurable_const 1 fun Y _ => by simp
  refine ⟨hc.measurable.comp measurable_fst, fun _ _ => hc, ⟨_, .zero, 1, one_pos,
    fun ε h1 h2 => ⟨max 1 γ⁻¹, by positivity, fun T Y _ => ?_⟩⟩, ⟨_, one, 1, one_pos,
    fun ε h1 h2 => ⟨max 1 γ, by positivity, fun T Y _ => ?_⟩⟩⟩
  · have hT := exp_pos T
    beta_reduce
    rw [sub_zero, abs_of_pos (by positivity), zero_mul, add_zero, one_mul]
    rcases le_total T 0 with h | h
    · refine mul_comm (exp T) _ ▸ mul_le_mul ((inv_anti₀ hγ (by linarith)).trans
        (le_max_right _ _)) (exp_le_exp.2 (by nlinarith)) hT.le (by positivity)
    · refine le_trans ?_ (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (one_le_exp (by positivity)))
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
  · have hT := exp_pos T
    beta_reduce
    rw [show exp T * (exp T + γ)⁻¹ - 1 = -(γ * (exp T + γ)⁻¹) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity), zero_mul, add_zero]
    rcases le_total T 0 with h | h
    · refine le_trans ?_ (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (one_le_exp (by nlinarith)))
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    · refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
      refine (inv_anti₀ hT (by linarith)).trans ?_
      rw [← exp_neg]
      exact exp_le_exp.2 (by nlinarith)

/-- **The kernel of a moving letter is in the class.** -/
theorem WexpLetter.kernel {M : Set ℝ} {m : ℝ} (hm : m ∈ M) {c : ℝ → ℝ} (hc : WexpLetter m c) :
    WexpMem M fun X Y => exp X * (exp X + c Y)⁻¹ := by
  obtain ⟨hcm, γ, μ, C, δ, hγ, hμ, hC, hδ, h⟩ := hc
  set s : ℝ → ℝ → ℝ := fun X Y => if 0 ≤ Y then
    exp X * (exp X + c Y)⁻¹ - exp (X + m * Y) * (exp (X + m * Y) + γ)⁻¹ else 0 with hs
  have hpos (Y : ℝ) (hY : 0 ≤ Y) : 0 < c Y := (mul_pos hμ (exp_pos _)).trans_le (h Y hY).1
  have key {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : WexpRate ς (-δ / 2) s := by
    refine ⟨min 1 (δ / 2 / (|m| + 1)), lt_min one_pos (by positivity), fun ε h1 h2 => ?_⟩
    have h3 : ε * (|m| + 1) < δ / 2 :=
      (lt_div_iff₀ (by positivity)).1 (h2.trans_le (min_le_right _ _))
    refine ⟨C * max 1 (μ * γ)⁻¹, by positivity, fun X Y hY => ?_⟩
    obtain ⟨k1, k2⟩ := h Y hY
    have hc0 := hpos Y hY
    set E := exp (-(m * Y)) with hE
    have hE0 : 0 < E := exp_pos _
    set u := exp (X + m * Y) with hu
    have hu0 : 0 < u := exp_pos _
    have huE : exp X = u * E := by rw [hu, hE, ← exp_add]; ring_nf
    have e1 : s X Y = -(c Y - γ * E) * (u * ((u * E + c Y) * (u + γ))⁻¹) := by
      rw [hs]
      simp only [hY, ↓reduceIte]
      rw [← hu, huE]
      field_simp
      ring
    have e2 : u * ((u * E + c Y) * (u + γ))⁻¹ ≤ E⁻¹ * (max 1 (μ * γ)⁻¹ * min u u⁻¹) := by
      have e3 : (u * ((u * E + c Y) * (u + γ))⁻¹) ≤ E⁻¹ * (u * ((u + μ) * (u + γ))⁻¹) := by
        rw [← mul_assoc, mul_comm E⁻¹, mul_assoc, ← mul_inv]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hu0.le
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      refine e3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total u u⁻¹ with hle | hle
      · rw [min_eq_left hle, mul_comm]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hu0.le
        exact inv_anti₀ (by positivity) (by gcongr <;> linarith)
      · rw [min_eq_right hle]
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hu0]
        exact mul_le_mul (by linarith) (by linarith) hu0.le (by positivity)
    have e4 := wexp_min_le (T := X + m * Y) hς h1 (h2.trans_le (min_le_left _ _))
    rw [exp_neg, ← hu] at e4
    rw [e1, abs_mul, abs_neg, abs_of_pos (a := u * _) (by positivity)]
    have e5 : exp (-(m * Y) - δ * Y) * E⁻¹ = exp (-(δ * Y)) := by
      rw [hE, ← exp_neg, ← exp_add]; ring_nf
    have e6 : ς * ε * m * Y ≤ δ / 2 * Y := by
      refine mul_le_mul_of_nonneg_right ?_ hY
      have : ς * m ≤ |m| := by
        rcases hς with rfl | rfl
        · simpa using le_abs_self m
        · simpa using neg_le_abs m
      nlinarith
    calc
      _ ≤ C * exp (-(m * Y) - δ * Y) *
          (E⁻¹ * (max 1 (μ * γ)⁻¹ * exp (ς * ε * (X + m * Y)))) :=
        mul_le_mul k2 (e2.trans (by gcongr)) (by positivity) (by positivity)
      _ = C * max 1 (μ * γ)⁻¹ * (exp (-(δ * Y)) * exp (ς * ε * (X + m * Y))) := by
        rw [← e5]; ring
      _ ≤ _ := by
        rw [← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        linarith
  have hfam : WexpFam (-δ / 2) s := by
    refine ⟨?_, fun Y hY => ?_, ⟨_, .zero, by simpa using key (.inl rfl)⟩,
      ⟨_, .zero, by simpa using key (.inr rfl)⟩⟩
    · refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
      fun_prop
    · simp only [hs, hY, ↓reduceIte]
      have := hpos Y hY
      refine Continuous.sub ?_ ?_
      · exact continuous_exp.mul (Continuous.inv₀ (by fun_prop) fun T => by positivity)
      · exact (WexpFam.cont (wexpE_kernel hγ) 0 le_rfl).comp (continuous_id.add continuous_const)
  refine ((WexpMem.ray 0 hm (wexpE_kernel hγ)).add (.small (by linarith) hfam)).congr
    fun X Y hY => ?_
  simp only [hs, hY, ↓reduceIte]
  ring

/-- Words in the class from kernels in the class. The letters are nonnegative functions `c Y`. -/
theorem wexp_word_of_kernel {M : Set ℝ} (h0 : 0 ∈ M) {w : List (ℝ → ℝ)}
    (hw : ∀ c ∈ w, (∀ Y, 0 ≤ Y → 0 ≤ c Y) ∧ WexpMem M fun X Y => exp X * (exp X + c Y)⁻¹) :
    WexpMem M fun X Y => mword (w.map (· Y)) (exp X) := by
  induction w with
  | nil => simpa using WexpMem.const h0 1
  | cons c w ih =>
    obtain ⟨G, h1, h2⟩ := ((hw c List.mem_cons_self).2.mul
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))).prim h0
    refine h1.congr fun X Y hY => ?_
    have hn : ∀ r ∈ (c :: w).map (· Y), 0 ≤ r := fun r hr => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
      exact (hw b hb).1 Y hY
    have hX := exp_pos X
    have := mword_eq_of_deriv (f := fun x => G (log x) Y) (g := mword ((c :: w).map (· Y)))
      (d := fun x => (x + c Y)⁻¹ * mword (w.map (· Y)) x) (B := exp X + 1) (c := 0)
      (fun x hx => ?_) (fun x hx => mword_hasDerivAt hn hx.1) (h2 Y hY).2
      (by simpa using mword_reg_zero hn) (show exp X ∈ Ioo 0 (exp X + 1) from ⟨hX, by linarith⟩)
    · simpa using this
    · refine (((h2 Y hY).1 (log x)).comp x (hasDerivAt_log hx.1.ne')).congr_deriv ?_
      beta_reduce
      rw [exp_log hx.1]
      have := hx.1.ne'
      field_simp

/-- **The word lemma.** A word of any length in letters that are `0` or of exponents in `M` has
expansions along the rays of `M`. -/
theorem wexp_word {M : Set ℝ} (h0 : 0 ∈ M) {w : List (ℝ → ℝ)}
    (hw : ∀ c ∈ w, (∀ Y, 0 ≤ Y → c Y = 0) ∨ ∃ m ∈ M, WexpLetter m c) :
    WexpMem M fun X Y => mword (w.map (· Y)) (exp X) := by
  refine wexp_word_of_kernel h0 fun c hc => ?_
  rcases hw c hc with h | ⟨m, hm, h⟩
  · exact ⟨fun Y hY => (h Y hY).ge, (WexpMem.const h0 1).congr fun X Y hY => by
      rw [h Y hY, add_zero, mul_inv_cancel₀ (exp_pos X).ne']⟩
  · exact ⟨fun Y hY => (h.pos hY).le, h.kernel hm⟩

end QED.Polylog

end
