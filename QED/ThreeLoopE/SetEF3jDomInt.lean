/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPower
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the separated bound

`jd_three_block` is the Tonelli bound for three blocks whose electron parameters are shifted by
nonnegative functions of the inner blocks. `jdCk` is the decidable condition on the exponents of a
monomial (with gate powers in thirds) under which the three block integrals and the integrals over
the interpolation parameters are finite.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace QED.ThreeLoopE.SetEF3j

open SetESep

/-- The integral of a block density over the quadrant. -/
@[expose] noncomputable def jdI (f : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), f a b

/-- The positive orthant. -/
@[expose] def jdOrth : Set (Fin 6 → ℝ) := univ.pi fun _ => Ioi 0

theorem mem_jdOrth {α : Fin 6 → ℝ} : α ∈ jdOrth ↔ ∀ i, 0 < α i := by simp [jdOrth]

theorem measurableSet_jdOrth : MeasurableSet jdOrth :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- **Tonelli for three blocks with triangular shifts.** -/
theorem jd_three_block {f g h : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f))
    (hg : Measurable (uncurry g)) (hh : Measurable (uncurry h)) {τ₁ τ₂ : (Fin 6 → ℝ) → ℝ}
    (m₁ : Measurable τ₁) (m₂ : Measurable τ₂) (p₁ : ∀ x, 0 ≤ τ₁ x) (p₂ : ∀ x, 0 ≤ τ₂ x)
    (i₁ : ∀ x c, ∀ i ∈ ({3, 0, 4, 1} : Finset (Fin 6)), τ₁ (update x i c) = τ₁ x)
    (i₂ : ∀ x c, ∀ i ∈ ({3, 0} : Finset (Fin 6)), τ₂ (update x i c) = τ₂ x) :
    ∫⁻ x in jdOrth, f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * h (x 0) (x 3 + τ₂ x) ≤
      jdI f * jdI g * jdI h := by
  have hf' {a b : (Fin 6 → ℝ) → ℝ} (ha : Measurable a) (hb : Measurable b) :
      Measurable fun x => f (a x) (b x) := hf.comp (ha.prodMk hb)
  have hg' {a b : (Fin 6 → ℝ) → ℝ} (ha : Measurable a) (hb : Measurable b) :
      Measurable fun x => g (a x) (b x) := hg.comp (ha.prodMk hb)
  have hh' {a b : (Fin 6 → ℝ) → ℝ} (ha : Measurable a) (hb : Measurable b) :
      Measurable fun x => h (a x) (b x) := hh.comp (ha.prodMk hb)
  have q (i : Fin 6) : Measurable fun x : Fin 6 → ℝ => x i := measurable_pi_apply i
  have G1 : Measurable fun a => ∫⁻ b in Ioi (0 : ℝ), g a b := hg.lintegral_prod_right'
  have H1 : Measurable fun a => ∫⁻ b in Ioi (0 : ℝ), h a b := hh.lintegral_prod_right'
  have F1 : Measurable fun a => ∫⁻ b in Ioi (0 : ℝ), f a b := hf.lintegral_prod_right'
  have M0 : Measurable fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * h (x 0) (x 3 + τ₂ x) :=
    ((hf' (q 2) (q 5)).mul (hg' (q 1) ((q 4).add m₁))).mul (hh' (q 0) ((q 3).add m₂))
  have M1 : Measurable fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * ∫⁻ b in Ioi (0 : ℝ), h (x 0) b :=
    ((hf' (q 2) (q 5)).mul (hg' (q 1) ((q 4).add m₁))).mul (H1.comp (q 0))
  have M2 : Measurable fun x : Fin 6 → ℝ => f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * jdI h :=
    ((hf' (q 2) (q 5)).mul (hg' (q 1) ((q 4).add m₁))).mul_const _
  have M3 : Measurable fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * (∫⁻ b in Ioi (0 : ℝ), g (x 1) b) * jdI h :=
    ((hf' (q 2) (q 5)).mul (G1.comp (q 1))).mul_const _
  have M4 : Measurable fun x : Fin 6 → ℝ => f (x 2) (x 5) * jdI g * jdI h :=
    ((hf' (q 2) (q 5)).mul_const _).mul_const _
  have M5 : Measurable fun x : Fin 6 → ℝ =>
      (∫⁻ b in Ioi (0 : ℝ), f (x 2) b) * jdI g * jdI h :=
    ((F1.comp (q 2)).mul_const _).mul_const _
  set μ : Fin 6 → Measure ℝ := fun _ => volume.restrict (Ioi 0) with hμ
  have e0 : (volume : Measure (Fin 6 → ℝ)).restrict jdOrth = Measure.pi μ := by
    rw [jdOrth, volume_pi, Measure.restrict_pi_pi]
  have eU : (Finset.univ : Finset (Fin 6)) =
      insert 3 (insert 0 (insert 4 (insert 1 (insert 5 {2})))) := by decide
  rw [e0, lintegral_eq_lmarginal_univ (fun _ => 0), eU, lmarginal_insert' _ M0 (by decide)]
  refine (lmarginal_mono (g := fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * ∫⁻ b in Ioi (0 : ℝ), h (x 0) b)
    (fun x => ?_) _).trans ?_
  · have e (c : ℝ) := i₁ x c 3 (by decide)
    have e' (c : ℝ) := i₂ x c 3 (by decide)
    simp only [e, e', update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
    have w : Measurable fun c : ℝ => h (x 0) (c + τ₂ x) :=
      hh.comp (measurable_const.prodMk (measurable_id.add_const _))
    rw [lintegral_const_mul _ w]
    exact mul_le_mul_right (sep_lintegral_shift (p₂ x) fun b => h (x 0) b) _
  rw [lmarginal_insert' _ M1 (by decide)]
  refine (lmarginal_mono (g := fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * g (x 1) (x 4 + τ₁ x) * jdI h) (fun x => ?_) _).trans ?_
  · have e (c : ℝ) := i₁ x c 0 (by decide)
    simp only [e, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
    exact (lintegral_const_mul _ H1).le
  rw [lmarginal_insert' _ M2 (by decide)]
  refine (lmarginal_mono (g := fun x : Fin 6 → ℝ =>
      f (x 2) (x 5) * (∫⁻ b in Ioi (0 : ℝ), g (x 1) b) * jdI h) (fun x => ?_) _).trans ?_
  · have e (c : ℝ) := i₁ x c 4 (by decide)
    simp only [e, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
    have w : Measurable fun c : ℝ => g (x 1) (c + τ₁ x) :=
      hg.comp (measurable_const.prodMk (measurable_id.add_const _))
    rw [lintegral_mul_const _ (w.const_mul _), lintegral_const_mul _ w]
    exact mul_le_mul_left (mul_le_mul_right
      (sep_lintegral_shift (p₁ x) fun b => g (x 1) b) _) _
  rw [lmarginal_insert' _ M3 (by decide)]
  refine (lmarginal_mono (g := fun x : Fin 6 → ℝ => f (x 2) (x 5) * jdI g * jdI h)
    (fun x => ?_) _).trans ?_
  · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
    rw [lintegral_mul_const _ (G1.const_mul _), lintegral_const_mul _ G1]
    exact le_rfl
  rw [lmarginal_insert' _ M4 (by decide)]
  refine (lmarginal_mono (g := fun x : Fin 6 → ℝ =>
      (∫⁻ b in Ioi (0 : ℝ), f (x 2) b) * jdI g * jdI h) (fun x => ?_) _).trans ?_
  · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
    have w : Measurable fun c : ℝ => f (x 2) c := hf.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ (w.mul_const _), lintegral_mul_const _ w]
  rw [lmarginal_singleton]
  simp only [update_self]
  rw [lintegral_mul_const _ (F1.mul_const _), lintegral_mul_const _ F1]
  exact le_rfl

/-! ### The block densities with nearby powers -/

theorem measurable_jdBl (p q r : ℝ) : Measurable (uncurry fun a b : ℝ =>
    ENNReal.ofReal (jdBl p q r a b)) := by
  unfold jdBl jdTwo sepBlock uncurry; fun_prop

private theorem jdI_congr {f g : ℝ → ℝ → ℝ≥0∞} (e : ∀ a, 0 < a → ∀ b, 0 < b → f a b = g a b) :
    jdI f = jdI g :=
  setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
    setLIntegral_congr_fun measurableSet_Ioi fun b hb => e a ha b hb

private theorem jdI_add {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) (g : ℝ → ℝ → ℝ≥0∞) :
    jdI (fun a b => f a b + g a b) = jdI f + jdI g := by
  have h1 (a : ℝ) : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable fun a => ∫⁻ b in Ioi (0 : ℝ), f a b := hf.lintegral_prod_right'
  unfold jdI
  rw [← lintegral_add_left h2]
  exact lintegral_congr fun a => lintegral_add_left (h1 a) _

private theorem jdBl_split (p q r : ℝ) (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal (jdBl p q r a b) = ENNReal.ofReal (sepBlock (p + 1 / 100) q r a b) +
      ENNReal.ofReal (sepBlock (p + -(1 / 100)) q r a b) := by
  have h0 : 0 < a + b := add_pos ha hb
  rw [← ENNReal.ofReal_add (sepBlock_nonneg _ _ _ ha hb) (sepBlock_nonneg _ _ _ ha hb), jdBl,
    jdTwo, sepBlock, sepBlock, sepBlock, Real.rpow_add h0, Real.rpow_add h0]
  congr 1; ring

private theorem jdI_sepBlock {p q r : ℝ} (hp : -2 < p) (hr : -1 < r) (hq : 2 * p + 3 < q) :
    jdI (fun a b => ENNReal.ofReal (sepBlock p q r a b)) < ∞ :=
  sepBlock_lintegral_lt_top hp hr hq

private theorem measurable_sepBlock' (p q r : ℝ) :
    Measurable (uncurry fun a b : ℝ => ENNReal.ofReal (sepBlock p q r a b)) :=
  (measurable_sepBlock p q r).ennreal_ofReal

theorem jdI_jdBl_lt_top {p q r : ℝ} (hp : -2 + 1 / 50 < p) (hr : -1 < r)
    (hq : 2 * p + 3 + 1 / 25 < q) : jdI (fun a b => ENNReal.ofReal (jdBl p q r a b)) < ∞ := by
  have h1 : -2 < p + 1 / 100 := by linarith
  have h2 : 2 * (p + 1 / 100) + 3 < q := by linarith
  have h3 : -2 < p + -(1 / 100) := by linarith
  have h4 : 2 * (p + -(1 / 100)) + 3 < q := by linarith
  rw [jdI_congr (jdBl_split p q r), jdI_add (measurable_sepBlock' (p + 1 / 100) q r)]
  exact ENNReal.add_lt_top.2 ⟨jdI_sepBlock h1 hr h2, jdI_sepBlock h3 hr h4⟩

/-! ### The exponent condition -/

/-- The condition on a monomial for gate powers `θ / 3`, `φ / 3` in one of the four regions; `si`
and `ti` say whether the parameters `s` and `t` are integrated. -/
@[expose] def jdCk (m : JMon) (si ti lx ly : Bool) (θ φ : ℕ) : Bool :=
  decide (3 * m.i + θ < 3) && decide (3 * m.j - θ + φ < 6) && decide (3 * m.k - φ < 6) &&
  decide (0 < 3 * m.c - 3 + 6 * m.k - φ) &&
  (if lx then decide (0 < 3 * m.a + 6 * m.i + θ) else
    decide (0 < 3 * m.a' + 3 - θ) && decide (-3 ≤ m.i)) &&
  (if ly then decide (0 < 3 * m.b - 3 + 6 * m.j - θ + φ) else
    decide (0 < 3 * m.b' + 3 - φ) && decide (-3 ≤ m.j) && decide (θ ≤ 9)) &&
  (!si || decide (θ < 3)) && (!ti || decide ((φ : ℤ) < 3 + 3 * m.n))

/-- The condition in all four regions, with gate powers up to three. -/
@[expose] def jdOk (si ti : Bool) (m : JMon) : Bool :=
  [true, false].all fun lx => [true, false].all fun ly =>
    (List.range 10).any fun θ => (List.range 10).any fun φ => jdCk m si ti lx ly θ φ

/-! ### Integrals over the orthant -/

/-- An interpolation parameter, or its end value one when it is not integrated. -/
@[expose] noncomputable def jdSel (i : Bool) (x : ℝ) : ℝ := if i then x else 1

theorem jdSel_pos {i : Bool} {x : ℝ} (hx : 0 < x) : 0 < jdSel i x := by
  unfold jdSel; split_ifs <;> [exact hx; exact one_pos]

theorem measurable_jdSel (i : Bool) : Measurable (jdSel i) := by
  cases i
  · exact measurable_const
  · exact measurable_id

/-- The constant of the separated bound. -/
@[expose] noncomputable def jdSepI (m : JMon) (θ φ : ℝ) (lx ly : Bool) : ℝ≥0∞ :=
  jdI (fun a b => ENNReal.ofReal (jdBl (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
      (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2 a b)) *
    jdI (fun a b => ENNReal.ofReal (jdBl (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
      (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2 a b)) *
    jdI (fun a b => ENNReal.ofReal (jdBl (-m.k + φ) (2 + m.c + φ) 0 a b))

theorem jdSep_lintegral_le (m : JMon) (θ φ : ℝ) (lx ly : Bool) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : ∫⁻ α in jdOrth, ENNReal.ofReal (jdSep m θ φ lx ly s t α) ≤
      ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (t ^ (m.n - φ)) * jdSepI m θ φ lx ly := by
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have mW : Measurable (jdW s) := by unfold jdW; fun_prop
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (jd_three_block
    (measurable_jdBl (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
      (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2)
    (measurable_jdBl (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
      (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2)
    (measurable_jdBl (-m.k + φ) (2 + m.c + φ) 0)
    (τ₁ := fun α => max (s * jdDel α) 0)
    (τ₂ := fun α => max (t * (α 1 * jdB s α / jdW s α)) 0)
    ((mD.const_mul s).max measurable_const)
    (((((measurable_pi_apply 1).mul mB).div mW).const_mul t).max measurable_const)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) ?_ ?_) _)
  · rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_jdOrth fun α hα => ?_
    have h := mem_jdOrth.1 hα
    have b1 := jdBl_nonneg (-1 - m.i - θ) (jdEnd lx (1 + m.a - θ) (m.a' - θ)).1
      (jdEnd lx (1 + m.a - θ) (m.a' - θ)).2 (h 2) (h 5)
    have b2 := jdBl_nonneg (-m.j + θ - φ) (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).1
      (jdEnd ly (2 + m.b + θ - φ) (m.b' - φ)).2 (h 1) (jdB_pos h hs.le)
    have w1 : max (s * jdDel α) 0 = s * jdDel α := max_eq_left (mul_nonneg hs.le (jdDel_pos h).le)
    have w2 : max (t * (α 1 * jdB s α / jdW s α)) 0 = t * (α 1 * jdB s α / jdW s α) :=
      max_eq_left (mul_nonneg ht.le (div_pos (mul_pos (h 1) (jdB_pos h hs.le))
        (jdW_pos h hs.le)).le)
    simp only [w1, w2]
    rw [jdSep, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (mul_nonneg b1 b2), ENNReal.ofReal_mul b1]
    rfl
  · intro x c i hi
    fin_cases hi <;> simp [jdDel, jV]
  · intro x c i hi
    fin_cases hi <;> simp [jdW, jdB, jdDel, jV]

theorem jdSepI_lt_top {m : JMon} {si ti lx ly : Bool} {θ φ : ℕ}
    (h : jdCk m si ti lx ly θ φ = true) : jdSepI m (θ / 3) (φ / 3) lx ly < ∞ := by
  simp only [jdCk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩ := h
  have r1 : (3 * m.i + θ + 1 : ℝ) ≤ 3 := by exact_mod_cast h1
  have r2 : (3 * m.j - θ + φ + 1 : ℝ) ≤ 6 := by exact_mod_cast h2
  have r3 : (3 * m.k - φ + 1 : ℝ) ≤ 6 := by exact_mod_cast h3
  have r4 : (1 : ℝ) ≤ 3 * m.c - 3 + 6 * m.k - φ := by exact_mod_cast h4
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) (jdI_jdBl_lt_top ?_ ?_ ?_)
  · cases lx
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h5
      have r5 : (1 : ℝ) ≤ 3 * m.a' + 3 - θ := by exact_mod_cast h5.1
      have r6 : (-3 : ℝ) ≤ m.i := by exact_mod_cast h5.2
      have r7 : (0 : ℝ) ≤ θ := Nat.cast_nonneg θ
      simp only [jdEnd, Bool.false_eq_true, ite_false]
      exact jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
    · simp only [ite_true, decide_eq_true_eq] at h5
      have r5 : (1 : ℝ) ≤ 3 * m.a + 6 * m.i + θ := by exact_mod_cast h5
      simp only [jdEnd, ite_true]
      exact jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
  · cases ly
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h6
      have r5 : (1 : ℝ) ≤ 3 * m.b' + 3 - φ := by exact_mod_cast h6.1.1
      have r6 : (-3 : ℝ) ≤ m.j := by exact_mod_cast h6.1.2
      have r7 : (θ : ℝ) ≤ 9 := by exact_mod_cast h6.2
      have r8 : (0 : ℝ) ≤ φ := Nat.cast_nonneg φ
      simp only [jdEnd, Bool.false_eq_true, ite_false]
      exact jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
    · simp only [ite_true, decide_eq_true_eq] at h6
      have r5 : (1 : ℝ) ≤ 3 * m.b - 3 + 6 * m.j - θ + φ := by exact_mod_cast h6
      simp only [jdEnd, ite_true]
      exact jdI_jdBl_lt_top (by linarith) (by linarith) (by linarith)
  · linarith
  · norm_num
  · linarith

/-! ### Domination of one monomial -/

theorem measurable_jdMaj (m : JMon) :
    Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => jdMaj m x.2.1 x.2.2 x.1 := by
  have mV : Measurable jV := by unfold jV; fun_prop
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => jdB x.2.1 x.1 := by unfold jdB; fun_prop
  have mW : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => jdW x.2.1 x.1 := by unfold jdW; fun_prop
  have mC : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => jdC x.2.1 x.2.2 x.1 := by
    unfold jdC; fun_prop
  have mT : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => jdT x.2.1 x.2.2 x.1 := by
    unfold jdT; fun_prop
  unfold jdMaj jdMon jdPhi jdTwo jdPre
  fun_prop

theorem measurable_jdSep (m : JMon) (θ φ : ℝ) (lx ly : Bool) (s t : ℝ) :
    Measurable (jdSep m θ φ lx ly s t) := by
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have mW : Measurable (jdW s) := by unfold jdW; fun_prop
  have mC : Measurable (jdC s t) := by unfold jdC; fun_prop
  unfold jdSep jdBl jdTwo sepBlock
  fun_prop

private theorem jdSel_lintegral {i : Bool} {e : ℝ} (h : i = true → -1 < e) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (jdSel i x ^ e) < ∞ := by
  cases i
  · simp [jdSel]
  · simpa [jdSel] using sep_lintegral_rpow_lt_top (h rfl)

private theorem square_lintegral {m : JMon} {si ti lx ly : Bool} {θ φ : ℕ}
    (h : jdCk m si ti lx ly θ φ = true) :
    ∫⁻ p in sepSquare, ENNReal.ofReal (jdSel si p.1 ^ (-(θ / 3 : ℝ))) *
      ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ / 3 : ℝ)) < ∞ := by
  simp only [jdCk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have h1 : si = true → -1 < (-(θ / 3) : ℝ) := fun e => by
    have : θ < 3 := h.1.2.resolve_left (by simp [e])
    have : (θ : ℝ) < 3 := by exact_mod_cast this
    linarith
  have h2 : ti = true → -1 < (m.n - φ / 3 : ℝ) := fun e => by
    have : (φ : ℤ) < 3 + 3 * m.n := h.2.resolve_left (by simp [e])
    have : (φ : ℝ) < 3 + 3 * m.n := by exact_mod_cast this
    linarith
  have m1 (i : Bool) (e : ℝ) : Measurable fun x : ℝ => ENNReal.ofReal (jdSel i x ^ e) :=
    ((measurable_jdSel i).pow_const e).ennreal_ofReal
  rw [sepSquare, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (m1 _ _).aemeasurable (m1 _ _).aemeasurable]
  exact ENNReal.mul_lt_top (jdSel_lintegral h1) (jdSel_lintegral h2)

/-- **The majorant of an admissible monomial is integrable.** -/
theorem jdMaj_integrable {m : JMon} {si ti : Bool} (h : jdOk si ti m = true) :
    IntegrableOn (fun α => ∫ p in sepSquare, jdMaj m (jdSel si p.1) (jdSel ti p.2) α) jdOrth := by
  have hm := measurable_jdMaj m
  have hsel : Measurable fun x : (Fin 6 → ℝ) × ℝ × ℝ => (x.1, jdSel si x.2.1, jdSel ti x.2.2) :=
    measurable_fst.prodMk (((measurable_jdSel si).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_jdSel ti).comp (measurable_snd.comp measurable_snd)))
  refine sep_integrable_unitSquare (R := fun p α => jdMaj m (jdSel si p.1) (jdSel ti p.2) α)
    measurableSet_jdOrth (hm.comp hsel) (fun p hp α hα => jdMaj_nonneg m (mem_jdOrth.1 hα)
      (jdSel_pos hp.1.1).le (jdSel_pos hp.2.1).le) ?_
  have ck (lx ly : Bool) : ∃ θ φ : ℕ, jdCk m si ti lx ly θ φ = true := by
    simp only [jdOk, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨θ, -, φ, -, e⟩ := h lx (by cases lx <;> simp) ly (by cases ly <;> simp)
    exact ⟨θ, φ, e⟩
  choose θ φ hck using ck
  have bd (lx ly : Bool) := jdMaj_le_sep m (θ := θ lx ly / 3) (φ := φ lx ly / 3)
    (by positivity) (by positivity) lx ly
  choose C hC hb using bd
  let G (lx ly : Bool) (p : ℝ × ℝ) (α : Fin 6 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (C lx ly) *
    ENNReal.ofReal (jdSep m (θ lx ly / 3) (φ lx ly / 3) lx ly (jdSel si p.1) (jdSel ti p.2) α)
  let H (lx ly : Bool) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (C lx ly) *
    (ENNReal.ofReal (jdSel si p.1 ^ (-(θ lx ly / 3 : ℝ))) *
      ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ lx ly / 3 : ℝ)) *
        jdSepI m (θ lx ly / 3) (φ lx ly / 3) lx ly)
  have mG (lx ly : Bool) (p : ℝ × ℝ) : Measurable (G lx ly p) :=
    (measurable_jdSep _ _ _ _ _ _ _).ennreal_ofReal.const_mul _
  have mE (i : Bool) (e : ℝ) : Measurable fun x : ℝ => ENNReal.ofReal (jdSel i x ^ e) :=
    ((measurable_jdSel i).pow_const e).ennreal_ofReal
  have mH (lx ly : Bool) : Measurable (H lx ly) :=
    ((((mE _ _).comp measurable_fst).mul ((mE _ _).comp measurable_snd)).mul_const _).const_mul _
  have step : ∀ p ∈ sepSquare,
      ∫⁻ α in jdOrth, ENNReal.ofReal (jdMaj m (jdSel si p.1) (jdSel ti p.2) α) ≤
        ∑ l : Bool × Bool, H l.1 l.2 p := by
    intro p hp
    have ps := jdSel_pos (i := si) hp.1.1
    have pt := jdSel_pos (i := ti) hp.2.1
    calc _ ≤ ∫⁻ α in jdOrth, ∑ l : Bool × Bool, G l.1 l.2 p α := by
          refine setLIntegral_mono' measurableSet_jdOrth fun α hα => ?_
          have hα' := mem_jdOrth.1 hα
          obtain ⟨lx, hx⟩ : ∃ lx : Bool, if lx then α 5 / jV α ≤ 1 / 2 else 1 / 2 ≤ α 5 / jV α := by
            rcases le_total (α 5 / jV α) (1 / 2) with r | r
            · exact ⟨true, by simpa using r⟩
            · exact ⟨false, by simpa using r⟩
          obtain ⟨ly, hy⟩ : ∃ ly : Bool, if ly then
              jdB (jdSel si p.1) α / jdW (jdSel si p.1) α ≤ 1 / 2 else
              1 / 2 ≤ jdB (jdSel si p.1) α / jdW (jdSel si p.1) α := by
            rcases le_total (jdB (jdSel si p.1) α / jdW (jdSel si p.1) α) (1 / 2) with r | r
            · exact ⟨true, by simpa using r⟩
            · exact ⟨false, by simpa using r⟩
          refine le_trans ?_ (Finset.single_le_sum (f := fun l : Bool × Bool => G l.1 l.2 p α)
            (fun _ _ => zero_le) (Finset.mem_univ (lx, ly)))
          exact (ENNReal.ofReal_le_ofReal (hb lx ly α _ _ hα' ps pt hx hy)).trans_eq
            (ENNReal.ofReal_mul (hC lx ly).le)
      _ = ∑ l : Bool × Bool, ∫⁻ α in jdOrth, G l.1 l.2 p α :=
          lintegral_finsetSum _ fun l _ => mG l.1 l.2 p
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
          rw [lintegral_const_mul _ (measurable_jdSep _ _ _ _ _ _ _).ennreal_ofReal]
          exact mul_le_mul_right (jdSep_lintegral_le m _ _ l.1 l.2 ps pt) _
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) step) ?_
  rw [lintegral_finsetSum _ fun l _ => mH l.1 l.2]
  refine ENNReal.sum_lt_top.2 fun l _ => ?_
  have me : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (jdSel si p.1 ^ (-(θ l.1 l.2 / 3 : ℝ))) *
        ENNReal.ofReal (jdSel ti p.2 ^ (m.n - φ l.1 l.2 / 3 : ℝ)) :=
    ((mE _ _).comp measurable_fst).mul ((mE _ _).comp measurable_snd)
  rw [lintegral_const_mul _ (me.mul_const _), lintegral_mul_const _ me]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (square_lintegral (hck _ _)) (jdSepI_lt_top (hck _ _)))

end QED.ThreeLoopE.SetEF3j
