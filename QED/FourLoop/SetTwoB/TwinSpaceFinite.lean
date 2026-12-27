/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceFiniteMoment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence of the parametric integrals

For each term of the four numerator tables one choice of weights in the geometric mean bounds all
its rows by a product of integrable functions of the single parameters. The conditions on the
weights are inequalities between natural numbers.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Finite
variable {p : Fin 5 → ℝ} {T : Term} {l : List (Fin 5)} {X Y Z : ℕ}

/-- The conditions on the weights `X/4, Y/4, Z/4` for one product of letters. -/
def Fit (T : Term) (X Y Z : ℕ) (l : List (Fin 5)) : Prop :=
  1 ≤ T.i ∧ 1 ≤ T.k ∧ T.i + T.j + T.k ≤ 8 ∧ X + Y + Z = 8 ∧
    2 * X + 2 * Y + 4 * grade₁ l ≤ 22 + 8 * (T.i - 1) ∧
    2 * X + 2 * Z + 4 * grade₂ l ≤ 15 + (8 * T.j - 1) ∧ 2 * Y + 2 * Z ≤ 8 * (T.k - 1) + 7 ∧
    l ∈ menu ∧ l.length ≤ 3

instance : Decidable (Fit T X Y Z l) := by unfold Fit; infer_instance

/-- The bound in the parameter of the second line. -/
def tail (n : ℕ) (u : ℝ) : ℝ := if n = 0 then exp (-(u / 4)) else single u

theorem slot_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ slot n u := by
  unfold slot
  split_ifs
  · exact zero_le_one
  · positivity

theorem slot_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    slot n u ≤ if n = 0 then 1 else u ^ (n - 1) := by
  unfold slot
  split_ifs
  · exact le_rfl
  · refine div_le_self (by positivity) ?_
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n - 1))

/-- **The pointwise bound** for one product of letters. -/
theorem estimate (hf : Fit T X Y Z l) {a x b y : ℝ} (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b)
    (hy : b ≤ y) : ∃ C, ∀ p, Dom p → (T.j ≠ 0 → 0 < p 2) →
      |load T p * (moment l (coefficient p) / det₂ (coefficient p) ^ 2 * exp (-energy p)) *
        pairDrop a x b y p| ≤
        C * (single (p 0) * single (p 1) * tail T.j (p 2) * single (p 3) * single (p 4)) := by
  obtain ⟨hi, hk, hsum, hs, h₁, h₂, h₃, hl, -⟩ := hf
  obtain ⟨M, hM, hm⟩ := menu_tamed l hl
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := by linarith
  refine ⟨M * x * y * ((4 * ((20 : ℕ) + 1)) ^ 20 * exp 1), fun p hp hj => ?_⟩
  have hd := hp.det
  have hr := hp.reach
  have hr₀ : 0 < reach p := zero_lt_one.trans_le hr
  set H : ℝ := if T.j = 0 then 1 else p 2 ^ (T.j - 1) with hH
  set G : ℝ := if T.j = 0 then 1 else p 2 ^ (-(7 / 8) : ℝ) with hG
  have cX : (X : ℝ) + Y + Z = 8 := by exact_mod_cast hs
  have c₁ : 2 * (X : ℝ) + 2 * Y + 4 * grade₁ l ≤ 22 + 8 * (T.i - 1 : ℕ) := by exact_mod_cast h₁
  have c₂ : 2 * (X : ℝ) + 2 * Z + 4 * grade₂ l ≤ 15 + (8 * T.j - 1 : ℕ) := by exact_mod_cast h₂
  have c₃ : 2 * (Y : ℝ) + 2 * Z ≤ 8 * (T.k - 1 : ℕ) + 7 := by exact_mod_cast h₃
  have c₄ : 8 * ((T.i - 1 : ℕ) : ℝ) + (8 * T.j - 1 : ℕ) + 8 * (T.k - 1 : ℕ) ≤ 64 := by
    exact_mod_cast (by omega : 8 * (T.i - 1) + (8 * T.j - 1) + 8 * (T.k - 1) ≤ 64)
  have hHG : 0 < H ∧ 0 < G ∧ log H - log G ≤ ((8 * T.j - 1 : ℕ) : ℝ) / 8 * log (p 2 + p 4) := by
    by_cases h : T.j = 0
    · simp [hH, hG, h]
    · have hu := hj h
      simp only [hH, hG, h, ite_false]
      refine ⟨by positivity, by positivity, ?_⟩
      have e : ((8 * T.j - 1 : ℕ) : ℝ) = 8 * ((T.j - 1 : ℕ) : ℝ) + 7 := by
        exact_mod_cast (by omega : 8 * T.j - 1 = 8 * (T.j - 1) + 7)
      have hle : log (p 2) ≤ log (p 2 + p 4) := log_le_log hu (by linarith [hp.h₄])
      rw [log_pow, log_rpow hu, e]
      have := mul_le_mul_of_nonneg_left hle
        (by positivity : 0 ≤ (8 * ((T.j - 1 : ℕ) : ℝ) + 7) / 8)
      linarith
  obtain ⟨hH₀, hG₀, hc⟩ := hHG
  have key := powers hp (x := X / 4) (y := Y / 4) (z := Z / 4) (μ := 7 / 8)
    (I := T.i - 1) (K := T.k - 1) (m := grade₁ l) (n := grade₂ l) (N := 20)
    (by positivity) (by positivity) (by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by push_cast; linarith) hH₀ hG₀ hc
  have dec := decay hp 20
  obtain ⟨p₀, p₁, p₂, p₃, p₄⟩ := hp
  have hload : load T p ≤ p 0 ^ (T.i - 1) * p 1 ^ (T.k - 1) * H := by
    have a₀ := slot_le T.i p₀.le
    have a₁ := slot_le T.k p₁.le
    have a₂ := slot_le T.j p₂
    rw [ite_eq_right (by omega)] at a₀ a₁
    exact mul_le_mul (mul_le_mul a₀ a₁ (slot_nonneg _ p₁.le) (by positivity)) a₂
      (slot_nonneg _ p₂) (by positivity)
  have hload₀ : 0 ≤ load T p :=
    mul_nonneg (mul_nonneg (slot_nonneg _ p₀.le) (slot_nonneg _ p₁.le)) (slot_nonneg _ p₂)
  have hmom := hm p ⟨p₀, p₁, p₂, p₃, p₄⟩
  have da := drop_le ha hx p₃
  have db := drop_le hb hy p₄
  have hs₁ : 0 ≤ scale₁ p := sqrt_nonneg _
  have hs₂ : 0 ≤ scale₂ p := sqrt_nonneg _
  have htail : G * exp (-(p 2 / 4)) = tail T.j (p 2) := by
    by_cases h : T.j = 0 <;> simp [hG, tail, single, h]
  rw [pairDrop, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hload₀,
    abs_of_pos (exp_pos _), abs_of_pos (pow_pos hd 2)]
  calc _ ≤ p 0 ^ (T.i - 1) * p 1 ^ (T.k - 1) * H *
        (M * (scale₁ p ^ grade₁ l * scale₂ p ^ grade₂ l) / det₂ (coefficient p) ^ 2 *
          exp (-energy p)) *
        (x * (p 3 * exp (-(4 * p 3))) * (y * (p 4 * exp (-(4 * p 4))))) := by gcongr
    _ = M * x * y * ((p 3 * p 4 * (p 0 ^ (T.i - 1) * p 1 ^ (T.k - 1) * H) /
          det₂ (coefficient p) ^ 2 * (scale₁ p ^ grade₁ l * scale₂ p ^ grade₂ l)) *
        (exp (-energy p) * (exp (-(4 * p 3)) * exp (-(4 * p 4))))) := by ring
    _ ≤ M * x * y * ((reach p ^ 20 * (p 0 ^ (-(7 / 8) : ℝ) * p 1 ^ (-(7 / 8) : ℝ) * G *
          p 3 ^ (-(7 / 8) : ℝ) * p 4 ^ (-(7 / 8) : ℝ))) *
        (exp (-energy p) * (exp (-(4 * p 3)) * exp (-(4 * p 4))))) := by gcongr
    _ = M * x * y * ((p 0 ^ (-(7 / 8) : ℝ) * p 1 ^ (-(7 / 8) : ℝ) * G *
          p 3 ^ (-(7 / 8) : ℝ) * p 4 ^ (-(7 / 8) : ℝ)) *
        (reach p ^ 20 * (exp (-energy p) * (exp (-(4 * p 3)) * exp (-(4 * p 4)))))) := by ring
    _ ≤ M * x * y * ((p 0 ^ (-(7 / 8) : ℝ) * p 1 ^ (-(7 / 8) : ℝ) * G *
          p 3 ^ (-(7 / 8) : ℝ) * p 4 ^ (-(7 / 8) : ℝ)) *
        ((4 * ((20 : ℕ) + 1)) ^ 20 * exp 1 *
          (exp (-(p 0 / 4)) * exp (-(p 1 / 4)) * exp (-(p 2 / 4)) * exp (-(p 3 / 4)) *
            exp (-(p 4 / 4))))) := by gcongr
    _ = _ := by
        rw [← htail]
        simp only [single]
        ring

/-! ### Measurability -/

theorem coefficient_meas (i : Fin 5) : Measurable fun p => coefficient p i := by
  fin_cases i <;> simp only [coefficient, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem det_meas : Measurable fun u : Fin 5 → ℝ => det₂ u := by unfold det₂; fun_prop
theorem adj_meas : Measurable fun u : Fin 5 → ℝ => adj₂ u := by unfold adj₂; fun_prop
theorem detD_meas (i : Fin 5) : Measurable fun u => detD u i := by
  fin_cases i <;> simp only [detD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
theorem adjD_meas (i : Fin 5) : Measurable fun u => adjD u i := by
  fin_cases i <;> simp only [adjD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
theorem adjE_meas (i j : Fin 5) : Measurable fun u => adjE u i j := by
  fin_cases i <;> fin_cases j <;> simp only [adjE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem cum₁_meas (i : Fin 5) : Measurable fun u => cum₁ u i := by
  have := det_meas; have := adj_meas; have := detD_meas i; have := adjD_meas i
  unfold cum₁; fun_prop
theorem cum₂_meas (i j : Fin 5) : Measurable fun u => cum₂ u i j := by
  have := det_meas; have := adj_meas; have := detD_meas; have := adjD_meas
  have := adjE_meas i j
  unfold cum₂; fun_prop
theorem cum₃_meas (i j l : Fin 5) : Measurable fun u => cum₃ u i j l := by
  have := det_meas; have := adj_meas; have := detD_meas; have := adjD_meas
  have := adjE_meas i j; have := adjE_meas i l; have := adjE_meas j l
  unfold cum₃; fun_prop

theorem moment_meas (l : List (Fin 5)) : Measurable (moment l) := by
  have := cum₁_meas; have := cum₂_meas; have := cum₃_meas
  unfold moment
  split <;> fun_prop

theorem slot_meas (n : ℕ) : Measurable (slot n) := by
  unfold slot
  split_ifs <;> fun_prop

theorem integrand_meas (T : Term) (l : List (Fin 5)) (a x b y : ℝ) : Measurable fun p =>
    load T p * (moment l (coefficient p) / det₂ (coefficient p) ^ 2 * exp (-energy p)) *
      pairDrop a x b y p := by
  have hc : Measurable coefficient := measurable_pi_iff.mpr coefficient_meas
  have h₁ := (moment_meas l).comp hc
  have h₂ := det_meas.comp hc
  have h₃ := adj_meas.comp hc
  have h₄ := slot_meas
  simp only [Function.comp_def] at h₁ h₂ h₃
  unfold load energy pairDrop drop
  fun_prop

/-! ### Integrability -/

theorem wide_meas : Measurable wide := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i <;> simp only [wide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- The integrand in real form. -/
theorem real_form (h : GaussMoment) (hp : Dom p) (hl : l.length ≤ 3) (a x b y : ℝ) :
    (load T p : ℂ) * gaussian l p * pairDrop a x b y p =
      ((load T p * (moment l (coefficient p) / det₂ (coefficient p) ^ 2 * exp (-energy p)) *
        pairDrop a x b y p : ℝ) : ℂ) := by
  rw [h p hp.h₀.le hp.h₁.le hp.h₂ hp.h₃ hp.h₄ l hl]
  push_cast
  ring

theorem row_five (h : GaussMoment) (hj : T.j ≠ 0) (hf : Fit T X Y Z l) {a x b y : ℝ}
    (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (fun p : Fin 5 → ℝ => (load T p : ℂ) * gaussian l p * pairDrop a x b y p)
      (orthant 5) := by
  obtain ⟨C, hC⟩ := estimate hf ha hx hb hy
  have hD {p : Fin 5 → ℝ} (hp : p ∈ orthant 5) : Dom p := ⟨hp 0, hp 1, (hp 2).le, hp 3, hp 4⟩
  refine IntegrableOn.congr_fun (f := fun p => ((load T p * (moment l (coefficient p) /
    det₂ (coefficient p) ^ 2 * exp (-energy p)) * pairDrop a x b y p : ℝ) : ℂ)) ?_
      (fun p hp => (real_form h (hD hp) hf.2.2.2.2.2.2.2.2 a x b y).symm) (orthant_meas 5)
  refine Integrable.ofReal (((product_int 5).const_mul C).mono'
    (integrand_meas T l a x b y).aestronglyMeasurable ?_)
  refine (ae_restrict_iff' (orthant_meas 5)).mpr (.of_forall fun p hp => ?_)
  refine (hC p (hD hp) fun _ => hp 2).trans_eq ?_
  simp only [Fin.prod_univ_five, tail, hj, ite_false]

theorem row_four (h : GaussMoment) (hj : T.j = 0) (hf : Fit T X Y Z l) {a x b y : ℝ}
    (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (fun w : Fin 4 → ℝ =>
      (load T (wide w) : ℂ) * gaussian l (wide w) * pairDrop a x b y (wide w)) (orthant 4) := by
  obtain ⟨C, hC⟩ := estimate hf ha hx hb hy
  have hD {w : Fin 4 → ℝ} (hw : w ∈ orthant 4) : Dom (wide w) :=
    ⟨hw 0, hw 1, le_rfl, hw 2, hw 3⟩
  refine IntegrableOn.congr_fun (f := fun w => ((load T (wide w) *
    (moment l (coefficient (wide w)) / det₂ (coefficient (wide w)) ^ 2 *
      exp (-energy (wide w))) * pairDrop a x b y (wide w) : ℝ) : ℂ)) ?_
        (fun w hw => (real_form h (hD hw) hf.2.2.2.2.2.2.2.2 a x b y).symm) (orthant_meas 4)
  refine Integrable.ofReal (((product_int 4).const_mul C).mono'
    ((integrand_meas T l a x b y).comp wide_meas).aestronglyMeasurable ?_)
  refine (ae_restrict_iff' (orthant_meas 4)).mpr (.of_forall fun w hw => ?_)
  refine (hC (wide w) (hD hw) fun h => absurd hj h).trans_eq ?_
  simp [Fin.prod_univ_four, tail, hj, wide]

/-! ### The weights -/

theorem four_fit : ∀ T ∈ ladderTerms ++ selfTerms ++ selfRaw, T.j = 0 ∧
    ((∀ r ∈ T.rows, Fit T 2 6 0 r.2) ∨ ∀ r ∈ T.rows, Fit T 5 3 0 r.2) := by decide +kernel

theorem five_fit : ∀ T ∈ cornerTerms ++ crossTerms, T.j ≠ 0 ∧
    ((∀ r ∈ T.rows, Fit T 6 2 0 r.2) ∨ (∀ r ∈ T.rows, Fit T 4 2 2 r.2) ∨
      (∀ r ∈ T.rows, Fit T 6 0 2 r.2) ∨ (∀ r ∈ T.rows, Fit T 2 3 3 r.2) ∨
      (∀ r ∈ T.rows, Fit T 2 4 2 r.2) ∨ ∀ r ∈ T.rows, Fit T 2 2 4 r.2) := by decide +kernel
end Finite

/-- **Absolute convergence in the parameters**, monomial by monomial. -/
theorem paramFinite (h : GaussMoment) : ParamFinite := fun a x b y ha hx hb hy => by
  refine ⟨fun T hT r hr => ?_, fun T hT r hr => ?_⟩
  · obtain ⟨hj, hf | hf⟩ := Finite.four_fit T hT <;>
      exact Finite.row_four h hj (hf r hr) ha hx hb hy
  · obtain ⟨hj, hf | hf | hf | hf | hf | hf⟩ := Finite.five_fit T hT <;>
      exact Finite.row_five h hj (hf r hr) ha hx hb hy
end
end QED.ChainPilot.Twin.Space
end
