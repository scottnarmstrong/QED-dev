/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceFiniteBase
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds for the moments

Every cumulant is a homogeneous polynomial in the displacements and in the inverse quadratic form,
with one degree for each momentum. After division by the scales of the two momenta its arguments
lie between `-1` and `1`, so the polynomial is bounded there.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Finite
noncomputable section
variable {p : Fin 5 → ℝ} {f g : (Fin 5 → ℝ) → ℝ} {m n m' n' : ℕ}

/-- A function of the coefficients is bounded by powers of the two scales. -/
def Tamed (m n : ℕ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ p, Dom p → |f (coefficient p)| ≤ C * (scale₁ p ^ m * scale₂ p ^ n)

theorem Tamed.mul (hf : Tamed m n f) (hg : Tamed m' n' g) :
    Tamed (m + m') (n + n') (fun u => f u * g u) := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨C', hC', h'⟩ := hg
  refine ⟨C * C', mul_nonneg hC hC', fun p hp => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (h p hp) (h' p hp) (abs_nonneg _) ((abs_nonneg _).trans (h p hp))).trans_eq
    (by ring)

theorem Tamed.add (hf : Tamed m n f) (hg : Tamed m n g) : Tamed m n (fun u => f u + g u) := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨C', hC', h'⟩ := hg
  refine ⟨C + C', add_nonneg hC hC', fun p hp => ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (h p hp) (h' p hp)).trans_eq (by ring))

/-- The five quantities in units of the two scales. -/
theorem scaled (h : Dom p) : ∃ v : Fin 5 → ℝ, (∀ i, v i ∈ Icc (-1 : ℝ) 1) ∧
    Trace.Atoms (coefficient p) (scale₁ p * v 0) (scale₂ p * v 1) (scale₁ p ^ 2 * v 2)
      (scale₂ p ^ 2 * v 3) (scale₁ p * scale₂ p * v 4) := by
  have hr := h.reach
  have hd := h.det
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  have hA : 0 < p 0 + p 3 := by positivity
  have hB : 0 < p 2 + p 4 := by positivity
  have hr₀ : 0 < reach p := zero_lt_one.trans_le hr
  have s₁ : 1 ≤ scale₁ p := Real.one_le_sqrt.mpr
    ((one_le_div hA).mpr (by unfold reach; linarith))
  have s₂ : 1 ≤ scale₂ p := Real.one_le_sqrt.mpr
    ((one_le_div hB).mpr (by unfold reach; linarith))
  have q₁ : scale₁ p ^ 2 = reach p / (p 0 + p 3) := sq_sqrt (div_pos hr₀ hA).le
  have q₂ : scale₂ p ^ 2 = reach p / (p 2 + p 4) := sq_sqrt (div_pos hr₀ hB).le
  have hde := det_eq p
  have k₀ : |shift₁ (coefficient p)| ≤ scale₁ p := by
    refine le_trans ?_ s₁
    have e : coefficient p 1 * coefficient p 3 - coefficient p 2 * coefficient p 4 =
        p 0 * p 1 + p 0 * p 2 + p 0 * p 4 + p 1 * p 4 := by
      simp only [coefficient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [shift₁, e, abs_of_nonneg (by positivity), div_le_one hd, hde]
    have : 0 ≤ p 3 * p 4 + p 3 * p 2 + p 3 * p 1 + p 1 * p 2 := by positivity
    linarith
  have m₀ : |shift₂ (coefficient p)| ≤ scale₂ p := by
    refine le_trans ?_ s₂
    have e : coefficient p 0 * coefficient p 4 - coefficient p 2 * coefficient p 3 =
        p 1 * p 2 + p 0 * p 2 + p 3 * p 2 + p 3 * p 1 := by
      simp only [coefficient, Matrix.cons_val_zero, Matrix.cons_val]; ring
    rw [shift₂, e, abs_of_nonneg (by positivity), div_le_one hd, hde]
    have : 0 ≤ p 3 * p 4 + p 0 * p 4 + p 1 * p 4 + p 0 * p 1 := by positivity
    linarith
  have P₀ : |Trace.invP (coefficient p)| ≤ scale₁ p ^ 2 := by
    have e : coefficient p 1 = p 2 + p 1 + p 4 := rfl
    rw [Trace.invP, e, abs_of_nonneg (by positivity), q₁, div_le_div_iff₀ hd hA, hde]
    have t : 0 ≤ (reach p - 1) * ((p 0 + p 3) * (p 2 + p 4) +
      p 1 * (p 0 + p 3 + (p 2 + p 4))) := mul_nonneg (by linarith) (by positivity)
    have : 0 ≤ p 1 * (p 2 + p 4) := by positivity
    linarith
  have Q₀ : |Trace.invQ (coefficient p)| ≤ scale₂ p ^ 2 := by
    have e : coefficient p 0 = p 0 + p 1 + p 3 := rfl
    rw [Trace.invQ, e, abs_of_nonneg (by positivity), q₂, div_le_div_iff₀ hd hB, hde]
    have t : 0 ≤ (reach p - 1) * ((p 0 + p 3) * (p 2 + p 4) +
      p 1 * (p 0 + p 3 + (p 2 + p 4))) := mul_nonneg (by linarith) (by positivity)
    have : 0 ≤ p 1 * (p 0 + p 3) := by positivity
    linarith
  have R₀ : |Trace.invR (coefficient p)| ≤ scale₁ p * scale₂ p := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have e : coefficient p 2 = p 1 := rfl
    rw [mul_pow, q₁, q₂, Trace.invR, e, div_pow, neg_sq, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have t₁ : p 1 ^ 2 * ((p 0 + p 3) * (p 2 + p 4)) ≤ det₂ (coefficient p) ^ 2 := by
      have a₁ : p 1 * (p 0 + p 3) ≤ det₂ (coefficient p) := by
        rw [hde]
        have : 0 ≤ (p 0 + p 3) * (p 2 + p 4) + p 1 * (p 2 + p 4) := by positivity
        linarith
      have a₂ : p 1 * (p 2 + p 4) ≤ det₂ (coefficient p) := by
        rw [hde]
        have : 0 ≤ (p 0 + p 3) * (p 2 + p 4) + p 1 * (p 0 + p 3) := by positivity
        linarith
      exact (by ring : _ = p 1 * (p 0 + p 3) * (p 1 * (p 2 + p 4))).trans_le
        ((mul_le_mul a₁ a₂ (by positivity) hd.le).trans_eq (by ring))
    exact t₁.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hr hr))
  have key {x y : ℝ} (hy : 0 < y) (hx : |x| ≤ y) : x / y ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hy]
    exact (div_le_one hy).mpr hx
  have t₁ : 0 < scale₁ p := zero_lt_one.trans_le s₁
  have t₂ : 0 < scale₂ p := zero_lt_one.trans_le s₂
  refine ⟨![shift₁ (coefficient p) / scale₁ p, shift₂ (coefficient p) / scale₂ p,
    Trace.invP (coefficient p) / scale₁ p ^ 2, Trace.invQ (coefficient p) / scale₂ p ^ 2,
    Trace.invR (coefficient p) / (scale₁ p * scale₂ p)], fun i => ?_, hd.ne', ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact key t₁ k₀
    · exact key t₂ m₀
    · exact key (pow_pos t₁ 2) P₀
    · exact key (pow_pos t₂ 2) Q₀
    · exact key (mul_pos t₁ t₂) R₀
  · exact mul_div_cancel₀ _ t₁.ne'
  · exact mul_div_cancel₀ _ t₂.ne'
  · exact mul_div_cancel₀ _ (pow_pos t₁ 2).ne'
  · exact mul_div_cancel₀ _ (pow_pos t₂ 2).ne'
  · exact mul_div_cancel₀ _ (mul_pos t₁ t₂).ne'

/-- A homogeneous polynomial in the five quantities is bounded by its scales. -/
theorem of_scaled (F : (Fin 5 → ℝ) → ℝ) (hF : Continuous F)
    (h : ∀ {u v : Fin 5 → ℝ} {s t : ℝ}, Trace.Atoms u (s * v 0) (t * v 1) (s ^ 2 * v 2)
      (t ^ 2 * v 3) (s * t * v 4) → f u = s ^ m * t ^ n * F v) : Tamed m n f := by
  have hc : IsCompact (univ.pi fun _ : Fin 5 => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 fun i _ => by simp), fun p hp => ?_⟩
  obtain ⟨v, hv, ha⟩ := scaled hp
  have hs : 0 ≤ scale₁ p ^ m * scale₂ p ^ n :=
    mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (pow_nonneg (sqrt_nonneg _) _)
  rw [h ha, abs_mul, abs_of_nonneg hs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC v fun i _ => hv i) hs

/-! ### Cumulants -/

theorem one_0 : Tamed 2 0 (fun u => cum₁ u 0) :=
  of_scaled (fun v => -v 0 ^ 2 + 2 * v 2) (by fun_prop) fun h => by
    rw [Trace.first_0 h]; ring

theorem one_1 : Tamed 0 2 (fun u => cum₁ u 1) :=
  of_scaled (fun v => -v 1 ^ 2 + 2 * v 3) (by fun_prop) fun h => by
    rw [Trace.first_1 h]; ring

theorem one_2 : Tamed 1 1 (fun u => cum₁ u 2) :=
  of_scaled (fun v => -2 * v 0 * v 1 + 4 * v 4) (by fun_prop) fun h => by
    rw [Trace.first_2 h]; ring

theorem one_3 : Tamed 1 0 (fun u => cum₁ u 3) :=
  of_scaled (fun v => 2 * v 0) (by fun_prop) fun h => by
    rw [Trace.first_3 h]; ring

theorem one_4 : Tamed 0 1 (fun u => cum₁ u 4) :=
  of_scaled (fun v => 2 * v 1) (by fun_prop) fun h => by
    rw [Trace.first_4 h]; ring

theorem two_00 : Tamed 4 0 (fun u => cum₂ u 0 0) :=
  of_scaled (fun v => -2 * v 0 ^ 2 * v 2 + 2 * v 2 ^ 2) (by fun_prop) fun h => by
    rw [Trace.second_00 h]; ring

theorem two_01 : Tamed 2 2 (fun u => cum₂ u 0 1) :=
  of_scaled (fun v => -2 * v 0 * v 1 * v 4 + 2 * v 4 ^ 2) (by fun_prop) fun h => by
    rw [Trace.second_01 h]; ring

theorem two_02 : Tamed 3 1 (fun u => cum₂ u 0 2) :=
  of_scaled (fun v => -2 * v 0 * v 1 * v 2 - 2 * v 0 ^ 2 * v 4 + 4 * v 2 * v 4) (by fun_prop)
    fun h => by
    rw [Trace.second_02 h]; ring

theorem two_03 : Tamed 3 0 (fun u => cum₂ u 0 3) :=
  of_scaled (fun v => 2 * v 0 * v 2) (by fun_prop) fun h => by
    rw [Trace.second_03 h]; ring

theorem two_04 : Tamed 2 1 (fun u => cum₂ u 0 4) :=
  of_scaled (fun v => 2 * v 0 * v 4) (by fun_prop) fun h => by
    rw [Trace.second_04 h]; ring

theorem two_11 : Tamed 0 4 (fun u => cum₂ u 1 1) :=
  of_scaled (fun v => -2 * v 1 ^ 2 * v 3 + 2 * v 3 ^ 2) (by fun_prop) fun h => by
    rw [Trace.second_11 h]; ring

theorem two_12 : Tamed 1 3 (fun u => cum₂ u 1 2) :=
  of_scaled (fun v => -2 * v 0 * v 1 * v 3 - 2 * v 1 ^ 2 * v 4 + 4 * v 3 * v 4) (by fun_prop)
    fun h => by
    rw [Trace.second_12 h]; ring

theorem two_13 : Tamed 1 2 (fun u => cum₂ u 1 3) :=
  of_scaled (fun v => 2 * v 1 * v 4) (by fun_prop) fun h => by
    rw [Trace.second_13 h]; ring

theorem two_14 : Tamed 0 3 (fun u => cum₂ u 1 4) :=
  of_scaled (fun v => 2 * v 1 * v 3) (by fun_prop) fun h => by
    rw [Trace.second_14 h]; ring

theorem two_22 : Tamed 2 2 (fun u => cum₂ u 2 2) :=
  of_scaled (fun v => -2 * v 1 ^ 2 * v 2 - 2 * v 0 ^ 2 * v 3 - 4 * v 0 * v 1 * v 4 + 4 * v 2 *
    v 3 + 4 * v 4 ^ 2) (by fun_prop) fun h => by
    rw [Trace.second_22 h]; ring

theorem two_23 : Tamed 2 1 (fun u => cum₂ u 2 3) :=
  of_scaled (fun v => 2 * v 1 * v 2 + 2 * v 0 * v 4) (by fun_prop) fun h => by
    rw [Trace.second_23 h]; ring

theorem two_24 : Tamed 1 2 (fun u => cum₂ u 2 4) :=
  of_scaled (fun v => 2 * v 0 * v 3 + 2 * v 1 * v 4) (by fun_prop) fun h => by
    rw [Trace.second_24 h]; ring

theorem two_33 : Tamed 2 0 (fun u => cum₂ u 3 3) :=
  of_scaled (fun v => -2 * v 2) (by fun_prop) fun h => by
    rw [Trace.second_33 h]; ring

theorem two_34 : Tamed 1 1 (fun u => cum₂ u 3 4) :=
  of_scaled (fun v => -2 * v 4) (by fun_prop) fun h => by
    rw [Trace.second_34 h]; ring

theorem two_44 : Tamed 0 2 (fun u => cum₂ u 4 4) :=
  of_scaled (fun v => -2 * v 3) (by fun_prop) fun h => by
    rw [Trace.second_44 h]; ring

theorem three_004 : Tamed 4 1 (fun u => cum₃ u 0 0 4) :=
  of_scaled (fun v => 4 * v 0 * v 2 * v 4) (by fun_prop) fun h => by
    rw [Trace.third_004 h]; ring

theorem three_013 : Tamed 3 2 (fun u => cum₃ u 0 1 3) :=
  of_scaled (fun v => 2 * v 1 * v 2 * v 4 + 2 * v 0 * v 4 ^ 2) (by fun_prop) fun h => by
    rw [Trace.third_013 h]; ring

theorem three_023 : Tamed 4 1 (fun u => cum₃ u 0 2 3) :=
  of_scaled (fun v => 2 * v 1 * v 2 ^ 2 + 6 * v 0 * v 2 * v 4) (by fun_prop) fun h => by
    rw [Trace.third_023 h]; ring

theorem three_024 : Tamed 3 2 (fun u => cum₃ u 0 2 4) :=
  of_scaled (fun v => 2 * v 0 * v 2 * v 3 + 2 * v 1 * v 2 * v 4 + 4 * v 0 * v 4 ^ 2) (by
    fun_prop) fun h => by
    rw [Trace.third_024 h]; ring

theorem three_033 : Tamed 4 0 (fun u => cum₃ u 0 3 3) :=
  of_scaled (fun v => -2 * v 2 ^ 2) (by fun_prop) fun h => by
    rw [Trace.third_033 h]; ring

theorem three_034 : Tamed 3 1 (fun u => cum₃ u 0 3 4) :=
  of_scaled (fun v => -2 * v 2 * v 4) (by fun_prop) fun h => by
    rw [Trace.third_034 h]; ring

theorem three_044 : Tamed 2 2 (fun u => cum₃ u 0 4 4) :=
  of_scaled (fun v => -2 * v 4 ^ 2) (by fun_prop) fun h => by
    rw [Trace.third_044 h]; ring

theorem three_133 : Tamed 2 2 (fun u => cum₃ u 1 3 3) :=
  of_scaled (fun v => -2 * v 4 ^ 2) (by fun_prop) fun h => by
    rw [Trace.third_133 h]; ring

theorem three_134 : Tamed 1 3 (fun u => cum₃ u 1 3 4) :=
  of_scaled (fun v => -2 * v 3 * v 4) (by fun_prop) fun h => by
    rw [Trace.third_134 h]; ring

theorem three_144 : Tamed 0 4 (fun u => cum₃ u 1 4 4) :=
  of_scaled (fun v => -2 * v 3 ^ 2) (by fun_prop) fun h => by
    rw [Trace.third_144 h]; ring

theorem three_233 : Tamed 3 1 (fun u => cum₃ u 2 3 3) :=
  of_scaled (fun v => -4 * v 2 * v 4) (by fun_prop) fun h => by
    rw [Trace.third_233 h]; ring

theorem three_234 : Tamed 2 2 (fun u => cum₃ u 2 3 4) :=
  of_scaled (fun v => -2 * v 2 * v 3 - 2 * v 4 ^ 2) (by fun_prop) fun h => by
    rw [Trace.third_234 h]; ring

theorem three_244 : Tamed 1 3 (fun u => cum₃ u 2 4 4) :=
  of_scaled (fun v => -4 * v 3 * v 4) (by fun_prop) fun h => by
    rw [Trace.third_244 h]; ring

theorem three_333 : Tamed 3 0 (fun u => cum₃ u 3 3 3) :=
  of_scaled (fun v => 0) (by fun_prop) fun h => by
    rw [Trace.third_333 h]; ring

theorem three_334 : Tamed 2 1 (fun u => cum₃ u 3 3 4) :=
  of_scaled (fun v => 0) (by fun_prop) fun h => by
    rw [Trace.third_334 h]; ring

theorem three_344 : Tamed 1 2 (fun u => cum₃ u 3 4 4) :=
  of_scaled (fun v => 0) (by fun_prop) fun h => by
    rw [Trace.third_344 h]; ring

theorem three_444 : Tamed 0 3 (fun u => cum₃ u 4 4 4) :=
  of_scaled (fun v => 0) (by fun_prop) fun h => by
    rw [Trace.third_444 h]; ring

/-! ### Moments -/

/-- The degree of a product of letters in the first momentum. -/
def grade₁ (l : List (Fin 5)) : ℕ := (l.map ![2, 0, 1, 1, 0]).sum
/-- The degree of a product of letters in the second momentum. -/
def grade₂ (l : List (Fin 5)) : ℕ := (l.map ![0, 2, 1, 0, 1]).sum

theorem Tamed.cast (h : Tamed m n f) (hm : m = m') (hn : n = n') : Tamed m' n' f :=
  hm ▸ hn ▸ h

theorem moment_two {i j : Fin 5} {a b c d : ℕ} (h₁ : Tamed a b fun u => cum₁ u i)
    (h₂ : Tamed c d fun u => cum₁ u j) (h : Tamed (a + c) (b + d) fun u => cum₂ u i j) :
    Tamed (a + c) (b + d) (moment [i, j]) := (h₁.mul h₂).add h

theorem moment_three {i j l : Fin 5} {a b c d e r : ℕ} (h₁ : Tamed a b fun u => cum₁ u i)
    (h₂ : Tamed c d fun u => cum₁ u j) (h₃ : Tamed e r fun u => cum₁ u l)
    (h₁₂ : Tamed (a + c) (b + d) fun u => cum₂ u i j)
    (h₁₃ : Tamed (a + e) (b + r) fun u => cum₂ u i l)
    (h₂₃ : Tamed (c + e) (d + r) fun u => cum₂ u j l)
    (h : Tamed (a + c + e) (b + d + r) fun u => cum₃ u i j l) :
    Tamed (a + c + e) (b + d + r) (moment [i, j, l]) :=
  ((((h₁.mul h₂).mul h₃).add (h₁₂.mul h₃)).add
    ((h₁₃.mul h₂).cast (by omega) (by omega))).add
      ((h₂₃.mul h₁).cast (by omega) (by omega)) |>.add h

/-- The products of letters which occur in the numerators of the four graphs. -/
def menu : List (List (Fin 5)) :=
  [[0], [1], [2], [3], [4], [0, 0], [0, 1], [0, 2], [0, 3], [0, 4], [1, 1], [1, 2], [1, 3], [1,
    4], [2, 2], [2, 3], [2, 4], [3, 3], [3, 4], [4, 4], [0, 0, 4], [0, 1, 3], [0, 2, 3], [0, 2,
    4], [0, 3, 3], [0, 3, 4], [0, 4, 4], [1, 3, 3], [1, 3, 4], [1, 4, 4], [2, 3, 3], [2, 3, 4],
    [2, 4, 4], [3, 3, 3], [3, 3, 4], [3, 4, 4], [4, 4, 4]]

/-- Every moment of the list is bounded by the scales of its letters. -/
theorem menu_tamed : ∀ l ∈ menu, Tamed (grade₁ l) (grade₂ l) (moment l) := by
  simp only [menu, List.forall_mem_cons]
  exact ⟨one_0, one_1, one_2, one_3, one_4, moment_two one_0 one_0 two_00, moment_two one_0
    one_1 two_01, moment_two one_0 one_2 two_02, moment_two one_0 one_3 two_03, moment_two one_0
    one_4 two_04, moment_two one_1 one_1 two_11, moment_two one_1 one_2 two_12, moment_two one_1
    one_3 two_13, moment_two one_1 one_4 two_14, moment_two one_2 one_2 two_22, moment_two one_2
    one_3 two_23, moment_two one_2 one_4 two_24, moment_two one_3 one_3 two_33, moment_two one_3
    one_4 two_34, moment_two one_4 one_4 two_44, moment_three one_0 one_0 one_4 two_00 two_04
    two_04 three_004, moment_three one_0 one_1 one_3 two_01 two_03 two_13 three_013, moment_three
    one_0 one_2 one_3 two_02 two_03 two_23 three_023, moment_three one_0 one_2 one_4 two_02
    two_04 two_24 three_024, moment_three one_0 one_3 one_3 two_03 two_03 two_33 three_033,
    moment_three one_0 one_3 one_4 two_03 two_04 two_34 three_034, moment_three one_0 one_4 one_4
    two_04 two_04 two_44 three_044, moment_three one_1 one_3 one_3 two_13 two_13 two_33
    three_133, moment_three one_1 one_3 one_4 two_13 two_14 two_34 three_134, moment_three one_1
    one_4 one_4 two_14 two_14 two_44 three_144, moment_three one_2 one_3 one_3 two_23 two_23
    two_33 three_233, moment_three one_2 one_3 one_4 two_23 two_24 two_34 three_234, moment_three
    one_2 one_4 one_4 two_24 two_24 two_44 three_244, moment_three one_3 one_3 one_3 two_33
    two_33 two_33 three_333, moment_three one_3 one_3 one_4 two_33 two_34 two_34 three_334,
    moment_three one_3 one_4 one_4 two_34 two_34 two_44 three_344, moment_three one_4 one_4 one_4
    two_44 two_44 two_44 three_444, fun _ h => absurd h List.not_mem_nil⟩
end
end QED.ChainPilot.Twin.Space.Finite
end
