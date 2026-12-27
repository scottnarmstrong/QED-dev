/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTeleComp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The coefficients of the two first order systems

The listed combinations are the derivatives of the sixteen functions.
-/

@[expose] public section

open Real
namespace QED.ChainPilot.Twin.Space.Tele
noncomputable section
open Rows Flow

variable {s t : ℝ}

/-- The two averages with one photon momentum in the numerator differ by an elementary function. -/
theorem left_right (hs : 0 < s) (h : s < t) :
    average (-1) 0 1 s t = average 0 (-1) 1 s t + (s - t) / t := by
  have ht := hs.trans h
  rw [averages.left s t hs ht h.ne, averages.right s t hs ht h.ne, max_eq_right h.le]
  ring

/-- The values of the factors of the denominators. -/
structure Symbols (x s t w p q : ℝ) : Prop where
  hx : x ≠ 0
  hm : 1 - x ≠ 0
  hl : 1 + x ≠ 0
  ht : t ≠ 0
  hf : t + 4 ≠ 0
  hw : w ≠ 0
  hp : p ≠ 0
  hq : q ≠ 0
  ew : w = x * t - (1 - x) ^ 2
  ep : p = x * t + (1 + x) ^ 2
  eq : q = x ^ 4 + (4 - 2 * t) * x ^ 3 + (6 + 12 * t + t ^ 2) * x ^ 2 + (4 - 2 * t) * x + 1
  es : s = (1 - x) ^ 2 / x
  st : s - t = -w / x
  ts : t - s = w / x
  sp : s + t + 4 = p / x
  tp : t + s + 4 = p / x
  sf : s + 4 = (1 + x) ^ 2 / x
  sq : quad s t = q / x ^ 2
  tq : quad t s = q / x ^ 2

theorem symbols (hs : 0 < s) (h : s < t) : ∃ w p q, Symbols (root s) s t w p q := by
  have ht := hs.trans h
  have h₀ := root_pos hs
  have h₁ := sub_pos.mpr (root_lt hs)
  have e := eq_root hs
  have g := good hs h
  refine ⟨root s * t - (1 - root s) ^ 2, root s * t + (1 + root s) ^ 2, root s ^ 4 +
    (4 - 2 * t) * root s ^ 3 + (6 + 12 * t + t ^ 2) * root s ^ 2 + (4 - 2 * t) * root s + 1, ?_⟩
  have g₁ := g [[-1], [2, 1], [-1]] (by simp [factors])
  have g₂ := g [[1], [2, 1], [1]] (by simp [factors])
  have g₃ := g [[1], [4, -2], [6, 12, 1], [4, -2], [1]] (by simp [factors])
  simp only [val₂, val₁] at g₁ g₂ g₃
  push_cast at g₁ g₂ g₃
  generalize root s = x at *
  constructor
  case hx => exact h₀.ne'
  case hm => exact h₁.ne'
  case hl => positivity
  case ht => exact ht.ne'
  case hf => positivity
  case hw => convert g₁ using 1; ring
  case hp => convert g₂ using 1; ring
  case hq => convert g₃ using 1; ring
  case ew => rfl
  case ep => rfl
  case eq => rfl
  case es => exact e
  all_goals try simp only [quad]
  all_goals rw [e]; field_simp; try ring

/-- The values of the eleven factors. -/
theorem factor_vals {x w p q : ℝ} (l : Symbols x s t w p q) :
    val₂ x t [[], [1]] = x ∧ val₂ x t [[1], [-1]] = 1 - x ∧ val₂ x t [[1], [1]] = 1 + x ∧
    val₂ x t [[0, 1]] = t ∧ val₂ x t [[4, 1]] = t + 4 ∧
    val₂ x t [[-1], [2, 1], [-1]] = w ∧ val₂ x t [[1], [2, 1], [1]] = p ∧
    val₂ x t [[1], [4, -2], [6, 12, 1], [4, -2], [1]] = q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [val₂, val₁, l.ew, l.ep, l.eq] <;>
    push_cast <;> ring

/-- **The system in `t`.** -/
theorem second_val (hs : 0 < s) (h : s < t) (c : Fin 16) :
    Comb.val (root s) t (fun i => comp i s t) (second c) = compSecond c s t := by
  have ht := hs.trans h
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have a := left_right hs h
  have b := phi_disc ht
  have b' := phi_root hs
  have hD := AverageMean.disc_pos ht
  have d := disc_sq ht
  have r : angle t = disc t * arc t / (t * (t + 4)) := by
    rw [arc, eq_div_iff (by positivity)]; linear_combination (-angle t) * d
  have r' : 1 / disc t = disc t / (t * (t + 4)) := by
    rw [div_eq_div_iff hD.ne' (by positivity)]; linear_combination -d
  have hx := l.hx
  have hm := l.hm
  have hl := l.hl
  have h₀ := l.ht
  have h₄ := l.hf
  have hw := l.hw
  have hp := l.hp
  have hq := l.hq
  fin_cases c
  all_goals simp only [second, second0, second1, second2, second3, second4, second5, second6,
    second7, second8, second9, second10, second11, second12, second13, second14, second15,
    Comb.val, Frac.val, prodVal, low, factors, f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀, compSecond, comp,
    entry, label, slope, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    pow_zero, pow_one, inv_one, one_mul, mul_one, add_zero]
  · simp only [val₂, val₁]; push_cast; field_simp; ring
  · rw [r']; simp only [val₂, val₁]; push_cast; field_simp; ring
  · simp only [val₂, val₁]; push_cast; field_simp; ring
  all_goals
    first
      | rw [speedOne hs ht]
      | rw [speedTwo hs ht]
      | rw [speedRight hs ht]
      | rw [speedFirst hs ht]
      | rw [speedSecond hs ht]
      | rw [speedKite hs ht]
    simp only [a, b, b', r, l.st, l.sp, l.sq]
    simp only [val₂, val₁]
    push_cast
    generalize average 0 0 1 s t = a₁
    generalize average 0 0 2 s t = a₂
    generalize average 0 (-1) 1 s t = a₃
    generalize average 1 0 1 s t = a₄
    generalize average 0 1 1 s t = a₅
    generalize average 1 1 1 s t = a₆
    generalize arc t = R
    generalize disc t = D
    generalize root s = x at l hx hm hl ⊢
    try rw [l.es]
    field_simp
    obtain ⟨rfl, rfl, rfl⟩ := And.intro l.ew (And.intro l.ep l.eq)
    try ring

/-- **The system in `s`.** -/
theorem first_val (hs : 0 < s) (h : s < t) (c : Fin 16) :
    Comb.val (root s) t (fun i => comp i s t) (first c) = compFirst c s t := by
  have ht := hs.trans h
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have a := left_right hs h
  have b := phi_disc ht
  have b' := phi_root hs
  have hD := AverageMean.disc_pos ht
  have d := disc_sq ht
  have r : angle t = disc t * arc t / (t * (t + 4)) := by
    rw [arc, eq_div_iff (by positivity)]; linear_combination (-angle t) * d
  have r' : 1 / disc t = disc t / (t * (t + 4)) := by
    rw [div_eq_div_iff hD.ne' (by positivity)]; linear_combination -d
  have w₀ := averages.swap 0 0 1 s t hs ht
  have w₁ := averages.swap 0 0 2 s t hs ht
  have w₂ := averages.swap (-1) 0 1 s t hs ht
  have w₃ := averages.swap 0 (-1) 1 s t hs ht
  have w₄ := averages.swap 1 0 1 s t hs ht
  have w₅ := averages.swap 0 1 1 s t hs ht
  have w₆ := averages.swap 1 1 1 s t hs ht
  have hx := l.hx
  have hm := l.hm
  have hl := l.hl
  have h₀ := l.ht
  have h₄ := l.hf
  have hw := l.hw
  have hp := l.hp
  have hq := l.hq
  fin_cases c
  all_goals simp only [first, first0, first1, first2, first3, first4, first5, first6, first7,
    first8, first9, first10, first11, first12, first13, first14, first15, Comb.val, Frac.val,
    prodVal, low, factors, f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀, compFirst, comp, entry, label,
    Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pow_zero, pow_one,
    inv_one, one_mul, mul_one, add_zero]
  all_goals
    first
      | rw [speedOne ht hs]
      | rw [speedTwo ht hs]
      | rw [speedLeft ht hs]
      | rw [speedFirst ht hs]
      | rw [speedSecond ht hs]
      | rw [speedKite ht hs]
    simp only [w₀, w₁, w₂, w₃, w₄, w₅, w₆, a, b, b', r, l.ts, l.tp, l.tq, l.sf]
    simp only [val₂, val₁]
    push_cast
    generalize average 0 0 1 s t = a₁
    generalize average 0 0 2 s t = a₂
    generalize average 0 (-1) 1 s t = a₃
    generalize average 1 0 1 s t = a₄
    generalize average 0 1 1 s t = a₅
    generalize average 1 1 1 s t = a₆
    generalize arc t = R
    generalize disc t = D
    generalize root s = x at l hx hm hl ⊢
    try rw [l.es]
    field_simp
    obtain ⟨rfl, rfl, rfl⟩ := And.intro l.ew (And.intro l.ep l.eq)
    try ring

end
end QED.ChainPilot.Twin.Space.Tele
end
