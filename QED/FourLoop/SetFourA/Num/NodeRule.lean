/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeChebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadrature rules with rational nodes, tested on Chebyshev polynomials

A symmetric rule on `[-1, 1]` is a list of pairs of natural numbers, a node and a weight with a
common denominator `2 ^ bits`. The test `Rule.test n E` evaluates the rule on the Chebyshev
polynomials of even degree below `2 n` in integer arithmetic. `Rule.near` says that then the rule
integrates all Chebyshev polynomials of degree below `2 n` up to `2 (E + 1) / 2 ^ bits`. Nothing
about roots of Legendre polynomials is needed: the nodes and weights are data.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeRule
open Polynomial.Chebyshev

noncomputable section

/-- A node and its weight, as numerators. -/
structure Pair where
  node : ℕ
  weight : ℕ

/-- A symmetric rule: each pair stands for the two nodes `± node / 2 ^ bits` with the same
weight. -/
structure Rule where
  bits : ℕ
  pairs : List Pair

/-- The value of the rule. -/
def Rule.sum (R : Rule) (f : ℝ → ℝ) : ℝ :=
  (R.pairs.map fun p => (p.weight : ℝ) / 2 ^ R.bits *
    (f ((p.node : ℝ) / 2 ^ R.bits) + f (-((p.node : ℝ) / 2 ^ R.bits)))).sum

/-! ### The test -/

/-- Evaluation of the argument before the function is applied. -/
def forceBool (x : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (k 0) (fun i _ => k (Nat.succ i)) x

/-- A node during the test: weight, square of the node, and the values of two consecutive
Chebyshev polynomials at `2 x ^ 2 - 1`, increased by two. -/
structure State where
  weight : ℕ
  square : ℕ
  now : ℕ
  next : ℕ

/-- The value after the next one. -/
def later (b q b₀ b₁ : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 4 q) b₁) b) (Nat.mul 8 (Nat.pow 2 b)))
    (Nat.add (Nat.add (Nat.mul 2 b₁) (Nat.mul 8 q)) b₀)

/-- The state for the next degree. -/
def State.step (b : ℕ) (s : State) : State :=
  ⟨s.weight, s.square, s.next, later b s.square s.now s.next⟩

/-- The states for the next degree, evaluated, are given to the function `k`. -/
def advance (b : ℕ) (l : List State) : (List State → Bool) → Bool :=
  List.rec (fun k => k []) (fun s _ ih k => forceBool (later b s.square s.now s.next) fun v =>
    ih fun l => k (⟨s.weight, s.square, s.next, v⟩ :: l)) l

/-- The weighted sum of the present values. -/
def stateSum (l : List State) : ℕ :=
  List.rec 0 (fun s _ ih => Nat.add (Nat.mul s.weight s.now) ih) l

/-- The sum of the weights. -/
def weightSum (l : List Pair) : ℕ := List.rec 0 (fun p _ ih => Nat.add p.weight ih) l

/-- The comparison for the degree `2 j`, with `c = 4 j ^ 2 - 1`. -/
def compare (P b W E c M : ℕ) : Bool :=
  and (Nat.ble (Nat.add (Nat.mul M c) (Nat.pow 2 (Nat.add P b)))
      (Nat.mul c (Nat.mul (Nat.pow 2 b) (Nat.add (Nat.mul 2 W) E))))
    (Nat.ble (Nat.mul c (Nat.mul (Nat.pow 2 b) (Nat.mul 2 W)))
      (Nat.add (Nat.add (Nat.mul M c) (Nat.pow 2 (Nat.add P b)))
        (Nat.mul c (Nat.mul (Nat.pow 2 b) E))))

/-- The comparisons for the degrees `2 j, 2 (j + 1), ...`. -/
def loop (P b W E : ℕ) (n : ℕ) : ℕ → List State → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih j l =>
    and (compare P b W E (Nat.sub (Nat.mul 4 (Nat.mul j j)) 1) (stateSum l))
      (advance b l (ih (Nat.succ j)))) n

/-- The states for the degree zero. -/
def begin (b : ℕ) (l : List Pair) : List State :=
  l.map fun p => ⟨p.weight, Nat.mul p.node p.node, Nat.mul 3 (Nat.pow 2 b),
    Nat.add (Nat.mul 2 (Nat.mul p.node p.node)) (Nat.pow 2 b)⟩

/-- All nodes are less than one, and all weights are positive. -/
def nodesOk (P : ℕ) (l : List Pair) : Bool :=
  List.rec true (fun p _ ih =>
    and (and (Nat.ble (Nat.succ p.node) (Nat.pow 2 P)) (Nat.ble 1 p.weight)) ih) l

/-- **The test of a rule** for the degrees below `2 (n + 1)`. -/
def Rule.test (R : Rule) (n E : ℕ) : Bool :=
  and (and (and (nodesOk R.bits R.pairs) (Nat.ble (Nat.mul 4 (Nat.mul (Nat.add n 2) (Nat.add n 2)))
      (Nat.pow 2 (Nat.mul 2 R.bits))))
    (and (Nat.ble (Nat.mul (weightSum R.pairs) (Nat.mul n n)) (Nat.pow 2 (Nat.mul 2 R.bits)))
      (and (Nat.ble (weightSum R.pairs) (Nat.add (Nat.pow 2 R.bits) E))
        (Nat.ble (Nat.pow 2 R.bits) (Nat.add (weightSum R.pairs) E)))))
    (advance (Nat.mul 2 R.bits) (begin (Nat.mul 2 R.bits) R.pairs)
      (loop R.bits (Nat.mul 2 R.bits) (weightSum R.pairs) E n 1))

/-! ### The recursion of the test -/

theorem forceBool_eq (x : ℕ) (k : ℕ → Bool) : forceBool x k = k x := by cases x <;> rfl

theorem advance_eq (b : ℕ) : ∀ (l : List State) (k : List State → Bool),
    advance b l k = k (l.map (State.step b))
  | [], _ => rfl
  | s :: l, k => by
    have h : advance b (s :: l) k = forceBool (later b s.square s.now s.next) fun v =>
      advance b l fun l => k (⟨s.weight, s.square, s.next, v⟩ :: l) := rfl
    rw [h, forceBool_eq, advance_eq b l]
    rfl

/-- The state of a node for the degree `2 j`. -/
def stateAt (b : ℕ) (p : Pair) : ℕ → State
  | 0 => ⟨p.weight, p.node * p.node, 3 * 2 ^ b, 2 * (p.node * p.node) + 2 ^ b⟩
  | j + 1 => (stateAt b p j).step b

theorem loop_sound {P b W E : ℕ} (l : List Pair) : ∀ (n j : ℕ),
    loop P b W E n j (l.map (stateAt b · j)) = true → ∀ i < n,
      compare P b W E (4 * ((j + i) * (j + i)) - 1) (stateSum (l.map (stateAt b · (j + i)))) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, j, h, i, hi => by
    have h' : (compare P b W E (4 * (j * j) - 1) (stateSum (l.map (stateAt b · j))) &&
      advance b (l.map (stateAt b · j)) (loop P b W E n (j + 1))) = true := h
    rw [Bool.and_eq_true, advance_eq, List.map_map] at h'
    rcases i with _ | i
    · exact h'.1
    · have := loop_sound l n (j + 1) h'.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by ring] at this

theorem square_at (b : ℕ) (p : Pair) : ∀ j, (stateAt b p j).square = p.node * p.node
  | 0 => rfl
  | j + 1 => square_at b p j

theorem weight_at (b : ℕ) (p : Pair) : ∀ j, (stateAt b p j).weight = p.weight
  | 0 => rfl
  | j + 1 => weight_at b p j

/-! ### The values of the states -/

/-- One step of the test is the step of the recurrence, up to an error of at most one. -/
theorem later_near {b q B₀ B₁ : ℕ} {z : ℝ} (hz : 2 ^ b * z = 2 * q - 2 ^ b)
    (h : 1 ≤ 2 * z * ((B₁ : ℝ) - 2 * 2 ^ b) - ((B₀ : ℝ) - 2 * 2 ^ b) + 2 * 2 ^ b) :
    |((later b q B₀ B₁ : ℝ) - 2 * 2 ^ b) -
      (2 * z * ((B₁ : ℝ) - 2 * 2 ^ b) - ((B₀ : ℝ) - 2 * 2 ^ b))| ≤ 1 := by
  have hD : (0 : ℝ) < 2 ^ b := by positivity
  have e₀ : later b q B₀ B₁ =
      4 * q * B₁ / 2 ^ b + 8 * 2 ^ b - (2 * B₁ + 8 * q + B₀) := by
    change (4 * q * B₁) >>> b + 8 * 2 ^ b - _ = _
    rw [Nat.shiftRight_eq_div_pow]; rfl
  have f₁ : ((4 * q * B₁ / 2 ^ b : ℕ) : ℝ) * 2 ^ b ≤ 4 * q * B₁ := by
    exact_mod_cast Nat.div_mul_le_self (4 * q * B₁) (2 ^ b)
  have f₂ : (4 * q * B₁ : ℝ) ≤ ((4 * q * B₁ / 2 ^ b : ℕ) : ℝ) * 2 ^ b + 2 ^ b := by
    exact_mod_cast (Nat.lt_div_mul_add (a := 4 * q * B₁) (b := 2 ^ b) (by positivity)).le
  rw [e₀]
  generalize 4 * q * B₁ / 2 ^ b = Q at *
  have e₁ : (4 * q * B₁ : ℝ) = 2 ^ b * (2 * z * ((B₁ : ℝ) - 2 * 2 ^ b) + 2 * B₁ + 8 * q -
      4 * 2 ^ b) := by linear_combination (-(2 * (B₁ : ℝ)) + 4 * 2 ^ b) * hz
  rw [e₁, mul_comm] at f₁ f₂
  have g₁ : (Q : ℝ) ≤ 2 * z * ((B₁ : ℝ) - 2 * 2 ^ b) + 2 * B₁ + 8 * q - 4 * 2 ^ b := by
    refine le_of_mul_le_mul_left ?_ hD
    linarith
  have g₂ : 2 * z * ((B₁ : ℝ) - 2 * 2 ^ b) + 2 * B₁ + 8 * q - 4 * 2 ^ b ≤ Q + 1 := by
    refine le_of_mul_le_mul_left ?_ hD
    linarith
  have hle : 2 * B₁ + 8 * q + B₀ ≤ Q + 8 * 2 ^ b := by
    have : ((2 * B₁ + 8 * q + B₀ : ℕ) : ℝ) ≤ ((Q + 8 * 2 ^ b : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  rw [Nat.cast_sub hle, abs_le]
  push_cast
  constructor <;> linarith

/-- The subtraction in one step of the test does not run below zero. -/
theorem room {z D t₀ t₁ T₀ T₁ T₂ j n : ℝ} (hz : |z| ≤ 1) (hT : T₂ = 2 * z * T₁ - T₀)
    (hT₂ : |T₂| ≤ 1) (h₀ : |t₀ - D * T₀| ≤ j ^ 2) (h₁ : |t₁ - D * T₁| ≤ (j + 1) ^ 2) (hj : 0 ≤ j)
    (hn : j + 1 ≤ n) (hD : 4 * (n + 2) ^ 2 ≤ D) : 1 ≤ 2 * z * t₁ - t₀ + 2 * D := by
  have g : |2 * z * (t₁ - D * T₁)| ≤ 2 * (j + 1) ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hz h₁ (abs_nonneg _) zero_le_one
    linarith
  have g₁ := (abs_le.mp g).1
  have g₂ := (abs_le.mp h₀).2
  have hD₀ : 0 ≤ D := le_trans (by positivity) hD
  have g₃ : -D ≤ D * T₂ := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hT₂).1 hD₀
    linarith
  have e : 2 * z * t₁ - t₀ = 2 * z * (t₁ - D * T₁) - (t₀ - D * T₀) + D * T₂ := by rw [hT]; ring
  have g₄ : (j + 1) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) hn 2
  have g₅ : j ^ 2 ≤ (j + 1) ^ 2 := pow_le_pow_left₀ hj (by linarith) 2
  rw [e]
  nlinarith

/-- The values in the test are the Chebyshev polynomials up to a small error. -/
theorem state_near {b : ℕ} {p : Pair} {n : ℕ} (hp : p.node * p.node ≤ 2 ^ b)
    (hn : 4 * ((n + 2) * (n + 2)) ≤ 2 ^ b) {j : ℕ} (hj : j ≤ n + 1) :
    |((stateAt b p j).now : ℝ) - 2 * 2 ^ b -
      2 ^ b * (T ℝ (j : ℤ)).eval (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b - 1)| ≤ (j : ℝ) ^ 2 := by
  have hD : (0 : ℝ) < 2 ^ b := by positivity
  have hq₁ : ((p.node * p.node : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast hp
  have hq₀ : (0 : ℝ) ≤ ((p.node * p.node : ℕ) : ℝ) := Nat.cast_nonneg _
  have hz₁ : |2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b - 1| ≤ 1 := by
    have h₁ : 0 ≤ 2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b := by positivity
    have h₂ : 2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b ≤ 2 := by rw [div_le_iff₀ hD]; linarith
    rw [abs_le]
    constructor <;> linarith
  have hzq : 2 ^ b * (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b - 1) =
      2 * ((p.node * p.node : ℕ) : ℝ) - 2 ^ b := by field_simp
  have hn' : 4 * ((n : ℝ) + 2) ^ 2 ≤ 2 ^ b := by
    have : ((4 * ((n + 2) * (n + 2)) : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at this; linarith
  have h₀ : ((stateAt b p 0).now : ℝ) - 2 * 2 ^ b = 2 ^ b := by
    change ((3 * 2 ^ b : ℕ) : ℝ) - _ = _
    push_cast; ring
  have h₁ : ((stateAt b p 1).now : ℝ) - 2 * 2 ^ b =
      2 ^ b * (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b - 1) := by
    change ((2 * (p.node * p.node) + 2 ^ b : ℕ) : ℝ) - _ = _
    rw [hzq, Nat.cast_add]; push_cast; ring
  have hs (j : ℕ) : (stateAt b p (j + 2)).now =
      later b (p.node * p.node) (stateAt b p j).now (stateAt b p (j + 1)).now := by
    change later b (stateAt b p j).square (stateAt b p j).now (stateAt b p j).next = _
    rw [square_at]; rfl
  generalize 2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ b - 1 = z at *
  have key : ∀ m ≤ n, ∀ j < m, |(((stateAt b p (j + 2)).now : ℝ) - 2 * 2 ^ b) -
      (2 * z * (((stateAt b p (j + 1)).now : ℝ) - 2 * 2 ^ b) -
        (((stateAt b p j).now : ℝ) - 2 * 2 ^ b))| ≤ 1 := by
    intro m
    induction m with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro hm j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact ih (by omega) j h
      have a₀ := recurrence_near hz₁ (t := fun j => ((stateAt b p j).now : ℝ) - 2 * 2 ^ b) h₀ h₁
        (ih (by omega)) (j := j) (by omega)
      have a₁ := recurrence_near hz₁ (t := fun j => ((stateAt b p j).now : ℝ) - 2 * 2 ^ b) h₀ h₁
        (ih (by omega)) (j := j + 1) le_rfl
      have hT := congrArg (Polynomial.eval z) (T_add_two ℝ (j : ℤ))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat] at hT
      push_cast at a₁
      rw [hs]
      exact later_near hzq (room hz₁ hT (abs_eval_T_real_le_one _ hz₁) a₀ a₁ (Nat.cast_nonneg j)
        (by exact_mod_cast hm) hn')
  exact recurrence_near hz₁ (t := fun j => ((stateAt b p j).now : ℝ) - 2 * 2 ^ b) h₀ h₁
    (key n le_rfl) hj

/-! ### Soundness -/

theorem stateSum_eq (l : List State) :
    stateSum l = (l.map fun s => s.weight * s.now).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Nat.add_comm _ _ |>.trans (Nat.add_comm _ _)

theorem weightSum_eq (l : List Pair) : weightSum l = (l.map fun p => p.weight).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Nat.add_comm _ _ |>.trans (Nat.add_comm _ _)

theorem nodesOk_sound {P : ℕ} : ∀ {l : List Pair}, nodesOk P l = true →
    ∀ p ∈ l, p.node < 2 ^ P ∧ 0 < p.weight
  | [], _, p, hp => absurd hp List.not_mem_nil
  | q :: l, h, p, hp => by
    have h' : ((Nat.ble (q.node + 1) (2 ^ P) && Nat.ble 1 q.weight) && nodesOk P l) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨Nat.le_of_ble_eq_true h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · exact nodesOk_sound h'.2 p hp

/-- A weighted sum of small errors. -/
theorem weighted_near {l : List Pair} {F G : Pair → ℝ} {δ : ℝ} (h : ∀ p ∈ l, |F p - G p| ≤ δ) :
    |(l.map fun p => (p.weight : ℝ) * F p).sum - (l.map fun p => (p.weight : ℝ) * G p).sum| ≤
      (weightSum l : ℝ) * δ := by
  induction l with
  | nil => simp [weightSum]
  | cons p l ih =>
    have h₁ := h p List.mem_cons_self
    have h₂ := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    have e : (weightSum (p :: l) : ℝ) = p.weight + weightSum l := by
      rw [weightSum_eq, weightSum_eq, List.map_cons, List.sum_cons]; push_cast; ring
    simp only [List.map_cons, List.sum_cons]
    rw [e, add_mul, add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ h₂)
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)

theorem compare_sound {P b W E c M : ℕ} (hc : 0 < c) (h : compare P b W E c M = true) :
    |((M : ℝ) - 2 * 2 ^ b * W) / 2 ^ b + 2 ^ P / c| ≤ E := by
  rw [compare, Bool.and_eq_true] at h
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.1)
  have h₂ := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.2)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add] at h₁ h₂
  have hD : (0 : ℝ) < 2 ^ b := by positivity
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have e : ((M : ℝ) - 2 * 2 ^ b * W) / 2 ^ b + 2 ^ P / c =
      (((M : ℝ) - 2 * 2 ^ b * W) * c + 2 ^ P * 2 ^ b) / (2 ^ b * c) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hD hc'), div_le_iff₀ (mul_pos hD hc'), abs_le]
  constructor <;> linarith

theorem rule_even (R : Rule) (j : ℕ) : R.sum (fun x => (T ℝ (2 * j : ℤ)).eval x) =
    2 / 2 ^ R.bits * (R.pairs.map fun p => (p.weight : ℝ) *
      (T ℝ (j : ℤ)).eval (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ (2 * R.bits) - 1)).sum := by
  rw [Rule.sum, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have e (x : ℝ) : (T ℝ (2 * j : ℤ)).eval x = (T ℝ (j : ℤ)).eval (2 * x ^ 2 - 1) := by
    rw [mul_comm, T_mul, Polynomial.eval_comp, T_two]; simp
  have e' : 2 * ((p.node : ℝ) / 2 ^ R.bits) ^ 2 - 1 =
      2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ (2 * R.bits) - 1 := by
    rw [div_pow, ← pow_mul, mul_comm R.bits 2]; push_cast; ring
  rw [e, e, neg_sq, e']
  ring

theorem rule_odd (R : Rule) (j : ℕ) : R.sum (fun x => (T ℝ (2 * j + 1 : ℤ)).eval x) = 0 := by
  rw [Rule.sum]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
  rw [T_eval_neg, Int.negOnePow_odd _ ⟨j, rfl⟩]
  simp

theorem integral_odd (j : ℕ) : ∫ x in (-1 : ℝ)..1, (T ℝ (2 * j + 1 : ℤ)).eval x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x => (T ℝ (2 * j + 1 : ℤ)).eval x)
  simp only [T_eval_neg, Int.negOnePow_odd _ ⟨(j : ℤ), rfl⟩, neg_neg] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    intervalIntegral.integral_neg] at h
  linarith

/-- The facts which the test contains. -/
theorem test_facts {R : Rule} {n E : ℕ} (h : R.test n E = true) :
    (∀ p ∈ R.pairs, p.node < 2 ^ R.bits ∧ 0 < p.weight) ∧
      4 * ((n + 2) * (n + 2)) ≤ 2 ^ (2 * R.bits) ∧
      weightSum R.pairs * (n * n) ≤ 2 ^ (2 * R.bits) ∧ weightSum R.pairs ≤ 2 ^ R.bits + E ∧
        2 ^ R.bits ≤ weightSum R.pairs + E ∧ ∀ i < n,
          compare R.bits (2 * R.bits) (weightSum R.pairs) E (4 * ((1 + i) * (1 + i)) - 1)
            (stateSum (R.pairs.map (stateAt (2 * R.bits) · (1 + i)))) = true := by
  rw [Rule.test, advance_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩, h₆⟩ := h
  refine ⟨nodesOk_sound h₁, Nat.le_of_ble_eq_true h₂, Nat.le_of_ble_eq_true h₃,
    Nat.le_of_ble_eq_true h₄, Nat.le_of_ble_eq_true h₅, loop_sound R.pairs n 1 ?_⟩
  rw [begin, List.map_map] at h₆
  exact h₆

/-- The sum of the weights of a tested rule. -/
theorem Rule.weights_near {R : Rule} {n E : ℕ} (h : R.test n E = true) :
    |(weightSum R.pairs : ℝ) / 2 ^ R.bits - 1| ≤ E / 2 ^ R.bits := by
  obtain ⟨-, -, -, h₁, h₂, -⟩ := test_facts h
  have h₁' : (weightSum R.pairs : ℝ) ≤ 2 ^ R.bits + E := by exact_mod_cast h₁
  have h₂' : (2 : ℝ) ^ R.bits ≤ weightSum R.pairs + E := by exact_mod_cast h₂
  have hD : (0 : ℝ) < 2 ^ R.bits := by positivity
  rw [div_sub_one hD.ne', abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ?_ hD.le
  rw [abs_le]
  constructor <;> linarith

/-- **A tested rule integrates the Chebyshev polynomials of degree at most `2 n + 1`**, up to
`2 (E + 1) / 2 ^ bits`. -/
theorem Rule.near {R : Rule} {n E : ℕ} (h : R.test n E = true) {k : ℕ} (hk : k < 2 * (n + 1)) :
    |R.sum (fun x => (T ℝ (k : ℤ)).eval x) - ∫ x in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval x| ≤
      2 * (E + 1) / 2 ^ R.bits := by
  have hD : (0 : ℝ) < 2 ^ R.bits := by positivity
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  swap
  · push_cast
    rw [rule_odd, integral_odd, sub_zero, abs_zero]
    positivity
  push_cast
  rw [rule_even, integral_even]
  obtain ⟨h₁, h₂, h₃, -, -, h₆⟩ := test_facts h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h₀ := R.weights_near h
    have e : (R.pairs.map fun p => (p.weight : ℝ) * (T ℝ ((0 : ℕ) : ℤ)).eval
        (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ (2 * R.bits) - 1)).sum = weightSum R.pairs := by
      rw [weightSum_eq]
      simp [Function.comp_def]
    rw [e]
    have e' : 2 / 2 ^ R.bits * (weightSum R.pairs : ℝ) - 2 / (1 - 4 * ((0 : ℕ) : ℝ) ^ 2) =
        2 * ((weightSum R.pairs : ℝ) / 2 ^ R.bits - 1) := by push_cast; ring
    rw [e', abs_mul, abs_two]
    calc _ ≤ 2 * ((E : ℝ) / 2 ^ R.bits) := by linarith
      _ ≤ _ := by rw [← mul_div_assoc]; gcongr; linarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hi : i < n := by omega
  have hc : 0 < 4 * ((1 + i) * (1 + i)) - 1 := by
    have : 1 ≤ (1 + i) * (1 + i) := Nat.mul_pos (by omega) (by omega)
    omega
  have hc' : ((4 * ((1 + i) * (1 + i)) - 1 : ℕ) : ℝ) = 4 * ((1 + i : ℕ) : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have a₁ := compare_sound hc (h₆ i hi)
  rw [hc', stateSum_eq, List.map_map] at a₁
  have hB : (0 : ℝ) < 2 ^ (2 * R.bits) := by positivity
  have a₂ := weighted_near (l := R.pairs)
    (F := fun p => (((stateAt (2 * R.bits) p (1 + i)).now : ℝ) - 2 * 2 ^ (2 * R.bits)) /
      2 ^ (2 * R.bits))
    (G := fun p => (T ℝ ((1 + i : ℕ) : ℤ)).eval
      (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ (2 * R.bits) - 1))
    (δ := ((1 + i : ℕ) : ℝ) ^ 2 / 2 ^ (2 * R.bits)) fun p hp => by
      have hp' : p.node * p.node ≤ 2 ^ (2 * R.bits) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul (h₁ p hp).1.le (h₁ p hp).1.le
      have := state_near hp' h₂ (j := 1 + i) (by omega)
      rw [le_div_iff₀ hB, ← abs_of_pos hB, ← abs_mul, abs_of_pos hB, sub_mul,
        div_mul_cancel₀ _ hB.ne', mul_comm (Polynomial.eval _ _)]
      exact this
  have a₃ : (weightSum R.pairs : ℝ) * (((1 + i : ℕ) : ℝ) ^ 2 / 2 ^ (2 * R.bits)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hB]
    have h' : ((weightSum R.pairs * (n * n) : ℕ) : ℝ) ≤ ((2 ^ (2 * R.bits) : ℕ) : ℝ) := by
      exact_mod_cast h₃
    push_cast at h'
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h'
    rw [← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 + i ≤ n)) 2
  have e : (R.pairs.map fun p => (p.weight : ℝ) *
      ((((stateAt (2 * R.bits) p (1 + i)).now : ℝ) - 2 * 2 ^ (2 * R.bits)) /
        2 ^ (2 * R.bits))).sum =
      (((R.pairs.map ((fun s => s.weight * s.now) ∘
        (stateAt (2 * R.bits) · (1 + i)))).sum : ℕ) - 2 * 2 ^ (2 * R.bits) *
          (weightSum R.pairs : ℝ)) / 2 ^ (2 * R.bits) := by
    rw [weightSum_eq]
    induction R.pairs with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, weight_at] at ih ⊢
      rw [ih]; push_cast; ring
  rw [e] at a₂
  generalize (R.pairs.map fun p => (p.weight : ℝ) * (T ℝ ((1 + i : ℕ) : ℤ)).eval
      (2 * ((p.node * p.node : ℕ) : ℝ) / 2 ^ (2 * R.bits) - 1)).sum = S at *
  have hc₀ : (0 : ℝ) < 4 * ((1 + i : ℕ) : ℝ) ^ 2 - 1 := by rw [← hc']; exact_mod_cast hc
  have e' : 2 / 2 ^ R.bits * S - 2 / (1 - 4 * ((1 + i : ℕ) : ℝ) ^ 2) =
      2 / 2 ^ R.bits * (S + 2 ^ R.bits / (4 * ((1 + i : ℕ) : ℝ) ^ 2 - 1)) := by
    rw [show 1 - 4 * ((1 + i : ℕ) : ℝ) ^ 2 = -(4 * ((1 + i : ℕ) : ℝ) ^ 2 - 1) by ring, div_neg]
    field_simp
    ring
  rw [e', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / 2 ^ R.bits), mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b₁ := abs_le.mp a₁
  have b₂ := abs_le.mp (a₂.trans a₃)
  rw [abs_le]
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]

end
end QED.FourLoop.SetFourA.Num.NodeRule
end
