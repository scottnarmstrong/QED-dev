/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BudgetNumbers
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A computation which bounds the error of the finite sum

`budgetCheck P q g δ ε` is a Boolean which the kernel evaluates. The structure `Bounds` contains
rational constants, and `Weaker q c` says that they are not better than the constants `c` of the
bounds of the integrand. `rule_error_of_check` proves `RuleError R g ε` from the Boolean.
-/

@[expose] public section

open Set

namespace QED.FourLoop.SetFourA.Num.Budget

open Eval (scaled mulUp quoUp force force_eq scaled_nonneg scaled_mono scaled_add lt_mulUp
  lt_quoUp)

/-! ### The constants -/

/-- Rational constants for the error of the finite sum; the names are those of `BoundData`. -/
structure Bounds where
  /-- The half width of the strip. -/
  stripWidth : ℚ
  /-- The bound in the strip. -/
  stripConst : ℕ
  /-- The parameter of the ellipse in the ratio near zero. -/
  coreEllipse : ℚ
  /-- The bound on this ellipse. -/
  coreConst : ℕ
  /-- The small semiaxis of the ellipses in the logarithm of the ratio. -/
  longWidth : ℚ
  /-- The bound on these ellipses. -/
  longConst : ℕ
  /-- The parameter of the ellipse for the full interval of the angular variable. -/
  fullEllipse : ℚ
  /-- The parameter of the ellipses for the other intervals. -/
  panelEllipse : ℚ
  /-- The bound on the ellipses in the angular variable. -/
  edgeConst : ℕ
  /-- The end of the range of the bound at small scales. -/
  lowEnd : ℚ
  /-- The rate at small scales. -/
  lowRate : ℕ
  /-- The bound at small scales. -/
  lowConst : ℕ
  /-- The beginning of the range of the bound at large scales. -/
  highEnd : ℚ
  /-- The bound at large scales. -/
  highConst : ℕ

/-- The conditions on the constants alone. -/
def Bounds.good (q : Bounds) : Bool :=
  decide (0 < q.stripWidth) && decide (1 < q.coreEllipse) && decide (0 < q.longWidth) &&
    decide (1 < q.fullEllipse) && decide (1 < q.panelEllipse) && decide (0 < q.lowRate)

/-- The rational constants are not better than the constants `c`. -/
structure Weaker (q : Bounds) (c : BoundData) : Prop where
  real : 0 ≤ c.realConst
  stripWidth : q.stripWidth ≤ c.stripWidth
  stripConst : 0 ≤ c.stripConst ∧ c.stripConst ≤ q.stripConst
  coreEllipse : q.coreEllipse ≤ c.coreEllipse
  coreConst : 0 ≤ c.coreConst ∧ c.coreConst ≤ q.coreConst
  longWidth : q.longWidth ≤ c.longWidth
  longConst : 0 ≤ c.longConst ∧ c.longConst ≤ q.longConst
  fullEllipse : q.fullEllipse ≤ c.fullEllipse
  panelEllipse : q.panelEllipse ≤ c.panelEllipse
  edgeConst : 0 ≤ c.edgeConst ∧ c.edgeConst ≤ q.edgeConst
  lowEnd : q.lowEnd ≤ c.lowEnd
  lowRate : q.lowRate ≤ c.lowRate
  lowConst : 0 ≤ c.lowConst ∧ c.lowConst ≤ q.lowConst
  highEnd : c.highEnd ≤ q.highEnd
  highConst : 0 ≤ c.highConst ∧ c.highConst ≤ q.highConst

/-! ### The conditions on the rules in the shapes -/

/-- The test of `Covers`; `G` belongs to `exp (-x)`. -/
def coversTest (P G : ℕ) : ℕ → List (Panel × ℕ) → Bool
  | _, [] => false
  | p, (.last q, n) :: l => Nat.beq q p && Nat.blt 0 n && l.isEmpty &&
      Nat.ble (5 * G) (4 * 5 ^ p * 2 ^ P)
  | p, (.step q, n) :: l => Nat.beq q p && Nat.blt 0 n && coversTest P G (p + 1) l
  | _, (.full, _) :: _ => false

/-- The test of `Allowed`. -/
def allowedTest (P G : ℕ) : List (Panel × ℕ) → Bool
  | [(.full, n)] => Nat.blt 0 n && Nat.ble (4 * G) (2 ^ P)
  | l => coversTest P G 0 l

variable {P G : ℕ} {x : ℝ}

theorem coversTest_covers (hG : Up P G (Real.exp (-x))) :
    ∀ (l : List (Panel × ℕ)) (p : ℕ), coversTest P G p l = true → Covers x p l
  | [], _, h => by simp [coversTest] at h
  | (.full, _) :: _, _, h => by simp [coversTest] at h
  | (.step q, n) :: l, p, h => by
    simp only [coversTest, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact ⟨h.1.1, h.1.2, coversTest_covers hG l (p + 1) h.2⟩
  | (.last q, n) :: l, p, h => by
    simp only [coversTest, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq,
      List.isEmpty_iff] at h
    refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
    have k : 5 * scaled P G ≤ 4 * 5 ^ p := by
      have := scaled_mono (P := P) h.2
      rw [scaled_mul_nat, scaled_mul_nat, scaled_unit, mul_one] at this
      exact_mod_cast this
    have e := hG.le
    rw [Real.exp_neg] at e
    have M := Real.exp_pos x
    have k' : 5 * (Real.exp x)⁻¹ ≤ 4 * 5 ^ p := by linarith
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    rw [← div_eq_mul_inv, div_le_iff₀ M] at k'
    linarith

theorem allowedTest_allowed (hG : Up P G (Real.exp (-x))) (l : List (Panel × ℕ))
    (h : allowedTest P G l = true) : Allowed x l := by
  unfold allowedTest at h
  split at h
  · rename_i n
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    refine Or.inr ⟨n, h.1, ?_, rfl⟩
    have k : 4 * scaled P G ≤ 1 := by
      have := scaled_mono (P := P) h.2
      rw [scaled_mul_nat, scaled_unit] at this
      exact_mod_cast this
    have e := hG.le
    rw [Real.exp_neg] at e
    have k' : 4 * (Real.exp x)⁻¹ ≤ 1 := by linarith
    rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos x)] at k'
  · exact Or.inl (coversTest_covers hG l 0 h)

/-- The test of `ShapeAllowed` at the scale `n h`. -/
def rightTest (P : ℕ) (W h : ℚ) (E n : ℕ) (s : ShapeRule) : Bool :=
  Nat.blt 0 s.core && decide (n * h ≤ s.cut) &&
    (Nat.beq s.cut 0 || (Nat.ble 6 s.cut && Nat.blt 0 s.long &&
      Nat.blt (longUp P W s.cut) (2 ^ P))) &&
    allowedTest P (powUp P 12 E n) s.panels

/-- The test of `ShapeAllowed` at the scale `-n h`. -/
def leftTest (P F n : ℕ) (s : ShapeRule) : Bool :=
  Nat.blt 0 s.core && Nat.beq s.cut 0 && allowedTest P (powUp P 12 F n) s.panels

theorem rightTest_allowed {W h : ℚ} (h₀ : 0 ≤ h) {E n : ℕ} (hE : Up P E (Real.exp (-h)))
    {s : ShapeRule} (t : rightTest P W h E n s = true) : ShapeAllowed (n * h) s ∧
      ∀ B : ℕ, 0 < B → s.cut = B → longUp P W B < 2 ^ P := by
  simp only [rightTest, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    decide_eq_true_eq] at t
  obtain ⟨⟨⟨t₁, t₂⟩, t₃⟩, t₄⟩ := t
  have x₀ : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast h₀)
  refine ⟨⟨t₁, by exact_mod_cast t₂, t₃.imp id fun t => ⟨x₀, t.1⟩,
    allowedTest_allowed ?_ _ t₄⟩, fun B hB e => ?_⟩
  swap
  · subst e; exact (t₃.resolve_left hB.ne').2
  have := powUp_up 12 hE n
  rwa [← Real.exp_nat_mul, mul_neg] at this

theorem leftTest_allowed {h : ℚ} (h₀ : 0 ≤ h) {F n : ℕ} (hF : Up P F (Real.exp h))
    {s : ShapeRule} (t : leftTest P F n s = true) : ShapeAllowed (-(n * h)) s := by
  simp only [leftTest, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at t
  obtain ⟨⟨t₁, t₂⟩, t₃⟩ := t
  have x₀ : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast h₀)
  refine ⟨t₁, by rw [t₂]; push_cast; linarith, Or.inl t₂, allowedTest_allowed ?_ _ t₃⟩
  have := powUp_up 12 hF n
  rwa [← Real.exp_nat_mul, ← neg_neg ((n : ℝ) * h)] at this

/-! ### The error at one scale -/

/-- An upper bound of `shapeError`. The numbers `d`, `i`, `f`, `p`, `e` belong to the defect, to the
inverse parameters of the three fixed ellipses, and to `exp (-1)`; the numbers `H`, `G`, `m` belong
to the square of `logGrowth x`, to `exp (-x)`, and to the fourth power of `min 1 (exp x)`. -/
def shapeUp (P : ℕ) (q : Bounds) (d i f p e : ℕ) (H G m : ℕ) (s : ShapeRule) : ℕ :=
  force H fun H => force G fun G => force m fun m =>
  force (powUp P 12 e s.cut) fun a =>
  force (mulUp P a (mulUp P (q.coreConst * H) (factorUp P d i s.core))) fun t =>
  force (bif Nat.beq s.cut 0 then 0 else force (longUp P q.longWidth s.cut) fun l =>
    s.cut * mulUp P (mulUp P (q.longConst * H) G) (factorUp P d l s.long)) fun u =>
  force (a + s.cut * (G / 2 + 1)) fun w =>
  t + u + mulUp P (mulUp P (2 ^ P + (d / 2 + 1)) w)
    (mulUp P (mulUp P (q.edgeConst * H) m) (panelsUp P d f p s.panels))

/-- The numbers of `shapeUp` which are the same for all scales. -/
structure Common (P : ℕ) (q : Bounds) (c : BoundData) (δ : ℝ) (d i f p e : ℕ) : Prop where
  good : q.good = true
  covers : Weaker q c
  defect : Up P d δ
  core : Up P i c.coreEllipse⁻¹
  full : Up P f c.fullEllipse⁻¹
  panel : Up P p c.panelEllipse⁻¹
  exp : Up P e (Real.exp (-1))
  core_lt : i < 2 ^ P
  full_lt : f < 2 ^ P
  panel_lt : p < 2 ^ P

theorem zero_up (P n : ℕ) : Up P n 0 := ⟨le_rfl, scaled_nonneg _ _⟩

theorem shapeUp_up {q : Bounds} {c : BoundData} {δ : ℝ} {d i f p e H G m : ℕ}
    (k : Common P q c δ d i f p e) (hH : Up P H (logGrowth x ^ 2)) (hG : Up P G (Real.exp (-x)))
    (hm : Up P m (min 1 (Real.exp x) ^ 4)) (s : ShapeRule)
    (long : ∀ B : ℕ, 0 < B → s.cut = B → longUp P q.longWidth B < 2 ^ P) :
    Up P (shapeUp P q d i f p e H G m s) (shapeError c δ x s) := by
  have w₀ : 0 < q.longWidth := by
    have := k.good; simp only [Bounds.good, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.2
  have a : Up P (powUp P 12 e s.cut) (Real.exp (-s.cut)) := by
    have := powUp_up 12 k.exp s.cut
    rwa [← Real.exp_nat_mul, mul_neg, mul_one] at this
  simp only [shapeUp, force_eq]
  rw [shapeError]
  refine Up.add (Up.add ?_ ?_) ?_
  · exact a.mul ((hH.nat_mul k.covers.coreConst.1 k.covers.coreConst.2).mul
      (factorUp_up k.defect k.core k.core_lt _))
  · cases h : Nat.beq s.cut 0
    · have B : 0 < s.cut := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h)
      exact (((hH.nat_mul k.covers.longConst.1 k.covers.longConst.2).mul hG).mul
        (factorUp_up k.defect (longUp_up w₀ B k.covers.longWidth) (long _ B rfl) _)).nat_mul
        (Nat.cast_nonneg _) le_rfl
    · rw [Nat.eq_of_beq_eq_true h, Nat.cast_zero]
      simpa only [zero_mul, Bool.cond_true] using zero_up P 0
  · have half {n : ℕ} {y : ℝ} (h : Up P n y) : Up P (n / 2 + 1) (y / 2) := by
      simpa using h.div_nat two_pos
    have w := a.add ((half hG).nat_mul (n := s.cut) (Nat.cast_nonneg _) le_rfl)
    have t := ((Up.one P).add (half k.defect)).mul w
    have r := ((hH.nat_mul k.covers.edgeConst.1 k.covers.edgeConst.2).mul hm).mul
      (panelsUp_up k.defect k.full k.panel k.full_lt k.panel_lt s.panels)
    exact t.mul r

/-! ### All scales -/

/-- The sum of `f 0`, ..., `f (n - 1)` and `acc`. -/
def sumUp (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => force (f n + acc) (sumUp f n)

theorem sumUp_eq (f : ℕ → ℕ) : ∀ n acc, sumUp f n acc = ∑ i ∈ Finset.range n, f i + acc
  | 0, acc => by simp [sumUp]
  | n + 1, acc => by rw [sumUp, force_eq, sumUp_eq f n, Finset.sum_range_succ, add_assoc]

/-- A test for all numbers below `n`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n}, allBelow f n = true → ∀ i < n, f i = true
  | 0, _, _, h => by omega
  | n + 1, h, i, hi => by
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    exacts [allBelow_spec h.2 i h', h.1]

theorem up_sum {f : ℕ → ℕ} {F : ℕ → ℝ} : ∀ {n : ℕ} (_ : ∀ i < n, Up P (f i) (F i)),
    Up P (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, F i)
  | 0, _ => by simpa using zero_up P 0
  | n + 1, h => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (up_sum (n := n) fun i hi => h i (by omega)).add (h n (by omega))

/-- A sum over the scales in two parts. -/
theorem sum_scales (f : ℤ → ℝ) (K J : ℕ) : ∑ k ∈ Finset.Icc (-(K : ℤ)) J, f k =
    ∑ n ∈ Finset.range (J + 1), f n + ∑ n ∈ Finset.range K, f (-((n + 1 : ℕ) : ℤ)) := by
  induction K with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    refine (Finset.sum_bij (M := ℝ) (fun (n : ℕ) _ => (n : ℤ)) (fun n hn => ?_)
      (fun _ _ _ _ h => by simpa using h) (fun k hk => ?_) fun _ _ => rfl).symm
    · simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · simp only [Finset.mem_Icc] at hk
      exact ⟨k.toNat, by simp only [Finset.mem_range]; omega, by omega⟩
  | succ K ih =>
    have e : Finset.Icc (-((K + 1 : ℕ) : ℤ)) J =
        insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) J) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_range_succ _ K]
    ring

/-- The integer part of a rational number which is not negative. -/
def ratFloor (q : ℚ) : ℕ := q.num.toNat / q.den

theorem ratFloor_le {q : ℚ} (hq : 0 ≤ q) : (ratFloor q : ℝ) ≤ q := by
  have n : ((q.num.toNat : ℤ) : ℝ) = q.num := by rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  have e : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [← Int.cast_natCast, n]; exact Rat.cast_def q
  rw [e]; exact Nat.cast_div_le

/-- The number `2 · 3.14159265358979323846 · 16 · w / h`, rounded down. -/
def stripSteps (w h : ℚ) : ℕ :=
  ratFloor (32 * (314159265358979323846 / 10 ^ 20) * w / h)

/-- The bound of the trapezoid rule. -/
def stripUp (P C y : ℕ) : ℕ := 21 * C * quoUp P y (2 ^ P - y)

theorem stripUp_up {w h : ℚ} (hw : 0 < w) (hh : 0 < h) {W C' : ℝ} (hW : w ≤ W) {C y : ℕ}
    (hC : 0 ≤ C' ∧ C' ≤ C) (hy : Up P y (Real.exp (-(1 / 16 : ℚ)) ^ stripSteps w h))
    (lt : y < 2 ^ P) :
    Up P (stripUp P C y) (21 * C' / (Real.exp (2 * Real.pi * W / h) - 1)) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have steps : (stripSteps w h : ℝ) * (1 / 16) ≤ 2 * Real.pi * W / h := by
    have pos : 0 ≤ 32 * (314159265358979323846 / 10 ^ 20) * w / h := by positivity
    have f : (stripSteps w h : ℝ) ≤ 32 * (314159265358979323846 / 10 ^ 20) * w / h := by
      have := ratFloor_le pos
      push_cast at this
      exact this
    have p : (314159265358979323846 / 10 ^ 20 : ℝ) ≤ Real.pi := by
      have := Real.pi_gt_d20; norm_num at this ⊢; linarith
    calc _ ≤ 32 * (314159265358979323846 / 10 ^ 20) * (w : ℝ) / h * (1 / 16) := by gcongr
      _ = 2 * (314159265358979323846 / 10 ^ 20) * (w : ℝ) / h := by ring
      _ ≤ _ := by gcongr
  set Q := 2 * Real.pi * W / h with hQ
  have Q₀ : 0 < Q := by have := hw'.trans_le hW; positivity
  have z : Up P y (Real.exp (-Q)) := hy.mono (Real.exp_pos _).le (by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith)
  have one : 1 < Real.exp Q := Real.one_lt_exp_iff.mpr Q₀
  have k := (z.div_one_sub z lt).nat_mul (n := 21 * C) (y := 21 * C')
    (by linarith [hC.1]) (by push_cast; linarith [hC.2])
  have e : 21 * C' / (Real.exp Q - 1) = 21 * C' * (Real.exp (-Q) / (1 - Real.exp (-Q))) := by
    have : Real.exp Q - 1 ≠ 0 := by linarith
    rw [Real.exp_neg]
    field_simp
  rwa [e]

/-- The polynomial in the bound of the tail at large scales. -/
def tailPoly (X : ℚ) : ℚ := (1 + X) ^ 3 / 2 + 3 * (1 + X) ^ 2 / 4 + 3 * (1 + X) / 4 + 3 / 8

/-- An upper bound of `gridError`. The numbers `e₀`, `E`, `F` belong to `exp (-1 / 16)`, `exp (-h)`
and `exp h` for the step `h`. -/
def gridUp (P : ℕ) (q : Bounds) (g : Grid) (d i f p e₀ E F : ℕ) : ℕ :=
  force (powUp P 12 e₀ 16) fun e =>
  force (stripUp P q.stripConst (powUp P 12 e₀ (stripSteps q.stripWidth g.step))) fun t₁ =>
  force (q.highConst *
    mulUp P (powUp P 12 E (2 * g.right)) (ratUp P (tailPoly (g.step * g.right)))) fun t₂ =>
  force (q.lowConst * (powUp P 12 E (q.lowRate * g.left) / q.lowRate + 1)) fun t₃ =>
  t₁ + t₂ + t₃ + mulUp P (ratUp P g.step)
    (sumUp (fun n => shapeUp P q d i f p e (ratUp P ((1 + n * g.step) ^ 2)) (powUp P 12 E n)
      (2 ^ P) (g.shape n)) (g.right + 1)
    (sumUp (fun n => shapeUp P q d i f p e (2 ^ P) (powUp P 12 F (n + 1))
      (powUp P 12 E (4 * (n + 1))) (g.shape (-((n + 1 : ℕ) : ℤ)))) g.left 0))

/-- All conditions on the grid. -/
def gridTest (P : ℕ) (q : Bounds) (g : Grid) (δ : ℚ) (i f p e₀ E F : ℕ) : Bool :=
  q.good && decide (0 ≤ δ) && decide (0 < g.step) && decide (g.step ≤ 1) &&
    decide (q.highEnd ≤ g.step * g.right) && decide (1 / 2 ≤ g.step * g.right) &&
    decide (-q.lowEnd ≤ g.step * g.left) &&
    Nat.blt i (2 ^ P) && Nat.blt f (2 ^ P) && Nat.blt p (2 ^ P) &&
    Nat.blt (powUp P 12 e₀ (stripSteps q.stripWidth g.step)) (2 ^ P) &&
    allBelow (fun n => rightTest P q.longWidth g.step E n (g.shape n)) (g.right + 1) &&
    allBelow (fun n => leftTest P F (n + 1) (g.shape (-((n + 1 : ℕ) : ℤ)))) g.left

/-- The bound `gridUp` with its numbers, or `2 ^ P * (ε + 1)` if a condition fails. -/
def budgetUp (P : ℕ) (q : Bounds) (g : Grid) (δ ε : ℚ) : ℕ :=
  force (ratUp P δ) fun d => force (ratUp P q.coreEllipse⁻¹) fun i =>
  force (ratUp P q.fullEllipse⁻¹) fun f => force (ratUp P q.panelEllipse⁻¹) fun p =>
  force (expNegUp P (1 / 16)) fun e₀ => force (expNegUp P g.step) fun E =>
  force (expPosUp P g.step) fun F =>
  bif gridTest P q g δ i f p e₀ E F then gridUp P q g d i f p e₀ E F
  else ratFloor (ε * 2 ^ P) + 1

/-- **The computation**: the error of the finite sum is at most `ε`, with `P` binary places. -/
def budgetCheck (P : ℕ) (q : Bounds) (g : Grid) (δ ε : ℚ) : Bool :=
  decide (0 ≤ ε) && Nat.ble (budgetUp P q g δ ε) (ratFloor (ε * 2 ^ P))

variable {q : Bounds} {c : BoundData} {g : Grid} {δ ε : ℚ}

theorem Weaker.proper (h : Weaker q c) (good : q.good = true) : Proper c := by
  simp only [Bounds.good, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨⟨-, g₂⟩, g₃⟩, g₄⟩, g₅⟩, -⟩ := good
  exact ⟨h.real, h.coreConst.1, h.longConst.1, h.edgeConst.1,
    lt_of_lt_of_le (by exact_mod_cast g₃) h.longWidth,
    lt_of_lt_of_le (by exact_mod_cast g₂) h.coreEllipse,
    lt_of_lt_of_le (by exact_mod_cast g₄) h.fullEllipse,
    lt_of_lt_of_le (by exact_mod_cast g₅) h.panelEllipse⟩

theorem inv_up {ρ : ℚ} {ρ' : ℝ} (h : 1 < ρ) (h' : ρ ≤ ρ') : Up P (ratUp P ρ⁻¹) ρ'⁻¹ := by
  have p : (0 : ℝ) < ρ := by exact_mod_cast one_pos.trans h
  refine (ratUp_up P (by positivity)).mono (inv_nonneg.mpr (p.le.trans h')) ?_
  push_cast
  exact inv_anti₀ p h'

/-- **The computation proves the bound.** -/
theorem gridError_le (h : budgetCheck P q g δ ε = true) (w : Weaker q c) :
    Proper c ∧ GridAllowed c g ∧ gridError c g δ ≤ ε := by
  rw [budgetCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨ε₀, h⟩ := h
  simp only [budgetUp, force_eq] at h
  cases t : gridTest P q g δ (ratUp P q.coreEllipse⁻¹) (ratUp P q.fullEllipse⁻¹)
      (ratUp P q.panelEllipse⁻¹) (expNegUp P (1 / 16)) (expNegUp P g.step) (expPosUp P g.step)
  · rw [t, Bool.cond_false] at h; omega
  rw [t, Bool.cond_true] at h
  simp only [gridTest, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨good, δ₀⟩, s₀⟩, s₁⟩, r₁⟩, r₂⟩, l₁⟩, hi⟩, hf⟩, hp⟩, hy⟩, right⟩, left⟩ := t
  have good' := good
  simp only [Bounds.good, Bool.and_eq_true, decide_eq_true_eq] at good'
  obtain ⟨⟨⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩, g₅⟩, g₆⟩ := good'
  have e₀ : Up P (expNegUp P (1 / 16)) _ := expNegUp_up (by norm_num)
  have E : Up P (expNegUp P g.step) _ := expNegUp_up s₀.le
  have F : Up P (expPosUp P g.step) _ := expPosUp_up s₀.le s₁
  have e : Up P (powUp P 12 (expNegUp P (1 / 16)) 16) (Real.exp (-1)) := by
    have := powUp_up 12 e₀ 16
    rw [← Real.exp_nat_mul] at this
    convert this using 2
    push_cast; norm_num
  have R := allBelow_spec right
  have L := allBelow_spec left
  have shapeR (n : ℕ) (hn : n < g.right + 1) := rightTest_allowed s₀.le E (R n hn)
  have shapeL (n : ℕ) (hn : n < g.left) := leftTest_allowed s₀.le F (L n hn)
  have allowed : GridAllowed c g :=
    { step := s₀
      width := lt_of_lt_of_le (by exact_mod_cast g₁) w.stripWidth
      strip := w.stripConst.1
      high := w.highConst.1
      low := w.lowConst.1
      rate := lt_of_lt_of_le (by exact_mod_cast g₆) w.lowRate
      right := max_le (w.highEnd.trans (by exact_mod_cast r₁)) (by
        have : ((1 / 2 : ℚ) : ℝ) ≤ ((g.step * g.right : ℚ) : ℝ) := by exact_mod_cast r₂
        push_cast at this; exact this)
      left := (neg_le_neg w.lowEnd).trans (by exact_mod_cast l₁)
      shape := fun k hk => by
        rw [Finset.mem_Icc] at hk
        rcases le_or_gt 0 k with h₀ | h₀
        · have := (shapeR k.toNat (by omega)).1
          have z : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg h₀
          have z' : ((k.toNat : ℕ) : ℝ) = k := by rw [← Int.cast_natCast, z]
          rwa [z, z'] at this
        · have := shapeL (-k - 1).toNat (by omega)
          have z : (((-k - 1).toNat + 1 : ℕ) : ℤ) = -k := by omega
          have z' : (((-k - 1).toNat + 1 : ℕ) : ℝ) = -k := by
            rw [← Int.cast_natCast, z, Int.cast_neg]
          rwa [z, z', neg_neg, neg_mul, neg_neg] at this }
  have common : Common P q c δ (ratUp P δ) (ratUp P q.coreEllipse⁻¹) (ratUp P q.fullEllipse⁻¹)
      (ratUp P q.panelEllipse⁻¹) (powUp P 12 (expNegUp P (1 / 16)) 16) :=
    ⟨good, w, ratUp_up P δ₀, inv_up g₂ w.coreEllipse, inv_up g₄ w.fullEllipse,
      inv_up g₅ w.panelEllipse, e, hi, hf, hp⟩
  have pow (n : ℕ) : Up P (powUp P 12 (expNegUp P g.step) n) (Real.exp (-(n * g.step))) := by
    have := powUp_up 12 E n
    rwa [← Real.exp_nat_mul, mul_neg] at this
  have strip := stripUp_up g₁ s₀ w.stripWidth w.stripConst (powUp_up 12 e₀ _) hy
  have high := ((pow (2 * g.right)).mul (ratUp_up P (q := tailPoly (g.step * g.right))
    (by rw [tailPoly]; positivity))).nat_mul w.highConst.1 w.highConst.2
  have low : Up P (q.lowConst * (powUp P 12 (expNegUp P g.step) (q.lowRate * g.left) /
      q.lowRate + 1)) (c.lowConst * (Real.exp (-c.lowRate * (g.step * g.left)) / c.lowRate)) := by
    have rate : (0 : ℝ) < q.lowRate := by exact_mod_cast g₆
    have X : (0 : ℝ) ≤ g.step * g.left := by
      have : (0 : ℝ) ≤ g.step := by exact_mod_cast s₀.le
      positivity
    refine Up.nat_mul (((pow (q.lowRate * g.left)).div_nat g₆).mono ?_ ?_) w.lowConst.1
      w.lowConst.2
    · exact div_nonneg (Real.exp_pos _).le (rate.le.trans w.lowRate)
    · refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) rate w.lowRate
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right w.lowRate X]
  have sumR : Up P _ _ := up_sum (P := P) (n := g.right + 1)
    (f := fun n => shapeUp P q (ratUp P δ) (ratUp P q.coreEllipse⁻¹) (ratUp P q.fullEllipse⁻¹)
      (ratUp P q.panelEllipse⁻¹) (powUp P 12 (expNegUp P (1 / 16)) 16)
      (ratUp P ((1 + n * g.step) ^ 2)) (powUp P 12 (expNegUp P g.step) n) (2 ^ P) (g.shape n))
    (F := fun n => shapeError c δ (n * g.step) (g.shape n)) fun n hn => by
      have x₀ : (0 : ℝ) ≤ n * g.step := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast s₀.le)
      refine shapeUp_up common ?_ (pow n) ?_ _ (shapeR n hn).2
      · have := ratUp_up P (q := (1 + n * g.step) ^ 2) (by positivity)
        rw [logGrowth, max_eq_right x₀]
        push_cast at this; exact this
      · exact (Up.one P).mono (by positivity)
          (pow_le_one₀ (le_min zero_le_one (Real.exp_pos _).le) (min_le_left _ _))
  have sumL : Up P _ _ := up_sum (P := P) (n := g.left)
    (f := fun n => shapeUp P q (ratUp P δ) (ratUp P q.coreEllipse⁻¹) (ratUp P q.fullEllipse⁻¹)
      (ratUp P q.panelEllipse⁻¹) (powUp P 12 (expNegUp P (1 / 16)) 16) (2 ^ P)
      (powUp P 12 (expPosUp P g.step) (n + 1)) (powUp P 12 (expNegUp P g.step) (4 * (n + 1)))
      (g.shape (-((n + 1 : ℕ) : ℤ))))
    (F := fun n => shapeError c δ (-((n + 1 : ℕ) * g.step)) (g.shape (-((n + 1 : ℕ) : ℤ))))
    fun n hn => by
      have x₀ : (0 : ℝ) ≤ (n + 1 : ℕ) * g.step :=
        mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast s₀.le)
      refine shapeUp_up common ?_ ?_ ?_ _ fun B hB e => ?_
      · rw [logGrowth, max_eq_left (by linarith), add_zero, one_pow]; exact Up.one P
      · have := powUp_up 12 F (n + 1)
        rwa [← Real.exp_nat_mul, ← neg_neg (((n + 1 : ℕ) : ℝ) * g.step)] at this
      · refine (pow (4 * (n + 1))).mono (by positivity) ?_
        calc _ ≤ Real.exp (-((n + 1 : ℕ) * g.step)) ^ 4 :=
              pow_le_pow_left₀ (le_min zero_le_one (Real.exp_pos _).le) (min_le_right _ _) 4
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      · have t := L n hn
        simp only [leftTest, Bool.and_eq_true, Nat.beq_eq] at t
        omega
  have total := ((strip.add high).add low).add ((ratUp_up P s₀.le).mul (sumR.add sumL))
  refine ⟨w.proper good, allowed, ?_⟩
  have last : scaled P (ratFloor (ε * 2 ^ P)) ≤ ε := by
    rw [scaled, div_le_iff₀ (by positivity)]
    have := ratFloor_le (q := ε * 2 ^ P) (by positivity)
    push_cast at this; exact this
  refine le_trans (le_of_eq ?_) ((total.le.trans (scaled_mono (le_trans (le_of_eq ?_) h))).trans
    last)
  · rw [gridError, sum_scales fun k => shapeError c δ (k * g.step) (g.shape k)]
    simp only [tailPoly]
    push_cast
    simp only [neg_mul]
    ring_nf
  · simp only [gridUp, force_eq, sumUp_eq, add_zero]

/-- **`RuleError` from the bounds of the integrand and a computation.** -/
theorem rule_error_of_check {R : RuleFamily} (h : budgetCheck P q g δ ε = true)
    (w : Weaker q c) (b : AnalyticBounds c) (fits : R.Fits g δ) : RuleError R g ε := by
  obtain ⟨proper, allowed, le⟩ := gridError_le h w
  exact rule_error b proper allowed fits le

end QED.FourLoop.SetFourA.Num.Budget

end
