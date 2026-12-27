/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalAngle
public import QED.FourLoop.SetFourA.Num.EvalConstants
public import QED.FourLoop.SetFourA.Num.EvalDilog
public import QED.FourLoop.SetFourA.Num.NodeParts
public import QED.FourLoop.SetFourA.Num.NodeSeries

/-!
# The dilogarithms at a node

`dilogSpan` encloses `8 + dilogAngle v θ` for `0 < θ < π` and `0 < v ≤ 1`. With `z = v exp (iθ)` it
uses the Bernoulli series at `-log (1 - z)` if `|1 - z| ^ 2` is at least about `1 / 4`, and at
`-log v + i θ` otherwise. The real part of `-log (1 - z)` can have both signs; it is written as the
difference of its positive and its negative part, and truncated subtraction encloses both.

`dilogSum` encloses the sum of the differences of dilogarithms over the three angles of the
triangle. An obtuse angle `α` is given by `2 π - 2 α`, and its terms have the other sign. The
number `8` cancels in each difference.

Each function appears in two forms. The plain form (`plainDilog` and its parts) is written with
enclosures. The form for the kernel passes the ends of the enclosures as arguments of short
definitions, because the kernel copies the body of a definition for each use. The two forms are
equal by definition (`dilogSpan_eq`).
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeDilog
open Eval NodeSpan NodeForm NodeParts NodeSeries

/-! ### Tools -/

/-- The number `512 (x ^ 2 + y ^ 2)` at the upper ends, rounded down. -/
def level (P : ℕ) (a b : Span) : ℕ :=
  Nat.shiftRight (Nat.shiftLeft (Nat.add (Nat.mul a.hi a.hi) (Nat.mul b.hi b.hi)) 9) (Nat.add P P)

theorem level_le {P n : ℕ} {a b : Span} {x y : ℝ} (h : Nat.ble (level P a b) n = true)
    (ha : a.Holds P x) (hb : b.Holds P y) : 512 * (x ^ 2 + y ^ 2) ≤ n + 1 := by
  have h₁ := (shift_bounds (Nat.shiftLeft (Nat.add (Nat.mul a.hi a.hi) (Nat.mul b.hi b.hi)) 9)
    (Nat.add P P)).2
  have h₂ : ((level P a b : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_ble_eq_true h
  have h₃ : ((Nat.shiftLeft (Nat.add (Nat.mul a.hi a.hi) (Nat.mul b.hi b.hi)) 9 : ℕ) : ℝ) =
      512 * (a.hi ^ 2 + b.hi ^ 2) := by
    change (((a.hi * a.hi + b.hi * b.hi) <<< 9 : ℕ) : ℝ) = _
    rw [Nat.shiftLeft_eq]
    push_cast
    ring
  have h₄ : (2 : ℝ) ^ (Nat.add P P) = 2 ^ P * 2 ^ P := pow_add 2 P P
  rw [h₃, h₄] at h₁
  have hx := pow_le_pow_left₀ ha.nonneg ha.upper 2
  have hy := pow_le_pow_left₀ hb.nonneg hb.upper 2
  have e : 512 * (scaled P a.hi ^ 2 + scaled P b.hi ^ 2) =
      512 * ((a.hi : ℝ) ^ 2 + b.hi ^ 2) / (2 ^ P * 2 ^ P) := by
    unfold scaled
    ring
  change _ < ((level P a b : ℕ) : ℝ) + 1 at h₁
  linarith

/-- The truncated difference encloses the positive part. -/
theorem sub_positive {P : ℕ} {s t : Span} {x y : ℝ} (h : s.Holds P x) (k : t.Holds P y) :
    (s.sub t).Holds P (max (x - y) 0) := by
  have e (m n : ℕ) : scaled P (Nat.sub m n) = max (scaled P m - scaled P n) 0 := by
    change scaled P (m - n) = _
    rcases Nat.le_total n m with h₁ | h₁
    · rw [max_eq_left (sub_nonneg.2 (scaled_mono h₁)), eq_sub_iff_add_eq, ← scaled_add,
        Nat.sub_add_cancel h₁]
    · rw [max_eq_right (sub_nonpos.2 (scaled_mono h₁)), Nat.sub_eq_zero_of_le h₁]
      simp [scaled]
  constructor
  · change scaled P (Nat.sub s.lo t.hi) ≤ _
    rw [e]
    exact max_le_max (sub_le_sub h.lower k.upper) le_rfl
  · change _ ≤ scaled P (Nat.sub s.hi t.lo)
    rw [e]
    exact max_le_max (sub_le_sub h.upper k.lower) le_rfl

/-- The lower end of an enclosure of `512 log 2`. -/
def shiftLow (T : Table) : ℕ := Nat.sub (Nat.shiftRight (Nat.mul 512 T.logTwo) 24) 1

/-- The upper end of an enclosure of `512 log 2`. -/
def shiftHigh (T : Table) : ℕ := Nat.add (Nat.shiftRight (Nat.mul 512 T.logTwo) 24) 2

theorem shift_holds {T : Table} (hT : T.Valid) :
    (⟨shiftLow T, shiftHigh T⟩ : Span).Holds T.bits (512 * Real.log 2) := by
  unfold shiftLow shiftHigh
  obtain ⟨h₁, h₂⟩ := abs_le.mp hT.logTwo
  obtain ⟨h₃, h₄⟩ := shift_bounds (Nat.mul 512 T.logTwo) 24
  have e : ((Nat.mul 512 T.logTwo : ℕ) : ℝ) = 512 * T.logTwo := by
    change ((512 * T.logTwo : ℕ) : ℝ) = _
    push_cast; rfl
  rw [e] at h₃ h₄
  rw [pow_add] at h₁ h₂
  generalize Nat.shiftRight (Nat.mul 512 T.logTwo) 24 = z at *
  rw [le_div_iff₀ (by norm_num)] at h₃
  rw [div_lt_iff₀ (by norm_num)] at h₄
  constructor
  · refine scaled_le ?_
    change ((z - 1 : ℕ) : ℝ) ≤ _
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      simp only [Nat.zero_sub, Nat.cast_zero]
      positivity
    · rw [Nat.cast_sub h]
      push_cast
      nlinarith
  · refine le_scaled ?_
    change _ ≤ ((z + 2 : ℕ) : ℝ)
    push_cast
    nlinarith

/-- A computation which always hands over `S`: if it gives an enclosure of `x`, then `S` is one. -/
theorem holds_of_gives {P : ℕ} {x : ℝ} {c : (Span → ℕ) → ℕ} {S : Span} (h : Gives P x c)
    (hc : ∀ k, c k = k S) : S.Holds P x := by
  classical
  obtain ⟨s, hs, e⟩ := h (fun s => if s = S then 1 else 0) (by rw [hc]; simp)
  rw [hc] at e
  by_cases h' : s = S
  · exact h' ▸ hs
  · simp [h'] at e

/-- The logarithm of `q / 2 ^ T.bits`, increased by `512 log 2`, for numbers of moderate size: the
binary exponent is read from a table if the number is between `1 / 32` and `8`. -/
def nearLog (T : Table) (q : ℕ) : ℕ :=
  logWith T (exponentLast (Nat.shiftRight q (Nat.sub T.bits 5)) (Nat.sub T.bits 5)) q

/-- The upper end which belongs to `nearLog` at the lower end. -/
def logHigh (P q₀ q₁ L : ℕ) : ℕ :=
  Nat.add (Nat.add L 10) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub q₁ q₀) P) q₀) 1)

theorem nearLog_holds {T : Table} (hT : T.Valid) (hP : T.bits ≤ 512) {q₀ q₁ : ℕ} {x : ℝ}
    (h : (⟨q₀, q₁⟩ : Span).Holds T.bits x) (h₀ : 1 ≤ q₀) (hx : x ≤ 4) :
    (⟨Nat.sub (nearLog T q₀) 10, logHigh T.bits q₀ q₁ (nearLog T q₀)⟩ : Span).Holds T.bits
      (512 * Real.log 2 + Real.log x) := by
  refine holds_of_gives (logarithm_gives hT h) fun k => ?_
  have h₁ : (q₀ : ℝ) ≤ 4 * 2 ^ T.bits := by
    have := h.lower.trans hx
    rwa [scaled, div_le_iff₀ (two_pos _)] at this
  have h₂ : q₀ ≤ 4 * 2 ^ T.bits := by exact_mod_cast h₁
  have h₃ : Nat.shiftRight q₀ (Nat.add T.bits 512) ≤ 1 := by
    rw [shift_eq]
    refine Nat.div_le_of_le_mul (h₂.trans ?_)
    change 4 * 2 ^ T.bits ≤ 2 ^ (T.bits + 512) * 1
    rw [pow_add, mul_one, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n := 2) (i := 2) (by omega) (by omega))
  unfold nearLog logarithm
  rw [logWith_eq]
  simp only [Nat.ble_eq_true_of_le h₀, Nat.ble_eq_true_of_le hP, Nat.ble_eq_true_of_le h₃]
  rfl

/-! ### The Bernoulli series -/

theorem bernoulliIm_abs_le {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 13 / 4) : |bernoulliIm a b| ≤ 2 := by
  have h₁ := bernoulliIm_lipschitz h (a' := 0) (b' := 0) (by norm_num)
  rw [bernoulliIm_zero, sub_zero, sub_zero, sub_zero] at h₁
  have h₂ := sq_abs a
  have h₃ := sq_abs b
  nlinarith [sq_nonneg (|a| - 1), sq_nonneg (|b| - 1)]

/-- The series which suffices for the number `n` of `level`. -/
def chosenSeries (C : Constants) (n : ℕ) : PairSeries :=
  @Bool.rec (fun _ => PairSeries) (@Bool.rec (fun _ => PairSeries)
    (@Bool.rec (fun _ => PairSeries) C.bernoulliFull C.bernoulliMedium (Nat.ble n 623))
    C.bernoulliSmall (Nat.ble n 77)) C.bernoulliTiny (Nat.ble n 0)

/-- The imaginary part of the Bernoulli series, plus `8`: one evaluation at the lower ends. It
fails if the argument may lie outside the disc of radius `√(13 / 4)`. -/
def plainSeries (C : Constants) (a b : Span) (k : Span → ℕ) : ℕ :=
  force (level C.table.bits a b) fun n => guard (Nat.ble n 1663) <|
  force (bernoulliPair C.table.bits (chosenSeries C n) a.lo b.lo) fun v =>
    force (Nat.add 111 (Nat.shiftRight
      (Nat.add (Nat.sub a.hi a.lo) (Nat.sub b.hi b.lo)) 1)) fun e =>
      bind ⟨Nat.sub v e, Nat.add v e⟩ k

theorem chosenSeries_error {C : Constants} (hC : C.Valid) {a b : Span} {x y : ℝ}
    (ha : a.Holds C.table.bits x) (hb : b.Holds C.table.bits y) (h : x ^ 2 + y ^ 2 ≤ 13 / 4) :
    |(bernoulliPair C.table.bits (chosenSeries C (level C.table.bits a b)) a.lo b.lo : ℝ) -
      2 ^ C.table.bits * (8 + bernoulliIm (scaled C.table.bits a.lo) (scaled C.table.bits b.lo))| ≤
      110 := by
  have hlo : scaled C.table.bits a.lo ^ 2 + scaled C.table.bits b.lo ^ 2 ≤ x ^ 2 + y ^ 2 :=
    add_le_add (pow_le_pow_left₀ (scaled_nonneg _ _) ha.lower 2)
      (pow_le_pow_left₀ (scaled_nonneg _ _) hb.lower 2)
  unfold chosenSeries
  cases h₁ : Nat.ble (level C.table.bits a b) 0
  · cases h₂ : Nat.ble (level C.table.bits a b) 77
    · cases h₃ : Nat.ble (level C.table.bits a b) 623
      · exact hC.bernoulli (hlo.trans h)
      · have := level_le h₃ ha hb
        have e : C.bernoulliMedium = _ := hC.bernoulliMedium
        change |(bernoulliPair _ C.bernoulliMedium _ _ : ℝ) - _| ≤ 110
        rw [e]
        exact shortSeries_bernoulli_error hC (by norm_num) (by norm_num at this ⊢; linarith)
    · have := level_le h₂ ha hb
      have e : C.bernoulliSmall = _ := hC.bernoulliSmall
      change |(bernoulliPair _ C.bernoulliSmall _ _ : ℝ) - _| ≤ 110
      rw [e]
      exact shortSeries_bernoulli_error hC (by norm_num) (by norm_num at this ⊢; linarith)
  · have := level_le h₁ ha hb
    have e : C.bernoulliTiny = _ := hC.bernoulliTiny
    change |(bernoulliPair _ C.bernoulliTiny _ _ : ℝ) - _| ≤ 110
    rw [e]
    exact shortSeries_bernoulli_error hC (by norm_num) (by norm_num at this ⊢; linarith)

theorem Span.Holds.ends {P : ℕ} {s : Span} {x : ℝ} (h : s.Holds P x) :
    |x - scaled P s.lo| ≤ (Nat.sub s.hi s.lo : ℕ) / 2 ^ P := by
  have h₁ : s.lo ≤ s.hi := by
    have := (div_le_div_iff_of_pos_right (two_pos P)).mp (h.lower.trans h.upper)
    exact_mod_cast this
  have h₂ : ((Nat.sub s.hi s.lo : ℕ) : ℝ) = s.hi - s.lo := Nat.cast_sub h₁
  rw [abs_of_nonneg (sub_nonneg.2 h.lower), h₂, sub_div]
  exact sub_le_sub_right h.upper _

theorem plainSeries_gives {C : Constants} (hC : C.Valid) {a b : Span} {x y : ℝ}
    (ha : a.Holds C.table.bits x) (hb : b.Holds C.table.bits y) (k : Span → ℕ)
    (hk : plainSeries C a b k ≠ 0) : x ^ 2 + y ^ 2 ≤ 13 / 4 ∧
      ∃ s : Span, s.Holds C.table.bits (8 + bernoulliIm x y) ∧ plainSeries C a b k = k s := by
  unfold plainSeries at hk ⊢
  rw [force_eq] at hk ⊢
  obtain ⟨hn, hk'⟩ := guard_ne hk
  rw [hk']
  have h : x ^ 2 + y ^ 2 ≤ 13 / 4 := by
    have := level_le hn ha hb
    norm_num at this
    linarith
  refine ⟨h, _, ?_, (force_eq _ _).trans ((force_eq _ _).trans (bind_eq _ _))⟩
  have hlo : scaled C.table.bits a.lo ^ 2 + scaled C.table.bits b.lo ^ 2 ≤ 13 / 4 :=
    (add_le_add (pow_le_pow_left₀ (scaled_nonneg _ _) ha.lower 2)
      (pow_le_pow_left₀ (scaled_nonneg _ _) hb.lower 2)).trans h
  have h₁ : |(bernoulliPair C.table.bits (chosenSeries C (level C.table.bits a b)) a.lo b.lo : ℝ) -
      2 ^ C.table.bits * (8 + bernoulliIm (scaled C.table.bits a.lo) (scaled C.table.bits b.lo))| ≤
      110 :=
    chosenSeries_error hC ha hb h
  have h₂ := bernoulliIm_lipschitz h hlo
  have h₃ := Span.Holds.ends ha
  have h₄ := Span.Holds.ends hb
  have h₅ := (shift_bounds (Nat.add (Nat.sub a.hi a.lo) (Nat.sub b.hi b.lo)) 1).2
  have e : ((Nat.add (Nat.sub a.hi a.lo) (Nat.sub b.hi b.lo) : ℕ) : ℝ) =
      (Nat.sub a.hi a.lo : ℕ) + (Nat.sub b.hi b.lo : ℕ) := Nat.cast_add _ _
  rw [e] at h₅
  have h₆ := (abs_le.mp (bernoulliIm_abs_le h)).1
  have hD := two_pos C.table.bits
  generalize bernoulliPair C.table.bits (chosenSeries C (level C.table.bits a b)) a.lo b.lo = v at *
  generalize Nat.shiftRight (Nat.add (Nat.sub a.hi a.lo) (Nat.sub b.hi b.lo)) 1 = m at *
  generalize ((Nat.sub a.hi a.lo : ℕ) : ℝ) = p at *
  generalize ((Nat.sub b.hi b.lo : ℕ) : ℝ) = q at *
  generalize bernoulliIm (scaled C.table.bits a.lo) (scaled C.table.bits b.lo) = β' at *
  generalize bernoulliIm x y = β at *
  have h₇ : |β - β'| ≤ 3 / 10 * ((p + q) / 2 ^ C.table.bits) := by
    rw [add_div]
    exact h₂.trans (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num))
  have h₈ : 2 ^ C.table.bits * |β - β'| ≤ 3 / 10 * (p + q) := by
    calc _ ≤ 2 ^ C.table.bits * (3 / 10 * ((p + q) / 2 ^ C.table.bits)) := by gcongr
      _ = _ := by field_simp
  have hpq : 0 ≤ p + q := by
    have : 0 ≤ 2 ^ C.table.bits * |β - β'| := by positivity
    linarith
  have h₉ : |(v : ℝ) - 2 ^ C.table.bits * (8 + β)| ≤ (Nat.add 111 m : ℕ) := by
    have e₂ : ((Nat.add 111 m : ℕ) : ℝ) = 111 + m := by
      change ((111 + m : ℕ) : ℝ) = _
      push_cast; rfl
    rw [e₂]
    have e₃ : (v : ℝ) - 2 ^ C.table.bits * (8 + β) =
        (v - 2 ^ C.table.bits * (8 + β')) - 2 ^ C.table.bits * (β - β') := by ring
    rw [e₃]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hD]
    norm_num at h₅
    linarith
  generalize Nat.add 111 m = w at *
  obtain ⟨g₁, g₂⟩ := abs_le.mp h₉
  constructor
  · refine scaled_le ?_
    change ((v - w : ℕ) : ℝ) ≤ _
    rcases Nat.le_total w v with h | h
    · rw [Nat.cast_sub h]
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact mul_nonneg hD.le (by linarith)
  · refine le_scaled ?_
    change _ ≤ ((v + w : ℕ) : ℝ)
    push_cast
    linarith

/-! ### One dilogarithm -/

/-- The series at `-log (1 - z)`: `n` and `d` enclose the imaginary part of `z` and the real part
of `1 - z`, and `z`, `g` enclose `512 log 2` and `512 log 2 + log |1 - z| ^ 2`. -/
def plainDirect (C : Constants) (l n d z g : Span) (k : Span → ℕ) : ℕ :=
  arctangent C.table n d fun b =>
  bind (z.sub g) fun p => bind (g.sub z) fun m =>
  bind ((p.add m).part 2) fun a =>
  plainSeries C a b fun s =>
    bind ((s.add (b.mul C.table.bits (((Span.one C.table.bits).add l).add (m.part 4)))).sub
      (b.mul C.table.bits (p.part 4))) k

/-- The series at `-log v + i θ`. -/
def plainReflected (C : Constants) (l θ z g : Span) (k : Span → ℕ) : ℕ :=
  guard (Nat.ble g.hi z.lo) <|
  plainSeries C l θ fun s =>
    bind ((s.add (θ.mul C.table.bits ((Span.one C.table.bits).add ((z.sub g).part 2)))).sub
      (θ.mul C.table.bits (l.part 2))) k

/-- An enclosure of `8 + dilogAngle v θ`, in the plain form. -/
def plainDilog (C : Constants) (v l θ sn cs : Span) (negative : Bool) (k : Span → ℕ) : ℕ :=
  bind (v.mul C.table.bits cs) fun c =>
  bind (@Bool.rec (fun _ => Span) ((Span.one C.table.bits).sub c) ((Span.one C.table.bits).add c)
    negative) fun d =>
  bind (v.mul C.table.bits sn) fun n =>
  bind ((d.mul C.table.bits d).add (n.mul C.table.bits n)) fun q =>
  guard (Nat.ble 1 q.lo) <|
  bind ⟨Nat.sub (nearLog C.table q.lo) 10, logHigh C.table.bits q.lo q.hi (nearLog C.table q.lo)⟩
    fun g => bind ⟨shiftLow C.table, shiftHigh C.table⟩ fun z =>
  @Bool.rec (fun _ => ℕ) (plainReflected C l θ z g k) (plainDirect C l n d z g k)
    (Nat.ble (Nat.pow 2 C.table.bits) (Nat.mul 4 q.lo))

/-! ### The form for the kernel -/

/-- The function `f` of the two ends. -/
def onEnds (f : ℕ → ℕ → ℕ) (s : Span) : ℕ := f s.lo s.hi

/-- The last step of the series: the two ends. -/
def seriesEnds (k : ℕ → ℕ → ℕ) (e v : ℕ) : ℕ := k (Nat.sub v e) (Nat.add v e)

/-- The series with the terms for the level `n`. -/
def seriesAt (C : Constants) (k : ℕ → ℕ → ℕ) (a₀ b₀ e n : ℕ) : ℕ :=
  guard (Nat.ble n 1663) (seriesEnds k e (bernoulliPair C.bits (chosenSeries C n) a₀ b₀))

/-- The series for the ends of two enclosures. -/
def seriesFrom (C : Constants) (k : ℕ → ℕ → ℕ) (a₀ a₁ b₀ b₁ : ℕ) : ℕ :=
  seriesAt C k a₀ b₀
    (Nat.add 111 (Nat.shiftRight (Nat.add (Nat.sub a₁ a₀) (Nat.sub b₁ b₀)) 1))
    (Nat.shiftRight (Nat.shiftLeft (Nat.add (Nat.mul a₁ a₁) (Nat.mul b₁ b₁)) 9)
      (Nat.add C.bits C.bits))

/-- The ends of `s + b a - b c`. -/
def combine (P : ℕ) (k : Span → ℕ) (b₀ b₁ a₀ a₁ c₀ c₁ s₀ s₁ : ℕ) : ℕ :=
  k ⟨Nat.sub (Nat.add s₀ (Nat.shiftRight (Nat.mul b₀ a₀) P))
      (Nat.add (Nat.shiftRight (Nat.mul b₁ c₁) P) 1),
    Nat.sub (Nat.add s₁ (Nat.add (Nat.shiftRight (Nat.mul b₁ a₁) P) 1))
      (Nat.shiftRight (Nat.mul b₀ c₀) P)⟩

/-- The direct form from the positive part `p` and the negative part `m` of twice the real part. -/
def directParts (C : Constants) (l : Span) (k : Span → ℕ) (b₀ b₁ p₀ p₁ m₀ m₁ : ℕ) : ℕ :=
  seriesFrom C (combine C.bits k b₀ b₁
      (Nat.add (Nat.add (Nat.pow 2 C.bits) l.lo) (Nat.div m₀ 4))
      (Nat.add (Nat.add (Nat.pow 2 C.bits) l.hi) (Nat.add (Nat.div m₁ 4) 1))
      (Nat.div p₀ 4) (Nat.add (Nat.div p₁ 4) 1))
    (Nat.div (Nat.add p₀ m₀) 2) (Nat.add (Nat.div (Nat.add p₁ m₁) 2) 1) b₀ b₁

/-- The direct form after the arctangent. -/
def directFrom (C : Constants) (l : Span) (k : Span → ℕ) (g₀ g₁ b₀ b₁ : ℕ) : ℕ :=
  directParts C l k b₀ b₁ (Nat.sub (shiftLow C.table) g₁) (Nat.sub (shiftHigh C.table) g₀)
    (Nat.sub g₀ (shiftHigh C.table)) (Nat.sub g₁ (shiftLow C.table))

/-- The reflected form. -/
def reflectedFrom (C : Constants) (l θ : Span) (k : Span → ℕ) (g₀ g₁ : ℕ) : ℕ :=
  guard (Nat.ble g₁ (shiftLow C.table)) <|
  seriesFrom C (combine C.bits k θ.lo θ.hi
      (Nat.add (Nat.pow 2 C.bits) (Nat.div (Nat.sub (shiftLow C.table) g₁) 2))
      (Nat.add (Nat.pow 2 C.bits) (Nat.add (Nat.div (Nat.sub (shiftHigh C.table) g₀) 2) 1))
      (Nat.div l.lo 2) (Nat.add (Nat.div l.hi 2) 1))
    l.lo l.hi θ.lo θ.hi

/-- The choice of the form, from the ends of the logarithm. -/
def dilogChoice (C : Constants) (l θ : Span) (k : Span → ℕ) (n₀ n₁ d₀ d₁ q₀ g₀ g₁ : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (reflectedFrom C l θ k g₀ g₁)
    (arctangent C.table ⟨n₀, n₁⟩ ⟨d₀, d₁⟩ (onEnds (directFrom C l k g₀ g₁)))
    (Nat.ble (Nat.pow 2 C.bits) (Nat.mul 4 q₀))

/-- The step after the logarithm. -/
def dilogLog (C : Constants) (l θ : Span) (k : Span → ℕ) (n₀ n₁ d₀ d₁ q₀ q₁ L : ℕ) : ℕ :=
  dilogChoice C l θ k n₀ n₁ d₀ d₁ q₀ (Nat.sub L 10) (logHigh C.bits q₀ q₁ L)

/-- The step after the square `q` of the distance from `1`. -/
def dilogSquare (C : Constants) (l θ : Span) (k : Span → ℕ) (n₀ n₁ d₀ d₁ q₀ q₁ : ℕ) : ℕ :=
  guard (Nat.ble 1 q₀) (dilogLog C l θ k n₀ n₁ d₀ d₁ q₀ q₁ (nearLog C.table q₀))

/-- The step after the real part `d` of `1 - z` and the imaginary part `n` of `z`. -/
def dilogPoint (C : Constants) (l θ : Span) (k : Span → ℕ) (n₀ n₁ d₀ d₁ : ℕ) : ℕ :=
  dilogSquare C l θ k n₀ n₁ d₀ d₁
    (Nat.add (Nat.shiftRight (Nat.mul d₀ d₀) C.bits) (Nat.shiftRight (Nat.mul n₀ n₀) C.bits))
    (Nat.add (Nat.add (Nat.shiftRight (Nat.mul d₁ d₁) C.bits) 1)
      (Nat.add (Nat.shiftRight (Nat.mul n₁ n₁) C.bits) 1))

/-- The step after the products `c` and `n` of `v` with the cosine and with the sine. -/
def dilogProducts (C : Constants) (l θ : Span) (negative : Bool) (k : Span → ℕ)
    (c₀ c₁ n₀ n₁ : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (dilogPoint C l θ k n₀ n₁ (Nat.sub (Nat.pow 2 C.bits) c₁) (Nat.sub (Nat.pow 2 C.bits) c₀))
    (dilogPoint C l θ k n₀ n₁ (Nat.add (Nat.pow 2 C.bits) c₀) (Nat.add (Nat.pow 2 C.bits) c₁))
    negative

/-- An enclosure of `8 + dilogAngle v θ`, from enclosures of `v`, `-log v`, `θ`, `sin θ` and
`|cos θ|`. -/
def dilogSpan (C : Constants) (v l θ sn cs : Span) (negative : Bool) (k : Span → ℕ) : ℕ :=
  dilogProducts C l θ negative k
    (Nat.shiftRight (Nat.mul v.lo cs.lo) C.bits)
    (Nat.add (Nat.shiftRight (Nat.mul v.hi cs.hi) C.bits) 1)
    (Nat.shiftRight (Nat.mul v.lo sn.lo) C.bits)
    (Nat.add (Nat.shiftRight (Nat.mul v.hi sn.hi) C.bits) 1)

theorem seriesFrom_eq (C : Constants) (k : ℕ → ℕ → ℕ) (a b : Span) :
    seriesFrom C k a.lo a.hi b.lo b.hi = plainSeries C a b fun s => k s.lo s.hi := rfl

theorem directFrom_eq (C : Constants) (l b g : Span) (k : Span → ℕ) :
    directFrom C l k g.lo g.hi b.lo b.hi =
      bind ((⟨shiftLow C.table, shiftHigh C.table⟩ : Span).sub g) fun p =>
      bind (g.sub ⟨shiftLow C.table, shiftHigh C.table⟩) fun m =>
      bind ((p.add m).part 2) fun a => plainSeries C a b fun s =>
        bind ((s.add (b.mul C.table.bits (((Span.one C.table.bits).add l).add (m.part 4)))).sub
          (b.mul C.table.bits (p.part 4))) k := rfl

theorem reflectedFrom_eq (C : Constants) (l θ g : Span) (k : Span → ℕ) :
    reflectedFrom C l θ k g.lo g.hi =
      plainReflected C l θ ⟨shiftLow C.table, shiftHigh C.table⟩ g k := rfl

/-- **The two forms are equal.** -/
theorem dilogSpan_eq (C : Constants) (v l θ sn cs : Span) (negative : Bool) (k : Span → ℕ) :
    dilogSpan C v l θ sn cs negative k = plainDilog C v l θ sn cs negative k := by
  cases negative <;> rfl

/-! ### The proof -/

variable {C : Constants} {v l θ sn cs n d z g : Span} {v' θ' q' : ℝ}

theorem plainDirect_gives (hC : C.Valid) (h₀ : 0 < θ') (h₁ : θ' < Real.pi) (hv₀ : 0 < v')
    (hv₁ : v' ≤ 1) (hl : l.Holds C.table.bits (-Real.log v'))
    (hn : n.Holds C.table.bits (v' * Real.sin θ'))
    (hd : d.Holds C.table.bits (1 - v' * Real.cos θ'))
    (hz : z.Holds C.table.bits (512 * Real.log 2))
    (hg : g.Holds C.table.bits (512 * Real.log 2 + Real.log
      ((1 - v' * Real.cos θ') ^ 2 + (v' * Real.sin θ') ^ 2))) :
    Gives C.table.bits (8 + dilogAngle v' θ') (plainDirect C l n d z g) := fun k hk => by
  unfold plainDirect at hk ⊢
  obtain ⟨b, hb, e⟩ := arctangent_gives hC.table hn hd _ hk
  rw [e] at hk ⊢
  simp only [bind_eq] at hk ⊢
  have hp := sub_positive hz hg
  have hm := sub_positive hg hz
  set g' := Real.log ((1 - v' * Real.cos θ') ^ 2 + (v' * Real.sin θ') ^ 2) with hg'
  set a' := -g' / 2 with ha'
  set b' := Real.arctan (v' * Real.sin θ' / (1 - v' * Real.cos θ')) with hb'
  have e₁ : (512 * Real.log 2 - (512 * Real.log 2 + g')) = 2 * a' := by rw [ha']; ring
  have e₂ : (512 * Real.log 2 + g' - 512 * Real.log 2) = -(2 * a') := by rw [ha']; ring
  rw [e₁] at hp
  rw [e₂] at hm
  have ha : (((z.sub g).add (g.sub z)).part 2).Holds C.table.bits |a'| := by
    have := (hp.add hm).part (n := 2) (by norm_num)
    convert this using 1
    push_cast
    rcases le_total 0 a' with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  obtain ⟨hab, s, hs, e₃⟩ := plainSeries_gives hC ha hb _ hk
  rw [e₃]
  refine ⟨_, ?_, rfl⟩
  rw [bernoulliIm_abs] at hs
  have hab' : a' ^ 2 + b' ^ 2 ≤ 13 / 4 := by rwa [sq_abs] at hab
  have key := dilogAngle_direct h₀ h₁ hv₀ hv₁ ha' hb' hab'
  have r₁ := hs.add (hb.mul (((Span.one_holds C.table.bits).add hl).add
    (hm.part (n := 4) (by norm_num))))
  have r₂ := hb.mul (hp.part (n := 4) (by norm_num))
  have hb₀ := hb.nonneg
  have hl₀ := hl.nonneg
  have e₄ : (max (2 * a') 0) = 2 * a' + max (-(2 * a')) 0 := by
    rcases le_total 0 a' with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hm₀ : 0 ≤ max (-(2 * a')) 0 := le_max_right _ _
  have hB := (abs_le.mp (bernoulliIm_abs_le hab')).1
  convert r₁.sub r₂ ?_ using 1
  · rw [key, e₄]
    push_cast
    ring
  · rw [e₄]
    push_cast
    nlinarith [mul_nonneg hb₀ hl₀, sq_nonneg (a' - b')]

theorem plainReflected_gives (hC : C.Valid) (h₀ : 0 < θ') (h₁ : θ' < Real.pi) (hv₀ : 0 < v')
    (hv₁ : v' ≤ 1) (hl : l.Holds C.table.bits (-Real.log v')) (hθ : θ.Holds C.table.bits θ')
    (hz : z.Holds C.table.bits (512 * Real.log 2))
    (hg : g.Holds C.table.bits (512 * Real.log 2 + Real.log
      ((1 - v' * Real.cos θ') ^ 2 + (v' * Real.sin θ') ^ 2))) :
    Gives C.table.bits (8 + dilogAngle v' θ') (plainReflected C l θ z g) := fun k hk => by
  unfold plainReflected at hk ⊢
  obtain ⟨h₂, h₃⟩ := guard_ne hk
  rw [h₃] at hk ⊢
  obtain ⟨hab, s, hs, e₃⟩ := plainSeries_gives hC hl hθ _ hk
  rw [e₃, bind_eq]
  refine ⟨_, ?_, rfl⟩
  set g' := Real.log ((1 - v' * Real.cos θ') ^ 2 + (v' * Real.sin θ') ^ 2) with hg'
  have hgz : 512 * Real.log 2 + g' ≤ 512 * Real.log 2 :=
    hg.upper.trans ((scaled_mono (Nat.le_of_ble_eq_true h₂)).trans hz.lower)
  have hl₀ := hl.nonneg
  have hv₂ : Real.exp (-5) ≤ v' := by
    rw [← Real.le_log_iff_exp_le hv₀]
    nlinarith [sq_nonneg θ']
  have key := dilogAngle_reflected h₀ h₁ hv₂ hv₁ rfl (a := -g' / 2) rfl
  have r₁ := hs.add (hθ.mul ((Span.one_holds C.table.bits).add
    ((hz.sub hg hgz).part (n := 2) (by norm_num))))
  have r₂ := hθ.mul (hl.part (n := 2) (by norm_num))
  have hB := (abs_le.mp (bernoulliIm_abs_le hab)).1
  convert r₁.sub r₂ ?_ using 1
  · rw [key]
    push_cast
    ring
  · push_cast
    generalize -Real.log v' = L at *
    have : 0 ≤ θ' * -g' := mul_nonneg h₀.le (by linarith)
    nlinarith [sq_nonneg (L - θ')]

/-- **The enclosure of a dilogarithm.** -/
theorem dilogSpan_gives (hC : C.Valid) {negative : Bool} (h₀ : 0 < θ') (h₁ : θ' < Real.pi)
    (hv₀ : 0 < v') (hv₁ : v' ≤ 1) (hv : v.Holds C.bits v')
    (hl : l.Holds C.bits (-Real.log v')) (hθ : θ.Holds C.bits θ')
    (hsn : sn.Holds C.bits (Real.sin θ')) (hcs : cs.Holds C.bits |Real.cos θ'|)
    (hneg : if negative then Real.cos θ' ≤ 0 else 0 ≤ Real.cos θ') :
    Gives C.bits (8 + dilogAngle v' θ') (dilogSpan C v l θ sn cs negative) := fun k hk => by
  unfold Constants.bits at *
  rw [dilogSpan_eq] at hk ⊢
  unfold plainDilog at hk ⊢
  simp only [bind_eq] at hk ⊢
  have hn := hv.mul hsn
  have hd : (@Bool.rec (fun _ => Span) ((Span.one C.table.bits).sub (v.mul C.table.bits cs))
      ((Span.one C.table.bits).add (v.mul C.table.bits cs)) negative).Holds C.table.bits
        (1 - v' * Real.cos θ') := by
    cases negative
    · have hc : 0 ≤ Real.cos θ' := by simpa using hneg
      rw [abs_of_nonneg hc] at hcs
      exact (Span.one_holds _).sub (hv.mul hcs)
        ((mul_le_of_le_one_left hc hv₁).trans (Real.cos_le_one θ'))
    · have hc : Real.cos θ' ≤ 0 := by simpa using hneg
      rw [abs_of_nonpos hc] at hcs
      have e : 1 - v' * Real.cos θ' = 1 + v' * -Real.cos θ' := by ring
      rw [e]
      exact (Span.one_holds C.table.bits).add (hv.mul hcs)
  generalize (@Bool.rec (fun _ => Span) ((Span.one C.table.bits).sub (v.mul C.table.bits cs))
      ((Span.one C.table.bits).add (v.mul C.table.bits cs)) negative) = d at *
  have hq := (hd.mul hd).add (hn.mul hn)
  rw [← pow_two, ← pow_two] at hq
  obtain ⟨h₂, h₃⟩ := guard_ne hk
  rw [h₃] at hk ⊢
  have hP : C.table.bits ≤ 512 := hC.bits_le
  have hq₄ : (1 - v' * Real.cos θ') ^ 2 + (v' * Real.sin θ') ^ 2 ≤ 4 := by
    have e : (1 - v' * Real.cos θ') ^ 2 + (v' * Real.sin θ') ^ 2 =
        1 - 2 * (v' * Real.cos θ') + v' ^ 2 := by
      linear_combination v' ^ 2 * Real.sin_sq_add_cos_sq θ'
    rw [e]
    nlinarith [Real.neg_one_le_cos θ']
  have hg := nearLog_holds hC.table hP hq (Nat.le_of_ble_eq_true h₂) hq₄
  have hz := shift_holds hC.table
  generalize Nat.ble _ _ = t at hk ⊢
  cases t
  · exact plainReflected_gives hC h₀ h₁ hv₀ hv₁ hl hθ hz hg k hk
  · exact plainDirect_gives hC h₀ h₁ hv₀ hv₁ hl hn hd hz hg k hk

/-! ### The three angles -/

/-- The last step of `addAngle`, from the ends `e₀`, `e₁` of the second dilogarithm. -/
def addEnds (k : ℕ → ℕ → ℕ → ℕ → ℕ) (obtuse : Bool) (c : Span) (p₀ p₁ m₀ m₁ e₀ e₁ : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (k (Nat.add p₀ c.lo) (Nat.add p₁ c.hi) (Nat.add m₀ e₀) (Nat.add m₁ e₁))
    (k (Nat.add p₀ e₀) (Nat.add p₁ e₁) (Nat.add m₀ c.lo) (Nat.add m₁ c.hi)) obtuse

/-- The two dilogarithms of one angle, added to the positive and to the negative terms, which are
given by the ends of their enclosures. -/
def addAngle (C : Constants) (a : Angle) (s : Side) (k : ℕ → ℕ → ℕ → ℕ → ℕ)
    (p₀ p₁ m₀ m₁ : ℕ) : ℕ :=
  dilogSpan C s.square s.log a.double a.doubleSine a.doubleCosine a.negative
    (onEnds (addEnds k a.obtuse a.clausen p₀ p₁ m₀ m₁))

/-- The difference of the positive and of the negative terms. -/
def sumEnd (k : Span → ℕ) (p₀ p₁ m₀ m₁ : ℕ) : ℕ :=
  guard (Nat.ble m₁ p₀) (k ⟨Nat.sub p₀ m₁, Nat.sub p₁ m₀⟩)

/-- The enclosure of `dilogPart`; it fails if the lower end would be negative. -/
def dilogSum (C : Constants) (a₀ a₁ a₂ : Angle) (s₀ s₁ s₂ : Side) (k : Span → ℕ) : ℕ :=
  addAngle C a₀ s₀ (addAngle C a₁ s₁ (addAngle C a₂ s₂ (sumEnd k))) 0 0 0 0

theorem decay_sq_pos (Q : ℝ) : 0 < decay Q ^ 2 := by
  have h : |Q| < √(Q ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Q) (by linarith)
  have := neg_abs_le Q
  have h' : 0 < Q + √(Q ^ 2 + 4) := by linarith
  unfold decay
  positivity

theorem addAngle_gives (hC : C.Valid) {up : Bool} {x r w Q p' m' : ℝ} {i : Fin 3} {a : Angle}
    {s : Side} {p m : Span} (ha : a.Holds C.table.bits r w i) (hs : s.Holds C.table.bits up x Q)
    (hp : p.Holds C.table.bits p') (hm : m.Holds C.table.bits m') (k : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hk : addAngle C a s k p.lo p.hi m.lo m.hi ≠ 0) :
    ∃ (p₁ m₁ : Span) (p₂ m₂ : ℝ), p₁.Holds C.table.bits p₂ ∧ m₁.Holds C.table.bits m₂ ∧
      p₂ - m₂ = p' - m' + (dilogAngle 1 (2 * shapeAngle r w i) -
        dilogAngle (decay Q ^ 2) (2 * shapeAngle r w i)) ∧
      addAngle C a s k p.lo p.hi m.lo m.hi = k p₁.lo p₁.hi m₁.lo m₁.hi := by
  have hv₀ := decay_sq_pos Q
  have hv₁ : decay Q ^ 2 ≤ 1 := by
    have h := hs.log.nonneg
    rw [← Real.log_nonpos_iff hv₀.le]
    linarith
  unfold addAngle at hk ⊢
  obtain ⟨e, he, h⟩ := dilogSpan_gives hC ha.range.1 ha.range.2 hv₀ hv₁ hs.square hs.log ha.double
    ha.doubleSine ha.doubleCosine ha.negative _ hk
  rw [h]
  have hc := ha.clausen
  cases ho : a.obtuse
  · simp only [ho, reduced, Bool.false_eq_true, ite_false] at he hc
    exact ⟨_, _, _, _, hp.add hc, hm.add he, by ring, rfl⟩
  · simp only [ho, reduced, ite_true, dilogAngle_two_pi_sub] at he hc
    exact ⟨_, _, _, _, hp.add he, hm.add hc, by ring, rfl⟩

/-- **The enclosure of the dilogarithms at a node.** -/
theorem dilogSum_gives (hC : C.Valid) {up : Bool} {x r w : ℝ} {a : Fin 3 → Angle}
    {s : Fin 3 → Side}
    (ha : ∀ i, (a i).Holds C.bits r w i)
    (hs : ∀ i, (s i).Holds C.bits up x (sideLen x r w i)) :
    Gives C.bits (dilogPart x r w)
      (dilogSum C (a 0) (a 1) (a 2) (s 0) (s 1) (s 2)) := fun k hk => by
  unfold Constants.bits at *
  have h0 : (⟨0, 0⟩ : Span).Holds C.table.bits 0 :=
    ⟨by simp [scaled], by simp [scaled]⟩
  change addAngle C (a 0) (s 0) _ (⟨0, 0⟩ : Span).lo (⟨0, 0⟩ : Span).hi (⟨0, 0⟩ : Span).lo
    (⟨0, 0⟩ : Span).hi ≠ 0 at hk
  change ∃ S : Span, _ ∧ addAngle C (a 0) (s 0) _ (⟨0, 0⟩ : Span).lo (⟨0, 0⟩ : Span).hi
    (⟨0, 0⟩ : Span).lo (⟨0, 0⟩ : Span).hi = _
  obtain ⟨p₀, m₀, P₀, M₀, hp₀, hm₀, e₀, h⟩ := addAngle_gives hC (ha 0) (hs 0) h0 h0 _ hk
  rw [h] at hk ⊢
  obtain ⟨p₁, m₁, P₁, M₁, hp₁, hm₁, e₁, h⟩ := addAngle_gives hC (ha 1) (hs 1) hp₀ hm₀ _ hk
  rw [h] at hk ⊢
  obtain ⟨p₂, m₂, P₂, M₂, hp₂, hm₂, e₂, h⟩ := addAngle_gives hC (ha 2) (hs 2) hp₁ hm₁ _ hk
  rw [h] at hk ⊢
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  unfold sumEnd
  rw [h₂]
  refine ⟨_, ?_, rfl⟩
  have hle : M₂ ≤ P₂ :=
    hm₂.upper.trans ((scaled_mono (Nat.le_of_ble_eq_true h₁)).trans hp₂.lower)
  have e : dilogPart x r w = P₂ - M₂ := by
    rw [dilogPart, Fin.sum_univ_three, e₂, e₁, e₀]
    ring
  rw [e]
  exact hp₂.sub hm₂ hle

end QED.FourLoop.SetFourA.Num.NodeDilog
end
