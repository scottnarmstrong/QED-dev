/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRowsPoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A finite test for the angular certificates

In the variables `s, t` and the three lines `A, B, C` both sides of a certificate are sums of
products `Aⁱ Bʲ Cᵏ` with integer exponents, whose coefficients are rational functions of `s, t`.
The test clears the denominators once and compares the integer coefficients.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Rows

/-- Exponents of the three lines. -/
abbrev Key := ℤ × ℤ × ℤ
/-- Sums of products of powers of the lines with polynomial coefficients. -/
abbrev Laurent := List (Key × Poly₂)

/-- The product of powers of the three lines. -/
noncomputable def lines (x : Letters) (k : Key) : ℂ :=
  lineA x ^ k.1 * lineB x ^ k.2.1 * lineC x ^ k.2.2

/-- The value of a sum of products. -/
noncomputable def value (x : Letters) (l : Laurent) : ℂ := total (x 0) (x 1) (lines x) l

/-- Multiplication by one labelled coefficient. -/
def mulOne (r : Key × Poly₂) : Laurent → Laurent
  | [] => []
  | q :: l => ((r.1.1 + q.1.1, r.1.2.1 + q.1.2.1, r.1.2.2 + q.1.2.2), mul₂ r.2 q.2) :: mulOne r l

/-- The product of two sums. -/
def times : Laurent → Laurent → Laurent
  | [], _ => []
  | r :: l, q => mulOne r q ++ times l q

/-- None of the three lines vanishes. -/
structure Open (x : Letters) : Prop where
  a : lineA x ≠ 0
  b : lineB x ≠ 0
  c : lineC x ≠ 0

theorem value_mulOne {x : Letters} (h : Open x) (r : Key × Poly₂) : ∀ l,
    value x (mulOne r l) = val₂ (x 0) (x 1) r.2 * lines x r.1 * value x l
  | [] => by simp [mulOne, value, total]
  | q :: l => by
    have ih := value_mulOne h r l
    simp only [value] at ih
    simp only [mulOne, value, total, ih, val₂_mul, lines, zpow_add₀ h.a, zpow_add₀ h.b,
      zpow_add₀ h.c]
    ring

theorem value_append (x : Letters) (l q : Laurent) :
    value x (l ++ q) = value x l + value x q := total_append _ _ _ _ _

theorem value_times {x : Letters} (h : Open x) (q : Laurent) : ∀ l,
    value x (times l q) = value x l * value x q
  | [] => by simp [times, value, total]
  | r :: l => by
    rw [times, value_append, value_mulOne h, value_times h q l]
    simp only [value, total]; ring

/-- A constant coefficient. -/
def const (p : Poly₂) : Laurent := [((0, 0, 0), p)]

theorem value_const (x : Letters) (p : Poly₂) : value x (const p) = val₂ (x 0) (x 1) p := by
  simp [const, value, total, lines]

/-- The five letters in terms of `s, t` and the three lines. -/
def letter : Fin 5 → Laurent := ![
  const [[], [1]], const [[0, 1]],
  [((0, 0, 1), [[1]]), ((1, 0, 0), [[-1]]), ((0, 1, 0), [[-1]])],
  [((1, 0, 0), [[1]]), ((0, 0, 0), [[], [-1]])],
  [((0, 1, 0), [[1]]), ((0, 0, 0), [[0, -1]])]]

theorem value_letter (x : Letters) (a : Fin 5) : value x (letter a) = x a := by
  fin_cases a <;> simp [letter, const, value, total, lines, val₂, val₁, lineA, lineB, lineC]
  ring

/-- The product `A⁻ⁱ B⁻ʲ C⁻ᵏ` with a constant coefficient. -/
def pow₃ (c : ℤ) (i j k : ℤ) : Laurent := [((-i, -j, -k), [[c]])]

theorem value_pow (x : Letters) (c i j k : ℤ) :
    value x (pow₃ c i j k) = c * power i j k x := by
  simp [pow₃, value, total, lines, val₂, val₁, power]

/-- A constant multiple. -/
def scale (c : ℤ) (l : Laurent) : Laurent := l.map fun r => (r.1, mul₂ [[c]] r.2)

theorem value_scale (x : Letters) (c : ℤ) : ∀ l, value x (scale c l) = c * value x l
  | [] => by simp [scale, value, total]
  | r :: l => by
    have ih := value_scale x c l
    simp only [value, scale] at ih
    simp only [value, scale, List.map, total, ih, val₂_mul]
    simp [val₂, val₁]; ring

/-- The common shape of the six rotations: `P f_X + Q f_C + R f`. -/
def shape (p q r fx fc f : Laurent) : Laurent := times p fx ++ (times q fc ++ times r f)

/-- The six rotations. -/
def turn (o : Fin 6) (i j k : ℤ) : Laurent :=
  let f := pow₃ 1 i j k
  let fC := pow₃ (-k) i j (k + 1)
  let fX := pow₃ (-i) (i + 1) j k ++ fC
  let fY := pow₃ (-j) i (j + 1) k ++ fC
  let s := letter 0
  let t := letter 1
  let c := letter 2
  let X := letter 3
  let Y := letter 4
  ![shape (scale 2 c ++ times X Y) (scale (-1) (times Y c) ++ scale 2 (times t X)) [] fX fC f,
    shape (scale 4 s ++ times X X) (scale (-2) (times s Y) ++ times X c) (scale 3 X) fX fC f,
    shape (scale 2 (times s Y) ++ scale (-1) (times X c))
      (scale 4 (times s t) ++ scale (-1) (times c c)) (scale (-3) c) fX fC f,
    shape (scale 2 c ++ times X Y) (scale (-1) (times X c) ++ scale 2 (times s Y)) [] fY fC f,
    shape (scale 4 t ++ times Y Y) (scale (-2) (times t X) ++ times Y c) (scale 3 Y) fY fC f,
    shape (scale 2 (times t X) ++ scale (-1) (times Y c))
      (scale 4 (times s t) ++ scale (-1) (times c c)) (scale (-3) c) fY fC f] o

theorem value_shape {x : Letters} (h : Open x) (p q r fx fc f : Laurent) :
    value x (shape p q r fx fc f) =
      value x p * value x fx + value x q * value x fc + value x r * value x f := by
  simp only [shape, value_append, value_times h]; ring

theorem value_nil (x : Letters) : value x [] = 0 := rfl

theorem value_turn {x : Letters} (h : Open x) (o : Fin 6) (i j k : ℤ) :
    value x (turn o i j k) = rot o i j k x := by
  fin_cases o <;>
    simp [turn, rot, value_shape h, value_append, value_times h, value_scale, value_letter,
      value_pow, value_nil] <;> ring

/-- The numerator of a graph, multiplied by an integer. -/
def word : List (Fin 5) → Laurent
  | [] => pow₃ 1 0 0 0
  | a :: l => times (letter a) (word l)

theorem value_word {x : Letters} (h : Open x) : ∀ l, value x (word l) = mono l x
  | [] => by simp [word, value_pow, mono, power]
  | a :: l => by rw [word, value_times h, value_letter, value_word h l]; simp [mono]

/-- The rational number becomes an integer after multiplication by `n`. -/
def whole (n : ℕ) (q : ℚ) : Bool := Nat.beq (n % q.den) 0

/-- The numerator of the product of `q` and `n`. -/
def lift (n : ℕ) (q : ℚ) : ℤ := q.num * ((n / q.den : ℕ) : ℤ)

theorem lift_cast {n : ℕ} {q : ℚ} (h : whole n q = true) : (lift n q : ℂ) = n * (q : ℂ) := by
  replace h := Nat.eq_of_beq_eq_true h
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hN : (n : ℂ) = ((n / q.den : ℕ) : ℂ) * q.den := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
  rw [Rat.cast_def, lift, hN, Int.cast_mul, Int.cast_natCast]
  field_simp

/-- One term of the integrand times `n`, multiplied by `d` and added to `a`. -/
def addRows (n : ℕ) (d : Poly₂) (i j k : ℤ) : List (ℚ × List (Fin 5)) → Laurent → Laurent
  | [], a => a
  | r :: l, a => merge d (times (pow₃ (lift n r.1) i j k) (word r.2)) (addRows n d i j k l a)

/-- The integrand times `n`, multiplied by `d` and added to `a`. -/
def addTerms (n : ℕ) (d : Poly₂) : List Term → Laurent → Laurent
  | [], a => a
  | T :: l, a => addRows n d T.i T.j T.k T.rows (addTerms n d l a)

theorem value_merge (x : Letters) (q : Poly₂) (l a : Laurent) :
    value x (merge q l a) = val₂ (x 0) (x 1) q * value x l + value x a := total_merge ..

theorem value_addRows {x : Letters} (h : Open x) (n : ℕ) (d : Poly₂) (T : Term) (a : Laurent) :
    ∀ l : List (ℚ × List (Fin 5)), (l.all fun r => whole n r.1) = true →
    value x (addRows n d T.i T.j T.k l a) = val₂ (x 0) (x 1) d * n *
      (l.map fun r => (r.1 : ℂ) * (mono r.2 x / T.den x)).sum + value x a
  | [], _ => by simp [addRows]
  | r :: l, hl => by
    rw [List.all_cons, Bool.and_eq_true] at hl
    rw [addRows, value_merge, value_times h, value_pow, value_word h, lift_cast hl.1,
      value_addRows h n d T a l hl.2, List.map_cons, List.sum_cons]
    have hp : power T.i T.j T.k x = 1 / T.den x := by
      simp only [power, Term.den, zpow_neg, zpow_natCast, one_div, mul_inv]
    rw [hp]; ring

theorem value_addTerms {x : Letters} (h : Open x) (n : ℕ) (d : Poly₂) (a : Laurent) :
    ∀ G : List Term, (G.all fun T => T.rows.all fun r => whole n r.1) = true →
    value x (addTerms n d G a) = val₂ (x 0) (x 1) d * n * amp G x + value x a
  | [], _ => by simp [addTerms, amp]
  | T :: G, hG => by
    rw [List.all_cons, Bool.and_eq_true] at hG
    rw [addTerms, value_addRows h n d T _ T.rows hG.1, value_addTerms h n d a G hG.2]
    simp only [amp, List.map_cons, List.sum_cons]; ring

/-- The averages over the common denominator, added to `a`. -/
def addCoefs (n : ℕ) (m : Fin 7 → ℕ) : List (Key × Ratio) → Laurent → Laurent
  | [], a => a
  | r :: l, a => merge (clear n m r.2) (pow₃ 1 r.1.1 r.1.2.1 r.1.2.2) (addCoefs n m l a)

/-- The rotations over the common denominator, added to `a`. -/
def addTurns (n : ℕ) (m : Fin 7 → ℕ) : List Row → Laurent → Laurent
  | [], a => a
  | r :: l, a =>
    merge (clear n m r.q) (merge [[1]] (turn r.op r.i r.j r.k) []) (addTurns n m l a)

theorem value_addCoefs {x : Letters} (h : Regular (x 0) (x 1)) (n : ℕ) (m : Fin 7 → ℕ)
    (a : Laurent) : ∀ L : List (Key × Ratio), (L.all fun r => fits n m r.2) = true →
    value x (addCoefs n m L a) = n * base (x 0) (x 1) m *
      (L.map fun r => r.2.eval (x 0) (x 1) * power r.1.1 r.1.2.1 r.1.2.2 x).sum + value x a
  | [], _ => by simp [addCoefs]
  | r :: L, hL => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [addCoefs, value_merge, value_pow, val₂_clear h hL.1, value_addCoefs h n m a L hL.2]
    simp only [List.map_cons, List.sum_cons]; push_cast; ring

theorem value_addTurns {x : Letters} (h : Regular (x 0) (x 1)) (ho : Open x) (n : ℕ)
    (m : Fin 7 → ℕ) (a : Laurent) : ∀ C : List Row, (C.all fun r => fits n m r.q) = true →
    value x (addTurns n m C a) = n * base (x 0) (x 1) m *
      (C.map fun r => r.q.eval (x 0) (x 1) * rot r.op r.i r.j r.k x).sum + value x a
  | [], _ => by simp [addTurns]
  | r :: C, hC => by
    rw [List.all_cons, Bool.and_eq_true] at hC
    rw [addTurns, value_merge, value_merge, value_turn ho, val₂_clear h hC.1,
      value_addTurns h ho n m a C hC.2, value_nil]
    simp only [List.map_cons, List.sum_cons, val₂, val₁]; push_cast; ring

/-- The denominators of all coefficients divide the common denominator. -/
def bounded (n : ℕ) (m : Fin 7 → ℕ) (G : List Term) (L : List (Key × Ratio)) (C : List Row) :
    Bool :=
  Nat.ble 1 n && (G.all fun T => T.rows.all fun r => whole n r.1) &&
    (L.all fun r => fits n m r.2) && (C.all fun r => fits n m r.q)

/-- The difference of the two sides over the common denominator. -/
def defect (n : ℕ) (m : Fin 7 → ℕ) (G : List Term) (L : List (Key × Ratio)) (C : List Row) :
    Laurent :=
  addTurns n m C (addCoefs n m L (addTerms n (powers m [[-1]]) G []))

/-- The finite test implies the certificate. -/
theorem certificate {n : ℕ} {m : Fin 7 → ℕ} {G : List Term} {L : List (Key × Ratio)}
    {C : List Row} (hb : bounded n m G L C = true) (hd : vanish (defect n m G L C) = true) :
    Certificate G L C := by
  intro x h0 h1 h2 h3 h4 h5 h6 ha hb' hc
  simp only [bounded, Bool.and_eq_true, Nat.ble_eq] at hb
  obtain ⟨⟨⟨hn, hG⟩, hL⟩, hC⟩ := hb
  have hr : Regular (x 0) (x 1) := ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have ho : Open x := ⟨ha, hb', hc⟩
  have hv : value x (defect n m G L C) = 0 := total_vanish _ _ _ hd
  rw [defect, value_addTurns hr ho n m _ C hC, value_addCoefs hr n m _ L hL,
    value_addTerms ho n _ _ G hG, val₂_powers, value_nil] at hv
  have hn' : (n : ℂ) * base (x 0) (x 1) m ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (base_ne hr m)
  simp only [val₂, val₁] at hv
  apply mul_left_cancel₀ hn'
  push_cast at hv
  linear_combination -hv

end QED.ChainPilot.Twin.Space.Rows
end
