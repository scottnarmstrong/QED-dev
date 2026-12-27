/-
Released under Apache 2.0.
-/
module
public import QED.Quadrature.ResidualForm
public import QED.Quadrature.ResidualJoin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Fast evaluation of the weighted row sums

`rowSum` adds the absolute values of the coefficients of shifted polynomials, which are computed one
after the other. Here all shifted polynomials of a row are formed at once: their coefficients are
the digits of one large number, the value at a power of two, and the sum of the absolute values is
read off with a few operations on that number. `quickRow_eq` says that the result is the same.
-/

@[expose] public section

namespace QED.Quadrature.Residual

noncomputable section

/-! ### The sum of the absolute values of signed digits -/

/-- The number whose digits in base `B` are given by a function of the entries of a list. -/
def digits (B : ℕ) (f : ℤ → ℕ) (l : List ℤ) : ℕ := l.foldr (fun q s => f q + B * s) 0

/-- The sum of a function over the entries of a list. -/
def total (f : ℤ → ℕ) (l : List ℤ) : ℕ := l.foldr (fun q s => f q + s) 0

@[simp] theorem digits_nil (B : ℕ) (f : ℤ → ℕ) : digits B f [] = 0 := rfl
@[simp] theorem digits_cons (B : ℕ) (f : ℤ → ℕ) (q : ℤ) (l : List ℤ) :
    digits B f (q :: l) = f q + B * digits B f l := rfl
@[simp] theorem total_nil (f : ℤ → ℕ) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : ℤ → ℕ) (q : ℤ) (l : List ℤ) :
    total f (q :: l) = f q + total f l := rfl

theorem land_digits {W a b x y : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    (a + 2 ^ W * x) &&& (b + 2 ^ W * y) = (a &&& b) + 2 ^ W * (x &&& y) := by
  have hp : 0 < 2 ^ W := by positivity
  have h1 := Nat.and_div_two_pow (a := a + 2 ^ W * x) (b := b + 2 ^ W * y) (n := W)
  have h2 := Nat.and_mod_two_pow (a := a + 2 ^ W * x) (b := b + 2 ^ W * y) (n := W)
  rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb, zero_add, zero_add] at h1
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h2
  rw [← Nat.mod_add_div ((a + 2 ^ W * x) &&& (b + 2 ^ W * y)) (2 ^ W), h1, h2]

theorem mod_digits {B : ℕ} (f : ℤ → ℕ) : ∀ l : List ℤ, total f l < B - 1 →
    digits B f l % (B - 1) = total f l := by
  intro l h
  have hB : 1 ≤ B := by omega
  have key : ∀ l : List ℤ, digits B f l ≡ total f l [MOD B - 1] := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih =>
      have h1 : B ≡ 1 [MOD B - 1] := by
        have : 1 + (B - 1) ≡ 1 [MOD B - 1] := Nat.add_mod_right 1 (B - 1)
        rwa [Nat.add_sub_cancel' hB] at this
      simpa using (Nat.ModEq.refl (f q)).add (h1.mul ih)
  have h1 : digits B f l % (B - 1) = total f l % (B - 1) := key l
  rw [h1, Nat.mod_eq_of_lt h]

/-- The digit `q + 2 ^ u`. -/
def digY (u : ℕ) (q : ℤ) : ℕ := (q + 2 ^ u).toNat
/-- The digit one for a nonnegative entry. -/
def digS (q : ℤ) : ℕ := if 0 ≤ q then 1 else 0
/-- The digit `q + 2 ^ u` of the nonnegative entries. -/
def digZ (u : ℕ) (q : ℤ) : ℕ := if 0 ≤ q then (q + 2 ^ u).toNat else 0

theorem digY_lt {u : ℕ} {q : ℤ} (h : q.natAbs < 2 ^ u) : digY u q < 2 ^ (u + 1) := by
  have h' : (q.natAbs : ℤ) < 2 ^ u := by exact_mod_cast h
  rw [digY, pow_succ]
  have h2 : ((2 ^ u : ℕ) : ℤ) = 2 ^ u := by push_cast; rfl
  omega

theorem land_sign {u : ℕ} {q : ℤ} (h : q.natAbs < 2 ^ u) :
    digY u q &&& 2 ^ u = 2 ^ u * digS q := by
  have h1 := digY_lt h
  have h2 : ((2 ^ u : ℕ) : ℤ) = 2 ^ u := by push_cast; rfl
  rw [Nat.and_two_pow, digS]
  by_cases hq : 0 ≤ q
  · have h3 : 2 ^ u ≤ digY u q := by rw [digY]; omega
    have h4 : (digY u q).testBit u = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : digY u q / 2 ^ u = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at h1; omega)
      simp [this]
    simp [h4, hq]
  · have h3 : digY u q < 2 ^ u := by rw [digY]; omega
    simp [Nat.testBit_lt_two_pow h3, hq]

theorem land_mask {u : ℕ} {q : ℤ} (h : q.natAbs < 2 ^ u) :
    digY u q &&& digS q * (2 ^ (u + 1) - 1) = digZ u q := by
  rw [digS, digZ]
  split_ifs with hq
  · rw [one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (digY_lt h), digY]
  · simp

/-- The number with all digits one. -/
def unit (B N : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow B N) 1) (Nat.sub B 1)

theorem unit_eq {B : ℕ} (hB : 2 ≤ B) (l : List ℤ) :
    unit B l.length = digits B (fun _ => 1) l := by
  have h : (B - 1) * digits B (fun _ => 1) l = B ^ l.length - 1 := by
    obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
    have : c * digits (c + 1) (fun _ => 1) l + 1 = (c + 1) ^ l.length := by
      induction l with
      | nil => simp
      | cons q l ih => rw [digits_cons, List.length_cons, pow_succ, ← ih]; ring
    rw [← this, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h0 : 0 < B - 1 := by omega
  exact Nat.div_eq_of_eq_mul_right h0 h.symm

/-- The sum of the absolute values of the `N` signed digits of `Y - 2 ^ u * unit`. -/
def absSum (W u N Y : ℕ) : ℕ :=
  let S := Nat.div (Nat.land Y (Nat.mul (Nat.pow 2 u) (unit (Nat.pow 2 W) N))) (Nat.pow 2 u)
  let B := Nat.sub (Nat.pow 2 W) 1
  Nat.sub (Nat.add (Nat.mul 2 (Nat.mod
    (Nat.land Y (Nat.mul S (Nat.sub (Nat.pow 2 (Nat.add u 1)) 1))) B)) (Nat.mul N (Nat.pow 2 u)))
    (Nat.add (Nat.mod Y B) (Nat.mul (Nat.pow 2 (Nat.add u 1))
      (Nat.mod S B)))

theorem absSum_eq {W u : ℕ} {l : List ℤ} (hl : ∀ q ∈ l, q.natAbs < 2 ^ u)
    (hW : l.length * 2 ^ (u + 1) < 2 ^ W - 1) (hu : u + 1 ≤ W) :
    absSum W u l.length (digits (2 ^ W) (digY u) l) = norm1 l := by
  have hB : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : 2 ^ (u + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hu
  have hd (q : ℤ) : digS q ≤ 1 := by rw [digS]; split_ifs <;> omega
  have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have e1 : digits (2 ^ W) (digY u) l &&& 2 ^ u * digits (2 ^ W) (fun _ => 1) l =
      2 ^ u * digits (2 ^ W) digS l := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have h1 := hl q (by simp)
      have ih' := ih (fun q hq => hl q (by simp [hq]))
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by simp)) hW)
      rw [digits_cons, digits_cons, digits_cons, mul_add, mul_one,
        show 2 ^ u * (2 ^ W * digits (2 ^ W) (fun _ => 1) l) =
          2 ^ W * (2 ^ u * digits (2 ^ W) (fun _ => 1) l) by ring,
        land_digits ((digY_lt h1).trans_le hlt)
          (lt_of_lt_of_le (by rw [pow_succ]; omega) hlt), ih', land_sign h1]
      ring
  have e2 : digits (2 ^ W) (digY u) l &&& digits (2 ^ W) digS l * (2 ^ (u + 1) - 1) =
      digits (2 ^ W) (digZ u) l := by
    clear e1
    induction l with
    | nil => simp
    | cons q l ih =>
      have h1 := hl q (by simp)
      have ih' := ih (fun q hq => hl q (by simp [hq]))
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by simp)) hW)
      have h2 : digS q * (2 ^ (u + 1) - 1) < 2 ^ W :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (hd q)) (by omega)
      rw [digits_cons, digits_cons, digits_cons, add_mul, mul_assoc,
        land_digits ((digY_lt h1).trans_le hlt) h2, ih', land_mask h1]
  have tY : ∀ l : List ℤ, (∀ q ∈ l, q.natAbs < 2 ^ u) →
      total (digY u) l ≤ l.length * 2 ^ (u + 1) ∧ total digS l ≤ l.length * 2 ^ (u + 1) ∧
      total (digZ u) l ≤ l.length * 2 ^ (u + 1) ∧
      norm1 l + (total (digY u) l + 2 ^ (u + 1) * total digS l) =
        2 * total (digZ u) l + l.length * 2 ^ u := by
    intro l
    induction l with
    | nil => intro _; simp [norm1]
    | cons q l ih =>
      intro hl
      have h1 := hl q (by simp)
      obtain ⟨i1, i2, i3, i4⟩ := ih fun q hq => hl q (by simp [hq])
      have h2 := digY_lt h1
      have hn : norm1 (q :: l) = q.natAbs + norm1 l := rfl
      have h3 : digZ u q ≤ digY u q := by rw [digZ, digY]; split_ifs <;> omega
      have h4 : q.natAbs + (digY u q + 2 ^ (u + 1) * digS q) = 2 * digZ u q + 2 ^ u := by
        have h5 : ((2 ^ u : ℕ) : ℤ) = 2 ^ u := by push_cast; rfl
        rw [digY, digS, digZ, pow_succ]
        split_ifs <;> omega
      have h6 := hd q
      have h7 : 1 ≤ 2 ^ (u + 1) := Nat.one_le_two_pow
      simp only [total_cons, List.length_cons, hn, add_mul, one_mul, mul_add]
      refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨b1, b2, b3, b4⟩ := tY l hl
  have hS : (2 ^ u * digits (2 ^ W) digS l) / 2 ^ u = digits (2 ^ W) digS l :=
    Nat.mul_div_cancel_left _ (by omega)
  change 2 * ((digits (2 ^ W) (digY u) l &&& (digits (2 ^ W) (digY u) l &&&
    2 ^ u * unit (2 ^ W) l.length) / 2 ^ u * (2 ^ (u + 1) - 1)) % (2 ^ W - 1)) +
      l.length * 2 ^ u - (digits (2 ^ W) (digY u) l % (2 ^ W - 1) + 2 ^ (u + 1) *
        (((digits (2 ^ W) (digY u) l &&& 2 ^ u * unit (2 ^ W) l.length) / 2 ^ u) %
          (2 ^ W - 1))) = norm1 l
  rw [unit_eq hB, e1, hS, e2, mod_digits _ l (by omega), mod_digits _ l (by omega),
    mod_digits _ l (by omega)]
  omega

/-! ### The value of a shifted polynomial -/

theorem ival_nil (u : ℤ) : ival u [] = 0 := rfl
theorem ival_cons (u c : ℤ) (l : List ℤ) : ival u (c :: l) = c + u * ival u l := rfl

theorem ival_step (A H u : ℤ) : ∀ (l : List ℤ) (c : ℤ),
    ival u (step A H l c) = c + (A + H * u) * ival u l
  | [], c => by
    have h : step A H [] c = [c] := rfl
    rw [h, ival_cons, ival_nil]; ring
  | a :: l, c => by
    have h : step A H (a :: l) c = (c + A * a) :: step A H l (H * a) := rfl
    rw [h, ival_cons, ival_step A H u l, ival_cons]; ring

theorem shift_cons (A H : ℤ) (m : ℕ) (c : ℤ) (l : List ℤ) :
    shift A H m (c :: l) = step A H (shift A H m l) (c * (m ^ l.length : ℕ)) := rfl

/-- The value of a shifted polynomial, by one multiplication for each coefficient. -/
theorem ival_shift (A H u : ℤ) (m : ℕ) (c : ℤ) (l : List ℤ) :
    ival u (shift A H m (c :: l)) =
      c * m ^ l.length + (A + H * u) * ival u (shift A H m l) := by
  rw [shift_cons, ival_step]; push_cast; ring

theorem length_step (A H : ℤ) : ∀ (l : List ℤ) (c : ℤ), (step A H l c).length = l.length + 1
  | [], _ => rfl
  | a :: l, c => by
    have h : step A H (a :: l) c = (c + A * a) :: step A H l (H * a) := rfl
    rw [h, List.length_cons, length_step A H l, List.length_cons]

theorem length_shift (A H : ℤ) (m : ℕ) : ∀ l : List ℤ, (shift A H m l).length = l.length
  | [] => rfl
  | c :: l => by rw [shift_cons, length_step, length_shift A H m l, List.length_cons]

theorem norm1_cons (c : ℤ) (l : List ℤ) : norm1 (c :: l) = c.natAbs + norm1 l := rfl

theorem norm1_step (A H : ℤ) : ∀ (l : List ℤ) (c : ℤ),
    norm1 (step A H l c) ≤ c.natAbs + (A.natAbs + H.natAbs) * norm1 l
  | [], c => by
    have h : step A H [] c = [c] := rfl
    rw [h, norm1_cons]; simp [norm1]
  | a :: l, c => by
    have h : step A H (a :: l) c = (c + A * a) :: step A H l (H * a) := rfl
    have h1 := norm1_step A H l (H * a)
    have h2 : (c + A * a).natAbs ≤ c.natAbs + A.natAbs * a.natAbs :=
      (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul])
    rw [Int.natAbs_mul] at h1
    rw [h, norm1_cons, norm1_cons]
    nlinarith

theorem norm1_shift {A H : ℤ} {m : ℕ} (hm : 0 < m) (h : A.natAbs + H.natAbs ≤ m) : ∀ l : List ℤ,
    norm1 (shift A H m l) ≤ m ^ l.length * norm1 l
  | [] => by simp [shift, norm1]
  | c :: l => by
    have ih := norm1_shift hm h l
    rw [shift_cons]
    refine (norm1_step A H _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast, List.length_cons, norm1_cons, pow_succ]
    have h1 : c.natAbs * m ^ l.length ≤ m ^ l.length * m * c.natAbs := by
      have := Nat.mul_le_mul_left (c.natAbs * m ^ l.length) hm
      nlinarith
    have h2 : (A.natAbs + H.natAbs) * norm1 (shift A H m l) ≤ m * (m ^ l.length * norm1 l) :=
      Nat.mul_le_mul h ih
    nlinarith

theorem norm1_append (l q : List ℤ) : norm1 (l ++ q) = norm1 l + norm1 q := by
  induction l with
  | nil => simp [norm1]
  | cons c l ih => rw [List.cons_append, norm1_cons, norm1_cons, ih]; ring

theorem norm1_scale (r : ℕ) (l : List ℤ) : norm1 (l.map fun q => r * q) = r * norm1 l := by
  induction l with
  | nil => simp [norm1]
  | cons c l ih => rw [List.map_cons, norm1_cons, norm1_cons, ih, Int.natAbs_mul]; simp; ring

theorem norm1_zeros (k : ℕ) : norm1 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, norm1_cons, ih]; rfl

theorem le_norm1 {q : ℤ} : ∀ {l : List ℤ}, q ∈ l → q.natAbs ≤ norm1 l
  | c :: l, h => by
    rw [norm1_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_norm1 h; omega

theorem ival_append (u : ℤ) (l q : List ℤ) :
    ival u (l ++ q) = ival u l + u ^ l.length * ival u q := by
  induction l with
  | nil => simp [ival_nil]
  | cons c l ih => rw [List.cons_append, ival_cons, ival_cons, ih, List.length_cons]; ring

theorem ival_scale (u r : ℤ) (l : List ℤ) : ival u (l.map fun q => r * q) = r * ival u l := by
  induction l with
  | nil => simp [ival_nil]
  | cons c l ih => rw [List.map_cons, ival_cons, ival_cons, ih]; ring

theorem ival_zeros (u : ℤ) (k : ℕ) : ival u (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ival_cons, ih]; ring

theorem digits_ival {u B : ℕ} {l : List ℤ} (h : ∀ q ∈ l, q.natAbs < 2 ^ u) :
    (digits B (digY u) l : ℤ) = ival B l + 2 ^ u * digits B (fun _ => 1) l := by
  induction l with
  | nil => simp [ival_nil]
  | cons q l ih =>
    have h1 := h q (by simp)
    have h2 : ((2 ^ u : ℕ) : ℤ) = 2 ^ u := by push_cast; rfl
    have h3 : (digY u q : ℤ) = q + 2 ^ u := by rw [digY]; omega
    rw [digits_cons, digits_cons, ival_cons]
    push_cast
    rw [ih fun q hq => h q (by simp [hq]), h3]; ring

/-! ### A row as one polynomial -/

/-- The positive part (`true`) or the negative part of an integer. -/
def part (s : Bool) (c : ℤ) : ℕ := cond s (Int.toNat c) (Int.toNat (Int.neg c))

/-- A list with `s` times the parts of `p` added. -/
def addTo (s : ℕ) (f : ℤ → ℕ) (p : List ℤ) : List ℕ → List ℕ :=
  List.rec (fun K => K) (fun c _ ih K => Nat.add (Nat.mul s (f c)) (K.headD 0) :: ih K.tail) p

/-- The polynomials of a row, with weights, in different digits of one list. -/
def pack (X : ℕ) (f : ℤ → ℕ) (l : List (List ℤ)) : List ℕ → ℕ → List ℕ :=
  List.rec (fun _ _ => []) (fun p _ ih w s => List.rec [] (fun v w _ =>
    List.rec (ih w s) (fun _ _ _ => addTo (Nat.mul s v) f p (ih w (Nat.mul s X))) p) w) l

/-- The value of `∑ K_i T ^ i m ^ (k - i)`. -/
def hom (m T : ℕ) (K : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun c _ ih k => Nat.add (Nat.mul c (Nat.pow m k))
    (Nat.mul T (ih (Nat.sub k 1)))) K

/-- The number of polynomials of the row which are not empty. -/
def count (l : List (List ℤ)) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun p _ ih w => List.rec 0 (fun _ w _ =>
    List.rec (ih w) (fun _ _ _ => Nat.add (ih w) 1) p) w) l

/-- The weighted sum of the norms of the given polynomials. -/
def rough (l : List (List ℤ)) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun p _ ih w => List.rec 0 (fun v w _ =>
    Nat.add (Nat.mul v (norm1 p)) (ih w)) w) l

/-- All coefficients of the shifted polynomials of a row, with weights. -/
def line (n : ℕ) (A H : ℤ) (m : ℕ) : List (List ℤ) → List ℕ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | [] :: l, _ :: w => line n A H m l w
  | (c :: p) :: l, v :: w => ((shift A H m (c :: p)).map (fun q =>
      ((v * m ^ (n - (p.length + 1)) : ℕ) : ℤ) * q) ++ List.replicate (n - (p.length + 1)) 0) ++
        line n A H m l w

theorem short_cons {n : ℕ} {p : List ℤ} {l : List (List ℤ)} (h : short n (p :: l) = true) :
    p.length ≤ n ∧ short n l = true := by
  have h' : (Nat.ble p.length n && short n l) = true := h
  rw [Bool.and_eq_true] at h'
  exact ⟨Nat.le_of_ble_eq_true h'.1, h'.2⟩

theorem line_length {n : ℕ} {A H : ℤ} {m : ℕ} : ∀ {l : List (List ℤ)} {w : List ℕ},
    short n l = true → (line n A H m l w).length = n * count l w
  | [], _, _ => by simp [line, count]
  | _ :: _, [], _ => by simp [line, count]
  | [] :: l, v :: w, h => line_length (l := l) (short_cons h).2
  | (c :: p) :: l, v :: w, h => by
    have h1 := (short_cons h).1
    have e : count ((c :: p) :: l) (v :: w) = count l w + 1 := rfl
    rw [List.length_cons] at h1
    rw [line, List.length_append, List.length_append, List.length_map, length_shift,
      List.length_replicate, line_length (short_cons h).2, e, List.length_cons, mul_add]
    omega

theorem norm1_line {n : ℕ} {A H : ℤ} {m : ℕ} : ∀ {l : List (List ℤ)} {w : List ℕ},
    norm1 (line n A H m l w) = rowSum n A H m l w
  | [], _ => rfl
  | _ :: _, [] => rfl
  | [] :: l, v :: w => by
    have e : rowSum n A H m ([] :: l) (v :: w) = m ^ (n - 0) * 0 * v + rowSum n A H m l w := rfl
    rw [line, norm1_line, e]; ring
  | (c :: p) :: l, v :: w => by
    have e : rowSum n A H m ((c :: p) :: l) (v :: w) = m ^ (n - (p.length + 1)) *
      norm1 (shift A H m (c :: p)) * v + rowSum n A H m l w := rfl
    rw [line, norm1_append, norm1_append, norm1_scale, norm1_zeros, norm1_line, e]; ring

theorem rowSum_le_rough {n : ℕ} {A H : ℤ} {m : ℕ} (hm : 0 < m) (h : A.natAbs + H.natAbs ≤ m) :
    ∀ {l : List (List ℤ)} {w : List ℕ}, short n l = true →
      rowSum n A H m l w ≤ m ^ n * rough l w
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | p :: l, v :: w, hs => by
    obtain ⟨h1, h2⟩ := short_cons hs
    have e : rowSum n A H m (p :: l) (v :: w) = m ^ (n - p.length) *
      norm1 (shift A H m p) * v + rowSum n A H m l w := rfl
    have e' : rough (p :: l) (v :: w) = v * norm1 p + rough l w := rfl
    have h3 := Nat.mul_le_mul_left (m ^ (n - p.length)) (norm1_shift hm h p)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h1] at h3
    have h4 := Nat.mul_le_mul_right v h3
    have h5 := rowSum_le_rough hm h (w := w) h2
    rw [e, e', mul_add]
    calc _ ≤ m ^ n * norm1 p * v + m ^ n * rough l w := Nat.add_le_add h4 h5
      _ = _ := by ring

theorem hom_cons (m T c : ℕ) (K : List ℕ) (k : ℕ) :
    hom m T (c :: K) k = c * m ^ k + T * hom m T K (k - 1) := rfl

theorem hom_head (m T : ℕ) (K : List ℕ) (k : ℕ) :
    hom m T K k = K.headD 0 * m ^ k + T * hom m T K.tail (k - 1) := by
  rcases K with _ | ⟨c, K⟩
  · simp [hom]
  · rfl

theorem hom_addTo (m T s : ℕ) (f : ℤ → ℕ) : ∀ (p : List ℤ) (K : List ℕ) (k : ℕ),
    hom m T (addTo s f p K) k = s * hom m T (p.map f) k + hom m T K k
  | [], K, k => by simp [addTo, hom]
  | c :: p, K, k => by
    have e : addTo s f (c :: p) K = (s * f c + K.headD 0) :: addTo s f p K.tail := rfl
    rw [e, hom_cons, hom_addTo m T s f p, List.map_cons, hom_cons, hom_head m T K k]; ring

theorem part_sub (c : ℤ) : (part true c : ℤ) - part false c = c := by
  have h1 : part true c = c.toNat := rfl
  have h2 : part false c = (-c).toNat := rfl
  rw [h1, h2]; omega

theorem hom_sub {A H : ℤ} {m T : ℕ} {u : ℤ} (hT : (T : ℤ) = A + H * u) : ∀ (p : List ℤ) (k : ℕ),
    p.length ≤ k + 1 → (hom m T (p.map (part true)) k : ℤ) - hom m T (p.map (part false)) k =
      m ^ (k + 1 - p.length) * ival u (shift A H m p)
  | [], k, _ => by simp [hom, shift, ival_nil]
  | c :: p, k, h => by
    rw [List.length_cons] at h
    rw [List.map_cons, List.map_cons, hom_cons, hom_cons, ival_shift, ← hT, List.length_cons]
    have h1 := part_sub c
    have h2 : m ^ (k + 1 - (p.length + 1)) * m ^ p.length = m ^ k := by
      rw [← pow_add]; congr 1; omega
    have h2' : (m : ℤ) ^ (k + 1 - (p.length + 1)) * m ^ p.length = m ^ k := by exact_mod_cast h2
    push_cast
    rcases k with _ | k
    · obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
      have e : shift A H m [] = [] := rfl
      simp only [List.map_nil, hom, e, ival_nil, List.length_nil, pow_zero]
      push_cast
      simp
      linear_combination h1
    · have ih := hom_sub (m := m) hT p k (by omega)
      have h3 : k + 1 + 1 - (p.length + 1) = k + 1 - p.length := by omega
      rw [h3] at h2'
      rw [Nat.add_sub_cancel]
      linear_combination (m : ℤ) ^ (k + 1) * h1 + T * ih - c * h2'

theorem pack_value {n : ℕ} {A H : ℤ} {m T : ℕ} {u : ℕ} (hn : 0 < n)
    (hT : (T : ℤ) = A + H * u) : ∀ {l : List (List ℤ)} {w : List ℕ} (s : ℕ), short n l = true →
    (hom m T (pack (u ^ n) (part true) l w s) (n - 1) : ℤ) -
      hom m T (pack (u ^ n) (part false) l w s) (n - 1) = s * ival u (line n A H m l w)
  | [], _, s, _ => by simp [pack, line, ival_nil]
  | _ :: _, [], s, _ => by simp [pack, line, ival_nil]
  | [] :: l, v :: w, s, h => pack_value hn hT (l := l) (w := w) s (short_cons h).2
  | (c :: p) :: l, v :: w, s, h => by
    obtain ⟨h1, h2⟩ := short_cons h
    have e (f : ℤ → ℕ) : pack (u ^ n) f ((c :: p) :: l) (v :: w) s =
      addTo (s * v) f (c :: p) (pack (u ^ n) f l w (s * u ^ n)) := rfl
    have h3 := hom_sub (m := m) hT (c :: p) (n - 1) (by omega)
    have h4 := pack_value (A := A) (m := m) hn hT (w := w) (s * u ^ n) h2
    rw [Nat.sub_add_cancel hn] at h3
    rw [List.length_cons] at h1 h3
    rw [e, e, hom_addTo, hom_addTo, line, ival_append, ival_append, ival_scale, ival_zeros,
      List.length_append, List.length_map, length_shift, List.length_replicate, List.length_cons,
      Nat.add_sub_cancel' h1]
    push_cast at h4 ⊢
    linear_combination (s : ℤ) * v * h3 + h4

/-- **The weighted row sum from one large number.** The digits have the width `W`, and the
coefficients are smaller than `2 ^ u`. -/
def quickRow (W u n : ℕ) (A H : ℤ) (m : ℕ) (l : List (List ℤ)) (w : List ℕ) : ℕ :=
  let T := Int.toNat (Int.add A (Int.mul H (Int.ofNat (Nat.pow 2 W))))
  let N := Nat.mul n (count l w)
  absSum W u N (Nat.sub (Nat.add
    (hom m T (pack (Nat.pow (Nat.pow 2 W) n) (part true) l w 1) (Nat.sub n 1))
    (Nat.mul (Nat.pow 2 u) (unit (Nat.pow 2 W) N)))
    (hom m T (pack (Nat.pow (Nat.pow 2 W) n) (part false) l w 1) (Nat.sub n 1)))

/-- The sizes for `quickRow`, which do not depend on the piece. -/
def rowOk (W u n m : ℕ) (l : List (List ℤ)) (w : List ℕ) : Bool :=
  and (short n l) (and (Nat.blt (Nat.mul (Nat.pow m n) (rough l w)) (Nat.pow 2 u))
    (Nat.blt (Nat.mul (Nat.mul n (count l w)) (Nat.pow 2 (Nat.add u 1)))
      (Nat.sub (Nat.pow 2 W) 1)))

theorem quickRow_eq {W u n : ℕ} {A H : ℤ} {m : ℕ} {l : List (List ℤ)} {w : List ℕ} (hn : 0 < n)
    (hu : u + 1 ≤ W) (hm : 0 < m) (hA : 0 ≤ A) (hH : 0 ≤ H) (h : A.natAbs + H.natAbs ≤ m)
    (hr : rowOk W u n m l w = true) : quickRow W u n A H m l w = rowSum n A H m l w := by
  rw [rowOk, Bool.and_eq_true, Bool.and_eq_true] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  replace h2 : m ^ n * rough l w < 2 ^ u := by simpa using h2
  replace h3 : n * count l w * 2 ^ (u + 1) < 2 ^ W - 1 := by simpa using h3
  set q := line n A H m l w with hq
  have hl : ∀ c ∈ q, c.natAbs < 2 ^ u := fun c hc =>
    ((le_norm1 hc).trans (norm1_line.le.trans (rowSum_le_rough hm h h1))).trans_lt h2
  have hN : q.length = n * count l w := line_length h1
  rw [← hN] at h3
  have hB : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  set T : ℕ := Int.toNat (A + H * ((2 ^ W : ℕ) : ℤ)) with hT0
  have hT : (T : ℤ) = A + H * ((2 ^ W : ℕ) : ℤ) := Int.toNat_of_nonneg (by positivity)
  have h4 := pack_value (m := m) hn hT (w := w) 1 h1
  have h5 := digits_ival (B := 2 ^ W) hl
  rw [← hq, Nat.cast_one, one_mul] at h4
  have e : quickRow W u n A H m l w = absSum W u (n * count l w)
      (hom m T (pack ((2 ^ W) ^ n) (part true) l w 1) (n - 1) +
        2 ^ u * unit (2 ^ W) (n * count l w) -
          hom m T (pack ((2 ^ W) ^ n) (part false) l w 1) (n - 1)) := rfl
  have e1 : hom m T (pack ((2 ^ W) ^ n) (part true) l w 1) (n - 1) +
      2 ^ u * unit (2 ^ W) (n * count l w) -
        hom m T (pack ((2 ^ W) ^ n) (part false) l w 1) (n - 1) =
          digits (2 ^ W) (digY u) q := by
    rw [← hN, unit_eq hB]
    refine Nat.sub_eq_of_eq_add ?_
    zify
    rw [h5]
    linear_combination h4
  rw [e, e1, ← hN, absSum_eq hl h3 hu, norm1_line]

/-! ### The test of the growth constant -/

/-- The sizes of all rows. -/
def rowsOk (W u n m : ℕ) (w : List ℕ) (G : List (List (List ℤ))) : Bool :=
  List.rec true (fun l _ ih => and (rowOk W u n m l w) ih) G

/-- `rowsBound` with the fast row sums. -/
def rowsQuick (W u n : ℕ) (A H : ℤ) (m s x y : ℕ) (w : List ℕ) (G : List (List (List ℤ))) :
    List ℕ → Bool :=
  List.rec (fun _ => true) (fun l _ ih v => List.rec true (fun a v _ => and
    (Nat.ble (Nat.mul y (quickRow W u n A H m l w)) (Nat.mul x (Nat.mul a s))) (ih v)) v) G

/-- `rateOne` with the fast row sums. -/
def quickOne (W u : ℕ) (A H : ℤ) (m δ x y : ℕ) (w : List ℕ) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and (and (Int.ble' 0 A) (Nat.ble (Nat.add A.natAbs H.natAbs) m))
    (and (Nat.ble δ (lead (shift A H m d)))
      (rowsQuick W u d.length A H m (lead (shift A H m d)) x y w G w))

/-- **The fast form of `rateAll`**, with digits of width `W` for coefficients below `2 ^ u`. -/
def quickRate (W u : ℕ) (A H : ℤ) (m δ x y : ℕ) (w : List ℕ) (d : List ℤ)
    (G : List (List (List ℤ))) (s : ℕ) : Bool :=
  and (and (and (Nat.ble (Nat.add u 1) W) (Nat.ble 1 m)) (and (Int.ble' 0 H) (Nat.ble 1 d.length)))
    (and (rowsOk W u d.length m w G) (Nat.rec true (fun k ih => and
      (quickOne W u (Int.add A (Int.mul H (Int.ofNat (Nat.add (Nat.mul 2 k) 1)))) H m δ x y w d G)
        ih) s))

theorem rowsBound_of_quick {W u n : ℕ} {A H : ℤ} {m s x y : ℕ} {w : List ℕ} (hn : 0 < n)
    (hu : u + 1 ≤ W) (hm : 0 < m) (hA : 0 ≤ A) (hH : 0 ≤ H) (h : A.natAbs + H.natAbs ≤ m) :
    ∀ {G : List (List (List ℤ))} {v : List ℕ}, rowsOk W u n m w G = true →
      rowsQuick W u n A H m s x y w G v = true → rowsBound n A H m s x y w G v = true
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | l :: G, a :: v, h1, h2 => by
    have h1' : (rowOk W u n m l w && rowsOk W u n m w G) = true := h1
    have h2' : (Nat.ble (y * quickRow W u n A H m l w) (x * (a * s)) &&
      rowsQuick W u n A H m s x y w G v) = true := h2
    rw [Bool.and_eq_true] at h1' h2'
    change ((short n l && Nat.ble (y * rowSum n A H m l w) (x * (a * s))) &&
      rowsBound n A H m s x y w G v) = true
    have h3 := h1'.1
    rw [rowOk, Bool.and_eq_true] at h3
    rw [← quickRow_eq hn hu hm hA hH h h1'.1, h3.1, h2'.1,
      rowsBound_of_quick hn hu hm hA hH h h1'.2 h2'.2]
    rfl

/-- **The fast test implies the test.** -/
theorem rateAll_of_quick {W u : ℕ} {A H : ℤ} {m δ x y : ℕ} {w : List ℕ} {d : List ℤ}
    {G : List (List (List ℤ))} {s : ℕ} (h : quickRate W u A H m δ x y w d G s = true) :
    rateAll A H m δ x y w d G s = true := by
  rw [quickRate, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨hu, hm⟩, hH, hn⟩, hG, hs⟩ := h
  replace hu : u + 1 ≤ W := Nat.le_of_ble_eq_true hu
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hn : 0 < d.length := Nat.le_of_ble_eq_true hn
  replace hH : 0 ≤ H := by simpa using hH
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs' : (quickOne W u (A + H * ((2 * s + 1 : ℕ) : ℤ)) H m δ x y w d G && _) = true := hs
    rw [Bool.and_eq_true] at hs'
    have h1 := hs'.1
    rw [quickOne, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    obtain ⟨⟨hA, h2⟩, h3, h4⟩ := h1
    replace hA : 0 ≤ A + H * ((2 * s + 1 : ℕ) : ℤ) := by simpa using hA
    have h5 := rowsBound_of_quick hn hu hm hA hH (Nat.le_of_ble_eq_true h2) hG h4
    change (rateOne (A + H * ((2 * s + 1 : ℕ) : ℤ)) H m δ x y w d G &&
      rateAll A H m δ x y w d G s) = true
    rw [ih hs'.2, rateOne, h3, h5]
    rfl

end

end QED.Quadrature.Residual

end
