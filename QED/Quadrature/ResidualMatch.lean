/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A fast test that packed coefficients are those of a system on a panel

`matchAll` compares the packed coefficients of a system with the shifted lists of the system, one
coefficient at a time. Here every polynomial is evaluated once at `X = 2 ^ w`: the shifted list
becomes one sum of products with a table of numbers which is the same for all lists. If the
coefficients are smaller than `2 ^ w`, equal values give equal coefficients, so that the fast test
`matchFast` implies `matchAll`. `fastRows` and `fastCode` form the packed coefficients in the
same way.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset

noncomputable section

namespace Match

/-- The numbers `z ^ (i + j) * m ^ (n - 1 - j)` for `j < n`. -/
def table (z m n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun k ih i => Nat.mul (Nat.pow z i) (Nat.pow m k) :: ih (Nat.add i 1)) n

/-- The sum of the products of the positive parts of `l` with the entries of the table. -/
def dotPos (l : List ℤ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun c _ ih P => List.rec 0
    (fun p P _ => Nat.add (Nat.mul (Int.toNat c) p) (ih P)) P) l

/-- The sum of the products of the negative parts of `l` with the entries of the table. -/
def dotNeg (l : List ℤ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun c _ ih P => List.rec 0
    (fun p P _ => Nat.add (Nat.mul (Int.toNat (Int.neg c)) p) (ih P)) P) l

/-- The test of one polynomial, with the factor `v`, the table `P` and the bound `B`. -/
def one (b g w v B : ℕ) (P : List ℕ) (c : Code) (l : List ℤ) : Bool :=
  and (and (Nat.beq c.len l.length) (Nat.ble (norm1 l) B))
    (Nat.beq (Nat.add (Nat.mul g (up b w c)) (Nat.mul v (dotNeg l P)))
      (Nat.add (Nat.mul g (dn b w c)) (Nat.mul v (dotPos l P))))

/-- The tests of the entries of one row. -/
def row (b g w v B n : ℕ) (P : List ℕ) (c : List Code) (l : List (List ℤ)) : Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun c _ ih l => List.rec false (fun p l _ => and (and (Nat.ble p.length n)
      (one b g w v B P c p)) (ih l)) l) c l

/-- The tests of all rows. -/
def rows (b g w v B n : ℕ) (P : List ℕ) (R : List Row) (G : List (List (List ℤ))) : Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun r _ ih G => List.rec false (fun l G _ => and (row b g w v B n P r.terms l) (ih G)) G) R G

/-- The value of the variable of the system at `X = 2 ^ w`. -/
def point (A H w : ℕ) : ℕ := Nat.add A (Nat.shiftLeft H w)

/-- The test of the sizes. -/
def side (b g A H m w B n : ℕ) : Bool :=
  and (and (Nat.ble 1 m) (Nat.ble 1 w)) (Nat.ble (Nat.add (Nat.add (Nat.mul g (Nat.pow 2 b))
    (Nat.mul (Nat.mul (Nat.add H m) B) (Nat.pow (Nat.add (Nat.add A H) m) n))) 1) (Nat.pow 2 w))

/-- The packed polynomial with the coefficients `v / g` times those of the shifted list: the value
of the shifted list at `X = 2 ^ b` is the packed number up to the offset of the digits. The table
belongs to `w = b`. This function carries no statement; `one` tests its output. -/
def pack (b g v : ℕ) (P : List ℕ) (l : List ℤ) : Code :=
  ⟨l.length, Nat.div (Nat.sub (Nat.add (Nat.mul v (dotPos l P))
    (Nat.mul g (Nat.mul (half b) (ones b l.length)))) (Nat.mul v (dotNeg l P))) g⟩

/-- One row of packed polynomials. -/
def packRow (b g v : ℕ) (P : List ℕ) (l : List (List ℤ)) : List Code :=
  List.rec [] (fun p _ ih => pack b g v P p :: ih) l

/-- All rows, with the exponents `e` of the bounds of the residuals. -/
def packRows (b g v : ℕ) (P : List ℕ) (G : List (List (List ℤ))) (e : List ℕ) : List Row :=
  List.rec (fun _ => []) (fun l _ ih e => List.rec []
    (fun k e _ => ⟨k, nil, packRow b g v P l⟩ :: ih e) e) G e

/-! ### Soundness -/

/-- The polynomial with the coefficients `l`. -/
def lpoly (l : List ℤ) : ℤ[X] := l.foldr (fun c s => C c + X * s) 0

@[simp] theorem lpoly_nil : lpoly [] = 0 := rfl
@[simp] theorem lpoly_cons (c : ℤ) (l : List ℤ) : lpoly (c :: l) = C c + X * lpoly l := rfl

theorem coeff_lpoly : ∀ (l : List ℤ) (k : ℕ), (lpoly l).coeff k = l.getD k 0
  | [], k => by simp
  | c :: l, 0 => by simp
  | c :: l, k + 1 => by
    rw [lpoly_cons, coeff_add, coeff_X_mul, coeff_lpoly l k, coeff_C_succ, zero_add,
      List.getD_cons_succ]

theorem abs_coeff_le : ∀ (l : List ℤ) (k : ℕ), |(lpoly l).coeff k| ≤ norm1 l
  | [], k => by simp [norm1]
  | c :: l, k => by
    have h : norm1 (c :: l) = c.natAbs + norm1 l := rfl
    rw [h]; push_cast
    rcases k with _ | k
    · simp
    · rw [lpoly_cons, coeff_add, coeff_X_mul, coeff_C_succ, zero_add]
      exact (abs_coeff_le l k).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem lpoly_step (A H : ℤ) : ∀ (l : List ℤ) (c : ℤ),
    lpoly (step A H l c) = C c + (C A + C H * X) * lpoly l
  | [], c => by simp [step]
  | a :: l, c => by
    have h : step A H (a :: l) c = (c + A * a) :: step A H l (H * a) := rfl
    rw [h, lpoly_cons, lpoly_step A H l, lpoly_cons]
    simp only [C_add, C_mul]; ring

theorem length_step (A H : ℤ) : ∀ (l : List ℤ) (c : ℤ), (step A H l c).length = l.length + 1
  | [], _ => rfl
  | a :: l, c => by
    have h : step A H (a :: l) c = (c + A * a) :: step A H l (H * a) := rfl
    rw [h, List.length_cons, length_step A H l, List.length_cons]

theorem shift_cons (A H : ℤ) (m : ℕ) (c : ℤ) (l : List ℤ) :
    shift A H m (c :: l) = step A H (shift A H m l) (c * (m ^ l.length : ℕ)) := rfl

theorem length_shift (A H : ℤ) (m : ℕ) : ∀ l : List ℤ, (shift A H m l).length = l.length
  | [] => rfl
  | c :: l => by rw [shift_cons, length_step, length_shift A H m l, List.length_cons]

theorem norm_step (A H : ℕ) : ∀ (l : List ℤ) (c : ℤ),
    norm1 (step A H l c) ≤ c.natAbs + (A + H) * norm1 l
  | [], c => by simp [step, norm1]
  | a :: l, c => by
    have h : norm1 (step A H (a :: l) c) = (c + A * a).natAbs + norm1 (step A H l (H * a)) := rfl
    have h' : norm1 (a :: l) = a.natAbs + norm1 l := rfl
    have h1 := norm_step A H l (H * a)
    have h2 := Int.natAbs_add_le c (A * a)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
    rw [h, h']
    linarith [mul_add (A + H) a.natAbs (norm1 l), add_mul A H a.natAbs]

/-- The coefficients of a shifted list. -/
theorem norm_shift (A H : ℕ) {m : ℕ} (hm : 1 ≤ m) : ∀ l : List ℤ,
    norm1 (shift A H m l) ≤ norm1 l * (A + H + m) ^ l.length
  | [] => by simp [shift, norm1]
  | c :: l => by
    have h := norm_step A H (shift A H m l) (c * (m ^ l.length : ℕ))
    have h' : norm1 (c :: l) = c.natAbs + norm1 l := rfl
    have ih := norm_shift A H hm l
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [shift_cons, h', List.length_cons]
    set M := A + H + m with hM
    have h1 : m ^ l.length ≤ M ^ (l.length + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc _ ≤ c.natAbs * m ^ l.length + (A + H) * norm1 (shift A H m l) := h
      _ ≤ c.natAbs * M ^ (l.length + 1) + M * (norm1 l * M ^ l.length) :=
        add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul (by omega) ih)
      _ = _ := by ring

/-- The value of a shifted list, from the table. -/
theorem dot_eq (A H m w : ℕ) : ∀ (l : List ℤ) (k i : ℕ), l.length ≤ k →
    (dotPos l (table (point A H w) m k i) : ℤ) - dotNeg l (table (point A H w) m k i) =
      (point A H w : ℤ) ^ i * (m ^ (k - l.length) * (lpoly (shift A H m l)).eval (2 ^ w))
  | [], k, i, _ => by simp [dotPos, dotNeg, shift]
  | c :: l, 0, i, h => absurd h (by simp)
  | c :: l, k + 1, i, h => by
    have hk : l.length ≤ k := by simpa using h
    have ih := dot_eq A H m w l k (i + 1) hk
    set z := point A H w with hz
    have hz' : (z : ℤ) = A + H * 2 ^ w := by
      have : z = A + H * 2 ^ w := congrArg (A + ·) (Nat.shiftLeft_eq H w)
      rw [this]; push_cast; ring
    have h1 : dotPos (c :: l) (table z m (k + 1) i) =
        c.toNat * (z ^ i * m ^ k) + dotPos l (table z m k (i + 1)) := rfl
    have h2 : dotNeg (c :: l) (table z m (k + 1) i) =
        (-c).toNat * (z ^ i * m ^ k) + dotNeg l (table z m k (i + 1)) := rfl
    have h3 : (c.toNat : ℤ) - (-c).toNat = c := Int.toNat_sub_toNat_neg c
    have h4 : (m : ℤ) ^ k = m ^ (k - l.length) * m ^ l.length := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [h1, h2, shift_cons, lpoly_step, List.length_cons, Nat.add_sub_add_right]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [← hz']
    push_cast
    rw [h4]
    rw [pow_succ] at ih
    linear_combination ih + (z : ℤ) ^ i * (m ^ (k - l.length) * m ^ l.length) * h3

theorem getD_coefs (b X : ℕ) : ∀ n i k : ℕ, (coefs b X n i).getD k 0 =
    if k < n then (digit b X (i + k) : ℤ) - half b else 0
  | 0, i, k => by simp [coefs]
  | n + 1, i, k => by
    have h : coefs b X (n + 1) i =
        Int.subNatNat (digit b X i) (half b) :: coefs b X n (i + 1) := rfl
    rw [h]
    rcases k with _ | k
    · simp [Int.subNatNat_eq_coe]
    · rw [List.getD_cons_succ, getD_coefs b X n (i + 1) k]
      simp only [Nat.add_lt_add_iff_right]
      rw [show i + 1 + k = i + (k + 1) by ring]

theorem length_coefs (b X : ℕ) : ∀ n i : ℕ, (coefs b X n i).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_coefs b X n (i + 1))

theorem prop_intro (g : ℕ) (u : ℤ) : ∀ l' l : List ℤ, l'.length = l.length →
    (∀ k, (g : ℤ) * l'.getD k 0 = u * l.getD k 0) → prop g u l' l = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: l', c :: l, h, hk => by
    have e : prop g u (a :: l') (c :: l) = (Int.beq' (g * a) (u * c) && prop g u l' l) := rfl
    have h0 : (g : ℤ) * a = u * c := by simpa using hk 0
    rw [e, Bool.and_eq_true]
    refine ⟨by simpa using h0, prop_intro g u l' l (by simpa using h) fun k => ?_⟩
    simpa using hk (k + 1)

/-- **One polynomial.** Equal values at `2 ^ w` give equal coefficients. -/
theorem one_sound {b g w v B n A H m : ℕ} {c : Code} {l : List ℤ} (hw : 0 < w) (hm : 1 ≤ m)
    (hs : g * 2 ^ b + v * B * (A + H + m) ^ n < 2 ^ w) (hl : l.length ≤ n)
    (h : one b g w v B (table (point A H w) m n 0) c l = true) :
    matchOne b g ((v : ℤ) * (m ^ (n - l.length) : ℕ)) A H m c l = true := by
  simp only [one, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  replace h1 : c.len = l.length := Nat.eq_of_beq_eq_true h1
  replace h2 : norm1 l ≤ B := Nat.le_of_ble_eq_true h2
  replace h3 : g * up b w c + v * dotNeg l (table (point A H w) m n 0) =
    g * dn b w c + v * dotPos l (table (point A H w) m n 0) := Nat.eq_of_beq_eq_true h3
  have h4 := dot_eq A H m w l n 0 hl
  have h5 := value hw b c
  set u : ℤ := (v : ℤ) * (m ^ (n - l.length) : ℕ) with hu
  set r : ℤ[X] := C (g : ℤ) * poly b c - C u * lpoly (shift A H m l) with hr
  have hv : r.eval (2 ^ w) = 0 := by
    have h3' : (g : ℤ) * up b w c + v * dotNeg l (table (point A H w) m n 0) =
      g * dn b w c + v * dotPos l (table (point A H w) m n 0) := by exact_mod_cast h3
    rw [hr, eval_sub, eval_mul, eval_mul, eval_C, eval_C, ← h5, hu]
    push_cast
    rw [pow_zero, one_mul] at h4
    linear_combination h3' + (v : ℤ) * h4
  have hb : ∀ k, |r.coeff k| < 2 ^ w := by
    intro k
    have e1 := coeff_poly_le b c k
    have e2 := abs_coeff_le (shift A H m l) k
    have e3 : m ^ (n - l.length) * norm1 (shift A H m l) ≤ B * (A + H + m) ^ n := by
      calc _ ≤ (A + H + m) ^ (n - l.length) * (B * (A + H + m) ^ l.length) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
              ((norm_shift A H hm l).trans (Nat.mul_le_mul_right _ h2))
        _ = B * ((A + H + m) ^ (n - l.length) * (A + H + m) ^ l.length) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hl]
    have e4 : |u * (lpoly (shift A H m l)).coeff k| ≤ (v * B * (A + H + m) ^ n : ℕ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u)]
      refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans ?_
      rw [hu]
      have := Nat.mul_le_mul_left v e3
      rw [← mul_assoc, ← mul_assoc] at this
      exact_mod_cast this
    have e5 : |(g : ℤ) * (poly b c).coeff k| ≤ (g * 2 ^ b : ℕ) := by
      rw [abs_mul, Nat.abs_cast]
      push_cast
      exact mul_le_mul_of_nonneg_left e1 (by positivity)
    rw [hr, coeff_sub, coeff_C_mul, coeff_C_mul]
    refine (abs_sub _ _).trans_lt ((add_le_add e5 e4).trans_lt ?_)
    exact_mod_cast hs
  have h0 := eq_zero_of_eval hb hv
  refine prop_intro g u _ _ ?_ fun k => ?_
  · rw [length_coefs, length_shift, h1]
  · have h6 := congrArg (fun p : ℤ[X] => p.coeff k) h0
    simp only [hr, coeff_sub, coeff_C_mul, coeff_zero, coeff_lpoly, coeff_poly] at h6
    rw [getD_coefs, zero_add]
    exact sub_eq_zero.mp h6

theorem row_sound {b g w B n A H m : ℕ} (hw : 0 < w) (hm : 1 ≤ m)
    (hs : g * 2 ^ b + H * B * (A + H + m) ^ n < 2 ^ w) : ∀ (c : List Code) (l : List (List ℤ)),
    row b g w H B n (table (point A H w) m n 0) c l = true → matchRow b g n A H m c l = true
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (show false = true from h) (by simp)
  | _ :: _, [], h => absurd (show false = true from h) (by simp)
  | c :: cs, l :: ls, h => by
    have h' : ((Nat.ble l.length n && one b g w H B (table (point A H w) m n 0) c l) &&
      row b g w H B n (table (point A H w) m n 0) cs ls) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have e : matchRow b g n A H m (c :: cs) (l :: ls) = ((Nat.ble l.length n &&
      matchOne b g ((H : ℤ) * (m ^ (n - l.length) : ℕ)) A H m c l) &&
        matchRow b g n A H m cs ls) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h'.1.1, one_sound hw hm hs (Nat.le_of_ble_eq_true h'.1.1) h'.1.2⟩,
      row_sound hw hm hs cs ls h'.2⟩

theorem rows_sound {b g w B n A H m : ℕ} (hw : 0 < w) (hm : 1 ≤ m)
    (hs : g * 2 ^ b + H * B * (A + H + m) ^ n < 2 ^ w) : ∀ (R : List Row)
    (G : List (List (List ℤ))), rows b g w H B n (table (point A H w) m n 0) R G = true →
      matchRows b g n A H m R G = true
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (show false = true from h) (by simp)
  | _ :: _, [], h => absurd (show false = true from h) (by simp)
  | r :: R, l :: G, h => by
    have h' : (row b g w H B n (table (point A H w) m n 0) r.terms l &&
      rows b g w H B n (table (point A H w) m n 0) R G) = true := h
    rw [Bool.and_eq_true] at h'
    have e : matchRows b g n A H m (r :: R) (l :: G) =
      (matchRow b g n A H m r.terms l && matchRows b g n A H m R G) := rfl
    rw [e, Bool.and_eq_true]
    exact ⟨row_sound hw hm hs _ _ h'.1, rows_sound hw hm hs R G h'.2⟩

end Match

/-- The system on the panel `(A + H X) / m` in packed form, for the common length `n`. It takes one
sum of products for each polynomial. -/
def fastRows (b g n A H m : ℕ) (G : List (List (List ℤ))) (e : List ℕ) : List Row :=
  Match.packRows b g H (Match.table (Match.point A H b) m n 0) G e

/-- The denominator `d` on the panel `(A + H X) / m` in packed form. -/
def fastCode (b g A H m : ℕ) (d : List ℤ) : Code :=
  Match.pack b g m (Match.table (Match.point A H b) m d.length 0) d

/-- **The fast test of the packed system.** All polynomials are compared by their values at
`X = 2 ^ w`; `B` bounds the sums of the absolute values of the coefficients of the lists. -/
def matchFast (b g A H m w B : ℕ) (D : Code) (R : List Row) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and (Match.side b g A H m w B d.length)
    (and (Match.one b g w m B (Match.table (Match.point A H w) m d.length 0) D d)
      (Match.rows b g w H B d.length (Match.table (Match.point A H w) m d.length 0) R G))

/-- **The fast test implies the test of all coefficients.** -/
theorem matchFast_sound {b g A H m w B : ℕ} {A' H' : ℤ} {D : Code} {R : List Row} {d : List ℤ}
    {G : List (List (List ℤ))} (hA : A' = A) (hH : H' = H)
    (h : matchFast b g A H m w B D R d G = true) : matchAll b g A' H' m D R d G = true := by
  subst hA hH
  simp only [matchFast, Match.side, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, hw⟩, h1⟩, h2, h3⟩ := h
  replace hw : 0 < w := Nat.le_of_ble_eq_true hw
  have hm : 1 ≤ m := Nat.le_of_ble_eq_true h0
  replace h1 : g * 2 ^ b + (H + m) * B * (A + H + m) ^ d.length + 1 ≤ 2 ^ w :=
    Nat.le_of_ble_eq_true h1
  have hB : ∀ v ≤ H + m, g * 2 ^ b + v * B * (A + H + m) ^ d.length < 2 ^ w := fun v hv => by
    have := Nat.mul_le_mul_right ((A + H + m) ^ d.length) (Nat.mul_le_mul_right B hv)
    omega
  rw [matchAll, Bool.and_eq_true]
  refine ⟨?_, Match.rows_sound hw hm (hB H (by omega)) R G h3⟩
  have h4 := Match.one_sound hw hm (hB m (by omega)) le_rfl h2
  rwa [Nat.sub_self, pow_zero, Nat.cast_one, mul_one] at h4

end

end QED.Quadrature.Residual

end
