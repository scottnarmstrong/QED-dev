/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndMatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lists of integers in a shifted variable

Products and sums of polynomials given by lists of integer coefficients, and the list `moved` of a
polynomial in `u = (A + H y) / m`, multiplied by a fixed power of `m`. `agreeMoved` and `agreePair`
compare packed polynomials in `y` with a system in `u` when the end point is not at `u = 0`.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open QED.Quadrature.Residual

noncomputable section

/-- The sum of two polynomials. -/
def addList : List ℤ → List ℤ → List ℤ :=
  List.rec (fun l => l) (fun a k ih l => List.rec (a :: k) (fun b l _ => Int.add a b :: ih l) l)

/-- The polynomial `l`, multiplied by the integer `c`. -/
def scaleList (c : ℤ) (l : List ℤ) : List ℤ := l.map (Int.mul c)

/-- The product of two polynomials. -/
def mulList (f l : List ℤ) : List ℤ :=
  List.rec [] (fun c _ ih => addList (scaleList c l) (0 :: ih)) f

/-- `m ^ n` times the polynomial `l` at `(A + H y) / m`, as a polynomial in `y`. -/
def moved (A H : ℤ) (m n : ℕ) (l : List ℤ) : List ℤ :=
  scaleList (Int.ofNat (Nat.pow m (Nat.sub n l.length))) (Residual.shift A H m l)

theorem lval_addList (t : ℝ) : ∀ k l : List ℤ, lval (addList k l) t = lval k t + lval l t
  | [], l => by simp [addList]
  | a :: k, [] => by simp [addList]
  | a :: k, b :: l => by
    have h : addList (a :: k) (b :: l) = (a + b) :: addList k l := rfl
    rw [h, lval_cons, lval_addList t k l, lval_cons, lval_cons]
    push_cast; ring

theorem lval_scaleList (c : ℤ) (t : ℝ) : ∀ l : List ℤ, lval (scaleList c l) t = c * lval l t
  | [] => by simp [scaleList]
  | a :: l => by
    have h : scaleList c (a :: l) = (c * a) :: scaleList c l := rfl
    rw [h, lval_cons, lval_scaleList c t l, lval_cons]
    push_cast; ring

theorem lval_mulList (l : List ℤ) (t : ℝ) : ∀ f : List ℤ,
    lval (mulList f l) t = lval f t * lval l t
  | [] => by simp [mulList]
  | c :: f => by
    have h : mulList (c :: f) l = addList (scaleList c l) (0 :: mulList f l) := rfl
    rw [h, lval_addList, lval_scaleList, lval_cons, lval_mulList l t f, lval_cons]
    push_cast; ring

/-- The value of the list in the shifted variable. -/
theorem lval_moved {A H : ℤ} {m n : ℕ} (hm : 0 < m) {l : List ℤ} (hl : l.length ≤ n) (y : ℝ) :
    m * lval (moved A H m n l) y = m ^ n * lval l ((A + H * y) / m) := by
  have h := lval_shift (A := A) (H := H) hm y l
  have e : ((Int.ofNat (Nat.pow m (Nat.sub n l.length)) : ℤ) : ℝ) = (m : ℝ) ^ (n - l.length) := by
    change (((m ^ (n - l.length) : ℕ) : ℤ) : ℝ) = _
    push_cast; rfl
  rw [moved, lval_scaleList, e, mul_left_comm, h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

/-! ### The comparison by one value

The coefficients are integers with a known bound, so that a polynomial vanishes if its value at
`2 ^ w` does. This needs no list of coefficients of the shifted polynomial. -/

/-- An integer, times a natural number. -/
def ofInt (c : ℤ) (k : ℕ) : Num :=
  ⟨Nat.mul (Int.toNat c) k, Nat.mul (Int.toNat (Int.neg c)) k, Nat.mul c.natAbs k⟩

/-- The value of a list. -/
def ofList (w : ℕ) (l : List ℤ) : Num :=
  List.rec zero (fun c _ ih => add (ofInt c 1) (Check.shift w 1 ih)) l

/-- The linear polynomial `A + H X`. -/
def line (w : ℕ) (A H : ℤ) : Num := add (ofInt A 1) (Check.shift w 1 (ofInt H 1))

/-- The value of `m ^ k` times the polynomial `l` at `(A + H X) / m`, where `Z` stands for
`A + H X`. -/
def homo (Z : Num) (m : ℕ) (l : List ℤ) : ℕ → Num :=
  List.rec (fun _ => zero) (fun c _ ih k =>
    add (ofInt c (Nat.pow m k)) (mul Z (ih (Nat.sub k 1)))) l

/-- The polynomial of a list. -/
def listPoly (l : List ℤ) : Polynomial ℤ :=
  List.rec 0 (fun c _ ih => Polynomial.C c + Polynomial.X * ih) l

/-- The polynomial of `homo`. -/
def homoPoly (A H : ℤ) (m : ℕ) (l : List ℤ) : ℕ → Polynomial ℤ :=
  List.rec (fun _ => 0) (fun c _ ih k => Polynomial.C (c * (m ^ k : ℕ)) +
    (Polynomial.C A + Polynomial.X * Polynomial.C H) * ih (k - 1)) l

theorem is_int {w : ℕ} (c : ℤ) (k : ℕ) : Is w (ofInt c k) (Polynomial.C (c * (k : ℤ))) := by
  constructor
  · rw [Polynomial.eval_C]
    change ((c.toNat * k : ℕ) : ℤ) - (((-c).toNat * k : ℕ) : ℤ) = _
    push_cast
    rw [← sub_mul]
    congr 1
    omega
  · have h := Bd.monomial (c * (k : ℤ)) 0
    rw [pow_zero, mul_one, Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h

theorem is_int_one {w : ℕ} (c : ℤ) : Is w (ofInt c 1) (Polynomial.C c) := by
  simpa using is_int (w := w) c 1

theorem is_list (w : ℕ) : ∀ l : List ℤ, Is w (ofList w l) (listPoly l)
  | [] => is_zero
  | c :: l => by
    have h := (is_int_one (w := w) c).add ((is_list w l).shift 1)
    rw [pow_one] at h
    exact h

theorem is_line (w : ℕ) (A H : ℤ) :
    Is w (line w A H) (Polynomial.C A + Polynomial.X * Polynomial.C H) := by
  have h := (is_int_one (w := w) A).add ((is_int_one (w := w) H).shift 1)
  rw [pow_one] at h
  exact h

theorem is_homo (w : ℕ) (A H : ℤ) (m : ℕ) : ∀ (l : List ℤ) (k : ℕ),
    Is w (homo (line w A H) m l k) (homoPoly A H m l k)
  | [], _ => is_zero
  | c :: l, k => (is_int c (m ^ k)).add ((is_line w A H).mul (is_homo w A H m l (k - 1)))

theorem aeval_listPoly (y : ℝ) : ∀ l : List ℤ, Polynomial.aeval y (listPoly l) = lval l y
  | [] => by simp [listPoly]
  | c :: l => by
    have h : listPoly (c :: l) = Polynomial.C c + Polynomial.X * listPoly l := rfl
    rw [h, map_add, map_mul, Polynomial.aeval_X, aeval_listPoly y l, lval_cons]
    simp

theorem aeval_homoPoly {A H : ℤ} {m : ℕ} (hm : 0 < m) (y : ℝ) : ∀ (l : List ℤ) (k : ℕ),
    l.length ≤ k → Polynomial.aeval y (homoPoly A H m l k) = m ^ k * lval l ((A + H * y) / m)
  | [], _, _ => by simp [homoPoly]
  | c :: l, 0, hk => absurd hk (by simp)
  | c :: l, k + 1, hk => by
    have h : homoPoly A H m (c :: l) (k + 1) = Polynomial.C (c * (m ^ (k + 1) : ℕ)) +
      (Polynomial.C A + Polynomial.X * Polynomial.C H) * homoPoly A H m l k := rfl
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have h' := aeval_homoPoly (A := A) (H := H) hm y l k (by simpa using hk)
    have e (z : ℤ) : Polynomial.aeval y (Polynomial.C z) = (z : ℝ) := by
      rw [Polynomial.aeval_C]; simp
    rw [h, lval_cons, map_add, map_mul (Polynomial.aeval y), map_add,
      map_mul (Polynomial.aeval y), Polynomial.aeval_X, h', e, e, e]
    push_cast
    field_simp
    ring

/-- A polynomial vanishes if the test says so. -/
theorem eq_of_entry {w : ℕ} {x x' : Num} {r r' : Polynomial ℤ} (h : Is w x r) (h' : Is w x' r')
    (ht : entry w 0 1 0 (add x (neg x')) = true) : r = r' := by
  have h₀ : r + -r' = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    exact (entry_sound (h.add h'.neg) ht k).2 (Or.inr (by simp))
  linear_combination h₀

/-- The comparison of a packed polynomial in `y` with a polynomial `l` in `u = (A + H y) / m`,
multiplied by the polynomial `f` in `y`. -/
def agreeMoved (w a g v : ℕ) (A H : ℤ) (m n : ℕ) (f : List ℤ) (c : Code) (l : List ℤ) (q : ℕ) :
    Bool :=
  and (Nat.ble l.length n) (entry w 0 1 0
    (add (scale v (mul (ofList w f) (homo (line w A H) m l n)))
      (neg (scale g (Check.shift w q (ofCode a w c))))))

/-- **Equal values, in the shifted variable.** -/
theorem agreeMoved_eval {w a g v : ℕ} {A H : ℤ} {m n : ℕ} {f : List ℤ} {c : Code} {l : List ℤ}
    {q : ℕ} (hm : 0 < m) (hw : 0 < w) (h : agreeMoved w a g v A H m n f c l q = true) (y : ℝ) :
    (v : ℝ) * (lval f y * (m ^ n * lval l ((A + H * y) / m))) =
      g * (y ^ q * Polynomial.aeval y (poly a c)) := by
  rw [agreeMoved, Bool.and_eq_true] at h
  have h₁ := congrArg (Polynomial.aeval y) (eq_of_entry
    (((is_list w f).mul (is_homo w A H m l n)).scale v) (((is_code hw a c).shift q).scale g) h.2)
  simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, aeval_listPoly,
    aeval_homoPoly hm y l n (Nat.le_of_ble_eq_true h.1)] at h₁
  simpa using h₁

/-- The comparison of a packed polynomial in `y` with `K l + T l'`, for two polynomials `l`, `l'`
in `u = (A + H y) / m` and a polynomial `T` in `y`, multiplied by the polynomial `f` in `y`. -/
def agreePair (w a g v K : ℕ) (A H : ℤ) (m n : ℕ) (f T : List ℤ) (c : Code) (l l' : List ℤ) :
    Bool :=
  and (and (Nat.ble l.length n) (Nat.ble l'.length n)) (entry w 0 1 0
    (add (scale v (mul (ofList w f) (add (scale K (homo (line w A H) m l n))
      (mul (ofList w T) (homo (line w A H) m l' n))))) (neg (scale g (ofCode a w c)))))

theorem agreePair_eval {w a g v K : ℕ} {A H : ℤ} {m n : ℕ} {f T : List ℤ} {c : Code}
    {l l' : List ℤ} (hm : 0 < m) (hw : 0 < w)
    (h : agreePair w a g v K A H m n f T c l l' = true) (y : ℝ) :
    (v : ℝ) * (lval f y * (K * (m ^ n * lval l ((A + H * y) / m)) +
      lval T y * (m ^ n * lval l' ((A + H * y) / m)))) = g * Polynomial.aeval y (poly a c) := by
  rw [agreePair, Bool.and_eq_true, Bool.and_eq_true] at h
  have h₁ := congrArg (Polynomial.aeval y) (eq_of_entry
    (((is_list w f).mul (((is_homo w A H m l n).scale K).add
      ((is_list w T).mul (is_homo w A H m l' n)))).scale v) ((is_code hw a c).scale g) h.2)
  simp only [map_mul, map_add, Polynomial.aeval_C, aeval_listPoly,
    aeval_homoPoly hm y l n (Nat.le_of_ble_eq_true h.1.1),
    aeval_homoPoly hm y l' n (Nat.le_of_ble_eq_true h.1.2)] at h₁
  simpa using h₁

/-- The entries `M x ^ k / k` for `k = 1, ..., n`, as integers, for `x = y / m` and with the
factor `m ^ n`: the Taylor polynomial of `-log (1 - x)`. -/
def logList (M m n : ℕ) : List ℤ :=
  0 :: (List.range n).map fun k => Int.ofNat (M / (k + 1) * m ^ (n - (k + 1)))

theorem lval_map_range (F : ℕ → ℤ) (t : ℝ) : ∀ n s : ℕ,
    lval ((List.range' s n).map F) t = ∑ k ∈ Finset.range n, (F (s + k) : ℝ) * t ^ k
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, lval_cons, lval_map_range F t n (s + 1),
      Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [pow_zero, mul_one, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show s + 1 + k = s + (k + 1) by ring, pow_succ]; ring

theorem lval_logList {M m n : ℕ} (hm : 0 < m) (hM : ∀ k < n, (k + 1) ∣ M) (y : ℝ) :
    lval (logList M m n) y =
      M * m ^ n * ∑ k ∈ Finset.range n, (y / m) ^ (k + 1) / (k + 1) := by
  rw [logList, lval_cons, List.range_eq_range', lval_map_range, Finset.mul_sum, Finset.mul_sum,
    Int.cast_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hk₀ : (k + 1 : ℝ) ≠ 0 := by positivity
  have e : (m : ℝ) ^ n = m ^ (n - (k + 1)) * m ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  have e' : ((Int.ofNat (M / (0 + k + 1) * m ^ (n - (0 + k + 1))) : ℤ) : ℝ) =
      M / (k + 1) * m ^ (n - (k + 1)) := by
    rw [zero_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_div (hM k hk') (by exact_mod_cast hk₀)]
    push_cast; rfl
  rw [e', e, div_pow]
  field_simp
  ring

end
end QED.Quadrature.RegularEnd.Check
end
