/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualCode
public import QED.Quadrature.ResidualCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Values of integer polynomials at a power of two, with a bound

A polynomial with integer coefficients is represented by its value at `2 ^ w`, written as a
difference of two natural numbers, together with a bound of its norm as a multiplication operator.
Sums, products and scalar products of rows are computed with natural numbers only, so that a test
can be carried out by the kernel. `entry` bounds the coefficients of such a polynomial and tests
that the lowest ones vanish.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual

/-- The value `p - n` of a polynomial at `2 ^ w`, with the bound `m`. -/
structure Num where
  p : ℕ
  n : ℕ
  m : ℕ

/-- A monomial `(p - n) X ^ d`. -/
structure Mono where
  d : ℕ
  p : ℕ
  n : ℕ

noncomputable section

/-- Zero. -/
def zero : Num := ⟨0, 0, 0⟩
/-- The sum. -/
def add (x y : Num) : Num := ⟨Nat.add x.p y.p, Nat.add x.n y.n, Nat.add x.m y.m⟩
/-- The negative. -/
def neg (x : Num) : Num := ⟨x.n, x.p, x.m⟩
/-- The product. -/
def mul (x y : Num) : Num :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p),
    Nat.mul x.m y.m⟩
/-- The product with a natural number. -/
def scale (c : ℕ) (x : Num) : Num := ⟨Nat.mul c x.p, Nat.mul c x.n, Nat.mul c x.m⟩
/-- The product with `X ^ d`. -/
def shift (w d : ℕ) (x : Num) : Num :=
  ⟨Nat.shiftLeft x.p (Nat.mul w d), Nat.shiftLeft x.n (Nat.mul w d), x.m⟩
/-- A packed polynomial. -/
def ofCode (a w : ℕ) (c : Code) : Num := ⟨up a w c, dn a w c, Nat.mul c.len (Nat.pow 2 a)⟩
/-- The polynomial `X p'` for a packed polynomial `p`. -/
def ofSlope (a w : ℕ) (c : Code) : Num :=
  ⟨upS a w c, dnS a w c, Nat.mul c.len (Nat.mul c.len (Nat.pow 2 a))⟩
/-- A monomial. -/
def ofMono (w : ℕ) (t : Mono) : Num := shift w t.d ⟨t.p, t.n, Nat.add t.p t.n⟩

/-- The scalar product of two rows; products with a factor zero are left out. -/
def dot {α β : Type} (f : α → Num) (g : β → Num) (x : List α) (y : List β) : Num :=
  List.rec (fun _ => zero) (fun x _ ih y => List.rec zero (fun y ys _ =>
    Nat.rec (ih ys) (fun _ _ => add (mul (f x) (g y)) (ih ys)) (Nat.mul (f x).m (g y).m)) y) x y

/-- The entry `i` of a list. -/
def nth {α : Type} (z : α) (l : List α) (i : ℕ) : α :=
  List.rec (fun _ => z) (fun x _ ih i => Nat.rec x (fun i _ => ih i) i) l i

/-- The list `f i, f (i + 1), ...` with `n` entries. -/
def tab {α : Type} (f : ℕ → α) (n i : ℕ) : List α :=
  Nat.rec (fun _ => []) (fun _ ih i => f i :: ih (Nat.succ i)) n i

/-- The sum of `f i` for `i < n`. -/
def natSum (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => Nat.add s (f i)) n

/-- The bound which belongs to an entry `t` of a table: zero, or `N 2 ^ (t - 1)`. -/
def bound (N t : ℕ) : ℕ := Nat.rec 0 (fun t _ => Nat.mul N (Nat.pow 2 t)) t

/-- **The test of one polynomial**: the coefficients with indices from `q` to `q + N - 1` are at
most `2 ^ (t - 1)`, and the others vanish. For `t = 0` the polynomial vanishes. -/
def entry (w q N t : ℕ) (x : Num) : Bool :=
  Nat.rec (and (Nat.ble (Nat.add x.m 2) (Nat.pow 2 w)) (test w q 0 0 x.p x.n))
    (fun t _ => and (Nat.ble (Nat.add x.m (Nat.pow 2 (Nat.add t 1))) (Nat.pow 2 w))
      (test w q N t x.p x.n)) t

/-- The test of `f i` for `lo ≤ i < lo + n`. -/
def all (f : ℕ → Bool) (lo n : ℕ) : Bool :=
  Nat.rec true (fun i ih => and (f (Nat.add lo i)) ih) n

/-- The `j`-th column of a matrix given by its rows. -/
def col {α : Type} (z : α) (S : List (List α)) (j : ℕ) : List α :=
  List.rec [] (fun r _ ih => nth z r j :: ih) S

/-! ### Soundness -/

/-- The multiplication with `r` is bounded by `m` in the maximum norm of the coefficients. -/
def Bd (r : ℤ[X]) (m : ℕ) : Prop :=
  ∀ (q : ℤ[X]) (M : ℤ), (∀ k, |q.coeff k| ≤ M) → ∀ k, |(r * q).coeff k| ≤ m * M

/-- The number `x` represents the polynomial `r`. -/
def Is (w : ℕ) (x : Num) (r : ℤ[X]) : Prop :=
  (x.p : ℤ) - x.n = r.eval (2 ^ w) ∧ Bd r x.m

theorem Bd.coeff {r : ℤ[X]} {m : ℕ} (h : Bd r m) (k : ℕ) : |r.coeff k| ≤ m := by
  have := h 1 1 (fun k => by rw [coeff_one]; split_ifs <;> simp) k
  simpa using this

theorem Bd.zero : Bd 0 0 := fun q M _ k => by simp

theorem Bd.add {r s : ℤ[X]} {m n : ℕ} (h : Bd r m) (h' : Bd s n) : Bd (r + s) (m + n) := by
  intro q M hq k
  rw [add_mul, coeff_add]
  push_cast
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h q M hq k) (h' q M hq k))

theorem Bd.neg {r : ℤ[X]} {m : ℕ} (h : Bd r m) : Bd (-r) m := fun q M hq k => by
  rw [neg_mul, coeff_neg, abs_neg]; exact h q M hq k

theorem Bd.mul {r s : ℤ[X]} {m n : ℕ} (h : Bd r m) (h' : Bd s n) : Bd (r * s) (m * n) := by
  intro q M hq k
  rw [mul_assoc]
  push_cast
  rw [mul_assoc]
  exact h _ _ (h' q M hq) k

theorem Bd.mono {r : ℤ[X]} {m n : ℕ} (h : Bd r m) (hm : m ≤ n) : Bd r n := fun q M hq k =>
  (h q M hq k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
    ((abs_nonneg _).trans (hq 0)))

theorem Bd.sum {ι : Type*} {s : Finset ι} {r : ι → ℤ[X]} {m : ι → ℕ} (h : ∀ i ∈ s, Bd (r i) (m i)) :
    Bd (∑ i ∈ s, r i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Bd.monomial (c : ℤ) (d : ℕ) : Bd (C c * X ^ d) c.natAbs := by
  intro q M hq k
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul, Int.natCast_natAbs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  split_ifs
  · exact hq _
  · simpa using (abs_nonneg _).trans (hq 0)

theorem Bd.poly (a : ℕ) (c : Code) : Bd (poly a c) (c.len * 2 ^ a) := by
  intro q M hq k
  have := coeff_mul_le a c hq k
  push_cast
  linarith

theorem Bd.slope (a : ℕ) (c : Code) :
    Bd (X * derivative (Residual.poly a c)) (c.len * (c.len * 2 ^ a)) := by
  have e : X * derivative (Residual.poly a c) =
      ∑ k ∈ range c.len, C ((k : ℤ) * coef a c k) * X ^ k := by
    rw [Residual.poly, derivative_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases k with _ | k
    · simp
    · rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
      rw [show (C ((k + 1 : ℕ) * coef a c (k + 1)) : ℤ[X]) = C (coef a c (k + 1) * (k + 1 : ℕ)) by
        rw [mul_comm]]
      ring
  rw [e]
  refine (Bd.sum fun k _ => Bd.monomial _ k).mono ?_
  refine (sum_le_card_nsmul _ _ (c.len * 2 ^ a) fun k hk => ?_).trans (by simp)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.mul_le_mul (mem_range.mp hk).le ?_
  have := coef_le a c k
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

variable {w : ℕ} {x y : Num} {r s : ℤ[X]}

theorem is_zero : Is w zero 0 := ⟨by simp [zero], Bd.zero⟩

theorem Is.add (h : Is w x r) (h' : Is w y s) : Is w (add x y) (r + s) := by
  refine ⟨?_, h.2.add h'.2⟩
  rw [eval_add, ← h.1, ← h'.1]
  simp only [Check.add, Nat.add_eq]; push_cast; ring

theorem Is.neg (h : Is w x r) : Is w (neg x) (-r) := by
  refine ⟨?_, h.2.neg⟩
  rw [eval_neg, ← h.1]; simp only [Check.neg]; ring

theorem Is.mul (h : Is w x r) (h' : Is w y s) : Is w (mul x y) (r * s) := by
  refine ⟨?_, h.2.mul h'.2⟩
  rw [eval_mul, ← h.1, ← h'.1]
  simp only [Check.mul, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem Is.scale (h : Is w x r) (c : ℕ) : Is w (scale c x) (C (c : ℤ) * r) := by
  refine ⟨?_, ?_⟩
  · rw [eval_mul, eval_C, ← h.1]
    simp only [Check.scale, Nat.mul_eq]; push_cast; ring
  · have := (Bd.monomial (c : ℤ) 0).mul h.2
    simpa [Check.scale] using this

theorem Is.shift (h : Is w x r) (d : ℕ) : Is w (shift w d x) (X ^ d * r) := by
  refine ⟨?_, ?_⟩
  · rw [eval_mul, eval_pow, eval_X, ← h.1]
    simp only [Check.shift]
    change ((x.p <<< (w * d) : ℕ) : ℤ) - ((x.n <<< (w * d) : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_mul]; push_cast; ring
  · have := (Bd.monomial 1 d).mul h.2
    simpa [Check.shift] using this

theorem is_code (hw : 0 < w) (a : ℕ) (c : Code) : Is w (ofCode a w c) (Residual.poly a c) :=
  ⟨value hw a c, Bd.poly a c⟩

theorem is_slope (a : ℕ) (c : Code) :
    Is w (ofSlope a w c) (X * derivative (Residual.poly a c)) :=
  ⟨valueS w a c, Bd.slope a c⟩

/-- The integer of a monomial. -/
def Mono.c (t : Mono) : ℤ := (t.p : ℤ) - t.n

theorem is_mono (t : Mono) : Is w (ofMono w t) (C t.c * X ^ t.d) := by
  have h : Is w ⟨t.p, t.n, Nat.add t.p t.n⟩ (C t.c) := by
    refine ⟨by simp [Mono.c], ?_⟩
    have := (Bd.monomial t.c 0).mono (n := t.p + t.n) (by unfold Mono.c; omega)
    simpa using this
  rw [mul_comm]
  exact h.shift t.d

theorem Bd.eq_zero {r : ℤ[X]} (h : Bd r 0) : r = 0 := by
  ext k
  have := h.coeff k
  simpa using this

theorem dot_cons {α β : Type} (f : α → Num) (g : β → Num) (x : α) (y : β) (xs : List α)
    (ys : List β) : dot f g (x :: xs) (y :: ys) =
      Nat.rec (dot f g xs ys) (fun _ _ => Check.add (Check.mul (f x) (g y)) (dot f g xs ys))
        ((f x).m * (g y).m) := rfl

/-- The scalar product of rows of polynomials. -/
theorem is_dot {α β : Type} {f : α → Num} {g : β → Num} {z : α} {z' : β} (hz : (f z).m = 0)
    (hz' : (g z').m = 0) : ∀ (n : ℕ) (l : List α) (l' : List β) (P Q : ℕ → ℤ[X]),
      l.length ≤ n → (∀ k < n, Is w (f (nth z l k)) (P k)) →
        (∀ k < n, Is w (g (nth z' l' k)) (Q k)) →
          Is w (dot f g l l') (∑ k ∈ range n, P k * Q k)
  | n, [], l', P, Q, _, hP, _ => by
    have h : ∑ k ∈ range n, P k * Q k = 0 := sum_eq_zero fun k hk => by
      have : Bd (P k) (f z).m := (hP k (mem_range.mp hk)).2
      rw [hz] at this
      rw [this.eq_zero, zero_mul]
    rw [h]; exact is_zero
  | n, c :: l, [], P, Q, _, _, hQ => by
    have h : ∑ k ∈ range n, P k * Q k = 0 := sum_eq_zero fun k hk => by
      have : Bd (Q k) (g z').m := (hQ k (mem_range.mp hk)).2
      rw [hz'] at this
      rw [this.eq_zero, mul_zero]
    rw [h]; exact is_zero
  | 0, _ :: _, _ :: _, _, _, h, _, _ => absurd h (by simp)
  | n + 1, c :: l, c' :: l', P, Q, h, hP, hQ => by
    have ih := is_dot hz hz' n l l' (fun k => P (k + 1)) (fun k => Q (k + 1)) (by simpa using h)
      (fun k hk => hP (k + 1) (by omega)) (fun k hk => hQ (k + 1) (by omega))
    have h₁ : Is w (f c) (P 0) := hP 0 (by omega)
    have h₂ : Is w (g c') (Q 0) := hQ 0 (by omega)
    rw [dot_cons, sum_range_succ']
    rcases hm : (f c).m * (g c').m with _ | m
    · have h0 : P 0 * Q 0 = 0 := Bd.eq_zero (hm ▸ h₁.2.mul h₂.2)
      rw [h0, add_zero]; exact ih
    · rw [add_comm (∑ k ∈ range n, _)]; exact (h₁.mul h₂).add ih

theorem nth_tab {α : Type} (z : α) (f : ℕ → α) : ∀ n i j : ℕ, j < n →
    nth z (tab f n i) j = f (i + j)
  | 0, _, _, h => absurd h (by omega)
  | n + 1, i, 0, _ => rfl
  | n + 1, i, j + 1, h => by
    change nth z (tab f n (i + 1)) j = _
    rw [nth_tab z f n (i + 1) j (by omega)]; congr 1; omega

theorem length_tab {α : Type} (f : ℕ → α) : ∀ n i : ℕ, (tab f n i).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg Nat.succ (length_tab f n (i + 1))

theorem natSum_eq (f : ℕ → ℕ) (n : ℕ) : natSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem entry_sound {q N t : ℕ} (h : Is w x r) (ht : entry w q N t x = true) :
    ∀ k, |r.coeff k| ≤ 2 ^ (t - 1) ∧
      (k < q ∨ q + (if t = 0 then 0 else N) ≤ k → r.coeff k = 0) := by
  have key (e n : ℕ) (h₁ : (and (Nat.ble (Nat.add x.m (Nat.pow 2 (Nat.add e 1))) (Nat.pow 2 w))
      (test w q n e x.p x.n)) = true) (k : ℕ) :
      |r.coeff k| ≤ 2 ^ e ∧ (k < q ∨ q + n ≤ k → r.coeff k = 0) := by
    rw [Bool.and_eq_true] at h₁
    have h₂ : x.m + 2 ^ (e + 1) ≤ 2 ^ w := Nat.le_of_ble_eq_true h₁.1
    have hew : e + 1 ≤ w := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
    exact test_sound (by omega) h.1 h.2.coeff h₂ h₁.2 k
  rcases t with _ | t
  · exact key 0 0 ht
  · simpa using key t N ht

/-- The values of a tested polynomial. -/
theorem entry_le {q N t : ℕ} (h : Is w x r) (ht : entry w q N t x = true) {u : ℝ}
    (hu : |u| ≤ 1) : |aeval u r| ≤ bound N t * |u| ^ q := by
  refine (aeval_le (entry_sound h ht) hu).trans (le_of_eq ?_)
  rcases t with _ | t
  · simp [bound]
  · rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    simp only [bound, Nat.mul_eq, Nat.pow_eq]; push_cast; ring

theorem all_sound {f : ℕ → Bool} {lo n : ℕ} (h : all f lo n = true) {i : ℕ} (h₁ : lo ≤ i)
    (h₂ : i < lo + n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (f (lo + n) && all f lo n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i - lo < n + 1) with h3 | h3
    · exact ih h'.2 (by omega)
    · rw [show i = lo + n by omega]; exact h'.1

theorem nth_col {α : Type} (z : α) (j : ℕ) : ∀ (S : List (List α)) (i : ℕ),
    nth z (col z S j) i = nth z (nth [] S i) j
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: S, i + 1 => nth_col z j S i

end
end QED.Quadrature.RegularEnd.Check
end
