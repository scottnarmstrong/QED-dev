/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Arith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel checks of linear combinations: numbers for polynomials, and trees of labels

A check of a combination of relations keeps, for each label, the coefficient which is collected so
far. The coefficient is a polynomial in two variables with integer coefficients. It is represented
by its value at the point `(B, B^D)` with `B = 2^W + 1000003` (`bs W`), together with a bound for
the sum of the absolute values of its coefficients (`Good`). If the value is `0` and the bound is
below `2^(W-1)`, then the polynomial is zero (`Good.eq_zero`).

The number `1000003` has no meaning for the proof. The kernel hashes a number by its lowest 64 bits,
and the time of a check grows with the square of its length if many different coefficients agree
there. For `W` from 64 on these bits are those of the value at `(1000003, 1000003^D)`. With `1` in
place of `1000003` they are zero for all multiples of `x - 1`, and this factor does occur.

The labels are the leaves of a binary search tree (`T`). `T.add` adds a number to the coefficient of
one label, `T.take` removes the coefficient of one label and hands it over. Both continue with the
new tree, so that the kernel always works with evaluated numbers.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

/-! ### Polynomials as numbers -/

section Good

variable {K : Type*} [CommRing K]

/-- The base of the numbers. -/
def bs (W : ℕ) : ℕ := 2 ^ W + 1000003

theorem bs_eq (W : ℕ) : 2 ^ W + 1000003 = bs W := rfl

/-- The value of the polynomial with the monomials `(i, j, c)`, that is `c x^i y^j`. -/
def evL (l : List (ℕ × ℕ × ℤ)) (x y : K) : K :=
  (l.map fun t => (t.2.2 : K) * x ^ t.1 * y ^ t.2.1).sum

/-- The sum of the absolute values of the coefficients. -/
def nrm (l : List (ℕ × ℕ × ℤ)) : ℕ := (l.map fun t => t.2.2.natAbs).sum

@[simp] theorem evL_nil (x y : K) : evL [] x y = 0 := rfl

@[simp] theorem evL_cons (t : ℕ × ℕ × ℤ) (l) (x y : K) :
    evL (t :: l) x y = (t.2.2 : K) * x ^ t.1 * y ^ t.2.1 + evL l x y := rfl

@[simp] theorem nrm_nil : nrm [] = 0 := rfl

@[simp] theorem nrm_cons (t : ℕ × ℕ × ℤ) (l) : nrm (t :: l) = t.2.2.natAbs + nrm l := rfl

theorem evL_append (l l' : List (ℕ × ℕ × ℤ)) (x y : K) :
    evL (l ++ l') x y = evL l x y + evL l' x y := by simp [evL]

theorem nrm_append (l l' : List (ℕ × ℕ × ℤ)) : nrm (l ++ l') = nrm l + nrm l' := by simp [nrm]

/-- The product of two polynomials. -/
def mulL (l l' : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  l.flatMap fun t => l'.map fun u => (t.1 + u.1, t.2.1 + u.2.1, t.2.2 * u.2.2)

theorem evL_mulL (l l' : List (ℕ × ℕ × ℤ)) (x y : K) :
    evL (mulL l l') x y = evL l x y * evL l' x y := by
  induction l with
  | nil => simp [mulL]
  | cons t l ih =>
    have h1 : evL (l'.map fun u => (t.1 + u.1, t.2.1 + u.2.1, t.2.2 * u.2.2)) x y =
        (t.2.2 : K) * x ^ t.1 * y ^ t.2.1 * evL l' x y := by
      clear ih
      induction l' with
      | nil => simp
      | cons u l' ih =>
        rw [List.map_cons, evL_cons, evL_cons, ih]
        push_cast
        ring
    rw [mulL, List.flatMap_cons, evL_append, h1, evL_cons, add_mul, ← ih, mulL]

theorem nrm_mulL (l l' : List (ℕ × ℕ × ℤ)) : nrm (mulL l l') = nrm l * nrm l' := by
  induction l with
  | nil => simp [mulL]
  | cons t l ih =>
    have h1 : nrm (l'.map fun u => (t.1 + u.1, t.2.1 + u.2.1, t.2.2 * u.2.2)) =
        t.2.2.natAbs * nrm l' := by
      clear ih
      induction l' with
      | nil => simp
      | cons u l' ih => rw [List.map_cons, nrm_cons, nrm_cons, ih, Int.natAbs_mul, mul_add]
    rw [mulL, List.flatMap_cons, nrm_append, h1, nrm_cons, add_mul, ← ih, mulL]

theorem deg_mulL {l l' : List (ℕ × ℕ × ℤ)} {a b : ℕ} (h : ∀ t ∈ l, t.1 ≤ a)
    (h' : ∀ t ∈ l', t.1 ≤ b) :
    ∀ t ∈ mulL l l', t.1 ≤ a + b := by
  intro t ht
  simp only [mulL, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨u, hu, u', hu', rfl⟩ := ht
  exact add_le_add (h u hu) (h' u' hu')

/-- **The number `v` represents a polynomial** with the value `a` at the point `(x, y)`: it is the
value at the point `(bs W, bs W ^ D)`, the exponents of `x` are at most `e`, and `n` bounds the sum
of the absolute values of the coefficients. -/
def Good (W D e : ℕ) (x y : K) (v : ℤ) (n : ℕ) (a : K) : Prop :=
  ∃ l, evL l (bs W : ℤ) ((bs W : ℤ) ^ D) = v ∧ nrm l ≤ n ∧ (∀ t ∈ l, t.1 ≤ e) ∧ evL l x y = a

variable {W D e e' n n' : ℕ} {x y : K} {v v' : ℤ} {a a' : K}

theorem Good.of_list (l : List (ℕ × ℕ × ℤ)) (h : ∀ t ∈ l, t.1 ≤ e) :
    Good W D e x y (evL l (bs W : ℤ) ((bs W : ℤ) ^ D)) (nrm l) (evL l x y) :=
  ⟨l, rfl, le_rfl, h, rfl⟩

theorem Good.zero (n : ℕ) : Good W D e x y 0 n 0 := ⟨[], rfl, n.zero_le, by simp, rfl⟩

theorem Good.add (h : Good W D e x y v n a) (h' : Good W D e x y v' n' a') :
    Good W D e x y (v + v') (n + n') (a + a') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ l', by rw [evL_append, h1, h1'], by rw [nrm_append]; exact add_le_add h2 h2',
    fun t ht => ?_, by rw [evL_append, h4, h4']⟩
  exact (List.mem_append.1 ht).elim (h3 t) (h3' t)

theorem Good.mul (h : Good W D e x y v n a) (h' : Good W D e' x y v' n' a') :
    Good W D (e + e') x y (v * v') (n * n') (a * a') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  exact ⟨mulL l l', by rw [evL_mulL, h1, h1'], by rw [nrm_mulL]; exact Nat.mul_le_mul h2 h2',
    deg_mulL h3 h3', by rw [evL_mulL, h4, h4']⟩

theorem Good.mono (h : Good W D e x y v n a) (he : e ≤ e') : Good W D e' x y v n a := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, fun t ht => (h3 t ht).trans he, h4⟩

/-- An integer. -/
theorem Good.int (c : ℤ) : Good W D e x y c c.natAbs (c : K) :=
  ⟨[(0, 0, c)], by simp, by simp, by simp, by simp⟩

/-- An integer times the second variable. -/
theorem Good.intY (c : ℤ) : Good W D e x y (c * (bs W : ℤ) ^ D) c.natAbs (c * y) :=
  ⟨[(0, 1, c)], by simp, by simp, by simp, by simp⟩

/-- An integer times the first variable. -/
theorem Good.intX (c : ℤ) : Good W D 1 x y (c * (bs W : ℤ)) c.natAbs (c * x) :=
  ⟨[(1, 0, c)], by simp, by simp, by simp, by simp⟩

/-- The coefficient of `x^i y^j`. -/
def cf (l : List (ℕ × ℕ × ℤ)) (i j _k : ℕ) : ℤ :=
  (l.map fun t => if t.1 = i ∧ t.2.1 = j then t.2.2 else 0).sum

theorem abs_cf_le (l : List (ℕ × ℕ × ℤ)) (i j k : ℕ) : |cf l i j k| ≤ nrm l := by
  induction l with
  | nil => simp [cf]
  | cons t l ih =>
    have h5 : cf (t :: l) i j k = (if t.1 = i ∧ t.2.1 = j then t.2.2 else 0) + cf l i j k := rfl
    rw [h5, nrm_cons]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs
    · exact le_rfl
    · simp

theorem boxSum_cf {E : ℕ} (x y : K) (l : List (ℕ × ℕ × ℤ)) (hD : ∀ t ∈ l, t.1 < D)
    (hE : ∀ t ∈ l, t.2.1 < E) : boxSum D E 1 (cf l) x y 1 = evL l x y := by
  induction l with
  | nil => simp [cf, boxSum]
  | cons t l ih =>
    have h5 : boxSum D E 1 (fun i j _ => if t.1 = i ∧ t.2.1 = j then t.2.2 else 0) x y (1 : K) =
        (t.2.2 : K) * x ^ t.1 * y ^ t.2.1 := by
      simp only [boxSum, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      rw [Finset.sum_eq_single_of_mem t.2.1 (Finset.mem_range.2 (hE t List.mem_cons_self))
        fun j _ hj => ?_]
      · rw [Finset.sum_eq_single_of_mem t.1 (Finset.mem_range.2 (hD t List.mem_cons_self))
          fun i _ hi => ?_]
        · simp
        · simp [hi.symm]
      · simp [hj.symm]
    rw [evL_cons, ← h5, ← ih (fun t ht => hD t (List.mem_cons_of_mem _ ht))
      fun t ht => hE t (List.mem_cons_of_mem _ ht), ← boxSum_add]
    rfl

/-- A number with small digits is zero only if all digits are zero. -/
theorem digits_eq_zero {B n : ℤ} (hB : n < B) {N : ℕ} : ∀ {f : ℕ → ℤ}, (∀ k, |f k| ≤ n) →
    ∑ k ∈ Finset.range N, f k * B ^ k = 0 → ∀ k < N, f k = 0 := by
  induction N with
  | zero => intro f _ _ k hk; omega
  | succ N ih =>
    intro f hf h k hk
    have hn : 0 ≤ n := (abs_nonneg _).trans (hf 0)
    have hB1 : 0 < B := hn.trans_lt hB
    rw [Finset.sum_range_succ'] at h
    have h1 : ∑ k ∈ Finset.range N, f (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range N, f (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1, pow_zero, mul_one] at h
    have h2 : f 0 = 0 := by
      have h3 : B ∣ f 0 := ⟨-(∑ k ∈ Finset.range N, f (k + 1) * B ^ k), by linarith⟩
      exact Int.eq_zero_of_abs_lt_dvd h3 ((hf 0).trans_lt hB)
    rw [h2, add_zero] at h
    cases k with
    | zero => exact h2
    | succ k =>
      exact ih (f := fun k => f (k + 1)) (fun k => hf _)
        ((mul_eq_zero.1 h).resolve_left hB1.ne') k (by omega)

/-- **A polynomial with small coefficients and the value `0` at the large point is zero.** -/
theorem Good.eq_zero (h : Good W D e x y 0 n a) (he : e < D) (hn : 2 * n < 2 ^ W) : a = 0 := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨E, hE⟩ : ∃ E, ∀ t ∈ l, t.2.1 < E := by
    refine ⟨(l.map fun t => t.2.1).sum + 1, fun t ht => Nat.lt_succ_of_le ?_⟩
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)
  have hD : ∀ t ∈ l, t.1 < D := fun t ht => (h3 t ht).trans_lt he
  have hD0 : 0 < D := by omega
  have h5 : ∀ E, ∑ k ∈ Finset.range (D * E), cf l (k % D) (k / D) 0 * (bs W : ℤ) ^ k =
      boxSum D E 1 (cf l) (bs W : ℤ) ((bs W : ℤ) ^ D) 1 := by
    intro E
    induction E with
    | zero => simp [boxSum]
    | succ E ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih]
      simp only [boxSum, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      rw [Finset.sum_range_succ, add_right_inj]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi', Nat.mul_add_div hD0, Nat.div_eq_of_lt hi',
        add_zero, pow_add, pow_mul, Int.cast_id]
      ring
  have h6 := h5 E
  rw [boxSum_cf _ _ l hD hE, h1] at h6
  have hb : (n : ℤ) < bs W := by
    have : n < bs W := by unfold bs; omega
    exact_mod_cast this
  have h7 := digits_eq_zero hb
    (fun k => (abs_cf_le l _ _ _).trans (by exact_mod_cast h2)) h6
  have h0 : ∀ i < D, ∀ j < E, ∀ k < 1, cf l i j k = 0 := by
    intro i hi j hj k _
    have h8 := h7 (D * j + i) (by nlinarith)
    rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hD0, Nat.div_eq_of_lt hi,
      add_zero] at h8
  rw [← h4, ← boxSum_cf x y l hD hE, boxSum_congr x y 1 h0, boxSum_zero]

end Good

/-! ### Control -/

/-- `f z`, where the kernel first evaluates the integer `z`. -/
noncomputable def forceZ {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => force n fun n => f (Int.ofNat n))
    (fun n => force n fun n => f (Int.negSucc n)) z

@[simp] theorem forceZ_eq {α : Type} (z : ℤ) (f : ℤ → α) : forceZ z f = f z := by
  cases z <;> simp [forceZ]

theorem cond_true {b c d : Bool} (h : (cif b then c else d) = true) :
    b = true ∧ c = true ∨ b = false ∧ d = true := by
  cases b
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

/-! ### Trees -/

/-- **A binary search tree of labels.** A leaf has a label `k`, a number `v` for its coefficient and
a bound `n`. In `nd m l r` the labels up to `m` are in `l`. -/
inductive T where
  /-- A label with its coefficient. -/
  | lf (k : ℕ) (v : ℤ) (n : ℕ)
  /-- Two subtrees. -/
  | nd (m : ℕ) (l r : T)

namespace T

/-- Adds `x`, with the bound `n`, to the coefficient of `key`, and continues with the new tree. The
result is `false` if the label is not in the tree. -/
noncomputable def add (key : ℕ) (x : ℤ) (n : ℕ) (t : T) : (T → Bool) → Bool :=
  T.rec (motive := fun _ => (T → Bool) → Bool)
    (fun k v m c => cif Nat.beq key k then
      forceZ (Int.add v x) fun v => force (Nat.add m n) fun m => c (.lf k v m) else false)
    (fun m l r il ir c => cif Nat.ble key m then il fun l => c (.nd m l r)
      else ir fun r => c (.nd m l r)) t

/-- Sets the coefficient of `key` to zero, and continues with the old coefficient, its bound and
the new tree. -/
noncomputable def take (key : ℕ) (t : T) : (ℤ → ℕ → T → Bool) → Bool :=
  T.rec (motive := fun _ => (ℤ → ℕ → T → Bool) → Bool)
    (fun k v m c => cif Nat.beq key k then c v m (.lf k (Int.ofNat (nat_lit 0)) (nat_lit 0))
      else false)
    (fun m l r il ir c => cif Nat.ble key m then il fun v n l => c v n (.nd m l r)
      else ir fun v n r => c v n (.nd m l r)) t

/-- All coefficients are zero, and the bounds are below `b`. -/
noncomputable def zeros (b : ℕ) (t : T) : Bool :=
  T.rec (motive := fun _ => Bool)
    (fun _ v n => Bool.and (izero v) (Nat.blt n b)) (fun _ _ _ il ir => Bool.and il ir) t

section Sound

variable {K : Type*} [CommRing K] (W D e : ℕ) (x y : K) (I : ℕ → K)

/-- **`a` is the sum** of the coefficients in the tree times the values `I` of the labels. -/
def Rep : T → K → Prop
  | .lf k v n, a => ∃ b, Good W D e x y v n b ∧ a = b * I k
  | .nd _ l r, a => ∃ a₁ a₂, Rep l a₁ ∧ Rep r a₂ ∧ a = a₁ + a₂

variable {W D e x y I}

theorem add_sound {key : ℕ} {z : ℤ} {n : ℕ} {b : K} (hz : Good W D e x y z n b) :
    ∀ (t : T) {c : T → Bool} {a : K}, t.add key z n c = true → t.Rep W D e x y I a →
      ∃ t', c t' = true ∧ t'.Rep W D e x y I (a + b * I key)
  | .lf k v m, c, a, h, ⟨b', h1, h2⟩ => by
    have h' : (cif Nat.beq key k then forceZ (v + z) fun v => force (m + n) fun m => c (.lf k v m)
      else false : Bool) = true := h
    rw [forceZ_eq, force_eq] at h'
    rcases cond_true h' with ⟨h3, h4⟩ | ⟨-, h4⟩
    · obtain rfl := Nat.eq_of_beq_eq_true h3
      exact ⟨_, h4, b' + b, h1.add hz, by rw [h2, add_mul]⟩
    · exact absurd h4 Bool.false_ne_true
  | .nd m l r, c, a, h, ⟨a₁, a₂, h1, h2, h3⟩ => by
    have h' : (cif Nat.ble key m then l.add key z n fun l => c (.nd m l r)
      else r.add key z n fun r => c (.nd m l r) : Bool) = true := h
    rcases cond_true h' with ⟨-, h4⟩ | ⟨-, h4⟩
    · obtain ⟨t', h5, h6⟩ := add_sound hz l h4 h1
      exact ⟨_, h5, _, _, h6, h2, by rw [h3]; ring⟩
    · obtain ⟨t', h5, h6⟩ := add_sound hz r h4 h2
      exact ⟨_, h5, _, _, h1, h6, by rw [h3]; ring⟩

theorem take_sound {key : ℕ} :
    ∀ (t : T) {c : ℤ → ℕ → T → Bool} {a : K}, t.take key c = true → t.Rep W D e x y I a →
      ∃ v n t' b a', c v n t' = true ∧ Good W D e x y v n b ∧ t'.Rep W D e x y I a' ∧
        a = a' + b * I key
  | .lf k v m, c, a, h, ⟨b', h1, h2⟩ => by
    have h' : (cif Nat.beq key k then c v m (.lf k 0 0) else false : Bool) = true := h
    rcases cond_true h' with ⟨h3, h4⟩ | ⟨-, h4⟩
    · obtain rfl := Nat.eq_of_beq_eq_true h3
      exact ⟨_, _, _, b', 0, h4, h1, ⟨0, Good.zero 0, by simp⟩, by rw [h2, zero_add]⟩
    · exact absurd h4 Bool.false_ne_true
  | .nd m l r, c, a, h, ⟨a₁, a₂, h1, h2, h3⟩ => by
    have h' : (cif Nat.ble key m then l.take key fun v n l => c v n (.nd m l r)
      else r.take key fun v n r => c v n (.nd m l r) : Bool) = true := h
    rcases cond_true h' with ⟨-, h4⟩ | ⟨-, h4⟩
    · obtain ⟨v, n, t', b, a', h5, h6, h7, h8⟩ := take_sound l h4 h1
      exact ⟨v, n, _, b, a' + a₂, h5, h6, ⟨_, _, h7, h2, rfl⟩, by rw [h3, h8]; ring⟩
    · obtain ⟨v, n, t', b, a', h5, h6, h7, h8⟩ := take_sound r h4 h2
      exact ⟨v, n, _, b, a₁ + a', h5, h6, ⟨_, _, h1, h7, rfl⟩, by rw [h3, h8]; ring⟩

theorem zeros_sound {b : ℕ} (hb : 2 * b ≤ 2 ^ W) (he : e < D) : ∀ (t : T) {a : K},
    t.zeros b = true → t.Rep W D e x y I a → a = 0
  | .lf k v m, a, h, ⟨b', h1, h2⟩ => by
    have h' : (izero v && Nat.blt m b) = true := h
    rw [Bool.and_eq_true] at h'
    have h3 : v = 0 := by
      rcases v with v | v
      · have h4 : Nat.beq v 0 = true := h'.1
        rw [Nat.eq_of_beq_eq_true h4]; rfl
      · exact absurd h'.1 Bool.false_ne_true
    have h4 : m < b := by simpa using h'.2
    rw [h3] at h1
    rw [h2, h1.eq_zero he (by omega), zero_mul]
  | .nd m l r, a, h, ⟨a₁, a₂, h1, h2, h3⟩ => by
    have h' : (l.zeros b && r.zeros b) = true := h
    rw [Bool.and_eq_true] at h'
    rw [h3, zeros_sound hb he l h'.1 h1, zeros_sound hb he r h'.2 h2, add_zero]

/-- The coefficients are zero at the beginning. -/
def start : T → Prop
  | .lf _ v n => v = 0 ∧ n = 0
  | .nd _ l r => l.start ∧ r.start

theorem start_sound : ∀ (t : T), t.start → t.Rep W D e x y I 0
  | .lf _ v n, ⟨h1, h2⟩ => ⟨0, h1 ▸ Good.zero n, by simp⟩
  | .nd _ l r, ⟨h1, h2⟩ => ⟨0, 0, start_sound l h1, start_sound r h2, by simp⟩

end Sound

end T

end QED.DimReg.GaussCert
