/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedSystem

/-!
# The tests of relations with keys

The kernel finds the values that it has computed by a key. For a large number the key has only the
lowest 64 bits. The packed coefficients of the certificates are multiples of `2 ^ 64`, and their
digits are often zero, so that many different numbers have the same key. The search is then slow,
above all for relations with many terms and with long polynomials. The tests of this file are
those of `SolvedGroup.lean`, `SolvedSystem.lean` and `SolvedPoint.lean`, with different keys.

* `keyReader`: the packed coefficients of the certificates, for polynomials with many digits;
* `GroupData.PackedRel.keyed`, `GroupData.PackedRel.form_keyed`: a relation with keys has the same
  form;
* `GroupData.relOkK`, `GroupData.derOkK`: the tests of a relation and of an equation;
* `partsVal`: the value of the digits at an integer `x`, for parts of the polynomial;
* `GroupData.rowOkK`, `GroupData.rowOkK_sound`: the test of a row of the matrix, and **the sum of
  the row**.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open QED.Algebra.SparseUnit
open QED.Algebra.RowCert (Box T64)
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

/-! ### Packed polynomials with many digits

The function `widen` takes the digits of a number away one after the other. In long polynomials
most digits are zero, and then many of these numbers have the same lowest 64 bits. The kernel finds
its values by these bits, so that this is slow. Here the digits are taken from one number, whose
lowest 64 bits are those of the packed polynomial, which are its key. -/

/-- The digits of the order `t` with the key of the packed polynomial `g`. -/
def keyDigs (P : Box) (t g : ℕ) : ℕ := Nat.add (Nat.mul T64 (ordDigs P t g)) (Nat.mod g T64)

/-- The number with the digits of `a / 2 ^ 64`, each one minus `k`, moved from the width `W` to the
width `B`. -/
def gather (W B k n a : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Nat.add (Nat.shiftLeft (Nat.sub (Nat.mod (Nat.shiftRight a
    (Nat.add 64 (Nat.mul W i))) (Nat.pow 2 W)) k) (Nat.mul B i)) ih) n

theorem gather_eq (W B k a : ℕ) :
    ∀ n, gather W B k n a = ∑ i ∈ Finset.range n, (slot W (a / T64) i - k) * (2 ^ B) ^ i
  | 0 => rfl
  | n + 1 => by
    have h1 : a >>> (64 + W * n) = a / T64 / 2 ^ (W * n) := by
      rw [Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
      rfl
    change (a >>> (64 + W * n) % 2 ^ W - k) <<< (B * n) + gather W B k n a = _
    rw [gather_eq W B k a n, Finset.sum_range_succ, h1, Nat.shiftLeft_eq, pow_mul 2 B,
      add_comm]
    rfl

/-- The digits of the coefficient, and those with `2 ^ c` in the middle. -/
theorem slot_ordDigs {P : Box} {t c g : ℕ} (hP : boxOk P t c = true) (h : lowOk P t c g = true)
    {i : ℕ} (hi : i < P.D) : slot P.W (ordDigs P t g) i =
      slot P.W (lowDigs P t c g) i + (2 ^ (P.H - 1) - 2 ^ c) := by
  simp only [boxOk, Bool.and_eq_true] at hP
  obtain ⟨h1, h2, -⟩ := hP
  have h1 : c + 2 ≤ P.H := Nat.le_of_ble_eq_true h1
  have h2 : P.H ≤ P.W := Nat.le_of_ble_eq_true h2
  obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h
  have h5 : lowDigs P t c g + (2 ^ (P.H - 1) - 2 ^ c) * onesN P.W P.D = ordDigs P t g :=
    Nat.eq_of_beq_eq_true h5
  obtain ⟨h6, h7⟩ := digsOk_spec (by omega : c + 1 ≤ P.W) h4
  have h8 : 2 ^ (c + 1) ≤ 2 ^ (P.H - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have h9 : 2 ^ P.H = 2 * 2 ^ (P.H - 1) := by rw [← pow_succ']; congr 1; omega
  have h10 : 2 ^ P.H ≤ 2 ^ P.W := Nat.pow_le_pow_right two_pos h2
  have h12 : ordDigs P t g = ∑ k ∈ Finset.range P.D,
      (slot P.W (lowDigs P t c g) k + (2 ^ (P.H - 1) - 2 ^ c)) * (2 ^ P.W) ^ k := by
    rw [← h5, SolvedData.onesN_eq, Finset.mul_sum]
    conv_lhs => rw [← h7]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact (slot_of_sum P.D (fun k _ => by have := h6 k; omega) h12).2 i hi

/-- **The packed coefficients of the certificates**, as `boxReader`, with their keys. -/
def keyReader (P : Box) (B t c : ℕ) (hP : boxOk P t c = true) : Reader B where
  pol := (boxReader P B t c hP).pol
  num g := withNat (gather P.W B (Nat.sub (Nat.pow 2 (Nat.pred P.H)) (Nat.pow 2 c)) P.D)
    (keyDigs P t g)
  mid := (boxReader P B t c hP).mid
  ok := (boxReader P B t c hP).ok
  len := (boxReader P B t c hP).len
  bd := (boxReader P B t c hP).bd
  val_eq g hg := by
    rw [(boxReader P B t c hP).val_eq g hg, withNat_eq, gather_eq]
    congr 2
    change withNat (widen P.W B P.D) (lowDigs P t c g) = _
    rw [withNat_eq, widen_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : keyDigs P t g / T64 = ordDigs P t g := by
      change (T64 * ordDigs P t g + g % T64) / T64 = _
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), add_zero]
    rw [h1, slot_ordDigs hP hg (Finset.mem_range.1 hi)]
    exact congrArg (· * _) (Nat.add_sub_cancel _ _).symm
  length_le := (boxReader P B t c hP).length_le
  abs_le := (boxReader P B t c hP).abs_le

namespace GroupData

/-! ### Relations with keys

The packed coefficients of the certificates are multiples of `2 ^ 64`. So the kernel has the same
key for all of them. In the tests the lowest 64 bits get the number of the relation and that of the
column. -/

/-- The packed coefficient of the pair `b` in the relation `i`, with its key. -/
def keyOf (i : ℕ) (b : ℕ × ℕ) : ℕ := Nat.add b.2 (Nat.add (Nat.mul 65536 i) b.1)

/-- The relation with the number `i`, with keys. -/
def PackedRel.keyed (i : ℕ) (r : PackedRel) : PackedRel :=
  ⟨r.P, r.t, List.rec [] (fun b _ ih => (b.1, keyOf i b) :: ih) r.v⟩

/-- The test that the keys change no coefficient. -/
def PackedRel.keyOk (i : ℕ) (r : PackedRel) : Bool :=
  r.v.all fun b => Nat.beq (Nat.mod (keyOf i b) T64) (Nat.add (Nat.mul 65536 i) b.1)

theorem PackedRel.form_keyed {i : ℕ} {r : PackedRel} (h : r.keyOk i = true) (γ : ℕ → ℕ) :
    (r.keyed i).form γ = r.form γ := by
  obtain ⟨P, t, v⟩ := r
  have key : ∀ v : List (ℕ × ℕ), (v.all fun b =>
      Nat.beq (Nat.mod (keyOf i b) T64) (Nat.add (Nat.mul 65536 i) b.1)) = true →
      ((⟨P, t, v⟩ : PackedRel).keyed i).form γ = (⟨P, t, v⟩ : PackedRel).form γ := by
    intro v
    induction v with
    | nil => exact fun _ => rfl
    | cons b v ih =>
      intro hv
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hv
      have h3 : (b.2 + (65536 * i + b.1)) % T64 = 65536 * i + b.1 := Nat.eq_of_beq_eq_true h1
      have h4 : keyOf i b / T64 = b.2 / T64 := by
        change (b.2 + (65536 * i + b.1)) / T64 = _
        have h5 : 0 < T64 := by decide
        have h6 := Nat.div_add_mod (b.2 + (65536 * i + b.1)) T64
        rw [h3] at h6
        have h7 : b.2 = T64 * ((b.2 + (65536 * i + b.1)) / T64) := by omega
        conv_rhs => rw [h7, Nat.mul_div_cancel_left _ h5]
      have h5 : coefL P (keyOf i b) t = coefL P b.2 t := by
        simp only [coefL, Box.digit, h4]
      exact congrArg₂ List.cons (congrArg (Prod.mk _) h5) (ih h2)
  exact key v h

/-- The test of the relation `i`, whose coefficients are at most `2 ^ c`. -/
def relOkK (S : GroupData) (G : Group) (γ : ℕ → ℕ) (c i : ℕ) (r : PackedRel) : Bool :=
  and (r.keyOk i) (if h : boxOk r.P r.t c = true then
    S.sumOk G (keyReader r.P S.B r.t c h) γ (r.keyed i).v [] else false)

/-- **The test of the equation `i`**, as `derOk`. -/
def derOkK (S : GroupData) (G : Group) (γ : ℕ → ℕ) (c i : ℕ) (r : PackedRel) (q : Der) : Bool :=
  and (r.keyOk i) (and (and (!zeroL q.g) (q.form.all fun e => Nat.blt e.1 S.N))
    (if h : boxOk r.P r.t c = true then
      S.sumOk G (keyReader r.P S.B r.t c h) γ (r.keyed i).v [(scaleL (-1) q.g, q.form)]
        else false))

end GroupData

/-! ### The value at an integer -/

/-- The value of the first `n m` digits of `a` at `x`, in `m` parts with `n` digits. In each part
the number `2 ^ W` is `x` modulo `2 ^ W - x`. -/
def partsVal (W x n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) fun _ ih a => Nat.add
    (Nat.mod (Nat.mod a (Nat.pow 2 (Nat.mul W n))) (Nat.sub (Nat.pow 2 W) x))
      (Nat.mul (Nat.pow x n) (ih (Nat.div a (Nat.pow 2 (Nat.mul W n)))))

theorem sum_slot (W a : ℕ) :
    ∀ n, ∑ i ∈ Finset.range n, slot W a i * (2 ^ W) ^ i = a % 2 ^ (W * n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_slot W a n, mul_add, mul_one, pow_add, Nat.mod_mul, slot,
      ← pow_mul, mul_comm (a / _ % _)]

theorem partsVal_eq {W x n c : ℕ} (h1 : x ≤ 2 ^ W) (h2 : 2 ^ (c + 1) * onesAt x n < 2 ^ W - x) :
    ∀ (m a : ℕ), (∀ i, slot W a i < 2 ^ (c + 1)) →
      partsVal W x n m a = ∑ i ∈ Finset.range (n * m), slot W a i * x ^ i
  | 0, _, _ => rfl
  | m + 1, a, h => by
    have h3 (i : ℕ) : slot W (a / 2 ^ (W * n)) i = slot W a (n + i) := by
      rw [slot, slot, Nat.div_div_eq_div_mul, ← pow_add, ← mul_add]
    have h4 : 2 ^ W ≡ x [MOD 2 ^ W - x] := ((Nat.modEq_iff_dvd' h1).2 dvd_rfl).symm
    have h5 : a % 2 ^ (W * n) % (2 ^ W - x) = ∑ i ∈ Finset.range n, slot W a i * x ^ i := by
      refine Nat.mod_eq_of_modEq ?_ (lt_of_le_of_lt ?_ h2)
      · rw [← sum_slot]
        clear h3
        generalize slot W a = s
        induction n with
        | zero => exact Nat.ModEq.refl _
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact (ih (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
            rw [onesAt_eq, onesAt_eq]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n)))) h2)
              ).add ((h4.pow n).mul_left _)
      · rw [onesAt_eq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i).le
    change a % 2 ^ (W * n) % (2 ^ W - x) + x ^ n * partsVal W x n m (a / 2 ^ (W * n)) = _
    rw [partsVal_eq h1 h2 m _ (fun i => h3 i ▸ h (n + i)), h5, mul_add, mul_one, add_comm (n * m),
      Finset.sum_range_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [h3, pow_add]
    ring

/-- The number of the parts with `n` digits. -/
def partsOf (D n : ℕ) : ℕ := Nat.succ (Nat.div (Nat.pred D) n)

/-- The test that the parts have all digits, and that their values at `x` are small. -/
def partsOk (P : Box) (c x n : ℕ) : Bool :=
  and (Nat.ble P.D (Nat.mul n (partsOf P.D n))) (and (Nat.ble x (Nat.pow 2 P.W))
    (Nat.ble (Nat.succ (Nat.mul (Nat.pow 2 (Nat.succ c)) (onesAt x n)))
      (Nat.sub (Nat.pow 2 P.W) x)))

/-- The value of a packed polynomial at `x` modulo `p`, in parts with `n` digits. -/
def partsPoint (P : Box) (t c x p n g : ℕ) : ℕ :=
  Nat.mod (Nat.add (partsVal P.W x n (partsOf P.D n) (lowDigs P t c g))
    (Nat.mul (Nat.pred p) (Nat.mul (Nat.pow 2 c) (onesAt x P.D)))) p

theorem partsPoint_eq {P : Box} {t c g x p n : ℕ} (hP : boxOk P t c = true)
    (hx : partsOk P c x n = true) (h : lowOk P t c g = true) (hp : 0 < p) :
    (partsPoint P t c x p n g : ZMod p) = ((evZ (x : ℤ) (coefL P g t) : ℤ) : ZMod p) := by
  simp only [partsOk, Bool.and_eq_true] at hx
  obtain ⟨h0, h1, h2⟩ := hx
  have h0 : P.D ≤ n * partsOf P.D n := Nat.le_of_ble_eq_true h0
  have h1 : x ≤ 2 ^ P.W := Nat.le_of_ble_eq_true h1
  have h2 : 2 ^ (c + 1) * onesAt x n < 2 ^ P.W - x := Nat.le_of_ble_eq_true h2
  have h3 := (coefL_eq hP h).2
  have h4 : lowDigs P t c g < 2 ^ (P.W * P.D) :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have h5 : partsVal P.W x n (partsOf P.D n) (lowDigs P t c g) =
      ∑ i ∈ Finset.range P.D, slot P.W (lowDigs P t c g) i * x ^ i := by
    rw [partsVal_eq h1 h2 _ _ h3]
    refine (Finset.sum_subset (Finset.range_mono h0) fun i _ hi => ?_).symm
    have h6 : P.D ≤ i := not_lt.1 fun h => hi (Finset.mem_range.2 h)
    rw [slot, Nat.div_eq_of_lt (h4.trans_le (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_left _ h6))), Nat.zero_mod, zero_mul]
  have h6 : partsPoint P t c x p n g = (partsVal P.W x n (partsOf P.D n) (lowDigs P t c g) +
    (p - 1) * (2 ^ c * onesAt x P.D)) % p := rfl
  rw [h6, ZMod.natCast_mod, h5, (coefL_eq hP h).1, evZ_map_range, onesAt_eq]
  push_cast [Nat.cast_sub hp]
  rw [ZMod.natCast_self, zero_sub, neg_one_mul, ← sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace GroupData

/-- **The test of the row `i` of the matrix**: the list `l` has the open columns of the relation,
in the same order, with the values of their coefficients at `x` modulo `p`. -/
def rowOkK (S : GroupData) (x p c n : ℕ) (γ : ℕ → ℕ) (i : ℕ) (r : PackedRel)
    (l : List (ℕ × ℕ)) : Bool :=
  and (r.keyOk i) (and (and (boxOk r.P r.t c) (partsOk r.P c x n))
    (List.rec (motive := fun _ => List (ℕ × ℕ) → Bool) (fun l => l.isEmpty)
      (fun b _ ih l => bif Nat.ble S.N (γ b.1) then
          List.rec (motive := fun _ => Bool) false (fun e l _ =>
            and (and (Nat.beq (Nat.add S.N e.1) (γ b.1)) (Nat.ble (Nat.succ e.1) S.m))
              (and (and (lowOk r.P r.t c b.2) (Nat.beq (partsPoint r.P r.t c x p n b.2) e.2))
                (ih l))) l
        else ih l) (r.keyed i).v l))

/-- **The sum of a row that passes the test**, for all values `y` of the open columns. -/
theorem rowOkK_sound {S : GroupData} {x p c n i : ℕ} {γ : ℕ → ℕ} {r : PackedRel}
    {l : List (ℕ × ℕ)} (hp : 0 < p) (h : S.rowOkK x p c n γ i r l = true) (f : ℕ → Form) (B : ℕ)
    (b : ℕ → ℕ) (y : ℕ → ZMod p) : (l.map fun e => (e.2 : ZMod p) * y e.1).sum =
      (r.form γ).sum (fun l => ((evZ (x : ℤ) l : ℤ) : ZMod p)) fun c =>
        if (S.solution f B b).pos c < S.m then y ((S.solution f B b).pos c) else 0 := by
  simp only [rowOkK, Bool.and_eq_true] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := h
  have h4 (c : ℕ) : (S.solution f B b).pos c = bif Nat.ble S.N c then c - S.N else S.m := rfl
  rw [← PackedRel.form_keyed h0, PackedRel.form]
  change _ = Form.sum _ _ ((r.keyed i).v.map fun b => (γ b.1, coefL r.P b.2 r.t))
  generalize (r.keyed i).v = v at h3 ⊢
  induction v generalizing l with
  | nil =>
    cases l with
    | nil => simp [Form.sum]
    | cons e l => exact absurd h3 Bool.false_ne_true
  | cons a v ih =>
    rw [Form.sum, List.map_cons, List.map_cons, List.sum_cons]
    dsimp only at h3
    cases hN : Nat.ble S.N (γ a.1) with
    | false =>
      rw [hN] at h3
      have h5 := ih h3
      rw [Form.sum] at h5
      rw [h5, h4, hN]
      simp
    | true =>
      rw [hN] at h3
      cases l with
      | nil => exact absurd h3 Bool.false_ne_true
      | cons e l =>
        simp only [Bool.cond_true, Bool.and_eq_true] at h3
        obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩, h9⟩ := h3
        have h5 : S.N + e.1 = γ a.1 := Nat.eq_of_beq_eq_true h5
        have h6 : e.1 < S.m := Nat.le_of_ble_eq_true h6
        have h10 := ih h9
        rw [Form.sum] at h10
        have h11 : (S.solution f B b).pos (γ a.1) = e.1 := by
          rw [h4, hN, ← h5, Bool.cond_true, Nat.add_sub_cancel_left]
        rw [List.map_cons, List.sum_cons, h10, h11, ite_eq_left h6, ← partsPoint_eq h1 h2 h7 hp,
          Nat.eq_of_beq_eq_true h8]

end GroupData

end

end QED.FourLoop.LoopB.Passage
