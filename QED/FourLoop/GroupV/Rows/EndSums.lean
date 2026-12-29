/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndLimitLeg
public import QED.FourLoop.Passage.RowLegLowTag
import Mathlib.Tactic.Ring

/-!
# The first coefficients of the sum over the further rows, computed in one pass

At an end of a row, the first coefficients of the stored row are compared with those of a sum of
multiples of further rows. Here these sums are computed only once for each function of the row,
only up to the order that is needed, and only from the entries that are not zero. The further rows
are read in parallel, function by function.

* `axpyK`, `mulK`, `shiftK`: sums and products of lists of coefficients, cut to a fixed length;
* `Starts l p`: the list `l` contains the first coefficients of the polynomial `p`;
* `stepK`: the entries of all further rows for one function;
* `colsK`: the loop over the functions; `colsK_sound`: what it proves.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

open Polynomial Finset
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

variable {β : Type}

/-! ### Integers with different last digits -/

/-- The value of `f` at `n`, where the number `n + r` is computed first, `r` a remainder of `n`. The
kernel finds a numeral again by its lowest `64` binary digits. Many numbers of the tests are
multiples of `2 ^ 64`; the numbers `n + r` are not. -/
def bindR (n : ℕ) (f : ℕ → β) : β := bindN (Nat.mod n 1000000007) fun r => bindT r n f

/-- `bindR` only changes the order of the computation. -/
theorem bindR_eq (n : ℕ) (f : ℕ → β) : bindR n f = f n := by rw [bindR, bindN_eq, bindT_eq]

/-- The value of `f` at the integer `z`, which is computed first. -/
def bindM (z : ℤ) (f : ℤ → β) : β :=
  Int.rec (motive := fun _ => β) (fun k => bindR k fun k => f (Int.ofNat k))
    (fun k => bindR k fun k => f (Int.negSucc k)) z

/-- `bindM` only changes the order of the computation. -/
theorem bindM_eq (z : ℤ) (f : ℤ → β) : bindM z f = f z := by
  cases z with
  | ofNat k => exact bindR_eq k fun k => f (Int.ofNat k)
  | negSucc k => exact bindR_eq k fun k => f (Int.negSucc k)

/-- The test of equality of two different numbers is false. -/
theorem beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')

/-! ### Lists of first coefficients -/

/-- The list `l` contains the first coefficients of `p`. -/
def Starts (l : List ℤ) (p : ℤ[X]) : Prop := ∀ i < l.length, l.getD i 0 = p.coeff i

/-- The first coefficients are the same for a polynomial with the same first coefficients. -/
theorem Starts.congr {l : List ℤ} {p q : ℤ[X]} (h : Starts l p)
    (hq : ∀ i < l.length, q.coeff i = p.coeff i) : Starts l q :=
  fun i hi => (h i hi).trans (hq i hi).symm

private theorem starts_cons {a : ℤ} {l : List ℤ} {p : ℤ[X]} :
    Starts (a :: l) p ↔ a = p.coeff 0 ∧ Starts l p.divX := by
  constructor
  · refine fun h => ⟨h 0 (Nat.succ_pos _), fun i hi => ?_⟩
    rw [coeff_divX]
    exact h (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero => exact h1
    | succ i =>
      have := h2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [coeff_divX] at this

/-- The list `l + a c`, cut to the length of `l`. -/
def axpyK (a : ℤ) (l : List ℤ) : List ℤ → (List ℤ → β) → β :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → β) → β) (fun _ k => k [])
    (fun x l ih c k => List.rec (motive := fun _ => β) (k (x :: l))
      (fun y c _ => bindM (Int.add x (Int.mul a y)) fun z => ih c fun l' => k (z :: l')) c) l

private theorem axpyK_eq (a : ℤ) : ∀ (l c : List ℤ), ∃ l' : List ℤ,
    (∀ {β : Type} (k : List ℤ → β), axpyK a l c k = k l') ∧ l'.length = l.length ∧
      ∀ i < l.length, l'.getD i 0 = l.getD i 0 + a * c.getD i 0
  | [], _ => ⟨[], fun _ => rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | x :: l, [] => ⟨x :: l, fun _ => rfl, rfl, fun i _ => by simp⟩
  | x :: l, y :: c => by
    obtain ⟨l', h1, h2, h3⟩ := axpyK_eq a l c
    refine ⟨(x + a * y) :: l', fun k => ?_, congrArg Nat.succ h2, fun i hi => ?_⟩
    · change bindM (x + a * y) (fun z => axpyK a l c fun l' => k (z :: l')) = _
      rw [bindM_eq, h1]
    · cases i with
      | zero => simp
      | succ i => simpa using h3 i (Nat.lt_of_succ_lt_succ hi)

/-- The list `l + u c`, cut to the length of `l`. -/
def mulK (c u : List ℤ) : List ℤ → (List ℤ → β) → β :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → β) → β) (fun l k => k l)
    (fun a _ ih l k => axpyK a l c fun l => List.rec (motive := fun _ => β) (k [])
      (fun h t _ => ih t fun t => k (h :: t)) l) u

private theorem mulK_eq (c : List ℤ) : ∀ (u l : List ℤ) {p : ℤ[X]}, Starts l p → ∃ l' : List ℤ,
    (∀ {β : Type} (k : List ℤ → β), mulK c u l k = k l') ∧ l'.length = l.length ∧
      Starts l' (p + polL u * polL c)
  | [], l, p, h => ⟨l, fun _ => rfl, rfl, by simpa using h⟩
  | a :: u, l, p, h => by
    obtain ⟨l₁, h1, h2, h3⟩ := axpyK_eq a l c
    have h4 : Starts l₁ (p + C a * polL c) := fun i hi => by
      rw [h3 i (h2 ▸ hi), coeff_add, coeff_C_mul, coeff_polL, h i (h2 ▸ hi)]
    cases l₁ with
    | nil =>
      refine ⟨[], fun k => ?_, h2, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      change axpyK a l c _ = _
      rw [h1]
    | cons x t =>
      obtain ⟨h5, h6⟩ := starts_cons.1 h4
      obtain ⟨t', h7, h8, h9⟩ := mulK_eq c u t h6
      refine ⟨x :: t', fun k => ?_, by rw [← h2, List.length_cons, h8, List.length_cons], ?_⟩
      · change axpyK a l c _ = _
        rw [h1]
        exact h7 _
      · refine starts_cons.2 ⟨?_, h9.congr fun i _ => ?_⟩
        · rw [h5, polL_cons, add_mul, mul_assoc, ← add_assoc, coeff_add (p + _), coeff_X_mul_zero,
            add_zero]
        · rw [polL_cons, add_mul, mul_assoc, ← add_assoc, coeff_divX, coeff_add (p + _),
            coeff_X_mul, coeff_add (divX _), coeff_divX]

/-- The list `l + X ^ o * u c`, cut to the length of `l`. -/
def shiftK (c u : List ℤ) (o : ℕ) : List ℤ → (List ℤ → β) → β :=
  Nat.rec (motive := fun _ => List ℤ → (List ℤ → β) → β) (mulK c u)
    (fun _ ih l k => List.rec (motive := fun _ => β) (k []) (fun h t _ => ih t fun t => k (h :: t))
      l) o

private theorem shiftK_eq (c u : List ℤ) : ∀ (o : ℕ) (l : List ℤ) {p : ℤ[X]}, Starts l p → ∃
    l' : List ℤ,
    (∀ {β : Type} (k : List ℤ → β), shiftK c u o l k = k l') ∧ l'.length = l.length ∧
      Starts l' (p + X ^ o * (polL u * polL c))
  | 0, l, p, h => by rw [pow_zero, one_mul]; exact mulK_eq c u l h
  | o + 1, [], p, _ => ⟨[], fun _ => rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | o + 1, x :: t, p, h => by
    obtain ⟨h5, h6⟩ := starts_cons.1 h
    obtain ⟨t', h7, h8, h9⟩ := shiftK_eq c u o t h6
    have e1 : X ^ (o + 1) * (polL u * polL c) = X * (X ^ o * (polL u * polL c)) := by ring
    refine ⟨x :: t', fun k => h7 _, congrArg Nat.succ h8, starts_cons.2
        ⟨?_, h9.congr fun i _ => ?_⟩⟩
    · rw [e1, coeff_add, coeff_X_mul_zero, add_zero, h5]
    · rw [e1, coeff_divX, coeff_add, coeff_X_mul, coeff_add, coeff_divX]

/-! ### The polynomials in the variable of the leg -/

/-- The products of two lists, as far as both reach, computed first. -/
def zipK (ps : List ℕ) : List ℤ → (List ℤ → β) → β :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → β) → β) (fun _ k => k [])
    (fun p _ ih c k => List.rec (motive := fun _ => β) (k [])
      (fun y c _ => bindM (Int.mul y (Int.ofNat p)) fun z => ih c fun l => k (z :: l)) c) ps

/-- The result of `zipK`: the products of the coefficients with the numbers `ps`. -/
theorem zipK_eq : ∀ (ps : List ℕ) (c : List ℤ), ∃ l' : List ℤ,
    (∀ {β : Type} (k : List ℤ → β), zipK ps c k = k l') ∧
      ∀ i < ps.length, l'.getD i 0 = c.getD i 0 * ps.getD i 0
  | [], _ => ⟨[], fun _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | p :: ps, [] => ⟨[], fun _ => rfl, fun i _ => by simp⟩
  | p :: ps, y :: c => by
    obtain ⟨l', h1, h2⟩ := zipK_eq ps c
    refine ⟨y * p :: l', fun k => ?_, fun i hi => ?_⟩
    · change bindM (y * (p : ℤ)) (fun z => zipK ps c fun l => k (z :: l)) = _
      rw [bindM_eq, h1]
    · cases i with
      | zero => simp
      | succ i => simpa using h2 i (Nat.lt_of_succ_lt_succ hi)

/-- The change of the variable `cv` is, up to the order `n`, the multiplication of the list `pre l`
with the numbers `ps`. -/
structure ConvK (cv pre : List ℤ → List ℤ) (ps : List ℕ) (D n : ℕ) : Prop where
  len : ps.length = n
  eq : ∀ l : List ℤ, l.length ≤ D + 1 → ∀ i < n, (cv l).getD i 0 = (pre l).getD i 0 * ps.getD i 0

/-- The coefficients of a product up to an order depend only on the coefficients up to it. -/
theorem coeff_mul_congr {n : ℕ} {p q r : ℤ[X]} (h : ∀ i < n, q.coeff i = r.coeff i) {i : ℕ}
    (hi : i < n) : (p * q).coeff i = (p * r).coeff i := by
  rw [coeff_mul, coeff_mul]
  exact sum_congr rfl fun a ha => by
    rw [h a.2 (by have := mem_antidiagonal.1 ha; omega)]

/-! ### Reading the further rows in parallel -/

/-- The entries of a further row that are not read yet. -/
abbrev Rest := List (ℕ × List ℤ)

/-- The first entry with the number `j`. -/
def getE (r : Rest) (j : ℕ) : List ℤ :=
  List.rec [] (fun p _ ih => bif Nat.beq p.1 j then p.2 else ih) r

/-- The numbers of the entries increase from `j` on. -/
def sorted (r : Rest) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih j => and (Nat.ble j p.1) (ih (Nat.succ p.1))) r

private theorem getE_of_sorted : ∀ {r : Rest} {j i : ℕ}, sorted r j = true → i < j → getE r i = []
  | [], _, _, _, _ => rfl
  | p :: r, j, i, h, hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have h1 := Nat.le_of_ble_eq_true h1
    change (bif Nat.beq p.1 i then p.2 else getE r i) = _
    rw [beq_ne (by omega), Bool.cond_false]
    exact getE_of_sorted h2 (by omega)

private theorem sorted_mono : ∀ {r : Rest} {j i : ℕ}, sorted r j = true → i ≤ j → sorted r i = true
  | [], _, _, _, _ => rfl
  | p :: r, j, i, h, hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    exact (Bool.and_eq_true _ _).to_iff.2
      ⟨Nat.ble_eq_true_of_le (hi.trans (Nat.le_of_ble_eq_true h1)), h2⟩

/-- The further rows with their weights. -/
abbrev Reads := List (Weight × Rest)

/-- The entries for the function `j`, in the variable of the leg, and the remaining rows. -/
def stepK (pre : List ℤ → List ℤ) (ps : List ℕ) (j : ℕ) (R : Reads) :
    (List (Weight × List ℤ) → Reads → β) → β :=
  List.rec (motive := fun _ => (List (Weight × List ℤ) → Reads → β) → β) (fun k => k [] [])
    (fun w _ ih k => Prod.rec (motive := fun _ => β)
        (fun w r => List.rec (motive := fun _ => β) (ih k)
      (fun p r _ => Bool.rec (ih fun A R => k A ((w, p :: r) :: R))
        (zipK ps (pre p.2) fun c => ih fun A R => k ((w, c) :: A) ((w, r) :: R))
          (Nat.beq p.1 j)) r) w) R

/-- The entries of a row without the first ones, whose numbers are below `a`. -/
def skipE (a : ℕ) (r : Rest) : (Rest → β) → β :=
  List.rec (motive := fun _ => (Rest → β) → β) (fun k => k [])
    (fun p r ih k => Bool.rec (k (p :: r)) (ih k) (Nat.blt p.1 a)) r

/-- The same for all rows. -/
def skipK (a : ℕ) (R : Reads) : (Reads → β) → β :=
  List.rec (motive := fun _ => (Reads → β) → β) (fun k => k [])
    (fun w _ ih k => skipE a w.2 fun r => ih fun R => k ((w.1, r) :: R)) R

/-- The sum over the further rows, for the power `t` of the logarithm and the function `j`. -/
def total (cv : List ℤ → List ℤ) (t j : ℕ) (R : Reads) : ℤ[X] :=
  (R.map fun w => X ^ w.1.1 * (polL (w.1.2.getD t []) * polL (cv (getE w.2 j)))).sum

/-- The same for the entries of one function. -/
def totalA (t : ℕ) (A : List (Weight × List ℤ)) : ℤ[X] :=
  (A.map fun w => X ^ w.1.1 * (polL (w.1.2.getD t []) * polL w.2)).sum

/-- The rows are sorted from `j` on, and the degrees are at most `D`. -/
def RowsOk (R : Reads) (D j : ℕ) : Prop :=
  ∀ w ∈ R, sorted w.2 j = true ∧ ∀ p ∈ w.2, p.2.length ≤ D + 1

variable {cv pre : List ℤ → List ℤ} {ps : List ℕ} {D n : ℕ}

private theorem skipE_eq (a : ℕ) : ∀ {r : Rest} {j₀ : ℕ}, sorted r j₀ = true → ∃ r' : Rest,
    (∀ {β : Type} (k : Rest → β), skipE a r k = k r') ∧ sorted r' a = true ∧ (∀ p ∈ r', p ∈ r) ∧
      ∀ j, a ≤ j → getE r' j = getE r j
  | [], _, _ => ⟨[], fun _ => rfl, rfl, fun _ h => h, fun _ _ => rfl⟩
  | p :: r, j₀, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have e1 {β : Type} (k : Rest → β) : skipE a (p :: r) k =
      Bool.rec (k (p :: r)) (skipE a r k) (Nat.blt p.1 a) := rfl
    cases hb : Nat.blt p.1 a with
    | false =>
      refine ⟨p :: r, fun k => by rw [e1, hb], ?_, fun _ h => h, fun _ _ => rfl⟩
      refine (Bool.and_eq_true _ _).to_iff.2 ⟨Nat.ble_eq_true_of_le ?_, h2⟩
      by_contra h3
      rw [Nat.blt_eq.mpr (not_le.1 h3)] at hb
      exact Bool.noConfusion hb
    | true =>
      obtain ⟨r', h3, h4, h5, h6⟩ := skipE_eq a h2
      refine ⟨r', fun k => by rw [e1, hb]; exact h3 k, h4, fun q hq => List.mem_cons_of_mem
          _ (h5 q hq),
        fun j hj => ?_⟩
      have e2 : getE (p :: r) j = bif Nat.beq p.1 j then p.2 else getE r j := rfl
      have h7 := Nat.blt_eq.mp hb
      rw [e2, beq_ne (by omega), Bool.cond_false, h6 j hj]

/-- The rows without the entries below `a` give the same sums from the function `a` on. -/
theorem skipK_eq (cv : List ℤ → List ℤ) (a : ℕ) : ∀ {R : Reads}, RowsOk R D 0 → ∃ R' : Reads,
    (∀ {β : Type} (k : Reads → β), skipK a R k = k R') ∧ RowsOk R' D a ∧
      ∀ t j, a ≤ j → total cv t j R' = total cv t j R
  | [], _ => ⟨[], fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl⟩
  | (w, r) :: R, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 h
    obtain ⟨r', h4, h5, h6, h7⟩ := skipE_eq a h1
    obtain ⟨R', h8, h9, h10⟩ := skipK_eq cv a h3
    refine ⟨(w, r') :: R', fun k => ?_, List.forall_mem_cons.2
        ⟨⟨h5, fun p hp => h2 p (h6 p hp)⟩, h9⟩,
      fun t j hj => ?_⟩
    · change skipE a r (fun r => skipK a R fun R => k ((w, r) :: R)) = _
      rw [h4]
      exact h8 _
    · have e1 (r : Rest) (R : Reads) : total cv t j ((w, r) :: R) =
        X ^ w.1 * (polL (w.2.getD t []) * polL (cv (getE r j))) + total cv t j R := rfl
      rw [e1, e1, h7 j hj, h10 t j hj]

private theorem cv_nil (hc : ConvK cv pre ps D n) (hp : pre [] = [] ∨ ∀ i, (pre []).getD i 0 = 0)
    {i : ℕ} (hi : i < n) : (polL (cv [])).coeff i = 0 := by
  rw [coeff_polL, hc.eq [] (Nat.zero_le _) i hi]
  rcases hp with h | h
  · simp [h]
  · rw [h, zero_mul]

private theorem stepK_eq (hc : ConvK cv pre ps D n) (hp : pre [] = [] ∨ ∀ i, (pre []).getD i 0 = 0)
    (j : ℕ) : ∀ {R : Reads}, RowsOk R D j → ∃ (A : List (Weight × List ℤ)) (R' : Reads),
      (∀ {β : Type} (k : List (Weight × List ℤ) → Reads → β), stepK pre ps j R k = k A R') ∧
      RowsOk R' D (j + 1) ∧ (∀ t, ∀ i < n, (total cv t j R).coeff i = (totalA t A).coeff i) ∧
      ∀ t, ∀ j' > j, ∀ i < n, (total cv t j' R).coeff i = (total cv t j' R').coeff i
  | [], _ => ⟨[], [], fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
  | (w, r) :: R, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 h
    obtain ⟨A, R', h4, h5, h6, h7⟩ := stepK_eq hc hp j h3
    have e1 (t j' : ℕ) : total cv t j' ((w, r) :: R) =
      X ^ w.1 * (polL (w.2.getD t []) * polL (cv (getE r j'))) + total cv t j' R := rfl
    have e0 (t j' i : ℕ) (hi : i < n) (h0 : getE r j' = []) :
        (X ^ w.1 * (polL (w.2.getD t []) * polL (cv (getE r j')))).coeff i = 0 := by
      rw [h0, ← mul_assoc, coeff_mul_congr (r := 0) (fun i hi => by
        rw [cv_nil hc hp hi, coeff_zero]) hi, mul_zero, coeff_zero]
    cases r with
    | nil =>
      refine ⟨A, R', h4, h5, fun t i hi => ?_, fun t j' hj i hi => ?_⟩
      · rw [e1, coeff_add, e0 t j i hi rfl, zero_add, h6 t i hi]
      · rw [e1, coeff_add, e0 t j' i hi rfl, zero_add, h7 t j' hj i hi]
    | cons p r =>
      obtain ⟨h8, h9⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
      have h8 := Nat.le_of_ble_eq_true h8
      obtain ⟨h10, h11⟩ := List.forall_mem_cons.1 h2
      have e2 (j' : ℕ) : getE (p :: r) j' = bif Nat.beq p.1 j' then p.2 else getE r j' := rfl
      cases hb : Nat.beq p.1 j with
      | false =>
        have hne : p.1 ≠ j := fun h' => by rw [h', Nat.beq_refl] at hb; exact Bool.noConfusion hb
        refine ⟨A, (w, p :: r) :: R', fun {γ} k => ?_, List.forall_mem_cons.2 ⟨⟨?_, h2⟩, h5⟩,
          fun t i hi => ?_, fun t j' hj i hi => ?_⟩
        · change Bool.rec (motive := fun _ => γ) _ _ (Nat.beq p.1 j) = _
          rw [hb]
          exact h4 _
        · exact (Bool.and_eq_true _ _).to_iff.2 ⟨Nat.ble_eq_true_of_le (by omega), h9⟩
        · rw [e1, coeff_add, h6 t i hi, e0 t j i hi, zero_add]
          exact getE_of_sorted (r := p :: r) (j := j + 1)
            ((Bool.and_eq_true _ _).to_iff.2 ⟨Nat.ble_eq_true_of_le (by omega), h9⟩) (by omega)
        · have e3 : total cv t j' ((w, p :: r) :: R') = X ^ w.1 * (polL (w.2.getD t []) *
            polL (cv (getE (p :: r) j'))) + total cv t j' R' := rfl
          rw [e1, e3, coeff_add, coeff_add, h7 t j' hj i hi]
      | true =>
        have hpj := Nat.eq_of_beq_eq_true hb
        obtain ⟨c, h12, h13⟩ := zipK_eq ps (pre p.2)
        refine ⟨(w, c) :: A, (w, r) :: R', fun {γ} k => ?_,
          List.forall_mem_cons.2 ⟨⟨hpj ▸ h9, h11⟩, h5⟩, fun t i hi => ?_, fun t j' hj i hi => ?_⟩
        · change Bool.rec (motive := fun _ => γ) _ _ (Nat.beq p.1 j) = _
          rw [hb]
          change zipK ps (pre p.2) _ = _
          rw [h12]
          exact h4 _
        · have e3 : totalA t ((w, c) :: A) = X ^ w.1 * (polL (w.2.getD t []) * polL c) +
            totalA t A := rfl
          rw [e1, e3, coeff_add, coeff_add, h6 t i hi, e2, hb, Bool.cond_true, ← mul_assoc,
              ← mul_assoc,
            coeff_mul_congr (fun i hi => ?_) hi]
          rw [coeff_polL, coeff_polL, h13 i (hc.len ▸ hi), hc.eq _ h10 i hi]
        · have e3 : total cv t j' ((w, r) :: R') = X ^ w.1 * (polL (w.2.getD t []) *
            polL (cv (getE r j'))) + total cv t j' R' := rfl
          rw [e1, e3, coeff_add, coeff_add, h7 t j' hj i hi, e2, beq_ne (by omega), Bool.cond_false]

/-- The sum of the multiples, for the power `t` of the logarithm. -/
def sumK (t : ℕ) (A : List (Weight × List ℤ)) : List ℤ → (List ℤ → β) → β :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → β) → β) (fun l k => k l)
    (fun w _ ih l k => List.rec (motive := fun _ => β) (ih l k)
      (fun a u _ => shiftK w.2 (a :: u) w.1.1 l fun l => ih l k) (w.1.2.getD t [])) A

private theorem sumK_eq (t : ℕ) : ∀ (A : List (Weight × List ℤ)) (l : List ℤ) {p : ℤ[X]},
    Starts l p →
    ∃ l' : List ℤ, (∀ {β : Type} (k : List ℤ → β), sumK t A l k = k l') ∧ l'.length = l.length ∧
      Starts l' (p + totalA t A)
  | [], l, p, h => ⟨l, fun _ => rfl, rfl, by simpa [totalA] using h⟩
  | (w, c) :: A, l, p, h => by
    have e1 : totalA t ((w, c) :: A) = X ^ w.1 * (polL (w.2.getD t []) * polL c) + totalA t A := rfl
    have e2 {β : Type} (k : List ℤ → β) : sumK t ((w, c) :: A) l k =
      List.rec (motive := fun _ => β) (sumK t A l k)
        (fun a u _ => shiftK c (a :: u) w.1 l fun l => sumK t A l k) (w.2.getD t []) := rfl
    cases hu : w.2.getD t [] with
    | nil =>
      obtain ⟨l', h1, h2, h3⟩ := sumK_eq t A l h
      refine ⟨l', fun k => ?_, h2, ?_⟩
      · rw [e2, hu]; exact h1 k
      · rw [e1, hu]; simpa using h3
    | cons a u =>
      obtain ⟨l₁, h1, h2, h3⟩ := shiftK_eq c (a :: u) w.1 l h
      obtain ⟨l', h4, h5, h6⟩ := sumK_eq t A l₁ h3
      refine ⟨l', fun k => ?_, h5.trans h2, ?_⟩
      · rw [e2, hu]; exact (h1 _).trans (h4 k)
      · rw [e1, hu, ← add_assoc]; exact h6

/-- The sums for the powers `t, …, t + T - 1` of the logarithm; `l` is a list of zeros. -/
def logsUpK (A : List (Weight × List ℤ)) (l : List ℤ) (T : ℕ) :
    ℕ → (List (List ℤ) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℤ) → β) → β) (fun _ k => k [])
    (fun _ ih t k => sumK t A l fun x => ih (Nat.succ t) fun L => k (x :: L)) T

/-- The result of `logsUpK`: the sums for each power of the logarithm. -/
theorem logsUpK_eq (A : List (Weight × List ℤ)) (n : ℕ) : ∀ (T t₀ : ℕ), ∃ L : List (List ℤ),
    (∀ {β : Type} (k : List (List ℤ) → β), logsUpK A (List.replicate n 0) T t₀ k = k L) ∧
      ∀ t < T, (L.getD t []).length = n ∧ Starts (L.getD t []) (totalA (t₀ + t) A)
  | 0, _ => ⟨[], fun _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | T + 1, t₀ => by
    have h0 : Starts (List.replicate n 0) 0 := fun i _ => by
      rw [coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    obtain ⟨x, h1, h2, h3⟩ := sumK_eq t₀ A _ h0
    obtain ⟨L, h4, h5⟩ := logsUpK_eq A n T (t₀ + 1)
    refine ⟨x :: L, fun k => ?_, fun t ht => ?_⟩
    · change sumK t₀ A _ _ = _
      rw [h1]
      exact h4 _
    · cases t with
      | zero => exact ⟨by simpa using h2, by simpa using h3⟩
      | succ t =>
        have := h5 t (Nat.lt_of_succ_lt_succ ht)
        rw [show t₀ + (t + 1) = t₀ + 1 + t by omega]
        simpa using this

/-- **The loop over the functions**: the test `f j K c` for each column `c` of the list `S`, where
`K` contains the sums for the function `j`. -/
def colsK {α : Type} (pre : List ℤ → List ℤ) (ps : List ℕ) (z : List ℤ) (T : ℕ)
    (f : ℕ → List (List ℤ) → α → Bool) (S : List α) : ℕ → Reads → Bool :=
  List.rec (motive := fun _ => ℕ → Reads → Bool) (fun _ _ => true)
    (fun c _ ih j R => stepK pre ps j R fun A R => logsUpK A z T 0 fun K =>
      and (f j K c) (bindN (Nat.succ j) fun j => ih j R)) S

/-- **The loop over the functions is sound**: each column passes the test `f` with the sums of
its function. -/
theorem colsK_sound {α : Type} (hc : ConvK cv pre ps D n)
    (hp : pre [] = [] ∨ ∀ i, (pre []).getD i 0 = 0) {T : ℕ} {f : ℕ → List (List ℤ) → α → Bool} :
    ∀ {S : List α} {j₀ : ℕ} {R : Reads}, RowsOk R D j₀ →
      colsK pre ps (List.replicate n 0) T f S j₀ R = true → ∀ j < S.length, ∃ c K, S[j]? = some c ∧
        f (j₀ + j) K c = true ∧
          ∀ t < T, (K.getD t []).length = n ∧ Starts (K.getD t []) (total cv t (j₀ + j) R)
  | [], _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | c :: S, j₀, R, hR, h, j, hj => by
    obtain ⟨A, R', h1, h2, h3, h4⟩ := stepK_eq hc hp j₀ hR
    obtain ⟨K, h5, h6⟩ := logsUpK_eq A n T 0
    replace h : stepK pre ps j₀ R (fun A R => logsUpK A (List.replicate n 0) T 0 fun K =>
      and (f j₀ K c) (colsK pre ps (List.replicate n 0) T f S (j₀ + 1) R)) = true := h
    rw [h1, h5, Bool.and_eq_true] at h
    cases j with
    | zero =>
      refine ⟨c, K, rfl, h.1, fun t ht => ⟨(h6 t ht).1, (h6 t ht).2.congr fun i hi => ?_⟩⟩
      rw [(h6 t ht).1] at hi
      rw [add_zero, zero_add, h3 t i hi]
    | succ j =>
      obtain ⟨c', K', h7, h8, h9⟩ := colsK_sound hc hp h2 h.2 j (Nat.lt_of_succ_lt_succ hj)
      rw [show j₀ + 1 + j = j₀ + (j + 1) by omega] at h8 h9
      refine ⟨c', K', by simpa using h7, h8, fun t ht => ⟨(h9 t ht).1, (h9 t ht).2.congr
        fun i hi => ?_⟩⟩
      rw [(h9 t ht).1] at hi
      exact h4 t _ (by omega) i hi

/-! ### The further rows of an end -/

/-- The further rows with their weights; rows with the weight zero are left out. -/
def rowsOf (Xs : List Further) : List Weight → Reads :=
  List.rec (motive := fun _ => List Weight → Reads) (fun _ => [])
    (fun X _ ih w => List.rec (motive := fun _ => Reads) (ih w.tail)
      (fun _ _ _ => (w.headD (0, []), X.2) :: ih w.tail) (w.headD (0, [])).2) Xs

private theorem getE_eq (X : Further) (j : ℕ) : getE X.2 j = X.get j := rfl

/-- The sum over the rows that `rowsOf` gives is the sum `comb` over all further rows. -/
theorem total_rowsOf (cv : List ℤ → List ℤ) (t j : ℕ) : ∀ (Xs : List Further) (w : List Weight),
    total cv t j (rowsOf Xs w) = polL (comb cv (fun X => X.get j) t Xs w)
  | [], _ => rfl
  | X :: Xs, w => by
    have h1 : polL (comb cv (fun X => X.get j) t (X :: Xs) w) = Polynomial.X ^ (w.headD (0, [])).1 *
        (polL ((w.headD (0, [])).2.getD t []) * polL (cv (X.get j))) +
          polL (comb cv (fun X => X.get j) t Xs w.tail) := by
      change polL (addL _ _) = _
      rw [polL_addL, polL_shiftL, polL_mulL]
      rfl
    have h2 : rowsOf (X :: Xs) w = List.rec (motive := fun _ => Reads) (rowsOf Xs w.tail)
      (fun _ _ _ => (w.headD (0, []), X.2) :: rowsOf Xs w.tail) (w.headD (0, [])).2 := rfl
    rw [h1, h2, ← total_rowsOf cv t j Xs w.tail]
    generalize w.headD (0, []) = v
    obtain ⟨o, b⟩ := v
    cases b with
    | nil => simp
    | cons a u => rfl

/-- All further rows are sorted. -/
def rowsSorted (Xs : List Further) : Bool := Xs.all fun X => sorted X.2 0

/-- The rows that `rowsOf` gives satisfy `RowsOk` if the entries are sorted and the degrees are
small. -/
theorem rowsOk_rowsOf (D : ℕ) : ∀ {Xs : List Further} (w : List Weight), furtherDeg Xs D = true →
    rowsSorted Xs = true → RowsOk (rowsOf Xs w) D 0
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | X :: Xs, w, h1, h2 => by
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
    obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
    have h7 := rowsOk_rowsOf D w.tail h4 h6
    have h8 : rowsOf (X :: Xs) w = List.rec (motive := fun _ => Reads) (rowsOf Xs w.tail)
      (fun _ _ _ => (w.headD (0, []), X.2) :: rowsOf Xs w.tail) (w.headD (0, [])).2 := rfl
    rw [h8]
    cases (w.headD (0, [])).2 with
    | nil => exact h7
    | cons a u =>
      refine List.forall_mem_cons.2 ⟨⟨h5, fun p hp => ?_⟩, h7⟩
      obtain ⟨-, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h3
      exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h3 p hp)

end

end QED.FourLoop.GroupV.Rows
