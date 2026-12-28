/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Renumber
public import QED.FourLoop.LoopB.SolvedTest

/-!
# From the certificates to the rows, with a verified solution

The certificates of the relations have their own numbers for the columns. The tables of a solution
have other ones: first the members and the free labels, then the open labels in the order of the
blocks. A function `τ` gives the old number of a new column, see `renum`.

* `matchOk`: the test that a stored relation is the form of a certificate;
* `Bits P M`: the statement `P i` holds for each bit `i` of the number `M`. Parts of a proof in any
  order are joined by `Bits.or`, and `Bits.all` compares the bits with all numbers below `m`;
* `Bits.of_forms`: the stored relations of a list of certificates tend to zero;
* `SRow`: a stored row with the form that reduces to it;
* `SolvedData.badSet`: the points that are left out;
* `SolvedData.final`: the rows with the numbers of their functions;
* `SolvedData.rows_vanish`: **the rows tend to zero**.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB.NumberB (RowsVanish)

variable {bad : Finset ℝ} {V : ℝ → ℝ → ℕ → ℝ}

/-! ### The columns -/

/-- The values of the old columns in the new ones. -/
def renamed (τ : ℕ → ℕ) (V : ℝ → ℝ → ℕ → ℝ) (d x : ℝ) (c : ℕ) : ℝ := V d x (τ c)

/-- **The test that `f` is the form `f₀` in new columns.** The entries stand in the same order. The
column `c` of `f` is the old column `τ c`. -/
def matchOk (τ : ℕ → ℕ) (f₀ : Form) : Form → Bool :=
  List.rec (motive := fun _ => Form → Bool) (fun f => f.isEmpty)
    (fun q _ ih f => List.rec (motive := fun _ => Bool) false
      (fun r f _ => and (Nat.beq (τ r.1) q.1) (and (zeroL (addL q.2 (scaleL (-1) r.2))) (ih f))) f)
    f₀

theorem matchOk_sum {τ : ℕ → ℕ} (x : ℝ) (v : ℕ → ℝ) : ∀ {f₀ f : Form}, matchOk τ f₀ f = true →
    f.sum (fun l => evp l x) (fun c => v (τ c)) = f₀.sum (fun l => evp l x) v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | q :: f₀, r :: f, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    have h4 : evp q.2 x + evp (scaleL (-1) r.2) x = 0 := by rw [← evp_addL, evp_of_zeroL h2]
    have h5 := matchOk_sum x v (show matchOk τ f₀ f = true from h3)
    simp only [Form.sum] at h5
    simp only [Form.sum, List.map_cons, List.sum_cons, h5, Nat.eq_of_beq_eq_true h1]
    rw [evp_scaleL] at h4
    push_cast at h4
    linear_combination -v q.1 * h4

/-- A stored relation tends to zero if the form of its certificate does. -/
theorem vanishes_of_match {τ : ℕ → ℕ} {f₀ f : Form} (h : matchOk τ f₀ f = true)
    (h0 : f₀.Vanishes bad V) : f.Vanishes bad (renamed τ V) :=
  h0.congr fun _ _ _ => Filter.Eventually.of_forall fun p =>
    (matchOk_sum p.2 (V p.1 p.2) h).symm

/-! ### Parts of a proof -/

/-- **The statement `P` holds for the bits of the number `M`.** -/
def Bits (P : ℕ → Prop) (M : ℕ) : Prop := ∀ i, M.testBit i = true → P i

theorem Bits.or {P : ℕ → Prop} {M M' : ℕ} (h : Bits P M) (h' : Bits P M') :
    Bits P (Nat.lor M M') := fun i hi => by
  have h1 : (M ||| M').testBit i = true := hi
  rw [Nat.testBit_or, Bool.or_eq_true] at h1
  exact h1.elim (h i) (h' i)

/-- All numbers below `m` are bits of `M`. -/
theorem Bits.all {P : ℕ → Prop} {M m : ℕ} (h : Bits P M)
    (e : Nat.beq M (Nat.pred (Nat.pow 2 m)) = true) : ∀ i < m, P i := fun i hi => h i <| by
  rw [Nat.eq_of_beq_eq_true e]
  change (2 ^ m - 1).testBit i = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

/-- The numbers of a list as bits. -/
def bitsOf (l : List (ℕ × Form)) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.lor (Nat.shiftLeft 1 q.1) ih) l

/-- **The test of a list of certificates**: with its number `i` each one is the relation `f i`. -/
def matchAll (τ : ℕ → ℕ) (f : ℕ → Form) (l : List (ℕ × Form)) : Bool :=
  l.all fun q => matchOk τ q.2 (f q.1)

/-- **The stored relations of a list of certificates tend to zero.** -/
theorem Bits.of_forms {τ : ℕ → ℕ} {f : ℕ → Form} : ∀ {l : List (ℕ × Form)},
    matchAll τ f l = true → RowsVanish bad V l →
      Bits (fun i => (f i).Vanishes bad (renamed τ V)) (bitsOf l)
  | [], _, _ => fun i hi => absurd hi (by rw [show bitsOf [] = 0 from rfl, Nat.zero_testBit]; simp)
  | q :: l, h, h' => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine Bits.or (fun i hi => ?_) (Bits.of_forms h2 h'.2)
    have h3 : (1 <<< q.1).testBit i = true := hi
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff] at h3
    subst h3
    exact vanishes_of_match h1 h'.1

/-- The same with the number of the bits. -/
theorem Bits.of_list {τ : ℕ → ℕ} {f : ℕ → Form} {M : ℕ} (l : List (ℕ × Form))
    (h : (Nat.beq (bitsOf l) M && matchAll τ f l) = true) (h' : RowsVanish bad V l) :
    Bits (fun i => (f i).Vanishes bad (renamed τ V)) M := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact Nat.eq_of_beq_eq_true h1 ▸ Bits.of_forms h2 h'

/-- **A test for the `n` numbers from `a` on.** -/
def testFrom (p : ℕ → Bool) (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih a => and (p a) (ih (Nat.succ a)))
    n a

theorem Range.of_test {p : ℕ → Bool} : ∀ {n a : ℕ}, testFrom p a n = true →
    Range (fun k => p k = true) a (a + n)
  | 0, _, _ => fun _ h1 h2 => absurd h2 (not_lt.2 h1)
  | n + 1, a, h => fun k h1 h2 => by
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h5
    · exact h3
    · exact Range.of_test (n := n) h4 k h5 (by omega)

/-- All numbers below `m`. -/
theorem Range.all {P : ℕ → Prop} {m : ℕ} (h : Range P 0 m) : ∀ k < m, P k :=
  fun k => h k (Nat.zero_le k)

/-! ### The rows -/

/-- **A stored row**: the form `F` of its certificate, the factors `L` of the form and `g` of the
row, the multipliers `u` of the open columns, given by their numbers, and the row itself, with the
coefficient `a` in the column `c` of the derivative and the entries `s` in other columns. -/
structure SRow where
  F : Form
  L : List ℤ
  g : List ℤ
  u : List (List ℤ × ℕ)
  c : ℕ
  a : List ℤ
  s : Form

/-- An empty row, for the places without one. -/
def noRow : SRow := ⟨[], [], [], [], 0, [], []⟩

/-- The row with its entries. -/
def SRow.form (q : SRow) : Form := (q.c, q.a) :: q.s

/-- The row with its entries in one number, which is computed from them. -/
def SRow.packed (Y : Lay) (q : SRow) : PRow := ⟨q.c, q.a, packNum Y [1] [1] q.s []⟩

namespace SolvedData

variable {S : SolvedData} {R : ℕ → SRow} {r K : ℕ} {τ : ℕ → ℕ}

/-- **The points that are left out**: the zeros of the denominators, of the determinants of the
blocks, and of the factors of the rows. -/
def badSet (S : SolvedData) (R : ℕ → SRow) (r : ℕ) : Finset ℝ :=
  S.solution.rowZeros (fun i => (R i).g) r

/-- The row `i` with the number of its function. The derivative of the function `j` has the column
`K + j`. -/
def final (R : ℕ → SRow) (K i : ℕ) : ℕ × Form := (Nat.sub (R i).c K, (R i).form)

/-- **The test of the row `i`**: its form reduces to it, the number has its entries, and its
columns have the same old numbers. -/
def lineOk (S : SolvedData) (R : ℕ → SRow) (τ : ℕ → ℕ) (i : ℕ) : Bool :=
  and (S.rowOk (R i).F (R i).L (R i).g (R i).u ((R i).packed S.Y))
    (and (packOk S.Y ((R i).packed S.Y) [1] [1] (R i).form [])
      (List.all (R i).form fun q => Nat.beq (τ q.1) q.1))

theorem lineOk_vanishes {i : ℕ} (hY : S.startOk = true) (h : S.lineOk R τ i = true)
    (h0 : (((R i).packed S.Y).form S.Y).Vanishes bad (renamed τ V)) :
    (final R K i).2.Vanishes bad V := by
  simp only [lineOk, startOk, Bool.and_eq_true] at h hY
  obtain ⟨h1, h2, h3⟩ := h
  simp only [rowOk, Bool.and_eq_true] at h1
  refine h0.congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  have h4 := packOk_sound hY.1 h1.2.1 (fun q hq => absurd hq List.not_mem_nil) h2 p.2
    (renamed τ V p.1 p.2)
  have h5 : evp [1] p.2 = 1 := by simp [evp]
  rw [h5, one_mul, one_mul, List.map_nil, List.sum_nil, add_zero] at h4
  change _ = _
  rw [h4]
  exact Solution.sum_congr fun q hq =>
    congrArg (V p.1 p.2) (Nat.eq_of_beq_eq_true (List.all_eq_true.1 h3 q hq))

/-- **The rows tend to zero.** The hypotheses are the tests of the solution, each of which can be
divided into parts, those of the rows, and that the stored forms tend to zero. -/
theorem rows_vanish (h0 : S.startOk = true) (h1 : ∀ j < S.m, S.entryOk j = true)
    (h2 : ∀ i < S.m, S.relOk i = true) (h3 : ∀ s < S.B, S.blockOk s = true)
    (h4 : ∀ i < S.m, S.factorOk i = true) (h5 : ∀ i < r, S.lineOk R τ i = true)
    (hf : ∀ i < S.m, (S.f i).Vanishes bad (renamed τ V))
    (hF : ∀ i < r, (R i).F.Vanishes bad (renamed τ V)) (hb : S.badSet R r ⊆ bad) :
    RowsVanish bad V ((List.range r).map (final R K)) := by
  have h6 := (ok h0 h1 h2 h3 h4).rows_vanish (R := fun i => (i, ((R i).packed S.Y).form S.Y)) hb
    hf hF fun i hi => reduces h0 h1 ((Bool.and_eq_true _ _).mp (h5 i hi)).1
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < r) →
      RowsVanish bad (renamed τ V) (l.map fun i => (i, ((R i).packed S.Y).form S.Y)) →
        RowsVanish bad V (l.map (final R K)) := by
    intro l
    induction l with
    | nil => exact fun _ _ => trivial
    | cons i l ih =>
      exact fun hl h => ⟨lineOk_vanishes h0 (h5 i (hl i List.mem_cons_self)) h.1,
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h.2⟩
  exact key _ (fun i hi => List.mem_range.1 hi) h6

end SolvedData

end QED.FourLoop.LoopB.Passage

end
