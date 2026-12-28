/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopB.SolvedTrees

/-!
# The row of a function that is a sum of labels

A function of the common list can be a sum of labels with integer coefficients, and the labels can
belong to several tables of certificates. In each table the labels of its part are functions with
derivatives of their own. The derivative of the part is a new column after those of the table, and
the parts are new columns after those of the common list.

* `sumSide l`, `partVal l`: the sum of the labels of `l` with their coefficients, and the value of
  its derivative; `extVal_slope_sum`: the column of the derivative of such a function;
* `withCols V c₀ P`: the values `V` with the new columns `P 0`, `P 1`, … from the number `c₀` on;
* `Form.Vanishes.withCols`, `Form.Vanishes.of_withCols`: forms without the new columns;
* `sumForm c₀ w`: the relation between the column `c₀` and the columns of `w`, and
  `sumForm_vanishes`: **the relation of a column which is a sum**;
* `part_vanishes`: the relation in a table, `whole_vanishes`: that in the common list;
* `Within.vanishes_part`: **the row of a part in the common list**.

The combination of these relations with the derivatives of the single labels, and with the rows of
the parts, is tested by `Form.Vanishes.of_cmb`.

**The signs.** A form is a sum which tends to zero, with all its terms on one side. The row of the
derivative `F'` of a function has the form `q * F' + ∑ j, f j * F j`, so that
`F' = -(∑ j, f j * F j) / q`: the coefficients `f j` have the opposite sign to those of the
derivative. In `sumForm c w` the column `c` has the coefficient `-1` and the columns of `w` have
their own coefficients. If the derivative of the label `j` has the form `F' j + r j`, then the form
of the derivative `P` of `∑ j, a j * F j` is `P + ∑ j, a j * r j`. It is the sum of `a j` times the
forms of the labels, minus the form `sumForm`.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology
open QED.Algebra.CompactCert (dgt)
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB (one RowsVanish)

variable {bad : Finset ℝ} {K N K' N' n : ℕ} {s : List ℕ}

/-! ### Sums of labels -/

/-- The sum of the labels of `l` with integer coefficients. -/
def sumSide (l : List (ℕ × ℤ)) : Side := l.map fun q => (q.1, [(0, 0, q.2)])

/-- The value of the derivative of a label. -/
def slopeVal (κ : ℕ) (d x : ℝ) : ℝ :=
  (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (one κ))).re

/-- The value of the derivative of a sum of labels. -/
def partVal (l : List (ℕ × ℤ)) (d x : ℝ) : ℝ := (l.map fun q => (q.2 : ℝ) * slopeVal q.1 d x).sum

theorem sideVal_slope_single (I : ℕ → ℂ) (x y : ℂ) (κ : ℕ) (a : ℤ) :
    sideVal I x y (slopeSide [(κ, [(0, 0, a)])]) = a * sideVal I x y (slopeSide (one κ)) := by
  have h (a : ℤ) : slopeSide [(κ, [(0, 0, a)])] = (κ, []) ::
      ((nthL loops (κ / 16 ^ 14)).filter fun h => !Nat.beq (dgt κ h) 6).map
        (raised κ [(0, 0, a)]) := by
    simp [slopeSide, diffX]
  rw [one, h, h, sideVal_cons, sideVal_cons, mul_add]
  refine congrArg₂ _ (by simp [Poly.eval]) ?_
  induction (nthL loops (κ / 16 ^ 14)).filter fun h => !Nat.beq (dgt κ h) 6 with
  | nil => simp [sideVal]
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, sideVal_cons, sideVal_cons, mul_add, ih]
    refine congrArg (· + _) ?_
    simp only [raised, Poly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring

/-- The derivative of a sum is the sum of the derivatives. -/
theorem re_slope_sum (d x : ℝ) : ∀ l : List (ℕ × ℤ),
    (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (sumSide l))).re = partVal l d x
  | [] => by simp [sumSide, slopeSide, sideVal, partVal]
  | q :: l => by
    have h1 : slopeSide (sumSide (q :: l)) =
        slopeSide [(q.1, [(0, 0, q.2)])] ++ slopeSide (sumSide l) := by
      simp [sumSide, slopeSide]
    have h2 : partVal (q :: l) d x = (q.2 : ℝ) * slopeVal q.1 d x + partVal l d x := rfl
    rw [h1, sideVal_append, sideVal_slope_single, Complex.add_re, re_slope_sum d x l, h2]
    refine congrArg (· + _) ?_
    rw [slopeVal, ← Complex.re_ofReal_mul]
    push_cast
    rfl

/-- **The column of the derivative of a function that is a sum of labels.** The order of the labels
does not matter. -/
theorem extVal_slope_sum {S : Fin K → Side} (hN : N ≤ K) {j : ℕ} (hj : j < N) {l : List (ℕ × ℤ)}
    (h : (S ⟨j, hj.trans_le hN⟩).Perm (sumSide l)) (d x : ℝ) :
    extVal S N d x (K + j) = partVal l d x := by
  rw [extVal_slope S hN d x ⟨j, hj⟩, ← re_slope_sum]
  exact congrArg Complex.re ((slopeSide_perm h).map _).sum_eq

theorem partVal_append (l l' : List (ℕ × ℤ)) (d x : ℝ) :
    partVal (l ++ l') d x = partVal l d x + partVal l' d x := by simp [partVal]

theorem partVal_flatten (d x : ℝ) : ∀ L : List (List (ℕ × ℤ)),
    partVal L.flatten d x = (L.map fun l => partVal l d x).sum
  | [] => rfl
  | l :: L => by
    rw [List.flatten_cons, partVal_append, partVal_flatten d x L, List.map_cons, List.sum_cons]

/-! ### New columns -/

/-- **The values with new columns** from the number `c₀` on. -/
def withCols (V : ℝ → ℝ → ℕ → ℝ) (c₀ : ℕ) (P : ℕ → ℝ → ℝ → ℝ) (d x : ℝ) (c : ℕ) : ℝ :=
  if c < c₀ then V d x c else P (c - c₀) d x

/-- The test that all columns of a form are below `c₀`. -/
def below (c₀ : ℕ) (f : Form) : Bool := f.all fun q => Nat.blt q.1 c₀

section

variable {V : ℝ → ℝ → ℕ → ℝ} {P : ℕ → ℝ → ℝ → ℝ} {c₀ : ℕ} {f : Form}

theorem withCols_old {c : ℕ} (h : c < c₀) (d x : ℝ) : withCols V c₀ P d x c = V d x c :=
  ite_eq_left h

theorem withCols_new (t : ℕ) (d x : ℝ) : withCols V c₀ P d x (c₀ + t) = P t d x := by
  rw [withCols, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The form in other columns with the same values. -/
theorem Form.Vanishes.map {V' : ℝ → ℝ → ℕ → ℝ} {σ : ℕ → ℕ} (h : f.Vanishes bad V)
    (hs : ∀ q ∈ f, ∀ d x, V d x q.1 = V' d x (σ q.1)) :
    Form.Vanishes bad V' (f.map fun q => (σ q.1, q.2)) := by
  refine h.congr fun _ _ _ => Eventually.of_forall fun p => ?_
  change Form.sum _ _ _ = Form.sum _ _ _
  rw [Form.sum, Form.sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q hq => by
    simp only [Function.comp_apply, hs q hq])

theorem below_spec (h : below c₀ f = true) : ∀ q ∈ f, q.1 < c₀ := fun q hq =>
  Nat.le_of_ble_eq_true (List.all_eq_true.1 h q hq)

/-- A form without the new columns tends to zero for the values with them. -/
theorem Form.Vanishes.withCols (h : f.Vanishes bad V) (hf : below c₀ f = true) :
    f.Vanishes bad (withCols V c₀ P) := by
  have h1 := h.map (σ := id) fun q hq d x => (withCols_old (P := P) (below_spec hf q hq) d x).symm
  simpa using h1

/-- A form without the new columns tends to zero also for the values without them. -/
theorem Form.Vanishes.of_withCols (h : f.Vanishes bad (Passage.withCols V c₀ P))
    (hf : below c₀ f = true) : f.Vanishes bad V := by
  have h1 := h.map (σ := id) fun q hq d x => withCols_old (P := P) (below_spec hf q hq) d x
  simpa using h1

/-- The same for a list of forms. -/
theorem rows_withCols : ∀ {l : List (ℕ × Form)}, (l.all fun q => below c₀ q.2) = true →
    RowsVanish bad V l → RowsVanish bad (withCols V c₀ P) l
  | [], _, _ => trivial
  | _ :: _, h, h' => ⟨h'.1.withCols ((Bool.and_eq_true _ _).mp h).1,
      rows_withCols ((Bool.and_eq_true _ _).mp h).2 h'.2⟩

/-! ### Relations of sums -/

/-- The relation between the column `c` and the sum of the columns of `w`. -/
def sumForm (c : ℕ) (w : List (ℕ × ℤ)) : Form := (c, [-1]) :: w.map fun q => (q.1, [q.2])

/-- **The relation of a column that is a sum of others.** -/
theorem sumForm_vanishes {c : ℕ} {w : List (ℕ × ℤ)}
    (h : ∀ d x, V d x c = (w.map fun q => (q.2 : ℝ) * V d x q.1).sum) :
    (sumForm c w).Vanishes bad V := by
  have h0 : ∀ d x : ℝ, Form.sum (fun l => evp l x) (V d x) (sumForm c w) = 0 := fun d x => by
    rw [sumForm, Form.sum, List.map_cons, List.sum_cons, List.map_map, h]
    have h1 : ((fun q : ℕ × List ℤ => evp q.2 x * V d x q.1) ∘ fun q : ℕ × ℤ => (q.1, [q.2])) =
        fun q => (q.2 : ℝ) * V d x q.1 := funext fun q => by simp [evp]
    rw [h1]
    simp [evp]
  intro x₀ _ _
  simp only [h0]
  exact tendsto_const_nhds

/-- **The derivative of a part in its table.** The labels of `w`, given by their numbers `j < N` as
functions of the table, are those of `l`. The new column has the number `K + N`. -/
theorem part_vanishes {label : Fin K → ℕ} (hN : N ≤ K) {w l : List (ℕ × ℤ)}
    (hw : ∀ q ∈ w, q.1 < N)
    (hl : (w.map fun q => (if h : q.1 < K then label ⟨q.1, h⟩ else 0, q.2)) = l) :
    (sumForm (K + N) (w.map fun q => (K + q.1, q.2))).Vanishes bad
      (withCols (extVal (fun j => one (label j)) N) (K + N) fun _ => partVal l) := by
  subst hl
  refine sumForm_vanishes fun d x => ?_
  have h0 := withCols_new (V := extVal (fun j => one (label j)) N) (c₀ := K + N)
    (P := fun _ => partVal (w.map fun q => (if h : q.1 < K then label ⟨q.1, h⟩ else 0, q.2))) 0 d x
  rw [add_zero] at h0
  rw [h0, partVal, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h1 := hw q hq
  have h2 : q.1 < K := h1.trans_le hN
  simp only [Function.comp_apply, dite_eq_left h2]
  rw [withCols_old (by omega), extVal_slope _ hN d x ⟨q.1, h1⟩]
  rfl

/-- **The derivative of a sum in the common list.** The function `g` consists of the parts `L`,
which have the new columns from `K' + N'` on. -/
theorem whole_vanishes {S' : Fin K' → Side} (hN : N' ≤ K') {g : ℕ} (hg : g < N')
    {L : List (List (ℕ × ℤ))} (h : (S' ⟨g, hg.trans_le hN⟩).Perm (sumSide L.flatten)) :
    (sumForm (K' + g) ((List.range L.length).map fun t => (K' + N' + t, 1))).Vanishes bad
      (withCols (extVal S' N') (K' + N') fun t => partVal (L.getD t [])) := by
  refine sumForm_vanishes fun d x => ?_
  rw [withCols_old (by omega), extVal_slope_sum hN hg h, partVal_flatten, List.map_map]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have h3 : i < L.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, withCols_new]
  rw [List.getD_eq_getElem _ _ h3]
  simp

/-- The column in the common list; the new column `K + N` of the table has the number `c'`. -/
def acrossPart (K N K' c' : ℕ) (s : List ℕ) (c : ℕ) : ℕ :=
  bif Nat.beq c (Nat.add K N) then c' else across K K' s c

/-- The test of the columns of the row of a part: the new column, and the first `n` functions with
their derivatives. -/
def partCols (K N n : ℕ) (f : Form) : Bool :=
  f.all fun q => or (Nat.beq q.1 (Nat.add K N))
    (or (Nat.blt q.1 n) (and (Nat.ble K q.1) (Nat.blt (Nat.sub q.1 K) n)))

/-- **The row of a part in the common list.** -/
theorem Within.vanishes_part {S : Fin K → Side} {S' : Fin K' → Side} (h : Within S N S' N' n s)
    {P' : ℕ → ℝ → ℝ → ℝ} {t : ℕ} (hP : P 0 = P' t) (hf : partCols K N n f = true)
    (hv : f.Vanishes bad (Passage.withCols (extVal S N) (K + N) P)) :
    Form.Vanishes bad (Passage.withCols (extVal S' N') (K' + N') P')
      (f.map fun q => (acrossPart K N K' (K' + N' + t) s q.1, q.2)) := by
  refine hv.map fun q hq d x => ?_
  have h1 := List.all_eq_true.1 hf q hq
  cases h2 : Nat.beq q.1 (Nat.add K N)
  · rw [h2, Bool.false_or] at h1
    have h3 : acrossPart K N K' (K' + N' + t) s q.1 = across K K' s q.1 := by
      rw [acrossPart, h2, Bool.cond_false]
    have h4 : q.1 < K + N ∧ across K K' s q.1 < K' + N' := by
      have h5 := h.le
      have h6 := h.le'
      have h7 := h.few
      rcases (Bool.or_eq_true _ _).mp h1 with h8 | h8
      · have h9 : q.1 < n := Nat.le_of_ble_eq_true h8
        have h10 : Nat.blt q.1 K = true := Nat.ble_eq_true_of_le (h9.trans_le (h7.trans h5))
        have h11 := h.lt ⟨q.1, h9⟩
        rw [across, h10, Bool.cond_true]
        simp only at h11
        omega
      · obtain ⟨h8, h9⟩ := (Bool.and_eq_true _ _).mp h8
        have h8 : K ≤ q.1 := Nat.le_of_ble_eq_true h8
        have h9 : q.1 - K < n := Nat.le_of_ble_eq_true h9
        have h10 : Nat.blt q.1 K = false :=
          Bool.eq_false_iff.2 fun h => absurd (Nat.le_of_ble_eq_true h) (by simpa using h8)
        have h11 := h.lt ⟨q.1 - K, h9⟩
        rw [across, h10, Bool.cond_false]
        change _ ∧ K' + s.getD (q.1 - K) 0 < _
        simp only at h11
        omega
    rw [h3, withCols_old h4.1, withCols_old h4.2, h.value_eq h1]
  · have h3 : q.1 = K + N + 0 := Nat.eq_of_beq_eq_true h2
    rw [acrossPart, h2, Bool.cond_true, withCols_new, h3, withCols_new, hP]

end

end QED.FourLoop.LoopB.Passage

end
