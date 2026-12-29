/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.ProductTest
public import QED.FourLoop.Passage.PathRowTests
import Mathlib.Data.List.GetD

/-!
# The test of the rows of the derivatives `theta^k G i`

A row has a leading polynomial and entries, and it belongs to the function `f` with
`lead * f = ∑ j, X j * H j`. A group of steps (`StepGroup`) has rows and steps. The step number `q`
says that the row `b` belongs to `theta f`, if the row `a` belongs to `f`, where `theta = x * d/dx`.
For the system `e j * H j' = ∑ k, m j k * H k` the numbers of the step are polynomials `U`, `W`, `g`
and `cof j` with

* `cof j * e j = x * U * X j` and `g * Y k = U * x * (X k)' - W * X k + ∑ j, cof j * m j k`;
* `lead * U = g * lead'`, `W * lead = U * x * lead'` (first and second `'`: new row, derivative).

`StepGroup.test` tests all steps together. For each column `k` of the system the identities of all
steps are one identity between linear forms, in which the number of the step is the column. So each
polynomial of the system is read once.

* `columnProducts`: the products of the entries of the rows in one column. It is defined for lists
  of products and for accumulators at once (`columnProducts_hom`);
* `stepColumnsTest`: the test of all columns;
* `StepGroup.test_sound`: **what the test proves**.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage.Leg hiding zeroL
open QED.FourLoop.Passage.Packed (scaleL evp_scaleL)
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-- One step: from the row `a` to the row `b`. -/
structure DerivativeStep where
  a : ℕ
  b : ℕ
  /-- the polynomials of the step, see the text of the module -/
  U : List ℤ
  W : List ℤ
  g : List ℤ

/-- The data of a group of steps. The list `cofactors` contains, for each `j` with a polynomial
`cof j` in some step `q`, the list of the pairs `(q, cof j)`; the numbers `j` increase. -/
structure StepGroup where
  /-- all numbers are at most `2 ^ B` -/
  B : ℕ
  /-- a bound for the lengths of the products -/
  D : ℕ
  /-- the same two numbers for each column of the system; `B`, `D` are those of the leading
  polynomials -/
  sizes : List (ℕ × ℕ)
  steps : List DerivativeStep
  /-- the rows of all groups -/
  rows : ITree Further
  cofactors : List (ℕ × Form)

/-- The coefficients `k * l k` of the polynomial `x * p'(x)`. -/
def thetaL (l : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => ℕ → List ℤ) (fun _ => []) (fun c _ ih k =>
    Int.mul (Int.ofNat k) c :: ih (Nat.succ k)) l 0

/-- The value of `thetaL`. -/
theorem evp_thetaL (l : List ℤ) (x : ℝ) : evp (thetaL l) x = x * evp (derL l) x := by
  cases l with
  | nil => simp [thetaL, derL]
  | cons c l =>
    change ((((0 : ℕ) : ℤ) * c : ℤ) : ℝ) + x * evp (derL (c :: l)) x = _
    simp

/-! ### The products of a column -/

/-- What belongs to a row of a step: the number of the step, `true` for the row `a` and `false` for
`b`. -/
abbrev StepTag := ℕ × Bool × DerivativeStep

/-- Rows of steps. -/
abbrev StepRows := List (StepTag × Form)

variable {β γ : Type}

/-- The products `F t` for the entries of the column `j`, which are the first ones of the rows. -/
def columnProducts (F : StepTag → List ℤ → β → β) (j : ℕ) (R : StepRows) (c : β) : β :=
  List.rec c (fun p _ ih => Prod.rec (fun t r => List.rec ih
    (fun e _ _ => bif Nat.beq e.1 j then F t e.2 ih else ih) r) p) R

/-- The value of `k` at the rows without their entries in the column `j`. Empty rows are left
out. -/
def withoutColumnThen (j : ℕ) (R : StepRows) : (StepRows → β) → β :=
  List.rec (fun k => k []) (fun p _ ih k => Prod.rec (fun t r => List.rec (ih k) (fun e l _ =>
    bif Nat.beq e.1 j then List.rec (ih k) (fun _ _ _ => ih fun R => k ((t, l) :: R)) l
    else ih fun R => k (p :: R)) r) p) R

/-- The products of the first identity. -/
def addFirst (X D E : ℕ) (t : StepTag) (l : List ℤ) (k : Accumulator) : Accumulator :=
  Bool.rec k (addProduct X D E l [(t.1, 0 :: scaleL (-1) t.2.2.U)] k) t.2.1

/-- The products of the second identity. -/
def addSecond (X D E : ℕ) (t : StepTag) (l : List ℤ) (k : Accumulator) : Accumulator :=
  Bool.rec (addProduct X D E l [(t.1, scaleL (-1) t.2.2.g)] k)
    (addProduct X D E (thetaL l) [(t.1, t.2.2.U)]
      (addProduct X D E l [(t.1, scaleL (-1) t.2.2.W)] k)) t.2.1

/-- **The test of a column.** -/
def stepColumnTest (X D E : ℕ) (cf : List (ℕ × Form)) (c : Col) (j : ℕ) (R : StepRows) : Bool :=
  and (addNonempty X D E (c.e.getD 0 []) (formAt cf j)
    (columnProducts (addFirst X D E) j R (finalTest X)) 0 0 0)
    (matchingProducts (addNonempty X D E) (columnProducts (addSecond X D E) j R (finalTest X)) cf
      c.ent 0 0 0)

/-- The test of all columns from `j` on, with the sizes `z = (B, D)` of the column. At the end no
entry of the rows is left. -/
def stepColumnsTest (cf : List (ℕ × Form)) (S : List Col) : List (ℕ × ℕ) → ℕ → StepRows → Bool :=
  List.rec (fun _ _ R => List.rec true (fun _ _ _ => false) R)
    (fun c _ ih sz j R => List.rec false (fun z sz _ =>
    and (bindN z.2 fun D => bindN (Nat.succ (Nat.pow 2 z.1)) fun X => bindN (Nat.pow X D) fun E =>
      stepColumnTest X D E cf c j R)
      (withoutColumnThen j R fun R => bindN (Nat.succ j) fun j => ih sz j R)) sz) S

/-- The rows of the steps, the first one with the number `q`. -/
def rowsOfSteps (Xs : ITree Further) (st : List DerivativeStep) : ℕ → StepRows :=
  List.rec (fun _ => []) (fun s _ ih q => ((q, true, s), (Xs.get s.a).2) ::
    ((q, false, s), (Xs.get s.b).2) :: bindN (Nat.succ q) fun q => ih q) st

/-- The leading polynomial of the row `t`. -/
def leadOf (Xs : ITree Further) (t : ℕ) : List ℤ := (Xs.get t).1

/-- The test of the leading polynomials of a step. -/
def stepLeadTest (X D E : ℕ) (Xs : ITree Further) (s : DerivativeStep) : Bool :=
  and (and (not (zeroL (leadOf Xs s.a))) (not (zeroL s.g)))
    (and (productsTest X D E [(leadOf Xs s.a, [(0, s.U)]),
      (leadOf Xs s.b, [(0, scaleL (-1) s.g)])] 0 0 0)
      (productsTest X D E [(leadOf Xs s.a, [(0, s.W)]),
        (thetaL (leadOf Xs s.a), [(0, scaleL (-1) s.U)])] 0 0 0))

/-- **The test of all steps**, for the system `S` with `N` functions. -/
def StepGroup.test (T : StepGroup) (S : List Col) (N : ℕ) : Bool :=
  StepGroup.rec (fun B D sz st Xs cf => bindN D fun D =>
    bindN (Nat.succ (Nat.pow 2 B)) fun X => bindN (Nat.pow X D) fun E =>
    and (increasingTest N cf 0) (and (List.rec true
      (fun s _ ih => and (stepLeadTest X D E Xs s) ih) st)
      (stepColumnsTest cf S sz 0 (rowsOfSteps Xs st 0)))) T

/-- The test of the system: `N` columns, the numbers of the rows increase and are smaller than
`N`. -/
def systemTest (S : List Col) (N : ℕ) : Bool :=
  and (Nat.beq S.length N) (incrs S)

/-! ### The lists of products and the accumulators -/

variable {q : ℕ} {x : ℝ}

/-- The step with the number `q`. -/
def stepAt (st : List DerivativeStep) (q : ℕ) : DerivativeStep := st.getD q ⟨0, 0, [], [], []⟩

/-- A map that respects the single steps respects the result. -/
private theorem columnProducts_hom {F : StepTag → List ℤ → β → β} {F' : StepTag → List ℤ → γ → γ}
    (h : β → γ) (hF : ∀ t l c, h (F t l c) = F' t l (h c)) (j : ℕ) (c : β) :
    ∀ R : StepRows, h (columnProducts F j R c) = columnProducts F' j R (h c) := by
  intro R
  induction R with
  | nil => rfl
  | cons p R ih =>
    obtain ⟨t, _ | ⟨e, r⟩⟩ := p
    · exact ih
    · change h (bif Nat.beq e.1 j then F t e.2 (columnProducts F j R c)
          else columnProducts F j R c) =
        bif Nat.beq e.1 j then F' t e.2 (columnProducts F' j R (h c))
          else columnProducts F' j R (h c)
      cases Nat.beq e.1 j
      · exact ih
      · rw [Bool.cond_true, Bool.cond_true, hF, ih]

/-- The products of the first identity as a list. -/
def consFirst (t : StepTag) (l : List ℤ) (c : Cmb) : Cmb :=
    Bool.rec c ((l, [(t.1, 0 :: scaleL (-1) t.2.2.U)]) :: c) t.2.1

/-- The products of the second identity as a list. -/
def consSecond (t : StepTag) (l : List ℤ) (c : Cmb) : Cmb :=
  Bool.rec ((l, [(t.1, scaleL (-1) t.2.2.g)]) :: c)
    ((thetaL l, [(t.1, t.2.2.U)]) :: (l, [(t.1, scaleL (-1) t.2.2.W)]) :: c) t.2.1

/-- The test of a column, for the lists of the products. -/
private theorem stepColumnTest_lists {X D E : ℕ} (hE : X ^ D ≤ E) {cf : List (ℕ × Form)} {c : Col}
    {j : ℕ} {R : StepRows} (h : stepColumnTest X D E cf c j R = true) (q : ℕ) (x : ℝ) :
    productsPart q x (consNonempty (c.e.getD 0 []) (formAt cf j)
      (columnProducts consFirst j R [])) = 0 ∧
      productsPart q x (matchingProducts consNonempty (columnProducts consSecond j R []) cf c.ent) =
        0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨products_eq_zero_of_test hE ?_ x _, products_eq_zero_of_test hE ?_ x _⟩
  · rw [productsTest_consNonempty, columnProducts_hom (F := consFirst) (F' :=
      addFirst X D E) (productsTest _ _ _) fun t l c => by
      obtain ⟨q, _ | _, s⟩ := t <;> rfl]
    exact h1
  · rw [matchingProducts_hom (F' := addNonempty X D E) (productsTest _ _ _) fun l f c =>
      productsTest_consNonempty _ _ _ _ _ _,
      columnProducts_hom (F := consSecond) (F' :=
        addSecond X D E) (productsTest _ _ _) fun t l c => by
        obtain ⟨q, _ | _, s⟩ := t <;> rfl]
    exact h2

/-! ### The rows -/

/-- The entry `j` of a row. -/
abbrev rowEntry (r : Form) (j : ℕ) : List ℤ := Further.get ([], r) j

/-- The entry `j`, from the first entry on. -/
theorem rowEntry_cons (p : ℕ × List ℤ) (r : Form) (j : ℕ) :
    rowEntry (p :: r) j = bif Nat.beq p.1 j then p.2 else rowEntry r j := rfl

/-- There is no entry `j` if all numbers are larger. -/
private theorem rowEntry_eq_nil {r : Form} {j : ℕ} (h : ∀ p ∈ r, j < p.1) : rowEntry r j = [] := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [rowEntry_cons, natBeq_eq_false h1.ne']
    exact ih h2

/-- The numbers of the columns of all rows are at least `j`. -/
def ColumnsFrom (j : ℕ) (R : StepRows) : Prop := ∀ r ∈ R, ∀ p ∈ r.2, j ≤ p.1

/-- The rows without their entries in the column `j`. -/
def withoutColumn (j : ℕ) (R : StepRows) : StepRows := withoutColumnThen j R id

/-- The value of `k` is taken at the rows without the column. -/
private theorem withoutColumnThen_eq (j : ℕ) (R : StepRows) :
    ∀ k : StepRows → β, withoutColumnThen j R k = k (withoutColumn j R) := by
  have key (R : StepRows) : ∀ {γ : Type} (k : StepRows → γ),
      withoutColumnThen j R k = k (withoutColumnThen j R id) := by
    induction R with
    | nil => intro γ k; rfl
    | cons p R ih =>
      intro γ k
      obtain ⟨t, _ | ⟨e, l⟩⟩ := p
      · exact ih k
      · change (bif Nat.beq e.1 j then List.rec (withoutColumnThen j R k)
          (fun _ _ _ => withoutColumnThen j R fun R => k ((t, l) :: R)) l
          else withoutColumnThen j R fun R => k ((t, e :: l) :: R)) = k (bif Nat.beq e.1 j then
            List.rec (withoutColumnThen j R id) (fun _ _ _ => withoutColumnThen j R fun R =>
              (t, l) :: R) l else withoutColumnThen j R fun R => (t, e :: l) :: R)
        cases Nat.beq e.1 j
        · rw [Bool.cond_false, Bool.cond_false, ih fun R => k ((t, e :: l) :: R), ih fun R =>
            (t, e :: l) :: R]
        · cases l with
          | nil => exact ih k
          | cons e' l =>
            rw [Bool.cond_true, Bool.cond_true]
            change (withoutColumnThen j R fun R => k ((t, e' :: l) :: R)) =
              k (withoutColumnThen j R fun R => (t, e' :: l) :: R)
            rw [ih fun R => k ((t, e' :: l) :: R), ih fun R => (t, e' :: l) :: R]
  exact fun k => key R k

/-- The sum of `v` over the entries of the rows in the column `j`. -/
def rowSum (v : StepTag → List ℤ → ℝ) (R : StepRows) (j : ℕ) : ℝ :=
    (R.map fun p => v p.1 (rowEntry p.2 j)).sum

/-- The sum with one more row. -/
private theorem rowSum_cons (v : StepTag → List ℤ → ℝ) (p : StepTag × Form) (R : StepRows) (j : ℕ) :
    rowSum v (p :: R) j = v p.1 (rowEntry p.2 j) + rowSum v R j := by simp [rowSum]

/-- What is known about one row and its rest: the numbers, the entry in the column `j`, and the sums
over later columns. -/
private theorem withoutColumn_row {j : ℕ} {t : StepTag} {r : Form} {R : StepRows}
    (h : ColumnsFrom (j + 1) (withoutColumn j ((t, r) :: R))) :
    ColumnsFrom (j + 1) (withoutColumn j R) ∧ (∀ p ∈ r, j ≤ p.1) ∧ (rowEntry r j = match r with
      | [] => []
      | e :: _ => bif Nat.beq e.1 j then e.2 else []) ∧
    ∀ (v : StepTag → List ℤ → ℝ), (∀ t, v t [] = 0) → ∀ k, j < k →
      rowSum v (withoutColumn j ((t, r) :: R)) k = v t (rowEntry r k) +
        rowSum v (withoutColumn j R) k := by
  cases r with
  | nil =>
    refine ⟨h, by simp, rfl, fun v hv k _ => ?_⟩
    change rowSum v (withoutColumn j R) k = v t [] + _
    rw [hv, zero_add]
  | cons e l =>
    have h0 : withoutColumn j ((t, e :: l) :: R) = bif Nat.beq e.1 j then
        List.rec (withoutColumn j R) (fun _ _ _ => withoutColumnThen j R fun R =>
          (t, l) :: R) l else withoutColumnThen j R fun R => (t, e :: l) :: R := rfl
    cases h1 : Nat.beq e.1 j
    · rw [h1, Bool.cond_false, withoutColumnThen_eq] at h0
      rw [h0] at h ⊢
      have h2 : ∀ p ∈ e :: l, j + 1 ≤ p.1 := h _ List.mem_cons_self
      refine ⟨fun r hr => h r (List.mem_cons_of_mem _ hr), fun p hp =>
        (Nat.le_succ j).trans (h2 p hp), ?_, ?_⟩
      · change rowEntry (e :: l) j = bif Nat.beq e.1 j then e.2 else []
        rw [h1]; exact rowEntry_eq_nil h2
      · exact fun v _ k _ => rowSum_cons _ _ _ _
    · have h3 := Nat.eq_of_beq_eq_true h1
      rw [h1, Bool.cond_true] at h0
      have h4 : ∀ k, j < k → rowEntry (e :: l) k = rowEntry l k := fun k hk => by
        rw [rowEntry_cons, natBeq_eq_false (by omega)]; rfl
      have h5 : rowEntry (e :: l) j = bif Nat.beq e.1 j then e.2 else [] := by
        rw [rowEntry_cons, h1]; rfl
      cases l with
      | nil =>
        change _ = withoutColumn j R at h0
        rw [h0] at h ⊢
        refine ⟨h, fun p hp => ?_, h5, fun v hv k hk => ?_⟩
        · rw [List.mem_singleton.1 hp]; exact h3.ge
        · rw [h4 k hk]; change _ = v t [] + _; rw [hv, zero_add]
      | cons e' l =>
        change _ = withoutColumnThen j R fun R => (t, e' :: l) :: R at h0
        rw [withoutColumnThen_eq] at h0
        rw [h0] at h ⊢
        have h2 : ∀ p ∈ e' :: l, j + 1 ≤ p.1 := h _ List.mem_cons_self
        refine ⟨fun r hr => h r (List.mem_cons_of_mem _ hr), fun p hp => ?_, h5, fun v _ k hk => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact h3.ge
          · exact (Nat.le_succ j).trans (h2 p hp)
        · rw [h4 k hk]; exact rowSum_cons _ _ _ _

/-- If the rest begins behind `j`, the rows begin at `j`. -/
private theorem ColumnsFrom.of_withoutColumn {j : ℕ} :
    ∀ {R : StepRows}, ColumnsFrom (j + 1) (withoutColumn j R) → ColumnsFrom j R := by
  intro R
  induction R with
  | nil => intro _ r hr; simp at hr
  | cons p R ih =>
    intro h
    obtain ⟨h1, h2, -⟩ := withoutColumn_row (t := p.1) (r := p.2) h
    exact List.forall_mem_cons.2 ⟨h2, ih h1⟩

/-- The sums over later columns do not change. -/
private theorem rowSum_withoutColumn {j k : ℕ} (hk : j < k) {v : StepTag → List ℤ → ℝ}
    (hv : ∀ t, v t [] = 0) :
    ∀ {R : StepRows},
    ColumnsFrom (j + 1) (withoutColumn j R) → rowSum v (withoutColumn j R) k = rowSum v R k := by
  intro R
  induction R with
  | nil => intro _; rfl
  | cons p R ih =>
    intro h
    obtain ⟨h1, -, -, h2⟩ := withoutColumn_row (t := p.1) (r := p.2) h
    rw [rowSum_cons, ← ih h1]
    exact h2 v hv k hk

/-- The value of the products of a column. -/
private theorem productsPart_columnProducts {F : StepTag → List ℤ → Cmb → Cmb}
    {v : StepTag → List ℤ → ℝ} (j : ℕ)
    (hF : ∀ t l c, productsPart q x (F t l c) = v t l + productsPart q x c) (hv : ∀ t, v t [] = 0) :
    ∀ {R : StepRows}, ColumnsFrom (j + 1) (withoutColumn j R) →
      productsPart q x (columnProducts F j R []) = rowSum v R j := by
  intro R
  induction R with
  | nil => intro _; rfl
  | cons p R ih =>
    obtain ⟨t, r⟩ := p
    intro h
    obtain ⟨h1, -, h2, -⟩ := withoutColumn_row h
    rw [rowSum_cons, ← ih h1, h2]
    cases r with
    | nil => change productsPart q x (columnProducts F j R []) = v t [] + _; rw [hv, zero_add]
    | cons e l =>
      change productsPart q x (bif Nat.beq e.1 j then F t e.2
        (columnProducts F j R []) else columnProducts F j R []) =
        v t (bif Nat.beq e.1 j then e.2 else []) + _
      cases Nat.beq e.1 j
      · rw [Bool.cond_false, Bool.cond_false, hv, zero_add]
      · rw [Bool.cond_true, Bool.cond_true, hF]

/-- **The sum over the rows of all steps**, if only the step `q + r` counts. -/
private theorem rowSum_rowsOfSteps {v : StepTag → List ℤ → ℝ} (Xs : ITree Further) (j : ℕ)
    (d : DerivativeStep) :
    ∀ (st : List DerivativeStep) (q r : ℕ),
    r < st.length → (∀ t l, t.1 ≠ q + r → v t l = 0) → rowSum v (rowsOfSteps Xs st q) j =
      v (q + r, true, st.getD r d) ((Xs.get (st.getD r d).a).get j) +
        v (q + r, false, st.getD r d) ((Xs.get (st.getD r d).b).get j) := by
  have h0 : ∀ (st : List DerivativeStep) (q a : ℕ), a < q → (∀ t l, t.1 ≠ a → v t l = 0) →
      rowSum v (rowsOfSteps Xs st q) j = 0 := by
    intro st
    induction st with
    | nil => intros; rfl
    | cons s st ih =>
      intro q a ha hv
      have h1 : rowsOfSteps Xs (s :: st) q = ((q, true, s), (Xs.get s.a).2) ::
          ((q, false, s), (Xs.get s.b).2) ::
        rowsOfSteps Xs st (q + 1) := by
          change _ :: _ :: bindN (Nat.succ q) (fun q => rowsOfSteps Xs st q) = _
          rw [bindN_eq]
      rw [h1, rowSum_cons, rowSum_cons, ih _ a (by omega) hv, hv _ _ (by simp; omega),
        hv _ _ (by simp; omega)]
      simp
  intro st
  induction st with
  | nil => intro q r hr; simp at hr
  | cons s st ih =>
    intro q r hr hv
    have h1 : rowsOfSteps Xs (s :: st) q = ((q, true, s), (Xs.get s.a).2) ::
        ((q, false, s), (Xs.get s.b).2) ::
      rowsOfSteps Xs st (q + 1) := by
        change _ :: _ :: bindN (Nat.succ q) (fun q => rowsOfSteps Xs st q) = _
        rw [bindN_eq]
    rw [h1, rowSum_cons, rowSum_cons]
    cases r with
    | zero =>
      rw [List.getD_cons_zero, h0 st (q + 1) q (by omega) hv, add_zero, add_zero]
      rfl
    | succ r =>
      rw [List.getD_cons_succ, ih (q + 1) r (by simpa using hr) (fun t l h => hv t l (by omega)),
        hv _ _ (by simp), hv _ _ (by simp), show q + 1 + r = q + (r + 1) by omega]
      simp

/-! ### What the tests say -/

/-- The value of the products of a row in the first identity. -/
def firstValue (q : ℕ) (x : ℝ) (t : StepTag) (l : List ℤ) : ℝ :=
  if t.1 = q then Bool.rec 0 (evp l x * -(x * evp t.2.2.U x)) t.2.1 else 0

/-- The value of the products of a row in the second identity. -/
def secondValue (q : ℕ) (x : ℝ) (t : StepTag) (l : List ℤ) : ℝ :=
  if t.1 = q then Bool.rec (-(evp l x * evp t.2.2.g x))
    (x * evp (derL l) x * evp t.2.2.U x - evp l x * evp t.2.2.W x) t.2.1 else 0

/-- **What the test of a column says for the step `q`.** -/
structure StepColumnEq (cf : List (ℕ × Form)) (R : StepRows) (c : Col) (j q : ℕ) (x : ℝ) :
  Prop where
  fst : formPart q x (formAt cf j) * evp (c.e.getD 0 []) x = -rowSum (firstValue q x) R j
  snd : (cf.map fun p => formPart q x p.2 * evp (entL p.1 c.ent) x).sum +
    rowSum (secondValue q x) R j = 0

/-- No entry, no value. -/
private theorem firstValue_nil (q : ℕ) (x : ℝ) (t : StepTag) : firstValue q x t [] = 0 := by
  obtain ⟨a, _ | _, s⟩ := t <;> simp [firstValue]

/-- No entry, no value. -/
private theorem secondValue_nil (q : ℕ) (x : ℝ) (t : StepTag) : secondValue q x t [] = 0 := by
  obtain ⟨a, _ | _, s⟩ := t <;> simp [secondValue, derL]

/-- **The test of a column** proves its two equations for each step. -/
theorem stepColumnTest_sound {X D E N : ℕ} (hE : X ^ D ≤ E) {cf : List (ℕ × Form)} {c : Col} {j : ℕ}
    {R : StepRows} (h : stepColumnTest X D E cf c j R = true)
    (hR : ColumnsFrom (j + 1) (withoutColumn j R)) (hcf : increasingTest N cf 0 = true)
    (hc : incr c.ent 0 = true) (q : ℕ) (x : ℝ) : StepColumnEq cf R c j q x := by
  obtain ⟨h1, h2⟩ := stepColumnTest_lists hE h q x
  rw [productsPart_consNonempty, productsPart_columnProducts (v :=
    firstValue q x) j (fun t l c => by
    obtain ⟨a, _ | _, s⟩ := t
    · change productsPart q x c = firstValue q x (a, false, s) l + _
      simp [firstValue]
    · change productsPart q x ((l, [(a, 0 :: scaleL (-1) s.U)]) :: c) =
        firstValue q x (a, true, s) l + _
      rw [productsPart_cons, formPart_single, evp_cons, evp_scaleL_neg_one]
      simp only [firstValue]
      split_ifs <;> simp) (firstValue_nil q x) hR] at h1
  rw [productsPart_matchingProducts _ hcf hc, productsPart_columnProducts (v :=
    secondValue q x) j (fun t l c => by
    obtain ⟨a, _ | _, s⟩ := t
    · change productsPart q x ((l, [(a, scaleL (-1) s.g)]) :: c) = secondValue q x (a, false, s) l +
        _
      rw [productsPart_cons, formPart_single, evp_scaleL_neg_one]
      simp only [secondValue]
      split_ifs <;> simp
    · change productsPart q x ((thetaL l, [(a, s.U)]) :: (l, [(a, scaleL (-1) s.W)]) :: c) =
        secondValue q x (a, true, s) l + _
      rw [productsPart_cons, productsPart_cons, formPart_single, formPart_single,
        evp_scaleL_neg_one, evp_thetaL]
      simp only [secondValue]
      split_ifs <;> ring) (secondValue_nil q x) hR] at h2
  exact ⟨by linear_combination h1, h2⟩

/-- **The test of all columns** proves the equations of each column. -/
theorem stepColumnsTest_sound {N : ℕ} {cf : List (ℕ × Form)} (hcf : increasingTest N cf 0 = true) :
    ∀ {S : List Col} {sz : List (ℕ × ℕ)} {j : ℕ} {R : StepRows}, incrs S = true →
      stepColumnsTest cf S sz j R = true →
      ColumnsFrom j R ∧ ∀ i < S.length, ∀ q x,
        StepColumnEq cf R (S.getD i default) (j + i) q x := by
  intro S
  induction S with
  | nil =>
    intro sz j R _ h
    refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    cases R with
    | nil => intro r hr; simp at hr
    | cons p R => exact Bool.noConfusion h
  | cons c S ih =>
    intro sz j R hS h
    cases sz with
    | nil => exact Bool.noConfusion h
    | cons z sz =>
      obtain ⟨hc, hS⟩ := (Bool.and_eq_true _ _).to_iff.1 hS
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      rw [bindN_eq, bindN_eq, bindN_eq] at h1
      rw [withoutColumnThen_eq, bindN_eq] at h2
      obtain ⟨h3, h4⟩ := ih hS h2
      refine ⟨h3.of_withoutColumn, fun i hi q x => ?_⟩
      cases i with
      | zero => exact stepColumnTest_sound le_rfl h1 h3 hcf hc q x
      | succ i =>
        obtain ⟨h5, h6⟩ := h4 i (by simpa using hi) q x
        rw [rowSum_withoutColumn (by omega) (firstValue_nil q x) h3] at h5
        rw [rowSum_withoutColumn (by omega) (secondValue_nil q x) h3] at h6
        rw [List.getD_cons_succ, show j + (i + 1) = j + 1 + i by omega]
        exact ⟨h5, h6⟩

/-! ### The steps -/

/-- **The identities of a step** from the row `X` to the row `Y`, for the system `e`, `m`. -/
structure StepIdentities {N : ℕ} (e : Fin N → List ℤ) (m : Fin N → Fin N → List ℤ) (X Y : Further)
    (U g : List ℤ) (cof : Fin N → List ℤ) : Prop where
  ne : ∃ c ∈ X.1, c ≠ 0
  neg : ∃ c ∈ g, c ≠ 0
  lead : ∀ x : ℝ, evp g x * evp Y.1 x = evp X.1 x * evp U x
  hcof : ∀ j, ∀ x : ℝ, evp (cof j) x * evp (e j) x = x * evp U x * evp (X.get j) x
  row : ∀ k : Fin N, ∀ x : ℝ, evp X.1 x * (evp g x * evp (Y.get k) x) = x * evp U x *
    (evp X.1 x * evp (derL (X.get k)) x - evp (derL X.1) x * evp (X.get k) x) +
      evp X.1 x * ∑ j, evp (cof j) x * evp (m j k) x

/-- **The test proves the identities of all steps.** -/
theorem StepGroup.test_sound {T : StepGroup} {S : List Col} {N : ℕ} (hS : systemTest S N = true)
    (h : T.test S N = true) (hq : q < T.steps.length) :
    StepIdentities (fun j : Fin N => eqLead S j) (fun j k => eqCoef S j k)
      (T.rows.get (stepAt T.steps q).a)
      (T.rows.get (stepAt T.steps q).b) (stepAt T.steps q).U (stepAt T.steps q).g fun j =>
        (formAt T.cofactors j).col q := by
  obtain ⟨B, D, sz, st, Xs, cf⟩ := T
  obtain ⟨hN, hi⟩ := (Bool.and_eq_true _ _).mp hS
  have hN : S.length = N := Nat.eq_of_beq_eq_true hN
  change q < st.length at hq
  simp only [StepGroup.test, bindN_eq] at h
  obtain ⟨hcf, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h3 : stepLeadTest (Nat.succ (Nat.pow 2 B)) D (Nat.pow (Nat.succ (Nat.pow 2 B)) D) Xs
      (stepAt st q) = true := by
    have key : ∀ (st : List DerivativeStep), (List.rec true
        (fun s _ ih => and (stepLeadTest (Nat.succ (Nat.pow 2 B)) D
          (Nat.pow (Nat.succ (Nat.pow 2 B)) D) Xs s) ih) st : Bool) = true →
        ∀ s ∈ st, stepLeadTest (Nat.succ (Nat.pow 2 B)) D
          (Nat.pow (Nat.succ (Nat.pow 2 B)) D) Xs s = true := by
      intro st
      induction st with
      | nil => simp
      | cons s st ih =>
        intro h
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
        exact List.forall_mem_cons.2 ⟨h1, ih h2⟩
    rw [stepAt, List.getD_eq_getElem _ _ hq]
    exact key st h1 _ (List.getElem_mem hq)
  simp only [stepLeadTest, Bool.and_eq_true, Bool.not_eq_true'] at h3
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h3
  have e1 (x : ℝ) := products_eq_zero_of_test le_rfl h5 x (unitAt 0)
  have e2 (x : ℝ) := products_eq_zero_of_test le_rfl h6 x (unitAt 0)
  simp only [Cmb.sum, Form.sum, unitAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, mul_one, add_zero, evp_scaleL_neg_one, evp_thetaL] at e1 e2
  have h7 := (stepColumnsTest_sound hcf hi h2).2
  refine ⟨exists_ne_zero_of_zeroL h3, exists_ne_zero_of_zeroL h4, fun x => ?_, fun j x => ?_,
    fun k x => ?_⟩
  · have := e1 x
    change evp (stepAt st q).g x * evp (leadOf Xs (stepAt st q).b) x =
      evp (leadOf Xs (stepAt st q).a) x * _
    linear_combination -this
  · have := (h7 j (hN ▸ j.2) q x).fst
    have h8 := rowSum_rowsOfSteps (v := firstValue q x) Xs j ⟨0, 0, [], [], []⟩ st 0 q hq
        (fun t l h => by
      rw [zero_add] at h; simp [firstValue, h])
    rw [zero_add] at h8 this
    rw [h8, formPart_eq] at this
    change _ * evp ((S.getD j default).e.getD 0 []) x = _
    rw [this]
    simp only [firstValue, ite_true, stepAt]
    ring
  · have h8 := (h7 k (hN ▸ k.2) q x).snd
    have h9 := rowSum_rowsOfSteps (v := secondValue q x) Xs k ⟨0, 0, [], [], []⟩ st 0 q hq
        (fun t l h => by
      rw [zero_add] at h; simp [secondValue, h])
    rw [zero_add] at h9 h8
    rw [h9, ← sum_formAt (fun i => evp (entL i (S.getD k default).ent) x) hcf] at h8
    simp only [formPart_eq, secondValue, ite_true] at h8
    have h10 := e2 x
    change evp (leadOf Xs (stepAt st q).a) x * _ = _ * (evp (leadOf Xs (stepAt st q).a) x * _ -
      evp (derL (leadOf Xs (stepAt st q).a)) x * _) + evp (leadOf Xs (stepAt st q).a) x *
        ∑ j : Fin N, evp ((formAt cf j).col q) x * evp (entL j (S.getD k default).ent) x
    change _ + (x * evp (derL ((Xs.get (stepAt st q).a).get k)) x * evp (stepAt st q).U x -
      evp ((Xs.get (stepAt st q).a).get k) x * evp (stepAt st q).W x +
        -(evp ((Xs.get (stepAt st q).b).get k) x * evp (stepAt st q).g x)) = 0 at h8
    linear_combination -evp (leadOf Xs (stepAt st q).a) x * h8 -
      evp ((Xs.get (stepAt st q).a).get k) x * h10

end

end QED.FourLoop.GroupV.Rows
