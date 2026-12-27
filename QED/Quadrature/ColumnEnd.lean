/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ColumnTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients of the columns from linear conditions at the ends

* `NearCols.row`: a linear condition for the solution at one point, with rational entries, gives a
  linear equation for the coefficients of the columns, with integer data.
* `row_scale`: such an equation is a row of a system for the coefficients times `2 ^ σ`.
* `SysD.le_bound` and `SysD.form`: the finite tests for the bound of the coefficients and for the
  value of a linear form.
-/

@[expose] public section

open Finset

namespace QED.Quadrature.ComplexPanel

/-! ### The conditions at one point -/

/-- The values of the functions of a column at the integer point `u` are the real integers `v`. -/
def valTest (u : ℤ) (P : List (Stair × Stair)) (v : List ℤ) : Bool :=
  List.rec (fun _ => true) (fun s _ ih v => List.rec false (fun a v _ =>
    and (and (decide (stairVal u s.1 = a)) (decide (stairVal u s.2 = 0))) (ih v)) v) P v

theorem valTest_get {u : ℤ} : ∀ {P : List (Stair × Stair)} {v : List ℤ}, valTest u P v = true →
    ∀ i < P.length, stairVal u (P.getD i ([], [])).1 = v.getD i 0 ∧
      stairVal u (P.getD i ([], [])).2 = 0
  | [], _, _, _, hi => absurd hi (by simp)
  | _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)
  | s :: P, a :: v, h, i, hi => by
    have h' : ((decide (stairVal u s.1 = a) && decide (stairVal u s.2 = 0)) && valTest u P v) = true :=
      h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
    rcases i with _ | i
    · exact h'.1
    · simpa using valTest_get h'.2 i (by simpa using hi)

/-- **The numbers of a point with conditions**: the values `v` of the columns, known vectors `V`
(one for each column, often empty), the weights `u` of the conditions and the sizes `s` of the
differences `v - V` in units of `u`. -/
structure EndD where
  /-- The values of the columns. -/
  v : List (List ℤ)
  /-- The known vectors. -/
  V : List (List ℤ)
  /-- The weights of the conditions. -/
  u : List ℕ
  /-- The sizes of the differences. -/
  s : List ℕ

/-- **The tests of a point with conditions.** -/
structure EndD.Passed (D : EndD) (N : ℕ) (w : List ℕ) (Cs : List Column) (z : ℤ) (E : List ℕ) :
    Prop where
  len : ∀ c < Cs.length, Nat.beq (Cs.getD c .zero).sol.length N = true
  vals : ∀ c < Cs.length, valTest z (Cs.getD c .zero).sol (D.v.getD c []) = true
  size : allN Cs.length (fun c => allN N fun i => Nat.ble (Nat.add
    (Int.sub ((D.v.getD c []).getD i 0) ((D.V.getD c []).getD i 0)).natAbs
      (Nat.mul (w.getD i 0) (E.getD c 0))) (Nat.mul (D.u.getD i 0) (D.s.getD c 0))) = true

/-- **The numbers of one condition**: the entries `m / 2 ^ r`, the error `ε / 2 ^ r` in units of the
size of the differences, and the equation for the coefficients: `M` and `δ` in units of
`2 ^ h / 2 ^ r`. -/
structure CondD where
  /-- The entries of the condition. -/
  m : List ℤ
  /-- The scale of the entries. -/
  r : ℕ
  /-- The error of the condition. -/
  ε : ℕ
  /-- The number of the bits that are rounded off in the equation. -/
  h : ℕ
  /-- The coefficients of the equation. -/
  M : List ℤ
  /-- The errors of the equation. -/
  δ : List ℕ

/-- **The test of one condition.** -/
def CondD.test (R : CondD) (D : EndD) (N C : ℕ) (w E : List ℕ) : Bool :=
  and (Nat.ble R.m.length N) (allN C fun c => Nat.ble (Nat.add (Nat.add
    (Int.sub (Int.sub (dotZ R.m (D.v.getD c [])) (dotZ R.m (D.V.getD c [])))
      (Int.mul (Int.ofNat (Nat.pow 2 R.h)) (R.M.getD c 0))).natAbs
    (Nat.mul (dotN R.m w) (E.getD c 0))) (Nat.mul R.ε (D.s.getD c 0)))
    (Nat.mul (Nat.pow 2 R.h) (R.δ.getD c 0)))

/-- **A linear condition at one point gives an equation for the coefficients.** -/
theorem NearCols.row {B : Panel} {N : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    {z : ℤ} {E : List ℕ} (h : NearCols B N Cs Z x (pnt ⟨z, 0⟩ 1) E) {D : EndD}
    (H : D.Passed N B.wt Cs z E) {R : CondD} (hR : R.test D N Cs.length B.wt E = true) {b β : ℝ}
    (hrow : ∀ M : ℝ, (∀ i < N, ‖Z i (B.ptC (pnt ⟨z, 0⟩ 1)) -
        ∑ c ∈ range Cs.length, (x c : ℂ) * ((D.V.getD c []).getD i 0 : ℤ)‖ ≤ (D.u.getD i 0 : ℝ) * M) →
      ‖∑ i ∈ range N, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * (Z i (B.ptC (pnt ⟨z, 0⟩ 1)) -
        ∑ c ∈ range Cs.length, (x c : ℂ) * ((D.V.getD c []).getD i 0 : ℤ)) - b‖ ≤
          R.ε / 2 ^ R.r * M + β) :
    |∑ c ∈ range Cs.length, x c * (R.M.getD c 0 : ℤ) - 2 ^ R.r / 2 ^ R.h * b| ≤
      2 ^ R.r / 2 ^ R.h * β + ∑ c ∈ range Cs.length, |x c| * (R.δ.getD c 0 : ℕ) := by
  rw [CondD.test, Bool.and_eq_true] at hR
  obtain ⟨hN, hR⟩ := hR
  replace hN := Nat.le_of_ble_eq_true hN
  have hr : (0 : ℝ) < 2 ^ R.r := by positivity
  have hh : (0 : ℝ) < 2 ^ R.h := by positivity
  have hA : ∀ c < Cs.length, ∀ i < N, (B.col (Cs.getD c .zero)).fnC i (pnt ⟨z, 0⟩ 1) =
      ((D.v.getD c []).getD i 0 : ℤ) := fun c hc i hi => by
    have h1 : i < (Cs.getD c .zero).sol.length := by
      rw [Nat.eq_of_beq_eq_true (H.len c hc)]; exact hi
    obtain ⟨g1, g2⟩ := valTest_get (H.vals c hc) i h1
    rw [Column.fnC_at, Column.at]
    simp only [g1, g2, Int.cast_zero, zero_mul, add_zero]
  have key := AtCols.row (P := B) (A := fun c => (B.col (Cs.getD c .zero)).fnC)
    (E := fun c => (E.getD c 0 : ℕ)) h (m := fun i => (R.m.getD i 0 : ℤ) / 2 ^ R.r)
    (u := fun i => (D.u.getD i 0 : ℕ)) (V := fun c i => ((D.V.getD c []).getD i 0 : ℤ)) (b := b)
    (β := β) (ε := R.ε / 2 ^ R.r) hrow (s := fun c => (D.s.getD c 0 : ℕ))
    (M := fun c => 2 ^ R.h / 2 ^ R.r * (R.M.getD c 0 : ℤ))
    (r := fun c => (dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) -
      2 ^ R.h * R.M.getD c 0).natAbs / 2 ^ R.r)
    (δ := fun c => 2 ^ R.h / 2 ^ R.r * (R.δ.getD c 0 : ℕ)) (fun c hc i hi => ?_) (fun c hc => ?_)
    (fun c hc => ?_)
  · -- the equation in the units of the data
    set a := ∑ c ∈ range Cs.length, x c * (R.M.getD c 0 : ℤ) with ha
    set d := ∑ c ∈ range Cs.length, |x c| * (R.δ.getD c 0 : ℕ) with hd
    have e1 : ∑ c ∈ range Cs.length, x c * (2 ^ R.h / 2 ^ R.r * (R.M.getD c 0 : ℤ)) =
        2 ^ R.h / 2 ^ R.r * a := by
      rw [ha, mul_sum]; exact sum_congr rfl fun c _ => by ring
    have e2 : ∑ c ∈ range Cs.length, |x c| * (2 ^ R.h / 2 ^ R.r * (R.δ.getD c 0 : ℕ)) =
        2 ^ R.h / 2 ^ R.r * d := by
      rw [hd, mul_sum]; exact sum_congr rfl fun c _ => by ring
    rw [e1, e2] at key
    have hκ : (0 : ℝ) < 2 ^ R.r / 2 ^ R.h := by positivity
    have e3 : a - 2 ^ R.r / 2 ^ R.h * b = 2 ^ R.r / 2 ^ R.h * (2 ^ R.h / 2 ^ R.r * a - b) := by
      field_simp
    rw [e3, abs_mul, abs_of_pos hκ]
    refine (mul_le_mul_of_nonneg_left key hκ.le).trans_eq ?_
    field_simp
  · have h1 := Nat.le_of_ble_eq_true (allN_get (allN_get H.size c hc) i hi)
    have h2 : ((((D.v.getD c []).getD i 0 - (D.V.getD c []).getD i 0).natAbs : ℕ) : ℝ) +
        B.wt.getD i 0 * E.getD c 0 ≤ D.u.getD i 0 * D.s.getD c 0 := by exact_mod_cast h1
    rw [hA c hc i hi, ← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact h2
  · have e1 : ∑ i ∈ range N, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) *
        ((B.col (Cs.getD c .zero)).fnC i (pnt ⟨z, 0⟩ 1) - ((D.V.getD c []).getD i 0 : ℤ)) =
        ((dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) : ℤ) : ℂ) / 2 ^ R.r := by
      rw [dotZ_eq _ _ N hN, dotZ_eq _ _ N hN, ← sum_sub_distrib, Int.cast_sum, sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [hA c hc i (mem_range.1 hi)]
      push_cast; ring
    have e2 : ((dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) : ℤ) : ℂ) / 2 ^ R.r -
        ((2 ^ R.h / 2 ^ R.r * (R.M.getD c 0 : ℤ) : ℝ) : ℂ) =
        ((dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) - 2 ^ R.h * R.M.getD c 0 : ℤ) : ℂ) /
          2 ^ R.r := by
      push_cast; ring
    rw [e1, e2, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_intCast, ← Int.cast_abs,
      ← Nat.cast_natAbs]
  · have h1 := Nat.le_of_ble_eq_true (allN_get hR c hc)
    have h2 : ((dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) -
        2 ^ R.h * R.M.getD c 0).natAbs : ℕ) + dotN R.m B.wt * E.getD c 0 + R.ε * D.s.getD c 0 ≤
          2 ^ R.h * R.δ.getD c 0 := by
      have e : ((2 ^ R.h : ℕ) : ℤ) = 2 ^ R.h := by push_cast; rfl
      rw [← e]; exact h1
    have h3 : (((dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) -
        2 ^ R.h * R.M.getD c 0).natAbs : ℕ) : ℝ) + dotN R.m B.wt * E.getD c 0 + R.ε * D.s.getD c 0 ≤
          2 ^ R.h * R.δ.getD c 0 := by exact_mod_cast h2
    have e1 : ∑ i ∈ range N, |((R.m.getD i 0 : ℤ) : ℝ) / 2 ^ R.r| * (B.wt.getD i 0 : ℝ) =
        (dotN R.m B.wt : ℝ) / 2 ^ R.r := by
      rw [dotN_eq _ _ N hN, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [abs_div, abs_of_pos hr, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e1]
    have h4 := div_le_div_of_nonneg_right h3 hr.le
    calc (dotN R.m B.wt : ℝ) / 2 ^ R.r * E.getD c 0 + R.ε / 2 ^ R.r * D.s.getD c 0 +
        ((dotZ R.m (D.v.getD c []) - dotZ R.m (D.V.getD c []) -
          2 ^ R.h * R.M.getD c 0).natAbs : ℕ) / 2 ^ R.r = _ := by ring
      _ ≤ _ := h4
      _ = _ := by ring

/-- **A relation for the functions themselves** at one point gives an equation for the coefficients
with the right side zero. -/
theorem NearCols.relation {B : Panel} {N : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    {z : ℤ} {E : List ℕ} (h : NearCols B N Cs Z x (pnt ⟨z, 0⟩ 1) E) {D : EndD}
    (H : D.Passed N B.wt Cs z E) (hV : D.V = []) {R : CondD}
    (hR : R.test D N Cs.length B.wt E = true) {T : ℂ} (hT : B.ptC (pnt ⟨z, 0⟩ 1) = T)
    (hrow : ∀ M : ℝ, (∀ i < N, ‖Z i T‖ ≤ (D.u.getD i 0 : ℝ) * M) →
      ‖∑ i ∈ range N, (((R.m.getD i 0 : ℤ) / 2 ^ R.r : ℝ) : ℂ) * Z i T‖ ≤ R.ε / 2 ^ R.r * M) :
    |∑ c ∈ range Cs.length, x c * (R.M.getD c 0 : ℤ) - 2 ^ R.r / 2 ^ R.h * 0| ≤
      2 ^ R.r / 2 ^ R.h * 0 + ∑ c ∈ range Cs.length, |x c| * (R.δ.getD c 0 : ℕ) := by
  refine h.row H hR (b := 0) (β := 0) fun M hM => ?_
  have e (i : ℕ) : ∑ c ∈ range Cs.length, (x c : ℂ) * ((D.V.getD c []).getD i 0 : ℤ) = 0 :=
    sum_eq_zero fun c _ => by rw [hV]; simp
  simp only [e, sub_zero, hT] at hM
  simpa only [e, sub_zero, hT, Complex.ofReal_zero, add_zero] using hrow M hM

/-! ### The same columns on a second path -/

/-- **The residuals of a tested column on another path**, with other weights and for the first `N'`
functions. The tests of the equations do not depend on the path and the weights. -/
theorem Column.Passed.solves_of_rest {B : Panel} {S : List RowD} {N N' dn : ℕ} {L L' : List Leg}
    {c : Column} (H : c.Passed B S N L) (w' : List ℕ) (hN : N' ≤ N)
    (hrest : ∀ l ∈ L', restRows (({ B with wt := w' } : Panel).col c) S N' c.k dn c.E l = true)
    (hm : 0 < B.m) (hL : ∀ l ∈ L', l.side = true) :
    Solves' { B with wt := w' } S N' L' (({ B with wt := w' } : Panel).col c).fnC
      (({ B with wt := w' } : Panel).col c).derC dn := by
  have hlen : c.sol.length = N := Nat.eq_of_beq_eq_true H.len
  exact c.solves_of_rows (B := { B with wt := w' }) H.sol (hN.trans hlen.ge)
    (fun i hi => H.rows i (hlen ▸ hi)) hrest hm hL

/-- The residuals of all columns, from a list with one entry for each column. -/
theorem solves_of_forall₂ {B : Panel} {S : List RowD} {N : ℕ} {L : List Leg} {Cs : List Column}
    {dn : List ℕ} (h : List.Forall₂ (fun c (d : ℕ) => Solves' B S N L (B.col c).fnC
      (B.col c).derC d) Cs dn) : ∀ c < Cs.length, Solves' B S N L
        (B.col (Cs.getD c .zero)).fnC (B.col (Cs.getD c .zero)).derC (dn.getD c 0 : ℕ) := by
  induction h with
  | nil => intro c hc; exact absurd hc (by simp)
  | cons h _ ih =>
    intro c hc
    rcases c with _ | c
    · exact h
    · exact ih c (by simpa using hc)

/-! ### A join with relations from conditions -/

/-- The test for a relation with an absolute error: the error is a multiple `d` of the unknown `c₀`. -/
def absorbTest (C c₀ d : ℕ) (δ δ' : List ℕ) : Bool :=
  allN C fun c => Nat.ble (Nat.add (δ.getD c 0) (cond (Nat.beq c c₀) d 0)) (δ'.getD c 0)

/-- A relation with an absolute error `β`, when the size of one unknown is known, is a relation
whose error is linear in the unknowns. -/
theorem absorb {C c₀ d : ℕ} {x : ℕ → ℝ} {M : ℕ → ℤ} {δ δ' : List ℕ} {β : ℝ}
    (h : |∑ c ∈ range C, x c * M c| ≤ β + ∑ c ∈ range C, |x c| * (δ.getD c 0 : ℕ)) (hc : c₀ < C)
    (hβ : β ≤ |x c₀| * d) (t : absorbTest C c₀ d δ δ' = true) :
    |∑ c ∈ range C, x c * M c| ≤ ∑ c ∈ range C, |x c| * (δ'.getD c 0 : ℕ) := by
  have e1 : |x c₀| * (d : ℝ) = ∑ c ∈ range C, |x c| * ((cond (Nat.beq c c₀) d 0 : ℕ) : ℝ) := by
    rw [sum_eq_single c₀ (fun c _ hne => ?_) fun h => absurd (mem_range.2 hc) h]
    · simp
    · have : Nat.beq c c₀ = false := by
        rw [← Bool.not_eq_true]; exact fun h => hne (Nat.eq_of_beq_eq_true h)
      simp [this]
  refine h.trans ((add_le_add (hβ.trans_eq e1) le_rfl).trans ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  have h1 : ((δ.getD c 0 : ℕ) : ℝ) + ((cond (Nat.beq c c₀) d 0 : ℕ) : ℝ) ≤ (δ'.getD c 0 : ℕ) := by
    exact_mod_cast Nat.le_of_ble_eq_true (allN_get t c (mem_range.1 hc))
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x c))
  linarith

/-- The numbers of a join with the relations `(M, δ)` of the list `Rs`: `∑ c, x c * M c = 0` up to
`∑ c, |x c| * δ c`. -/
def JoinD.ofRows (Rs : List (List ℤ × List ℕ)) (C t : ℕ) (Q : List (List ℤ)) (q ε : List ℕ)
    (X Y : ℕ) : JoinD where
  K := Rs.length
  μ := (List.range C).map fun c => Rs.map fun R => R.1.getD c 0
  η := (List.range C).map fun c => Rs.map fun R => R.2.getD c 0
  t := t
  Q := Q
  q := q
  ε := ε
  X := X
  Y := Y

theorem getD_range_map {α : Type*} {C c : ℕ} (hc : c < C) (f : ℕ → α) (a : α) :
    ((List.range C).map f).getD c a = f c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]; rfl

/-- **The step to the next disc with relations from conditions at the common point.** -/
theorem NearCols.join_rows {B B' : Panel} {N : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    {u : ℤ} {E : List ℕ} (h : NearCols B N Cs Z x (pnt ⟨u, 0⟩ 1) E) (Cs' : List Column) (u' : ℤ)
    (E' : List ℕ) {Rs : List (List ℤ × List ℕ)} (hR : ∀ R ∈ Rs,
      |∑ c ∈ range Cs.length, x c * (R.1.getD c 0 : ℤ)| ≤
        ∑ c ∈ range Cs.length, |x c| * (R.2.getD c 0 : ℕ)) {t X Y : ℕ} {Q : List (List ℤ)}
    {q ε : List ℕ} (hm : meetAt B B' u u' = true) (hlen : Nat.beq Cs'.length Cs.length = true)
    (hside : (JoinD.ofRows Rs Cs.length t Q q ε X Y).sideTest N B.wt B'.wt = true)
    (hjump : ∀ c < Cs.length, allN N ((JoinD.ofRows Rs Cs.length t Q q ε X Y).jumpTest B'.wt u u'
      (Cs.getD c .zero) (Cs'.getD c .zero) (Rs.map fun R => R.1.getD c 0) (ε.getD c 0)) = true)
    (herr : allN Cs.length (fun c => (JoinD.ofRows Rs Cs.length t Q q ε X Y).errTest
      (E.getD c 0) (E'.getD c 0) c) = true) :
    NearCols B' N Cs' Z x (pnt ⟨u', 0⟩ 1) E' := by
  refine h.join Cs' u' E' (JoinD.ofRows Rs Cs.length t Q q ε X Y) hm (fun k hk => ?_) hlen hside
    (fun c hc => ?_) herr
  · have hk' : k < Rs.length := hk
    have e1 : ∀ c < Cs.length, (((JoinD.ofRows Rs Cs.length t Q q ε X Y).μ.getD c []).getD k 0) =
        Rs[k].1.getD c 0 := fun c hc => by
      rw [JoinD.ofRows, getD_range_map hc, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk']
      rfl
    have e2 : ∀ c < Cs.length, (((JoinD.ofRows Rs Cs.length t Q q ε X Y).η.getD c []).getD k 0) =
        Rs[k].2.getD c 0 := fun c hc => by
      rw [JoinD.ofRows, getD_range_map hc, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk']
      rfl
    have h1 := hR Rs[k] (List.getElem_mem hk')
    refine le_of_eq_of_le ?_ (h1.trans_eq ?_)
    · exact congrArg _ (sum_congr rfl fun c hc => by rw [e1 c (mem_range.1 hc)])
    · exact sum_congr rfl fun c hc => by rw [e2 c (mem_range.1 hc)]
  · have e : (JoinD.ofRows Rs Cs.length t Q q ε X Y).μ.getD c [] = Rs.map fun R => R.1.getD c 0 := by
      rw [JoinD.ofRows, getD_range_map hc]
    rw [e]
    exact hjump c hc

/-! ### The linear system -/

/-- An equation for the coefficients is an equation for the coefficients times `2 ^ σ`, with an
integer right side. -/
theorem row_scale {C : ℕ} {x : ℕ → ℝ} {M : ℕ → ℤ} {δ : ℕ → ℕ} {a β : ℝ}
    (h : |∑ c ∈ range C, x c * M c - a| ≤ β + ∑ c ∈ range C, |x c| * δ c) (σ : ℕ) (b : ℤ) {β' : ℕ}
    (hb : |2 ^ σ * a - b| + 2 ^ σ * β ≤ β') :
    |∑ c ∈ range C, 2 ^ σ * x c * M c - b| ≤ β' + ∑ c ∈ range C, |2 ^ σ * x c| * δ c := by
  have hσ : (0 : ℝ) < 2 ^ σ := by positivity
  have e1 : ∑ c ∈ range C, 2 ^ σ * x c * M c = 2 ^ σ * ∑ c ∈ range C, x c * M c := by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  have e2 : ∑ c ∈ range C, |2 ^ σ * x c| * (δ c : ℝ) = 2 ^ σ * ∑ c ∈ range C, |x c| * δ c := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by rw [abs_mul, abs_of_pos hσ]; ring
  have h1 := mul_le_mul_of_nonneg_left h hσ.le
  have e3 : 2 ^ σ * ∑ c ∈ range C, x c * M c - b =
      2 ^ σ * (∑ c ∈ range C, x c * M c - a) + (2 ^ σ * a - b) := by ring
  rw [e1, e2, e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hσ]
  linarith

/-- **The numbers of the linear system** with `K` equations for `C` unknowns. The lists `M` and `δ`
have one list for each unknown. `R / 2 ^ g` is an approximate left inverse of the matrix, with one
row for each unknown, and `X` is the bound of the unknowns. -/
structure SysD where
  /-- The number of the equations. -/
  K : ℕ
  /-- The number of the unknowns. -/
  C : ℕ
  /-- The matrix. -/
  M : List (List ℤ)
  /-- The right sides. -/
  b : List ℤ
  /-- The errors of the right sides. -/
  β : List ℕ
  /-- The errors of the matrix. -/
  δ : List (List ℕ)
  /-- The scale of the inverse. -/
  g : ℕ
  /-- The approximate inverse. -/
  R : List (List ℤ)
  /-- The bound of the unknowns. -/
  X : List ℕ

namespace SysD
variable (Y : SysD)

/-- The unknowns satisfy the equations up to the errors. -/
def Holds (x : ℕ → ℝ) : Prop :=
  IsSystem Y.K Y.C x (fun k c => (Y.M.getD c []).getD k 0) (fun k => Y.b.getD k 0)
    (fun k => Y.β.getD k 0) (fun k c => (Y.δ.getD c []).getD k 0)

/-- The error of the combination `y / 2 ^ g` of the equations at the unknown `c`, for a form with
the coefficient `l`. -/
def comb (g : ℕ) (y : List ℤ) (l : ℤ) (c : ℕ) : ℕ :=
  Nat.add (Int.sub (Int.mul (Int.ofNat (Nat.pow 2 g)) l) (dotZ y (Y.M.getD c []))).natAbs
    (dotN y (Y.δ.getD c []))

theorem comb_eq (g : ℕ) {y : List ℤ} (hy : y.length ≤ Y.K) (l : ℕ → ℤ) (c : ℕ) :
    Y.comb g y (l c) c = combErr Y.K g (fun k c => (Y.M.getD c []).getD k 0)
      (fun k c => (Y.δ.getD c []).getD k 0) (fun k => y.getD k 0) l c := by
  rw [combErr, ← dotZ_eq _ _ _ hy, ← dotN_eq _ _ _ hy]
  have e : ((2 ^ g : ℕ) : ℤ) = 2 ^ g := by push_cast; rfl
  rw [← e]; rfl

/-- **The test of the bound for the unknown `c`.** -/
def boundRow (c : ℕ) : Bool :=
  let y := Y.R.getD c []
  let s := sumN Y.C fun d => Nat.mul (Y.comb Y.g y (cond (Nat.beq d c) 1 0) d) (Y.X.getD d 0)
  let t := Nat.mul (Nat.pow 2 Y.g) (Y.X.getD c 0)
  and (Nat.ble y.length Y.K) (and
    (Nat.ble (Nat.add (Nat.add (dotZ y Y.b).natAbs (dotN y Y.β)) s) t) (Nat.blt s t))

/-- **The bound of the unknowns** from the finite test. -/
theorem le_bound {x : ℕ → ℝ} (h : Y.Holds x) (t : allN Y.C Y.boundRow = true) :
    ∀ c < Y.C, |x c| ≤ (Y.X.getD c 0 : ℕ) := by
  refine IsSystem.le_bound (g := Y.g) (R := fun c k => (Y.R.getD c []).getD k 0)
    (X := fun c => Y.X.getD c 0) h fun c hc => ?_
  have h1 := allN_get t c hc
  simp only [boundRow, Bool.and_eq_true] at h1
  obtain ⟨hy, h2, h3⟩ := h1
  replace hy := Nat.le_of_ble_eq_true hy
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h3 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h3)
  have e (d : ℕ) : Y.comb Y.g (Y.R.getD c []) (cond (Nat.beq d c) 1 0) d =
      combErr Y.K Y.g (fun k c => (Y.M.getD c []).getD k 0) (fun k c => (Y.δ.getD c []).getD k 0)
        (fun k => (Y.R.getD c []).getD k 0) (fun d => if d = c then 1 else 0) d := by
    rw [← Y.comb_eq Y.g hy (fun d => if d = c then 1 else 0) d]
    congr 1
    by_cases hd : d = c
    · simp [hd]
    · have : Nat.beq d c = false := by
        rw [← Bool.not_eq_true]; exact fun h => hd (Nat.eq_of_beq_eq_true h)
      simp [hd, this]
  rw [sumN_eq] at h2 h3
  simp only [e] at h2 h3
  rw [dotZ_eq _ _ _ hy, dotN_eq _ _ _ hy] at h2
  exact ⟨h2, h3⟩

/-- **The test of the value of a linear form** with the coefficients `l`, known up to `β` and `δ`, from
the combination `y / 2 ^ g` of the equations. The error is `e / 2 ^ g`. -/
def formTest (g : ℕ) (y l : List ℤ) (β : ℕ) (δ : List ℕ) (e : ℕ) : Bool :=
  and (Nat.ble y.length Y.K) (Nat.ble (Nat.add (Nat.add (dotN y Y.β) (Nat.mul (Nat.pow 2 g) β))
    (sumN Y.C fun c => Nat.mul (Nat.add (Y.comb g y (l.getD c 0) c)
      (Nat.mul (Nat.pow 2 g) (δ.getD c 0))) (Y.X.getD c 0))) e)

/-- **The value of a linear form** from the finite test. -/
theorem form {x : ℕ → ℝ} (h : Y.Holds x) (hx : ∀ c < Y.C, |x c| ≤ (Y.X.getD c 0 : ℕ)) {v : ℝ} {g : ℕ}
    {y l : List ℤ} {β : ℕ} {δ : List ℕ} {e : ℕ}
    (hv : |∑ c ∈ range Y.C, x c * (l.getD c 0 : ℤ) - v| ≤
      β + ∑ c ∈ range Y.C, |x c| * (δ.getD c 0 : ℕ))
    (t : Y.formTest g y l β δ e = true) : |v - dotZ y Y.b / 2 ^ g| ≤ e / 2 ^ g := by
  rw [formTest, Bool.and_eq_true] at t
  obtain ⟨hy, t⟩ := t
  replace hy := Nat.le_of_ble_eq_true hy
  replace t := Nat.le_of_ble_eq_true t
  rw [sumN_eq] at t
  simp only [Y.comb_eq g hy fun c => l.getD c 0] at t
  rw [dotN_eq _ _ _ hy] at t
  have := IsSystem.form (X := fun c => Y.X.getD c 0) (l := fun c => l.getD c 0)
    (δ₀ := fun c => δ.getD c 0) h hx hv g (fun k => y.getD k 0) t
  rwa [← dotZ_eq _ _ _ hy] at this

end SysD

end QED.Quadrature.ComplexPanel
end
