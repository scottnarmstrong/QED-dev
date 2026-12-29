/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Pack
public import QED.FourLoop.LineTrace.KernelRun
public import Mathlib.Tactic.LinearCombination

/-!
# The traces of words from a check of the kernel

The scalar products are given by a table of linear forms in the labels, the result by a list of
integer coefficients. If the program of the kernel returns the packed value of the list, then the
sum of the traces of the words is this polynomial in the dimension and the labels.

* `Lay.tab`: the tables of the kernel from the table of the scalar products;
* `run_smul`: the program is linear in the state at the start;
* `Target`, `Lay.poly`: a list of coefficients and its polynomial;
* `Lay.goal`: the packed value of the list;
* `Side`: the conditions that are checked: exponents, coefficients, places;
* `result_eq`, `trace_eq`: **the result of the program and the sum of the traces are the polynomial
  of the list**, for every dimension and all labels that are units.
-/

@[expose] public section

open Finset QED.FourLoop.LineTrace.Kernel
open QED.FourLoop.TraceKernel (Pol El Dot force)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

/-! ### Linear forms -/

/-- The coefficient of the variable `z`. -/
def coefOf (l : List (ℕ × ℤ)) (z : ℕ) : ℤ := (l.map fun e => if e.1 = z then e.2 else 0).sum

/-- Equal variables are collected. -/
def collect (Z : ℕ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  ((List.range (Z + 1)).map fun z => (z, coefOf l z)).filter fun e => e.2 ≠ 0

/-- A table of scalar products from a list. -/
def gramOf (t : List (List (List (ℕ × ℤ)))) : Gram := fun i j => (t.getD i []).getD j []

/-- Beyond the end of a list the entry is the default value. -/
theorem getD_of_le {α : Type*} {l : List α} {i : ℕ} {a : α} (h : l.length ≤ i) :
    l.getD i a = a := by
  rw [List.getD, List.getElem?_eq_none h, Option.getD_none]

/-- A table with at most five rows of at most five entries is empty at all places beyond the five
generators. -/
theorem gramOf_zero {t : List (List (List (ℕ × ℤ)))} (h : t.length ≤ 5)
    (h' : ∀ r ∈ t, r.length ≤ 5) (i j : ℕ) (hij : 5 ≤ i ∨ 5 ≤ j) : gramOf t i j = [] := by
  rw [gramOf]
  by_cases hi : i < t.length
  · have h1 : t.getD i [] ∈ t := by
      rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have h2 := h' _ h1
    exact getD_of_le (by omega)
  · rw [getD_of_le (l := t) (by omega)]
    rfl

/-- The scalar product of a vector with a generator. -/
def dotL (G : Gram) (v : List (ℕ × ℤ)) (j : ℕ) : List (ℕ × ℤ) :=
  v.flatMap fun e => (G e.1 j).map fun f => (f.1, e.2 * f.2)

/-- The scalar product of two vectors. -/
def pairL (G : Gram) (v w : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  w.flatMap fun e => (dotL G v e.1).map fun f => (f.1, -e.2 * f.2)

section Forms

variable {R : Type*} [CommRing R] (u : ℕ → Rˣ)

/-- The value of a concatenation of two linear forms is the sum of the values. -/
theorem linOf_append (l m : List (ℕ × ℤ)) : linOf u (l ++ m) = linOf u l + linOf u m := by
  rw [linOf, List.map_append, List.sum_append]; rfl

/-- Multiplying all coefficients of a linear form by `c` multiplies its value by `c`. -/
theorem linOf_scale (c : ℤ) (l : List (ℕ × ℤ)) :
    linOf u (l.map fun f => (f.1, c * f.2)) = c * linOf u l := by
  rw [linOf, linOf, ← List.sum_map_mul_left, List.map_map]
  refine congrArg _ (List.map_congr_left fun f _ => ?_)
  rw [Function.comp_apply, Int.cast_mul, mul_assoc]

/-- The value of a concatenation of linear forms over a list is the sum of the values. -/
theorem linOf_flatMap {α : Type*} (v : List α) (f : α → List (ℕ × ℤ)) :
    linOf u (v.flatMap f) = (v.map fun a => linOf u (f a)).sum := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.flatMap_cons, linOf_append, ih, List.map_cons, List.sum_cons]

/-- The value of the linear form `dotL` is the scalar product of the vector with the generator for
the data of the table. -/
theorem linOf_dotL (G : Gram) (v : List (ℕ × ℤ)) (j : ℕ) :
    linOf u (dotL G v j) = (dataOf u G).dots v j := by
  rw [dotL, linOf_flatMap, Data.dots]
  exact congrArg _ (List.map_congr_left fun e _ => linOf_scale u _ _)

/-- The value of the linear form `pairL` is the scalar product of the two vectors for the data of
the table. -/
theorem linOf_pairL (G : Gram) (v w : List (ℕ × ℤ)) :
    linOf u (pairL G v w) = (dataOf u G).pair v w := by
  rw [pairL, linOf_flatMap, Data.pair, ← neg_one_mul, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rw [linOf_scale, linOf_dotL, Int.cast_neg, neg_one_mul, neg_mul]

/-- Leaving out the entries with the coefficient zero does not change the value of a linear form. -/
theorem linOf_filter (l : List (ℕ × ℤ)) : linOf u (l.filter fun e => e.2 ≠ 0) = linOf u l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [linOf, List.map_cons, List.sum_cons, ← linOf, ih]; rfl
    · have h0 : e.2 = 0 := by simpa using h
      rw [ih, linOf, linOf, List.map_cons, List.sum_cons, h0, Int.cast_zero, zero_mul, zero_add]

/-- Collecting equal variables does not change the value of a linear form whose variables are at
most `Z`. -/
theorem linOf_collect {Z : ℕ} {l : List (ℕ × ℤ)} (h : ∀ e ∈ l, e.1 ≤ Z) :
    linOf u (collect Z l) = linOf u l := by
  rw [collect, linOf_filter]
  induction l with
  | nil =>
    rw [linOf, List.map_map]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
      simp [coefOf]
  | cons e l ih =>
    have h1 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have h2 := h e List.mem_cons_self
    rw [linOf, List.map_map] at h1 ⊢
    rw [linOf, List.map_cons, List.sum_cons, ← linOf, ← h1]
    have h3 : ((List.range (Z + 1)).map fun z => (if e.1 = z then (e.2 : R) else 0) *
        if z = 0 then (1 : R) else (u z : R)).sum = e.2 *
          if e.1 = 0 then (1 : R) else (u e.1 : R) := by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      simp only [ite_mul, zero_mul]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
    rw [← h3, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun z _ => ?_)
    simp only [Function.comp_apply, coefOf, List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    congr 2
    split_ifs <;> simp

end Forms

/-! ### The tables of the kernel -/

/-- A linear form as a scalar product of the kernel. -/
def Lay.dot (L : Lay) : List (ℕ × ℤ) → Dot
  | [] => .nil
  | e :: l => .cons (if e.2 < 0 then 1 else 0) (if e.1 = 0 then 0 else kOf L.K e.1) e.2.natAbs
      (if e.1 = 0 then 0 else L.U * wOf L.P e.1 % L.N) (L.dot l)

/-- The scalar products of a vector with the generators from `j` on. -/
def Lay.dotFrom (L : Lay) (Z : ℕ) (G : Gram) (v : List (ℕ × ℤ)) : List ℕ → Dots
  | [] => .nil
  | j :: J => if collect Z (dotL G v j) = [] then L.dotFrom Z G v J else
      .cons j (L.dot (collect Z (dotL G v j))) (L.dotFrom Z G v J)

/-- The tables of the kernel. -/
def Lay.tab (L : Lay) (Z : ℕ) (G : Gram) : Tab where
  dots v := L.dotFrom Z G v [0, 1, 2, 3, 4]
  key j := kOf L.K (j + 1)
  ex j := (L.N - 1) * (L.U * wOf L.P (j + 1)) % L.N
  W := L.W

noncomputable section

namespace Lay

variable {L : Lay} (hN : 0 < L.N)

/-- The power `2 ^ N` is one modulo `2 ^ N - 1`. -/
theorem two_pow_N : L.two hN ^ L.N = 1 := by
  ext1
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  have h1 : ((2 ^ L.N - 1 : ℕ) : ZMod L.M) = 0 := ZMod.natCast_self _
  rw [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] at h1
  exact (by exact_mod_cast h1 : (2 : ZMod L.M) ^ L.N = 1)

/-- The exponent of a power of `2` can be reduced modulo `N`. -/
theorem two_pow_mod (h : ℕ) : L.two hN ^ (h % L.N) = L.two hN ^ h := by
  conv_rhs => rw [← Nat.div_add_mod h L.N, pow_add, pow_mul, two_pow_N, one_pow, one_mul]

/-- The value of the unit `2` to the power `h` is `2 ^ h`. -/
theorem two_val (h : ℕ) : ((L.two hN ^ h : (ZMod L.M)ˣ) : ZMod L.M) = 2 ^ h := by
  rw [Units.val_pow_eq_pow_val]; rfl

/-- The value of the variable `i` in the packed ring is its key with the power of `2` of its
place. -/
theorem unit_val (i : ℕ) : (L.unit hN i : Lau L.M) =
    .single ((if i = 0 then 0 else kOf L.K i : ℕ) : ℤ) (2 ^ L.exOf i) := by
  change AddMonoidAlgebra.single _ ((L.two hN ^ (L.exOf i : ℤ) : (ZMod L.M)ˣ) : ZMod L.M) = _
  rw [zpow_natCast, two_val]

/-- The value of the scalar product of the kernel is the value of the linear form at the packed
values of the variables. -/
theorem dotV_dot (l : List (ℕ × ℤ)) : dotV L.M (L.dot l) = linOf (L.unit hN) l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [dot, dotV, ih, linOf, linOf, List.map_cons, List.sum_cons]
    congr 1
    rw [termV, natAbs_sign, ← two_val hN]
    split_ifs with h
    · rw [pow_zero, Units.val_one, mul_one, mul_one]
      rfl
    · rw [two_pow_mod, two_val, unit_val, exOf, ite_eq_right h, ite_eq_right h,
        show ((e.2 : ℤ) : Lau L.M) = .single 0 (e.2 : ZMod L.M) from rfl,
        AddMonoidAlgebra.single_mul_single, zero_add]

/-- All signs of the scalar product of a linear form are `0` or `1`. -/
theorem okD_dot (l : List (ℕ × ℤ)) : OkD (L.dot l) := by
  induction l with
  | nil => trivial
  | cons e l ih => exact ⟨by split_ifs <;> omega, ih⟩

/-- The scalar product with the generator `j` in the list `dotFrom` is the value of the collected
linear form if `j` is in the list of generators, and else zero. -/
theorem dotsV_dotFrom {Z : ℕ} {G : Gram} (v : List (ℕ × ℤ)) {J : List ℕ} (hJ : J.Nodup) (j : ℕ) :
    dotsV L.M (L.dotFrom Z G v J) j =
      if j ∈ J then linOf (L.unit hN) (collect Z (dotL G v j)) else 0 := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [List.nodup_cons] at hJ
    have h1 := ih hJ.2
    rw [dotFrom]
    split_ifs with h2 h3 h3
    · rw [h1]
      rcases List.mem_cons.mp h3 with rfl | h3
      · rw [ite_eq_right hJ.1, h2]; rfl
      · rw [ite_eq_left h3]
    · rw [h1, ite_eq_right fun e => h3 (List.mem_cons_of_mem _ e)]
    all_goals
      rw [dotsV, Dots.list, List.map_cons, List.sum_cons, ← dotsV, h1]
    · rcases List.mem_cons.mp h3 with rfl | h3
      · rw [ite_eq_right hJ.1, add_zero]
        exact (ite_eq_left rfl).trans (dotV_dot hN _)
      · rw [ite_eq_left h3]
        change (if i = j then _ else _) + _ = _
        rw [ite_eq_right fun e : i = j => hJ.1 (e ▸ h3), zero_add]
    · rw [List.mem_cons, not_or] at h3
      change (if i = j then _ else _) + _ = _
      rw [ite_eq_right (Ne.symm h3.1), zero_add, ite_eq_right h3.2]

/-- The entries of the list `dotFrom` belong to generators, and their signs are `0` or `1`. -/
theorem okDots_dotFrom {Z : ℕ} {G : Gram} (v : List (ℕ × ℤ)) {J : List ℕ} (hJ : ∀ j ∈ J, j < 5) :
    OkDots (L.dotFrom Z G v J) := by
  induction J with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons i J ih =>
    have h1 := ih fun j hj => hJ j (List.mem_cons_of_mem _ hj)
    rw [dotFrom]
    split_ifs
    · exact h1
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hJ _ List.mem_cons_self, okD_dot _⟩
      · exact h1 e he

/-- **The tables have the values of the data.** -/
theorem tab_rep {Z : ℕ} {G : Gram} (hG : ∀ i < 5, ∀ j < 5, ∀ e ∈ G i j, e.1 ≤ Z)
    {basis : ℕ → V}
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)])) :
    (L.tab Z G).Rep basis (dataOf (L.unit hN) G) where
  dim := by
    change (L.unit hN 0 : Lau L.M) = _
    rw [unit_val, exOf, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  ok v := okDots_dotFrom v (by decide)
  dots v hv j hj := by
    change dotsV L.M (L.dotFrom Z G v [0, 1, 2, 3, 4]) j = _
    rw [dotsV_dotFrom hN v (by decide), ite_eq_left (by interval_cases j <;> decide),
      linOf_collect _ fun e he => ?_, linOf_dotL]
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact hG _ (hv a ha) j hj f hf
  inv j := by
    change ((((L.unit hN (j + 1))⁻¹ : (Lau L.M)ˣ)) : Lau L.M) = _
    change AddMonoidAlgebra.single (-_) ((L.two hN ^ (-(L.exOf (j + 1) : ℤ)) : (ZMod L.M)ˣ) :
      ZMod L.M) = .single _ _
    rw [tab, ← two_val hN, two_pow_mod]
    congr 2
    rw [exOf, ite_eq_right (Nat.succ_ne_zero j), zpow_neg, zpow_natCast, inv_eq_iff_mul_eq_one,
      ← pow_add, show ∀ a, a + (L.N - 1) * a = L.N * a from fun a => ?_, pow_mul,
      two_pow_N, one_pow]
    obtain ⟨n, hn⟩ : ∃ n, L.N = n + 1 := ⟨L.N - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    ring
  basis := hb

end Lay

/-! ### The start of a program -/

section Linear

variable {C : Type*} [CommRing C]

/-- Multiplying all states of a list by `x` multiplies the entry at any place by `x`. -/
theorem getD_smul (x : C) (r : List (State C)) (i : ℕ) :
    (r.map (x • ·)).getD i 0 = x • r.getD i 0 := by
  induction r generalizing i with
  | nil => exact (smul_zero x).symm
  | cons S r ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- One instruction is linear in the states of the registers. -/
theorem exec_smul (Δ : Data C) (x : C) (r : List (State C)) (a : Ins) :
    exec Δ (r.map (x • ·)) a = x • exec Δ r a := by
  cases a with
  | drop i => exact (smul_zero x).symm
  | _ => simp only [exec, getD_smul, map_smul, smul_add, smul_comm _ x, map_add]

/-- A program is linear in the states of the registers at the start. -/
theorem run_smul (Δ : Data C) (x : C) (l : List Ins) (r : List (State C)) :
    run Δ l (r.map (x • ·)) = (run Δ l r).map (x • ·) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change run Δ l (step Δ (r.map (x • ·)) a) = (run Δ l (step Δ r a)).map (x • ·)
    rw [← ih]
    congr 1
    cases a with
    | drop i => rw [step, step, List.map_set, smul_zero]
    | _ => simp only [step, List.map_cons, exec_smul]

/-- Another state at the start. -/
theorem run_start (Δ : Data C) (x : C) (l : List Ins) :
    (run Δ l [.single 0 x]).getD 0 0 0 = x * result Δ l := by
  have h := run_smul Δ x l [.single 0 1]
  rw [List.map_cons, List.map_nil, Finsupp.smul_single, smul_eq_mul, mul_one] at h
  rw [h, getD_smul]
  rfl

end Linear

/-! ### The polynomial of a list of coefficients -/

/-- A list of coefficients: a number for the exponents of the variables in the key, then numbers for
the exponents of the other labels, each with the coefficients of the powers of the dimension. The
exponents are the digits in the base `16`, and the lower bounds are added to them. -/
abbrev Target := List (ℕ × List (ℕ × List ℤ))

/-- The first `n` digits. -/
def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, c => c % 16 :: digs n (c / 16)

/-- The exponents from the digits. -/
def expo : List (ℕ × ℕ) → ℕ → Exps
  | [], _ => 0
  | (j, l) :: J, c => .single j ((c % 16 : ℕ) - l : ℤ) + expo J (c / 16)

/-- The exponents of the labels. -/
def Lay.expT (L : Lay) (k c : ℕ) : Exps := expo L.K k + expo (L.P.map fun p => (p.1, p.2.1)) c

/-- The dimension as a polynomial. -/
def dX : Lab := (X 0 : Labˣ).val

/-- **The polynomial of a list.** -/
def Lay.poly (L : Lay) (T : Target) : Lab := (T.map fun g => (g.2.map fun e =>
  (.single (L.expT g.1 e.1) 1 : Lab) * polyAt e.2 dX).sum).sum

/-- The value of the polynomial of a list. -/
theorem ev_poly {R : Type*} [CommRing R] (u : ℕ → Rˣ) (L : Lay) (T : Target) :
    ev u (L.poly T) = (T.map fun g => (g.2.map fun e =>
      ((mono u (L.expT g.1 e.1) : Rˣ) : R) * polyAt e.2 (u 0 : R)).sum).sum := by
  rw [Lay.poly, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun g _ => ?_)
  rw [Function.comp_apply, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, map_mul, ev_single, Int.cast_one, one_mul, map_polyAt, dX, ev_X]

/-- A variable that is not in the list has the exponent zero. -/
theorem expo_zero {J : List (ℕ × ℕ)} {i : ℕ} (h : i ∉ J.map Prod.fst) (c : ℕ) :
    expo J c i = 0 := by
  classical
  induction J generalizing c with
  | nil => rfl
  | cons e J ih =>
    obtain ⟨j, l⟩ := e
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [expo, Finsupp.add_apply, ih h.2, add_zero, Finsupp.single_apply,
      ite_eq_right (Ne.symm h.1)]

/-- The exponents of the variables in the key. -/
theorem kv_expo {K : List (ℕ × ℕ)} (hK : (K.map Prod.fst).Nodup) {k : ℕ} (hk : k < 16 ^ K.length)
    {y : Exps} (hy : ∀ j ∈ K.map Prod.fst, y j = 0) :
    (∀ e ∈ K, 0 ≤ (expo K k + y) e.1 + e.2 ∧ (expo K k + y) e.1 + e.2 < 16) ∧
      Lay.kv K (expo K k + y) = k - (K.foldr (fun e r => e.2 + 16 * r) 0 : ℕ) := by
  classical
  induction K generalizing k y with
  | nil =>
    refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
    have : k = 0 := by simpa using hk
    rw [this]; rfl
  | cons e K ih =>
    obtain ⟨j, l⟩ := e
    rw [List.map_cons, List.nodup_cons] at hK
    have h1 : k / 16 < 16 ^ K.length := by
      rw [List.length_cons, pow_succ] at hk
      omega
    have h2 : expo ((j, l) :: K) k + y =
        expo K (k / 16) + (y + .single j ((k % 16 : ℕ) - l : ℤ)) := by
      rw [expo]; abel
    have h3 := ih hK.2 h1 (y := y + .single j ((k % 16 : ℕ) - l : ℤ)) fun i hi => by
      rw [Finsupp.add_apply, hy i (List.mem_cons_of_mem _ hi), Finsupp.single_apply,
        ite_eq_right fun e : j = i => hK.1 (e ▸ hi), add_zero]
    have h4 : (expo K (k / 16) + (y + .single j ((k % 16 : ℕ) - l : ℤ))) j = (k % 16 : ℕ) - l := by
      rw [Finsupp.add_apply, Finsupp.add_apply, expo_zero hK.1, hy j List.mem_cons_self,
        Finsupp.single_eq_same, zero_add, zero_add]
    rw [h2]
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [h4]
        dsimp only
        omega
      · exact h3.1 e he
    · rw [Lay.kv, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, h3.2, Finsupp.applyAddHom_apply,
        h4, List.foldr_cons, smul_eq_mul]
      push_cast
      omega

/-- The exponents of the variables in the number. -/
theorem digP_expo {P : List (ℕ × ℕ × ℕ)} (hP : (P.map Prod.fst).Nodup) {c : ℕ}
    {y : Exps} (hy : ∀ j ∈ P.map Prod.fst, y j = 0) :
    (∀ p ∈ P, 0 ≤ (expo (P.map fun p => (p.1, p.2.1)) c + y) p.1 + p.2.1) ∧
      digP P (expo (P.map fun p => (p.1, p.2.1)) c + y) = digs P.length c := by
  classical
  induction P generalizing c y with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons p P ih =>
    obtain ⟨j, l, w⟩ := p
    rw [List.map_cons, List.nodup_cons] at hP
    have h0 : j ∉ (P.map fun p => (p.1, p.2.1)).map Prod.fst := by
      rw [List.map_map]; exact hP.1
    have h2 : expo (((j, l, w) :: P).map fun p => (p.1, p.2.1)) c + y =
        expo (P.map fun p => (p.1, p.2.1)) (c / 16) + (y + .single j ((c % 16 : ℕ) - l : ℤ)) := by
      rw [List.map_cons, expo]; abel
    have h3 := ih hP.2 (c := c / 16) (y := y + .single j ((c % 16 : ℕ) - l : ℤ)) fun i hi => by
      rw [Finsupp.add_apply, hy i (List.mem_cons_of_mem _ hi), Finsupp.single_apply,
        ite_eq_right fun e : j = i => hP.1 (e ▸ hi), add_zero]
    have h4 : (expo (P.map fun p => (p.1, p.2.1)) (c / 16) +
        (y + .single j ((c % 16 : ℕ) - l : ℤ))) j = (c % 16 : ℕ) - l := by
      rw [Finsupp.add_apply, Finsupp.add_apply, expo_zero h0, hy j List.mem_cons_self,
        Finsupp.single_eq_same, zero_add, zero_add]
    rw [h2]
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [h4]
        dsimp only
        omega
      · exact h3.1 e he
    · have h5 := h3.2
      rw [digP] at h5 ⊢
      rw [List.map_cons, h5, List.length_cons, digs]
      dsimp only
      rw [h4]
      congr 1
      omega

/-! ### The packed value of the list -/

/-- The first part of a number, with positive coefficients. -/
def posD (W : ℕ) (c : List ℤ) : ℕ := c.foldr (fun a r => a.toNat + 2 ^ W * r) 0

/-- The second part of a number, with negative coefficients. -/
def negD (W : ℕ) (c : List ℤ) : ℕ := c.foldr (fun a r => (-a).toNat + 2 ^ W * r) 0

/-- The number of a polynomial at `2 ^ W` is the part with its positive coefficients minus the part
with its negative coefficients. -/
theorem numOf_eq_sub (W : ℕ) (c : List ℤ) : numOf W c = posD W c - negD W c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change a + 2 ^ W * numOf W c = ((a.toNat + 2 ^ W * posD W c : ℕ) : ℤ) -
      ((-a).toNat + 2 ^ W * negD W c : ℕ)
    rw [ih]
    push_cast
    have : a = (a.toNat : ℤ) - (-a).toNat := by omega
    linear_combination this

/-- A part of the number of a key. -/
def Lay.part (L : Lay) (f : List ℤ → ℕ) (es : List (ℕ × List ℤ)) : ℕ :=
  es.foldr (fun e r => f e.2 * 2 ^ (L.U * plc L.P (digs L.P.length e.1)) + r) 0

/-- **The packed value of a list**, multiplied by `E`. -/
def Lay.goal (L : Lay) (M E : ℕ) : Target → Pol
  | [] => .nil
  | g :: T => .cons g.1 (E * (L.part (posD L.W) g.2 % M + (M - L.part (negD L.W) g.2 % M)) % M)
      (L.goal M E T)

/-- The key at the start: the sum of the lower bounds. -/
def Lay.k0 (L : Lay) : ℕ := L.K.foldr (fun e r => e.2 + 16 * r) 0

/-- The number at the start: a unit times the lower bounds. -/
def Lay.u0 (L : Lay) (M e : ℕ) : ℕ := 3 ^ e * 2 ^ (L.U * cst L.P) % M

/-- The conditions for a list. -/
structure Lay.Fits (L : Lay) (T : Target) : Prop where
  key : ∀ g ∈ T, g.1 < 16 ^ L.K.length
  place : ∀ g ∈ T, ∀ e ∈ g.2, okP L.P L.n (digs L.P.length e.1) = true
  dim : ∀ g ∈ T, ∀ e ∈ g.2, e.2.length ≤ L.a + 1

/-- The sum of the values of `f`; the kernel computes it from the left. -/
def sumF {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
    (fun x _ ih a => force (Nat.add a (f x)) fun a => TraceKernel.step (ih a)) l 0

/-- The function `sumF` is the sum of the values of `f` over the list. -/
theorem sumF_eq {α : Type} (f : α → ℕ) (l : List α) : sumF f l = (l.map f).sum := by
  have key (a : ℕ) : List.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
      (fun x _ ih a => force (Nat.add a (f x)) fun a => TraceKernel.step (ih a)) l a =
        a + (l.map f).sum := by
    induction l generalizing a with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, ← add_assoc]
      exact (force_eq _ _).trans (ih _)
  exact (key 0).trans (zero_add _)

/-- All members of the list satisfy `f`. -/
def allF {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) false (TraceKernel.step ih) (f x)) l

/-- The function `allF` is true if and only if `f` is true for all members of the list. -/
theorem allF_eq {α : Type} (f : α → Bool) (l : List α) :
    allF f l = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons x l ih =>
    rw [List.forall_mem_cons, ← ih]
    change Bool.rec (motive := fun _ => Bool) false (allF f l) (f x) = true ↔ _
    cases f x <;> simp

/-- The sum of the absolute values of the coefficients. -/
def Target.size (T : Target) : ℕ := sumF (fun g => sumF (fun e => sumF Int.natAbs e.2) g.2) T

section Poly

variable {L : Lay}

/-- For a good layout the key variables are different from each other, the same holds for the
variables in the number, the two sets are disjoint, and none of them is the variable `0`. -/
theorem labels_disj (hL : L.Good) : (L.K.map Prod.fst).Nodup ∧ (L.P.map Prod.fst).Nodup ∧
    (∀ j ∈ L.K.map Prod.fst, j ∉ L.P.map Prod.fst) ∧ 0 ∉ L.labels := by
  obtain ⟨h0, h1⟩ := List.nodup_cons.mp hL.nodup
  obtain ⟨h2, h3, h4⟩ := List.nodup_append.mp h1
  exact ⟨h2, h3, fun j hj hj' => h4 j hj j hj' rfl, h0⟩

/-- Dropping the places from the variables in the number does not change their list. -/
theorem fst_P (P : List (ℕ × ℕ × ℕ)) :
    (P.map fun p => (p.1, p.2.1)).map Prod.fst = P.map Prod.fst := by rw [List.map_map]; rfl

/-- The exponents of one term. -/
theorem in_expT (hL : L.Good) {k c : ℕ} (hk : k < 16 ^ L.K.length)
    (hc : okP L.P L.n (digs L.P.length c) = true) {a : ℤ} (ha : 0 ≤ a ∧ a ≤ L.a) :
    L.In (L.expT k c + .single 0 a) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := labels_disj hL
  rw [Lay.labels, List.mem_append, not_or] at h4
  have h0 (j : ℕ) (hj : j ∈ L.labels) : (.single 0 a : Exps) j = 0 := by
    rw [Finsupp.single_apply, ite_eq_right]
    rintro rfl
    exact (List.nodup_cons.mp hL.nodup).1 hj
  have e1 : L.expT k c + .single 0 a = expo L.K k +
      (expo (L.P.map fun p => (p.1, p.2.1)) c + .single 0 a) := add_assoc _ _ _
  have e2 : L.expT k c + .single 0 a = expo (L.P.map fun p => (p.1, p.2.1)) c +
      (expo L.K k + .single 0 a) := by rw [Lay.expT]; abel
  have h5 := digP_expo h2 (c := c) (y := expo L.K k + .single 0 a) fun j hj => by
    rw [Finsupp.add_apply, expo_zero fun h => h3 j h hj, h0 j (List.mem_append_right _ hj),
      add_zero]
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.mem_cons, not_or, Lay.labels, List.mem_append, not_or] at hi
    rw [e1, Finsupp.add_apply, Finsupp.add_apply, expo_zero hi.2.1,
      expo_zero (by rw [fst_P]; exact hi.2.2), Finsupp.single_apply,
      ite_eq_right (Ne.symm hi.1), add_zero, add_zero]
  · rw [e1, Finsupp.add_apply, Finsupp.add_apply, expo_zero h4.1,
      expo_zero (by rw [fst_P]; exact h4.2), Finsupp.single_eq_same, zero_add, zero_add]
    exact ha
  · rw [e1]
    exact (kv_expo h1 hk fun j hj => by
      rw [Finsupp.add_apply, expo_zero (by rw [fst_P]; exact h3 j hj),
        h0 j (List.mem_append_left _ hj), add_zero]).1
  · rw [e2]
    exact h5.1
  · rw [e2, h5.2]
    exact mem_enumP hc

/-- One term of the polynomial of a list. -/
theorem term_facts (hL : L.Good) {k c : ℕ} (hk : k < 16 ^ L.K.length)
    (hc : okP L.P L.n (digs L.P.length c) = true) {l : List ℤ} (hl : l.length ≤ L.a + 1)
    (m : Exps) (hm : ((.single (L.expT k c) 1 : Lab) * polyAt l dX).coeff m ≠ 0) :
    L.In m := by
  classical
  have h1 : (.single (L.expT k c) 1 : Lab) = .single (-(-L.expT k c)) 1 := by rw [neg_neg]
  rw [h1, coeff_shift] at hm
  have h2 := (bd_polyAt (bd_dim 0) l).ok _ hm
  have h3 : m = L.expT k c + .single 0 ((m + -L.expT k c) 0) := by
    have h4 : m + -L.expT k c = .single 0 ((m + -L.expT k c) 0) := by
      ext i
      rw [Finsupp.single_apply]
      split_ifs with e
      · rw [e]
      · exact h2.zero i (by omega)
    rw [← h4]
    abel
  rw [h3]
  exact in_expT hL hk hc ⟨h2.nonneg 0, h2.dim.trans (by omega)⟩

/-- A nonzero coefficient of a sum over a list comes from a nonzero coefficient of one of its
terms. -/
theorem coeff_list {α : Type*} (v : List α) (f : α → Lab) (m : Exps)
    (h : ((v.map f).sum).coeff m ≠ 0) : ∃ a ∈ v, (f a).coeff m ≠ 0 := by
  induction v with
  | nil => exact absurd rfl h
  | cons a v ih =>
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases e : (f a).coeff m = 0
    · obtain ⟨b, hb, h'⟩ := ih fun e' => h (by rw [e, e', add_zero])
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩
    · exact ⟨a, List.mem_cons_self, e⟩

/-- The size of a sum over a list is at most the sum of bounds for the sizes of the terms. -/
theorem size_list {α : Type*} (v : List α) (f : α → Lab) (g : α → ℕ)
    (h : ∀ a ∈ v, size (f a) ≤ g a) : size (v.map f).sum ≤ (v.map g).sum := by
  induction v with
  | nil => exact le_rfl
  | cons a v ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (size_add _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- The exponents of the polynomial of a list. -/
theorem in_poly (hL : L.Good) {T : Target} (hT : L.Fits T) (m : Exps)
    (hm : (L.poly T).coeff m ≠ 0) : L.In m := by
  obtain ⟨g, hg, h1⟩ := coeff_list _ _ m hm
  obtain ⟨e, he, h2⟩ := coeff_list _ _ m h1
  exact term_facts hL (hT.key g hg) (hT.place g hg e he) (hT.dim g hg e he) m h2

/-- The coefficients of the polynomial of a list. -/
theorem size_poly (T : Target) : size (L.poly T) ≤ T.size := by
  rw [Target.size, sumF_eq]
  refine size_list _ _ _ fun g _ => ?_
  rw [sumF_eq]
  refine size_list _ _ _ fun e _ => by
    rw [sumF_eq]
    refine (size_mul _ _).trans ?_
    rw [size_single]
    exact (one_mul _).le.trans (bd_polyAt (bd_dim 0) e.2).size

/-- The packed value of one term. -/
theorem pack_term (hL : L.Good) (hN : 0 < L.N) {k c : ℕ} (hk : k < 16 ^ L.K.length) (l : List ℤ) :
    .single (L.k0 : ℤ) (2 ^ (L.U * cst L.P)) *
        L.pack hN ((.single (L.expT k c) 1 : Lab) * polyAt l dX) =
      .single (k : ℤ) (((numOf L.W l : ℤ) : ZMod L.M) *
        2 ^ (L.U * plc L.P (digs L.P.length c))) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := labels_disj hL
  have h5 := digP_expo h2 (c := c) (y := expo L.K k) fun j hj =>
    expo_zero (fun h => h3 j h hj) _
  have h6 := (kv_expo h1 hk (y := expo (L.P.map fun p => (p.1, p.2.1)) c) fun j hj =>
    expo_zero (by rw [fst_P]; exact h3 j hj) _).2
  have h7 : L.ex (L.expT k c) + (L.U * cst L.P : ℕ) =
      (L.U * plc L.P (digs L.P.length c) : ℕ) := by
    have h8 := plc_digP h5.1
    rw [h5.2] at h8
    rw [Lay.labels, List.mem_append, not_or] at h4
    have h9 : L.expT k c 0 = 0 := by
      rw [Lay.expT, Finsupp.add_apply, expo_zero h4.1, expo_zero (by rw [fst_P]; exact h4.2),
        add_zero]
    rw [Nat.cast_mul, Nat.cast_mul, h8, Lay.ex, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply, h9, smul_zero, zero_add, smul_eq_mul,
      ← mul_add, Lay.expT, add_comm (expo L.K k)]
  have h10 : L.pack hN (polyAt l dX) = .single 0 ((numOf L.W l : ℤ) : ZMod L.M) := by
    rw [numOf_eq, map_polyAt, Lay.pack, dX, ev_X, Lay.unit_val, Lay.exOf, ite_eq_left rfl,
      ite_eq_left rfl]
    rfl
  rw [map_mul, h10, Lay.pack_single hN h4, Int.cast_one, one_mul,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero]
  have h11 : (L.k0 : ℤ) + Lay.kv L.K (L.expT k c) = k := by
    rw [Lay.expT, h6, Lay.k0]
    omega
  rw [h11, ← Lay.two_val hN, ← Lay.two_val hN, ← mul_assoc, ← Units.val_mul, mul_comm (numOf L.W l :
    ZMod L.M), ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← h7, add_comm]

/-- The sum of the numbers of the terms of one key is the part with the positive coefficients minus
the part with the negative ones. -/
theorem part_eq (es : List (ℕ × List ℤ)) :
    (es.map fun e => ((numOf L.W e.2 : ℤ) : ZMod L.M) *
      2 ^ (L.U * plc L.P (digs L.P.length e.1))).sum =
        (L.part (posD L.W) es : ZMod L.M) - (L.part (negD L.W) es : ZMod L.M) := by
  induction es with
  | nil => simp [Lay.part]
  | cons e es ih =>
    have h (f : List ℤ → ℕ) : L.part f (e :: es) =
        f e.2 * 2 ^ (L.U * plc L.P (digs L.P.length e.1)) + L.part f es := rfl
    rw [List.map_cons, List.sum_cons, ih, numOf_eq_sub, h, h]
    push_cast
    ring

/-- **The packed value of the list is the packed value of its polynomial.** -/
theorem polV_goal (hL : L.Good) (hN : 0 < L.N) (E : ℕ) (T : Target)
    (hT : ∀ g ∈ T, g.1 < 16 ^ L.K.length) : polV L.M (L.goal L.M E T) =
      .single (L.k0 : ℤ) ((E : ZMod L.M) * 2 ^ (L.U * cst L.P)) * L.pack hN (L.poly T) := by
  have h0 : 0 < L.M := by
    have := Nat.one_lt_two_pow hN.ne'
    rw [Lay.M]
    omega
  have e0 : (.single (L.k0 : ℤ) ((E : ZMod L.M) * 2 ^ (L.U * cst L.P)) : Lau L.M) =
      .single 0 (E : ZMod L.M) * .single (L.k0 : ℤ) (2 ^ (L.U * cst L.P)) := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
  rw [e0, mul_assoc]
  induction T with
  | nil => rw [Lay.goal, polV, Lay.poly, List.map_nil, List.sum_nil, map_zero, mul_zero, mul_zero]
  | cons g T ih =>
    have h1 : L.poly (g :: T) = (g.2.map fun e =>
      (.single (L.expT g.1 e.1) 1 : Lab) * polyAt e.2 dX).sum + L.poly T := by
        rw [Lay.poly, List.map_cons, List.sum_cons]; rfl
    rw [Lay.goal, polV, ih fun g hg => hT g (List.mem_cons_of_mem _ hg), h1, map_add,
      mul_add (AddMonoidAlgebra.single (L.k0 : ℤ) _), mul_add (AddMonoidAlgebra.single 0 _)]
    congr 1
    have h2 : (.single (L.k0 : ℤ) (2 ^ (L.U * cst L.P)) : Lau L.M) * L.pack hN (g.2.map fun e =>
        (.single (L.expT g.1 e.1) 1 : Lab) * polyAt e.2 dX).sum =
          .single (g.1 : ℤ) ((L.part (posD L.W) g.2 : ZMod L.M) - L.part (negD L.W) g.2) := by
      rw [← part_eq, map_list_sum, List.map_map, ← List.sum_map_mul_left]
      have h3 := hT g List.mem_cons_self
      induction g.2 with
      | nil => exact (AddMonoidAlgebra.single_zero _).symm
      | cons e es ih' =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih',
          AddMonoidAlgebra.single_add, Function.comp_apply, pack_term hL hN h3]
    rw [h2, AddMonoidAlgebra.single_mul_single, zero_add]
    congr 1
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod,
      Nat.cast_sub (Nat.mod_lt _ h0).le, ZMod.natCast_mod, ZMod.natCast_self, zero_sub,
      ← sub_eq_add_neg]

end Poly

/-! ### The check -/

/-- A function on the numbers below `5`. -/
def basisOf (a b c d e : V) (i : ℕ) : V :=
  Nat.rec (motive := fun _ => V) a (fun i _ => Nat.rec (motive := fun _ => V) b (fun i _ =>
    Nat.rec (motive := fun _ => V) c (fun i _ => Nat.rec (motive := fun _ => V) d (fun _ _ => e)
      i) i) i) i

/-- The calculation of the kernel: the program returns the packed value of the list. -/
def Lay.run (L : Lay) (basis : ℕ → V) (q : Prog) (e : ℕ) (T : Target) : Bool :=
  force (2 ^ L.N - 1) fun M => force (3 ^ e % M) fun E => force (L.u0 M e) fun u =>
    runP L.N M L.W bitTable gradeTable parityTable gradeList basis q
      (.cons (.cons 0 (.cons L.k0 u .nil) .nil) .nil) fun r => lastP r fun p =>
        same p (L.goal M E T)

/-- The conditions for a program and a list. `S` is a list of the momenta, `μ` a bound for their
scalar products. -/
structure Side (L : Lay) (Z : ℕ) (G : Gram) (ws : List Term) (S : List (List (ℕ × ℤ))) (μ : ℕ)
    (T : Target) : Prop where
  good : L.Good
  cover : ∀ i ≤ Z, i ∈ 0 :: L.labels
  comm : ∀ i < 5, ∀ j < 5, G i j = G j i
  vars : ∀ i < 5, ∀ j < 5, ∀ e ∈ G i j, e.1 ≤ Z
  lines : ∀ t ∈ ws, ∀ v ∈ linesOf t.w, v ∈ S
  gens : ∀ v ∈ S, ∀ e ∈ v, e.1 < 5
  pairs : ∀ v ∈ S, ∀ w ∈ S, ((collect Z (pairL G v w)).map fun e => e.2.natAbs).sum ≤ μ
  degD : ∀ t ∈ ws, t.degD ≤ L.a
  degX : ∀ t ∈ ws, t.degX ≤ L.n
  keyDen : ∀ t ∈ ws, ∀ e ∈ L.K, t.d.count (e.1 - 1) ≤ e.2
  placeDen : ∀ t ∈ ws, ∀ p ∈ L.P, t.d.count (p.1 - 1) ≤ p.2.1
  den : ∀ t ∈ ws, ∀ j ∈ t.d, j + 1 ∈ L.labels
  fits : L.Fits T
  size : (ws.map (Term.bound μ)).sum + 4 * T.size < 4 * 2 ^ L.W

instance (L : Lay) : Decidable L.Good := decidable_of_iff
  ((0 :: L.labels).Nodup ∧ (∀ e ∈ L.K, L.n + e.2 < 16) ∧
    QED.FourLoop.LineTrace.dis ((enumP L.P L.n).map (plc L.P)) 0 = true ∧
    (∀ t ∈ enumP L.P L.n, L.U * (plc L.P t + 1) < L.N) ∧ L.N % 2 = 1 ∧ 0 < L.W)
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩

/-- The conditions for a list as a calculation. -/
def Lay.fitsB (L : Lay) (T : Target) : Bool := force (16 ^ L.K.length) fun B =>
  allF (fun g => Nat.blt g.1 B && allF (fun e => okP L.P L.n (digs L.P.length e.1) &&
    Nat.ble e.2.length (L.a + 1)) g.2) T

instance (L : Lay) (T : Target) : Decidable (L.Fits T) := decidable_of_iff (L.fitsB T = true) (by
  simp only [Lay.fitsB, force_eq, allF_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact ⟨fun h => ⟨fun g hg => (h g hg).1, fun g hg e he => ((h g hg).2 e he).1,
    fun g hg e he => ((h g hg).2 e he).2⟩,
    fun h g hg => ⟨h.key g hg, fun e he => ⟨h.place g hg e he, h.dim g hg e he⟩⟩⟩)

/-- The exponent of the variable `i` in the denominator of a term is zero for the dimension, and
else the number of the inverse lines with the label `i - 1`. -/
theorem den_apply (t : Term) (i : ℕ) : t.den i = if i = 0 then 0 else (t.d.count (i - 1) : ℤ) := by
  classical
  rw [Term.den]
  induction t.d with
  | nil => simp
  | cons j d ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : i = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h' : j + 1 = i
      · rw [ite_eq_left h', ite_eq_left (by simp; omega)]
        push_cast
        ring
      · rw [ite_eq_right h', ite_eq_right (by simp; omega)]
        simp

/-- **The result of a program from the check of the kernel.** -/
theorem result_eq {L : Lay} {Z μ : ℕ} {G : Gram} (h5 : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    {l : List Ins} {ws : List Term} {S : List (List (ℕ × ℤ))} {T : Target} {basis : ℕ → V}
    {q : Prog} {e : ℕ} (hw : words l = some ws) (hs : Side L Z G ws S μ T)
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)]))
    (hq : (L.tab Z G).compile l [⟨[], L.k0⟩] = some q) (hr : L.run basis q e T = true) :
    result (dataOf X G) l = L.poly T := by
  have hN : 0 < L.N := by have := hs.good.odd; omega
  have h0 : 0 < L.M := by
    have := Nat.one_lt_two_pow hN.ne'
    rw [Lay.M]
    omega
  have hG : G.Symm := ⟨hs.comm, h5⟩
  have hg (i j : ℕ) : ∀ e ∈ G i j, e.1 ≤ Z := by
    by_cases h : i < 5 ∧ j < 5
    · exact hs.vars i h.1 j h.2
    · rw [h5 i j (by omega)]
      exact fun _ h => absurd h List.not_mem_nil
  -- the packed values
  have key : L.pack hN (result (dataOf X G) l) = L.pack hN (L.poly T) := by
    simp only [Lay.run, force_eq] at hr
    have h1 := result_of_lastP (M := L.M) (N := L.N) rfl h0 (Lay.tab_rep hN hs.vars hb)
      (Nat.mod_lt _ h0).le hq (f := fun p => same p (L.goal L.M (3 ^ e % L.M) T))
      (t := polV L.M (L.goal L.M (3 ^ e % L.M) T)) (fun p hp => by rw [eq_of_same hp]) hr
    have hu : ((L.u0 L.M e : ℕ) : ZMod L.M) = 3 ^ e * 2 ^ (L.U * cst L.P) := by
      rw [Lay.u0, ZMod.natCast_mod]
      push_cast
      rfl
    have hE : ((3 ^ e % L.M : ℕ) : ZMod L.M) = 3 ^ e := by
      rw [ZMod.natCast_mod]
      push_cast
      rfl
    rw [run_start, polV_goal hs.good hN _ _ hs.fits.key, hE] at h1
    change (AddMonoidAlgebra.single (L.k0 : ℤ) ((L.u0 L.M e : ℕ) : ZMod L.M) :
      Lau L.M) * _ = _ at h1
    rw [hu] at h1
    rw [Lay.pack, ev_result]
    have h2 : IsUnit (.single (L.k0 : ℤ) (3 ^ e * 2 ^ (L.U * cst L.P)) : Lau L.M) := by
      have h3 : IsUnit (3 : ZMod L.M) := by
        have h4 := TracePack.isCoprime_three (Nat.odd_iff.mpr hs.good.odd) 1
        have h5 : IsCoprime ((3 : ℕ) : ℤ) (L.M : ℤ) := by
          rw [Lay.M, Nat.cast_sub Nat.one_le_two_pow]
          push_cast
          simpa using h4.symm
        exact_mod_cast (ZMod.isUnit_iff_coprime 3 L.M).mpr (Nat.isCoprime_iff_coprime.mp h5)
      have h4 : IsUnit (2 : ZMod L.M) := (L.two hN).isUnit
      obtain ⟨a, ha⟩ := (h3.pow e).mul (h4.pow (L.U * cst L.P))
      refine IsUnit.of_mul_eq_one (.single (-(L.k0 : ℤ)) (a⁻¹ : (ZMod L.M)ˣ)) ?_
      rw [← ha, AddMonoidAlgebra.single_mul_single, add_neg_cancel, Units.mul_inv]
      rfl
    exact h2.mul_left_cancel h1
  -- the bounds
  have hB : ∀ t ∈ ws, ∀ v ∈ linesOf t.w, ∀ u ∈ linesOf t.w,
      Bd Z 0 1 μ ((dataOf X G).pair v u) := fun t ht v hv u hu => by
    rw [← linOf_pairL, ← linOf_collect X fun e he => ?_]
    · refine (bd_linOf fun e he => ?_).mono le_rfl le_rfl
        (hs.pairs v (hs.lines t ht v hv) u (hs.lines t ht u hu))
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hz)
    · obtain ⟨a, -, he⟩ := List.mem_flatMap.mp he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      obtain ⟨b, -, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hf
      exact hg _ _ g hg'
  have hR := bd_result hG hw hB hs.degD hs.degX le_rfl
  rw [← sub_eq_zero]
  refine eq_zero_of_pack hs.good hN (fun m hm => ?_) (fun m => ?_) (by rw [map_sub, key, sub_self])
  · by_cases h : (result (dataOf X G) l).coeff m = 0
    · refine in_poly hs.good hs.fits m fun h' => hm ?_
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h, h', sub_zero]
    · obtain ⟨t, ht, hO⟩ := (hR m).2 h
      refine in_of_ok hs.good hs.cover hO (fun i => ?_) (fun i hi => ?_) (fun e he => ?_)
        fun p hp => ?_
      · rw [den_apply]
        split_ifs <;> omega
      · rw [den_apply]
        split_ifs with h
        · rfl
        · rw [Nat.cast_eq_zero, List.count_eq_zero]
          intro h'
          have := hs.den t ht _ h'
          rw [Nat.sub_add_cancel (by omega)] at this
          exact hi this
      · have := hs.keyDen t ht e he
        rw [den_apply]
        split_ifs <;> omega
      · have := hs.placeDen t ht p hp
        rw [den_apply]
        split_ifs <;> omega
  · have h1 := (hR m).1
    have h2 := (natAbs_coeff_le (L.poly T) m).trans (size_poly T)
    have h3 := hs.size
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have h4 := abs_sub ((result (dataOf X G) l).coeff m) ((L.poly T).coeff m)
    rw [Int.abs_eq_natAbs ((result (dataOf X G) l).coeff m),
      Int.abs_eq_natAbs ((L.poly T).coeff m)] at h4
    have h6 : ((result (dataOf X G) l).coeff m).natAbs + ((L.poly T).coeff m).natAbs <
      2 ^ L.W := by omega
    refine h4.trans_lt ?_
    exact_mod_cast h6

/-- **The sum of the traces of the words is the polynomial of the list**, for every dimension and
all labels that are units of a commutative ring. The dimension is `u 0`, the labels are
`u 1, u 2, …`. -/
theorem trace_eq {L : Lay} {Z μ : ℕ} {G : Gram} (h5 : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    {l : List Ins} {ws : List Term} {S : List (List (ℕ × ℤ))} {T : Target} {basis : ℕ → V}
    {q : Prog} {e : ℕ} (hw : words l = some ws) (hs : Side L Z G ws S μ T)
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)]))
    (hq : (L.tab Z G).compile l [⟨[], L.k0⟩] = some q) (hr : L.run basis q e T = true)
    {R : Type*} [CommRing R] (u : ℕ → Rˣ) :
    (ws.map (Term.trace (dataOf u G))).sum = 4 * (T.map fun g => (g.2.map fun e =>
      ((mono u (L.expT g.1 e.1) : Rˣ) : R) * polyAt e.2 (u 0 : R)).sum).sum := by
  have hG : G.Symm := ⟨hs.comm, h5⟩
  rw [← trace_run (hG.data u) hw, ← ev_result, result_eq h5 hw hs hb hq hr, ev_poly]

end

end QED.FourLoop.LineTrace

end
