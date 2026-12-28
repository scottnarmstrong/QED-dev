/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedPoint
public import QED.FourLoop.LoopB.SolvedUnit
public import QED.FourLoop.LoopB.LabelHigher

/-!
# The solution of a system from its groups

* `GroupData.solution_ok`: **the tests of the groups and of the matrix prove all conditions of
  `Solution.Ok`**, with one block;
* `GroupData.relVanishes`: a relation of the table tends to zero, because the form of its
  certificate does;
* `GroupData.der_vanishes`: **an equation of a function tends to zero**, if it passes the test
  `GroupData.derOk` with its relation.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.Algebra.SparseUnit
open QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

namespace GroupData

/-- The ends of the only block. -/
def oneBlock (m s : ℕ) : ℕ := bif Nat.beq s 0 then 0 else m

/-- The solution with the relations of the table `rel`. -/
def sys (S : GroupData) (γ : ℕ → ℕ) (rel : ℕ → PackedRel) : Solution :=
  S.solution (fun i => (rel i).form γ) 1 (oneBlock S.m)

variable {S : GroupData} {γ δ : ℕ → ℕ} {rel : ℕ → PackedRel}

theorem sys_pos_of_le {c : ℕ} (h : S.N ≤ c) : (S.sys γ rel).pos c = c - S.N := by
  change (bif Nat.ble S.N c then c - S.N else S.m) = _
  rw [Nat.ble_eq_true_of_le h]
  rfl

theorem sys_pos_of_lt {c : ℕ} (h : c < S.N) : (S.sys γ rel).pos c = S.m := by
  change (bif Nat.ble S.N c then c - S.N else S.m) = _
  rw [Bool.eq_false_iff.2 fun h' => absurd (Nat.le_of_ble_eq_true h') (not_le.2 h)]
  rfl

/-- **All conditions of the solution**, from the tests of the expressions, of the groups and of the
matrix. -/
theorem solution_ok (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hr : ∀ i < S.m, (S.sys γ rel).Solves ((rel i).form γ)) {r : ℕ → List (ℕ × ℕ)} {x c : ℕ}
    (hp : ∀ i < S.m, S.rowOk x 31 c γ (rel i) (r i) = true)
    (hz : ∀ y : ℕ → ZMod 31, (∀ i < S.m, rowSum y (r i) = 0) → ∀ c < S.m, y c = 0) :
    (S.sys γ rel).Ok where
  pos_o j _ := by
    change (S.sys γ rel).pos (S.N + j) = j
    rw [sys_pos_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  o_pos c hc := by
    by_cases h1 : S.N ≤ c
    · rw [sys_pos_of_le h1]
      exact Nat.add_sub_cancel' h1
    · rw [sys_pos_of_lt (not_le.1 h1)] at hc
      exact absurd hc (lt_irrefl _)
  den j hj := den_ne hs (h j hj)
  num j hj u hu := by
    have h1 := h j hj
    simp only [entryOk, Bool.and_eq_true] at h1
    rw [sys_pos_of_lt (SExp.lt_of_ok h1.2.2.1 u hu)]
    exact le_rfl
  first := rfl
  last := rfl
  le s _ := by
    change oneBlock S.m (s + 1) ≤ S.m
    exact le_rfl
  below s _ i _ _ u _ hu := hu
  inv s hs := by
    obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
    exact Solution.inv_of_rows (S := S.sys γ rel) (x₀ := x) rfl rfl
      (fun i hi y => rowOk_sound (by norm_num) (hp i hi) _ 1 (oneBlock S.m) y) hz
  solves := hr

/-! ### The relations tend to zero -/

variable {K N L : ℕ} {bad : Finset ℝ} {V U : ℝ → ℝ → ℕ → ℝ} {t : SysTab}

/-- The values `V` in the first `K` columns, and then the values of `U` from the column `L` on. -/
def joinVal (K : ℕ) (V U : ℝ → ℝ → ℕ → ℝ) (L : ℕ) (d x : ℝ) (b : ℕ) : ℝ :=
  if b < K then V d x b else U d x (L + (b - K))

/-- The test that the function `δ` gives back the columns of a list from their numbers, and that
all of them are below `K`. -/
def backOk (γ δ : ℕ → ℕ) (K : ℕ) (v : List (ℕ × ℕ)) : Bool :=
  v.all fun b => and (Nat.beq (δ (γ b.1)) b.1) (Nat.blt b.1 K)

/-- A form in the numbers of the solution, when the values of its columns agree. -/
theorem form_sum {r : PackedRel} {W : ℕ → ℝ} {W' : ℕ → ℝ}
    (h : ∀ b ∈ r.v, W' (γ b.1) = W b.1) (x : ℝ) :
    (r.form γ).sum (fun l => evp l x) W' =
      Form.sum (fun l => evp l x) W (r.v.map fun b => (b.1, coefL r.P b.2 r.t)) := by
  rw [PackedRel.form, Form.sum, Form.sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  simp only [Function.comp_apply]
  rw [h b hb]

theorem joinVal_back {v : List (ℕ × ℕ)} (h : backOk γ δ K v = true) (d x : ℝ) :
    ∀ b ∈ v, joinVal K V U L d x (δ (γ b.1)) = V d x b.1 := by
  intro b hb
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 h b hb)
  rw [Nat.eq_of_beq_eq_true h1, joinVal, ite_eq_left (Nat.blt_eq.mp h2)]

/-- The relation of a certificate, for values that agree. -/
theorem relVanishes_of {W : ℝ → ℝ → ℕ → ℝ} {c : SysCert} (h : (c.full K N t).Vanishes bad V)
    (hb : Nat.beq c.b (K + N) = true) {r : PackedRel} (hr : r = ⟨t.P.free, 0, c.v⟩)
    (hd : ∀ d x, ∀ b ∈ c.v, W d x (γ b.1) = V d x b.1) : (r.form γ).Vanishes bad W := by
  subst hr
  rw [SysCert.full, hb] at h
  refine h.congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  exact (form_sum (r := ⟨t.P.free, 0, c.v⟩) (hd p.1 p.2) p.2).symm

/-- The relation of a certificate for a derivative, which has the first column. -/
theorem relVanishes_own {W : ℝ → ℝ → ℕ → ℝ} {c : SysCert} (h : (c.full K N t).Vanishes bad V)
    (hb : Nat.beq c.b (K + N) = false) {r : PackedRel}
    (hr : r = ⟨t.P.free, 0, (c.b, c.r.g₀) :: c.v⟩)
    (hd : ∀ d x, ∀ b ∈ (c.b, c.r.g₀) :: c.v, W d x (γ b.1) = V d x b.1) :
    (r.form γ).Vanishes bad W := by
  subst hr
  rw [SysCert.full, hb] at h
  refine h.congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  exact (form_sum (r := ⟨t.P.free, 0, (c.b, c.r.g₀) :: c.v⟩) (hd p.1 p.2) p.2).symm

theorem sum_filter_zero (x : ℝ) (W : ℕ → ℝ) (f : Form) :
    Form.sum (fun l => evp l x) W (f.filter fun q => !zeroL q.2) =
      Form.sum (fun l => evp l x) W f := by
  induction f with
  | nil => rfl
  | cons q f ih =>
    have h1 (g : Form) : Form.sum (fun l => evp l x) W (q :: g) =
      evp q.2 x * W q.1 + Form.sum (fun l => evp l x) W g := rfl
    rw [List.filter_cons, h1]
    cases h : zeroL q.2 with
    | true =>
      rw [evp_of_zeroL h, zero_mul, zero_add]
      exact ih
    | false =>
      simp only [Bool.not_false, ite_true]
      rw [h1, ih]

/-- The relation of a certificate of higher order, for values that agree. -/
theorem relVanishes_ord_of {W : ℝ → ℝ → ℕ → ℝ} {q : OrdCert}
    (h : (q.form K N t).Vanishes bad V) (hb : Nat.beq q.c.b (K + N) = true) {r : PackedRel}
    (hr : r = ⟨t.mulBox q.n, q.k, q.c.v⟩)
    (hd : ∀ d x, ∀ b ∈ q.c.v, W d x (γ b.1) = V d x b.1) : (r.form γ).Vanishes bad W := by
  subst hr
  rw [OrdCert.form, hb] at h
  refine h.congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  refine Eq.trans ?_ (form_sum (r := ⟨t.mulBox q.n, q.k, q.c.v⟩) (hd p.1 p.2) p.2).symm
  exact sum_filter_zero p.2 (V p.1 p.2) _

/-- The relation of a certificate. -/
theorem relVanishes {c : SysCert} (h : (c.full K N t).Vanishes bad V)
    (hb : Nat.beq c.b (K + N) = true) {r : PackedRel} (hr : r = ⟨t.P.free, 0, c.v⟩)
    (hd : backOk γ δ K c.v = true) :
    (r.form γ).Vanishes bad fun d x c => joinVal K V U L d x (δ c) :=
  relVanishes_of h hb hr fun d x b hb => joinVal_back hd d x b hb

/-- The relation of a certificate of higher order. -/
theorem relVanishes_ord {q : OrdCert} (h : (q.form K N t).Vanishes bad V)
    (hb : Nat.beq q.c.b (K + N) = true) {r : PackedRel} (hr : r = ⟨t.mulBox q.n, q.k, q.c.v⟩)
    (hd : backOk γ δ K q.c.v = true) :
    (r.form γ).Vanishes bad fun d x c => joinVal K V U L d x (δ c) :=
  relVanishes_ord_of h hb hr fun d x b hb => joinVal_back hd d x b hb

/-! ### The equations of the functions -/

/-- An equation: the column `c` of the derivative with its coefficient `a`, the other columns `s`,
and the factor `g` for which it follows from its relation. -/
structure Der where
  c : ℕ
  a : List ℤ
  s : Form
  g : List ℤ

/-- The form of an equation. -/
def Der.form (q : Der) : Form := (q.c, q.a) :: q.s

/-- **The test of an equation**: the common denominator times the relation `r` is the factor times
the equation, after the replacement of the open columns, and the equation has no open column. -/
def derOk (S : GroupData) (G : Group) (γ : ℕ → ℕ) (c : ℕ) (r : PackedRel) (q : Der) : Bool :=
  and (and (!zeroL q.g) (q.form.all fun e => Nat.blt e.1 S.N))
    (if h : boxOk r.P r.t c = true then
      S.sumOk G (boxReader r.P S.B r.t c h) γ r.v [(scaleL (-1) q.g, q.form)] else false)

/-- **An equation that passes the test tends to zero**, if its relation does. The set `bad`
contains the zeros of the factor. -/
theorem der_vanishes {G : Group} (hs : sumFits S.B S.h S.k = true)
    (h : ∀ j < S.m, S.entryOk j = true) (hl : S.lamOk G = true) (hS : (S.sys γ rel).Ok)
    (hb : (S.sys γ rel).zeros ⊆ bad) (hf : ∀ i < S.m, ((rel i).form γ).Vanishes bad V)
    {γ' : ℕ → ℕ} {c : ℕ} {r : PackedRel} {q : Der} (ht : S.derOk G γ' c r q = true)
    (hz : (listPoly q.g).roots.toFinset ⊆ bad) (h0 : (r.form γ').Vanishes bad V) :
    q.form.Vanishes bad V := by
  simp only [derOk, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  split_ifs at h3 with h4
  refine hS.row_vanishes hb hf (reduces hs h hl h3 _ _ _) h1 hz h0 fun u hu => ?_
  rw [sys_pos_of_lt (Nat.blt_eq.mp (List.all_eq_true.1 h2 u hu))]
  exact le_rfl

/-- One relation more. -/
theorem range_cons {p : ℕ → Prop} {a b : ℕ} (h : p a) (h' : Range p (Nat.succ a) b) :
    Range p a b := by
  intro i h1 h2
  rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
  · exact h' i h3 h2
  · exact h

theorem range_nil {p : ℕ → Prop} (a : ℕ) : Range p a a :=
  fun _ h1 h2 => absurd h2 (not_lt.2 h1)

end GroupData

end

end QED.FourLoop.LoopB.Passage
