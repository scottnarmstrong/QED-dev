/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BPack
public import QED.ThreeLoopE.SetEI1BKer
import Mathlib.Tactic.IntervalCases

/-!
# The `s` step of side B: from the target of the check to the table `WB3`

`pack_eq_of_eval` is `pack_eq` for a check that is cut into parts. The constants of the target are
products of words in the letters `0`, `1` at infinity. A list `C` gives ten times the value of every
product that occurs as an integer combination of the constants `i1BConst`; `convOk` compares the
target with a list of `WB3`, and `conv_eq` is the equality of the values.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

theorem rowsOk_node {T : MwordTable} {G : Gaps} {W At l r : Table} {w : ℕ} {d : Diff} {m : Sum}
    (h : rowOk T G W At w d m = true) (hl : Table.rowsOk T G W At l = true)
    (hr : Table.rowsOk T G W At r = true) : Table.rowsOk T G W At (.node w d m l r) = true := by
  rw [Table.rowsOk, h, hl, hr]
  rfl

/-- `pack_eq` from an identity of series, for a check that is cut into parts. -/
theorem pack_eq_of_eval {T : MwordTable} {W At : Table} {Z ρ : ℕ → ℕ} {B s y : ℝ}
    {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ} (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {E m : Sum} {F : Target}
    (hE : E.eval (keySeries (serV s Λ T W)) =
      WordSeries.const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At))
    (hy : y ∈ Set.Ioo 0 B)
    (hZ : ∀ k, digitProd (fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) (Z k) =
      i1WB2Const k) {P : List (ℤ × ℕ × List I1TabTerm)} (hP : packOk W Z ρ P E = true) :
    packVal (fun w => mwordInf (w.map (c · y))) (fun w => mwordK K 0 (w.map ρ) y) P =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => mwordK K 0 (v.map Nat.pred) y := by
  rw [← h.packed_of_eval hT hL hE hy,
    packOk_eval (V := fun w => mwordInf (w.map (c · y))) (by simp) hZ hP]
  simp only [List.map_map]
  rfl

theorem holds_node {A : ℕ → ℝ} {x : ℕ → WordSeries} {lo k : ℕ} {m : Sum} {s n : Target}
    (h : lo ≤ k) (e : x k = WordSeries.const (m.eval (digitProd A)) + s.eval A)
    (hn : n.Holds A x (k + 1)) : (Target.node k m s n).Holds A x lo :=
  ⟨h, e, hn⟩

/-- Words depend only on the kernels of their letters. -/
theorem mwordK_congr_kernel {K K' : ℕ → ℝ → ℝ} {w : List ℕ} (h : ∀ a ∈ w, K a = K' a) :
    mwordK K 0 w = mwordK K' 0 w := by
  induction w with
  | nil => funext x; simp
  | cons a w ih =>
    funext x
    rw [mwordK, mwordK, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The kernels `0` to `3` of the check are those of `WB3`. -/
theorem i1BKerX_eq {a : ℕ} (h : a < 4) : i1BKerX a = i1BKer a := by
  interval_cases a <;> rfl

/-! ### Conversion of the constants -/

/-- Look up a product of atoms. -/
def convFind (c : ℕ) : List (ℕ × List (ℤ × ℕ)) → List (ℤ × ℕ)
  | [] => []
  | p :: l => bif Nat.beq p.1 c then p.2 else convFind c l

/-- The product of atoms is in the list. -/
def convMem (c : ℕ) : List (ℕ × List (ℤ × ℕ)) → Bool
  | [] => false
  | p :: l => bif Nat.beq p.1 c then true else convMem c l

/-- All products of a sum are in the list. -/
def convHas (C : List (ℕ × List (ℤ × ℕ))) : Sum → Bool
  | .nil => true
  | .cons c _ _ t => bif convMem c C then convHas C t else false

/-- All products of a target are in the list. -/
def convHasT (C : List (ℕ × List (ℤ × ℕ))) : Target → Bool
  | .nil => true
  | .node _ m s n =>
    bif convHas C m then (bif convHasT C s then convHasT C n else false) else false

/-- Constants in front of the word `v`, times ten; the number of the constant is put in front of
the word. -/
def convSum (C : List (ℕ × List (ℤ × ℕ))) (v : List ℕ) : Sum → MwordSum
  | .nil => []
  | .cons c a b t => ((convFind c C).map fun q => ([q.2 :: v], [Int.subNatNat a b * q.1])) ++
      convSum C v t

/-- The words of a target below the word `u`. -/
def convTarget (C : List (ℕ × List (ℤ × ℕ))) : List ℕ → Target → MwordSum
  | _, .nil => []
  | u, .node k m s n => convSum C (u ++ [k]) m ++ (convTarget C (u ++ [k]) s ++ convTarget C u n)

/-- A list of `WB3` in the same format, times `10 * N`. -/
def convTab (N : ℤ) (L : List I1BTerm) : MwordSum :=
  L.map fun t => ([t.2.2.1 :: t.2.2.2.map Nat.succ], [10 * N * t.1 / t.2.1])

/-- The divisions are exact and only the kernels of `WB3` occur. -/
def convTabOk (N : ℤ) (L : List I1BTerm) : Bool :=
  L.all fun t => !Nat.beq t.2.1 0 && decide (10 * N * t.1 / t.2.1 * t.2.1 = 10 * N * t.1) &&
    t.2.2.2.all fun a => Nat.blt a 4

/-- Entries at the even and at the odd places. -/
def halves {α : Type} : List α → List α × List α
  | [] => ([], [])
  | a :: l => match halves l with
    | (u, v) => (a :: v, u)

/-- A sorted list in an order that gives a balanced search tree. -/
def deal {α : Type} : ℕ → List α → List α
  | _, [] => []
  | _, [a] => [a]
  | 0, l => l
  | f + 1, a :: b :: l => match halves (a :: b :: l) with
    | (u, v) => deal f u ++ deal f v

/-- The target agrees with `N` times the list of `WB3`. -/
def convOk (C : List (ℕ × List (ℤ × ℕ))) (N : ℤ) (m : Sum) (F : Target) (L : List I1BTerm) :
    Bool :=
  convHas C m && convHasT C F && convTabOk N L &&
    MwordSum.equal (deal 12 (convSum C [] m ++ convTarget C [] F)) (deal 12 (convTab N L))

/-- Evaluation of a word with the number of a constant in front. -/
noncomputable def convY (Y : List ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | k :: v => i1BConst k * Y v

variable {C : List (ℕ × List (ℤ × ℕ))} {D : ℕ → ℝ} {Y : List ℕ → ℝ}

theorem value_single (S : List (ℤ × ℕ)) (x : ℤ) (v : List ℕ) (Λ : ℕ → ℝ) :
    MwordSum.value 0 Λ (convY Y) (S.map fun q => ([q.2 :: v], [x * q.1])) =
      x * (S.map fun q => (q.1 : ℝ) * i1BConst q.2).sum * Y v := by
  induction S with
  | nil => simp
  | cons q S ih =>
    rw [List.map_cons, MwordSum.value_cons, ih]
    simp [MwordSum.keyValue, convY]
    ring

theorem convFind_eval (hC : ∀ p ∈ C, 10 * D p.1 = (p.2.map fun q => (q.1 : ℝ) * i1BConst q.2).sum)
    {c : ℕ} (h : convMem c C = true) :
    ((convFind c C).map fun q => (q.1 : ℝ) * i1BConst q.2).sum = 10 * D c := by
  induction C with
  | nil => exact absurd h (by simp [convMem])
  | cons p C ih =>
    rw [convFind]
    rw [convMem] at h
    cases h1 : Nat.beq p.1 c with
    | true =>
      rw [Bool.cond_true, ← Nat.eq_of_beq_eq_true h1]
      exact (hC p List.mem_cons_self).symm
    | false =>
      rw [h1] at h
      exact ih (fun q hq => hC q (List.mem_cons_of_mem _ hq)) h

variable (hC : ∀ p ∈ C, 10 * D p.1 = (p.2.map fun q => (q.1 : ℝ) * i1BConst q.2).sum)
include hC

theorem convSum_eval (Λ : ℕ → ℝ) (v : List ℕ) {m : Sum} (h : convHas C m = true) :
    MwordSum.value 0 Λ (convY Y) (convSum C v m) = 10 * (m.eval D * Y v) := by
  induction m with
  | nil => simp [convSum, Sum.eval]
  | cons c a b t ih =>
    rw [convHas] at h
    cases h1 : convMem c C with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rw [convSum, MwordSum.value_append, ih h, value_single, convFind_eval hC h1, Sum.eval,
        Int.subNatNat_eq_coe]
      push_cast
      ring

theorem convTarget_eval {A : ℕ → ℝ} (hA : D = digitProd A) (Λ : ℕ → ℝ) (u : List ℕ) {F : Target}
    (h : convHasT C F = true) : MwordSum.value 0 Λ (convY Y) (convTarget C u F) =
      10 * F.value A fun v => Y (u ++ v) := by
  induction F generalizing u with
  | nil => simp [convTarget, Target.value]
  | node k m s n is ih =>
    rw [convHasT] at h
    cases h1 : convHas C m with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : convHasT C s with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2] at h
        rw [convTarget, MwordSum.value_append, MwordSum.value_append, convSum_eval hC Λ _ h1,
          is _ h2, ih _ h, Target.value, hA]
        simp only [List.append_assoc, List.singleton_append]
        ring

omit hC in
theorem convTab_eval (Λ : ℕ → ℝ) {N : ℤ} {L : List I1BTerm} (h : convTabOk N L = true)
    {K : ℕ → ℝ → ℝ} (hK : ∀ a < 4, K a = i1BKer a) (g : ℝ) :
    MwordSum.value 0 Λ (convY fun v => mwordK K 0 (v.map Nat.pred) g) (convTab N L) =
      10 * (N * i1BSum L g) := by
  induction L with
  | nil => simp [convTab, i1BSum]
  | cons t L ih =>
    rw [convTabOk, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at h1
    obtain ⟨⟨h3, h4⟩, h5⟩ := h1
    have h6 : (t.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_beq_eq_false h3)
    have h7 : ((10 * N * t.1 / t.2.1 : ℤ) : ℝ) = 10 * N * (t.1 / t.2.1) := by
      rw [← mul_div_assoc, eq_div_iff h6]
      exact_mod_cast h4
    have h8 : mwordK K 0 ((t.2.2.2.map Nat.succ).map Nat.pred) g = mwordK i1BKer 0 t.2.2.2 g := by
      rw [List.map_map, show Nat.pred ∘ Nat.succ = id from rfl, List.map_id,
        mwordK_congr_kernel fun a ha => hK a (Nat.le_of_ble_eq_true (h5 a ha))]
    have h9 := ih h2
    rw [convTab] at h9 ⊢
    rw [List.map_cons, MwordSum.value_cons, h9]
    simp only [MwordSum.keyValue, List.headD_cons, List.tail_cons, List.map_nil, List.prod_nil,
      mul_one, convY, h8, MwordSum.poly_cons, MwordSum.poly_nil, mul_zero, add_zero, h7, i1BSum,
      List.sum_cons, List.map_cons]
    ring

omit hC in
theorem value_halves (Λ : ℕ → ℝ) (S : MwordSum) : MwordSum.value 0 Λ Y (halves S).1 +
    MwordSum.value 0 Λ Y (halves S).2 = MwordSum.value 0 Λ Y S := by
  induction S with
  | nil => simp [halves]
  | cons a S ih =>
    rw [MwordSum.value_cons, ← ih, halves, MwordSum.value_cons]
    ring

omit hC in
theorem value_deal (Λ : ℕ → ℝ) (f : ℕ) (S : MwordSum) :
    MwordSum.value 0 Λ Y (deal f S) = MwordSum.value 0 Λ Y S := by
  induction f generalizing S with
  | zero => rcases S with _ | ⟨a, _ | ⟨b, S⟩⟩ <;> rfl
  | succ f ih =>
    rcases S with _ | ⟨a, _ | ⟨b, S⟩⟩
    · rfl
    · rfl
    · rw [deal, MwordSum.value_append, ih, ih, value_halves]

/-- **The target of the check in the constants of `WB3`.** -/
theorem conv_eq {A : ℕ → ℝ} (hA : D = digitProd A) {N : ℤ} {m : Sum} {F : Target}
    {L : List I1BTerm} (h : convOk C N m F L = true) {K : ℕ → ℝ → ℝ}
    (hK : ∀ a < 4, K a = i1BKer a) (g : ℝ) :
    m.eval (digitProd A) + F.value A (fun v => mwordK K 0 (v.map Nat.pred) g) =
      N * i1BSum L g := by
  simp only [convOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have H := MwordSum.value_eq_of_equal (s := 0) (Λ := fun _ => 0)
    (Y := convY fun v => mwordK K 0 (v.map Nat.pred) g) h4
  rw [value_deal, value_deal, MwordSum.value_append, convSum_eval hC _ _ h1,
    convTarget_eval hC hA _ _ h2,
    convTab_eval _ h3 hK] at H
  simp only [List.map_nil, mwordK_nil, mul_one, List.nil_append, hA] at H
  linarith

omit hC

/-- Products of two and three atoms. -/
theorem digitProd_two {V : ℕ → ℝ} (hV : V 0 = 1) {a b c : ℕ} (hb : b < 4096) (ha : a < 4096)
    (h : a * 4096 + b = c) : digitProd V c = V a * V b := by
  rw [← h, digitProd_cons hV _ hb, ← zero_add a, ← zero_mul 4096, digitProd_cons hV _ ha,
    digitProd_zero, mul_one, mul_comm]
  simp

theorem digitProd_one {V : ℕ → ℝ} (hV : V 0 = 1) {a : ℕ} (ha : a < 4096) :
    digitProd V a = V a := by
  rw [digitProd_two hV ha (show 0 < 4096 by norm_num) (by simp), hV, one_mul]

theorem digitProd_three {V : ℕ → ℝ} (hV : V 0 = 1) {a b c d : ℕ} (hd : d < 4096) (hb : b < 4096)
    (ha : a < 4096) (h : (a * 4096 + b) * 4096 + d = c) :
    digitProd V c = V a * V b * V d := by
  rw [← h, digitProd_cons hV _ hd, digitProd_two hV hb ha rfl, mul_comm]

end QED.ThreeLoopE

end
