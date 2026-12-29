/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceInner
public import QED.DimReg.FormalTraceList
public import QED.FourLoop.GroupV.Words

/-!
# The trace of a product read backwards

The formal trace in any dimension does not change when the order of the factors is reversed, if no
index occurs more than twice (`wordTrace_reverse`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

section Trace

variable {R V : Type*} [CommRing R]

/-- Appending one entry separates the last term of the alternating sum. -/
private theorem con_append_singleton {α : Type*} (F : α → List α → R) (a : α) (l : List α) :
    con F (l ++ [a]) = con (fun z m => F z (m ++ [a])) l +
      (-1) ^ l.length * F a l := by
  induction l generalizing F with
  | nil => simp [con]
  | cons z l ih =>
    simp only [List.cons_append, List.length_cons, con, ih, pow_succ]
    ring

/-- Reversing the list reverses the sign order and the remainder of each term. -/
private theorem con_reverse {α : Type*} (F : α → List α → R) (l : List α) :
    (-1) ^ l.length * con F l.reverse = -con (fun z m => F z m.reverse) l := by
  induction l generalizing F with
  | nil => simp [con]
  | cons a l ih =>
    have hs : (-1 : R) ^ l.length * (-1) ^ l.length = 1 := by rw [← mul_pow]; simp
    simp only [List.reverse_cons, List.length_reverse, List.length_cons, con_append_singleton, con,
      pow_succ, mul_neg_one, neg_mul, mul_add, ih]
    simp only [← mul_assoc, hs, one_mul]
    ring

/-- The trace of an odd number of letters vanishes. -/
private theorem letterTrace_odd (d : R) (B : V → V → R) (l : List (Letter V)) :
    Odd l.length → letterTrace d B l = 0 := by
  induction l using word_induction with
  | h0 => simp
  | h a l ih =>
    intro hodd
    rw [letterTrace_cons, con_congr (G := fun _ _ => 0 * 0) (fun z m hm => ?_), con_mul,
      zero_mul, neg_zero]
    have hlen := hm.length_eq
    have hlt := length_lt_of_perm hm
    obtain ⟨k, hk⟩ := hodd
    rw [ih _ (by rwa [length_joined]) ⟨k - 1, by simp only [length_joined]; simp at hlen hk; omega⟩,
      mul_zero, mul_zero]

/-- Pair contraction and list reversal commute. -/
private theorem joined_reverse (a z : Letter V) (m : List (Letter V)) :
    joined a z m.reverse = (joined a z m).reverse := by
  cases a <;> cases z <;> simp [joined, List.map_reverse]

/-- The trace of a paired word is unchanged by reading it backwards. -/
private theorem letterTrace_reverse_paired (d : R) {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) (l : List (Letter V)) :
    Paired l → letterTrace d B l.reverse = letterTrace d B l := by
  induction l using word_induction with
  | h0 => simp
  | h a l ih =>
    intro hpt
    rcases Nat.even_or_odd l.length with he | ho
    · have he' : Odd (a :: l).length := by simpa using he.add_one
      rw [letterTrace_odd d B _ (by simpa using he'), letterTrace_odd d B _ he']
    · have hp' : Paired (a :: l.reverse) := hpt.perm (l.reverse_perm.symm.cons a)
      rw [List.reverse_cons, letterTrace_rotate d hB a hp', letterTrace_cons, letterTrace_cons]
      have hr := con_reverse (fun z m => pairing d B a z * letterTrace d B (joined a z m)) l
      rw [ho.neg_one_pow, neg_one_mul, neg_inj] at hr
      rw [hr]
      apply congrArg Neg.neg
      refine con_congr fun z m hm => ?_
      rw [joined_reverse, ih _ (by rw [length_joined]; exact length_lt_of_perm hm)
        (hpt.perm (hm.cons a).symm).joined]

/-- Joining a pair preserves the bound of two occurrences per index. -/
private theorem count_joined_le_two {a z : Letter V} {m : List (Letter V)}
    (h : ∀ p, FormalTrace.count p (a :: z :: m) ≤ 2) (p : ℕ) : FormalTrace.count p (joined a z m) ≤
        2 := by
  have hpt := h p
  rcases a with v | q <;> rcases z with w | r
  · simpa [joined] using hpt
  · simp only [joined, count_put_vec, count_vec, count_idx] at hpt ⊢
    split_ifs <;> omega
  · simp only [joined, count_put_vec, count_vec, count_idx] at hpt ⊢
    split_ifs <;> omega
  · by_cases hqr : q = r
    · subst r
      rw [joined, put_self]
      exact (count_le_cons p _ _).trans ((count_le_cons p _ _).trans hpt)
    · have hq := h q
      have hr := h r
      by_cases hpq : p = q
      · subst p
        simp [joined, count_put_idx, Ne.symm hqr]
      · by_cases hpr : p = r
        · subst p
          simp [joined, count_put_idx, hqr]
          simp [hqr, Ne.symm hqr] at hq hr
          omega
        · simp only [joined, count_put_idx, ite_eq_right (Ne.symm hpq),
            ite_eq_right (Ne.symm hpr), add_zero]
          simpa [Ne.symm hpq, Ne.symm hpr] using hpt

/-- A singleton index acts as a vector whose scalar product with every vector is one. -/
private theorem letterTrace_put_single (d : R) {B : V → V → R} (u : V)
    (hu : ∀ v, B u v = 1) (hu' : ∀ v, B v u = 1) (l : List (Letter V)) :
    ∀ q, FormalTrace.count q l ≤ 1 → (∀ p, FormalTrace.count p l ≤ 2) →
      letterTrace d B (l.map (Letter.put q (.vec u))) = letterTrace d B l := by
  induction l using word_induction with
  | h0 => simp
  | h a l ih =>
    intro q hq hle
    rw [List.map_cons, letterTrace_cons, letterTrace_cons, con_map]
    apply congrArg Neg.neg
    refine con_congr fun z m hm => ?_
    have hc (p : ℕ) := count_perm (hm.cons a) p
    have hqm : FormalTrace.count q (a :: z :: m) ≤ 1 := (hc q).trans_le hq
    have hle' (p : ℕ) : FormalTrace.count p (a :: z :: m) ≤ 2 := (hc p).trans_le (hle p)
    have hlen := length_lt_of_perm hm
    by_cases ha : a = .idx q
    · subst a
      have hzero : FormalTrace.count q m = 0 := by
        have hh := count_le_cons q z m
        simp only [count_idx, ite_true] at hqm
        omega
      rcases z with v | r
      · simp [Letter.put, pairing, joined, hu, put_eq_self (z := .vec u) hzero,
          put_eq_self (z := .vec v) hzero]
      · have hr : r ≠ q := by intro hr; subst r; simp at hqm
        have hrm := hle' r
        simp only [count_idx, ite_true, ite_eq_right (Ne.symm hr), add_zero] at hrm
        simp only [Letter.put, ite_true, ite_eq_right hr, pairing, ite_eq_right (Ne.symm hr),
            joined,
          put_eq_self (z := .vec u) hzero, put_eq_self (z := .idx r) hzero]
        rw [ih m hlen r (by omega) (fun p =>
          (count_le_cons p _ _).trans ((count_le_cons p _ _).trans (hle' p)))]
    · by_cases hz : z = .idx q
      · subst z
        have hzero : FormalTrace.count q m = 0 := by
          have hh := count_le_cons q a (.idx q :: m)
          simp only [count_idx, ite_true] at hh
          omega
        rcases a with v | r
        · simp [Letter.put, pairing, joined, hu', put_eq_self (z := .vec u) hzero,
            put_eq_self (z := .vec v) hzero]
        · have hr : r ≠ q := fun h => ha (congrArg Letter.idx h)
          have hrm := hle' r
          simp only [count_idx, ite_true, ite_eq_right (Ne.symm hr), add_zero] at hrm
          simp only [Letter.put, ite_true, ite_eq_right hr, pairing, joined,
            put_eq_self (z := .vec u) hzero]
          rw [← put_put r q (.vec u) m hzero]
          exact congrArg (1 * ·) (ih _ (by simpa using hlen) q
            (by rw [count_put_idx, ite_eq_right hr, ite_eq_left rfl, hzero]; omega)
            (count_joined_le_two hle'))
      · rw [put_of_ne _ ha, put_of_ne _ hz, joined_put _ _ ha hz,
          ih _ (by rwa [length_joined]) q (by rwa [count_joined m ha hz]) (count_joined_le_two
              hle')]

/-- Index counts are invariant under reversing letters. -/
private theorem letter_count_reverse (q : ℕ) (l : List (Letter V)) : FormalTrace.count q l.reverse =
    FormalTrace.count q l :=
  count_perm l.reverse_perm q

/-- Once singleton indices can be replaced by a vector, removal reduces to paired words. -/
private theorem letterTrace_reverse_with_unit (d : R) {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) (u : V) (hu : ∀ v, B u v = 1)
    (l : List (Letter V)) (hle : ∀ p, FormalTrace.count p l ≤ 2) :
    letterTrace d B l.reverse = letterTrace d B l := by
  induction hn : size l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hpt : Paired l
    · exact letterTrace_reverse_paired d hB l hpt
    · have hex : ∃ q, FormalTrace.count q l = 1 := by
        by_contra! h
        exact hpt (fun q => by have := hle q; have := h q; omega)
      obtain ⟨q, hq⟩ := hex
      have hsize := size_put q u l
      have hle' (p : ℕ) : FormalTrace.count p (l.map (Letter.put q (.vec u))) ≤ 2 := by
        rw [count_put_vec]
        split_ifs <;> simp [hle p]
      have hu' (v : V) : B v u = 1 := (hB v u).trans (hu v)
      rw [← letterTrace_put_single d u hu hu' l q hq.le hle,
        ← letterTrace_put_single d u hu hu' l.reverse q (by simpa only [letter_count_reverse] using
            hq.le)
          (fun p => by rw [letter_count_reverse]; exact hle p), List.map_reverse]
      exact ih _ (by omega) _ hle' rfl

/-- Adjoin a vector with unit scalar products to handle singleton indices. -/
private theorem letterTrace_reverse_bounded (d : R) {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) (l : List (Letter V)) (hle : ∀ p, FormalTrace.count p l ≤ 2) :
    letterTrace d B l.reverse = letterTrace d B l := by
  let B' : Option V → Option V → R := fun
    | some x, some y => B x y
    | _, _ => 1
  have hB' (v w : Option V) : B' v w = B' w v := by cases v <;> cases w <;> simp [B', hB]
  rw [letterTrace_on (B' := B') d some l.reverse (fun _ _ _ _ => rfl),
    letterTrace_on (B' := B') d some l (fun _ _ _ _ => rfl), List.map_reverse]
  exact letterTrace_reverse_with_unit d hB' none (fun _ => rfl) _
    (fun p => by rw [count_on]; exact hle p)

/-- Expanding a reversed word reverses each of its letter lists. -/
private theorem ev_reverse_eq (f : List (Letter V) → R) (M : R) (l : List (Factor V)) :
    ev f M l.reverse = ev (fun m => f m.reverse) M l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, ev_append, ih]
    cases a with
    | site z => simp [ev_site, ev_nil, List.reverse_cons]
    | prop v => simp [ev_prop, ev_nil, List.reverse_cons]

/-- **The trace of a word read backwards** is the same, for scalar products in any commutative ring,
if no index occurs more than twice. -/
theorem wordTrace_reverse {R V : Type} [CommRing R] (d : R) (B : V → V → R) (M : R)
    (hB : ∀ x y, B x y = B y x) (l : List (Factor V)) (hle : ∀ q, countF q l ≤ 2) :
    wordTrace d B M l.reverse = wordTrace d B M l := by
  rw [wordTrace_eq_ev, wordTrace_eq_ev, ev_reverse_eq]
  exact ev_congr fun m hm => letterTrace_reverse_bounded d hB m (fun p => (hm p).trans_le (hle p))

end Trace

end

end QED.FourLoop.GroupV.Word

end
