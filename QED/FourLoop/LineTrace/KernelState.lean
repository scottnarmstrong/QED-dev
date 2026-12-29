/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.KernelPoly
public import QED.FourLoop.LineTrace.Tables
public import QED.FourLoop.LineTrace.Steps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The states of the program

A list of codes with polynomials is a state in the sense of `QED.FourLoop.LineTrace.Steps`, with
coefficients in the ring `Lau M`. The operations of the program are the operations on states.

* `staV`, `OkE`: the value of a list; the conditions on its codes, keys and numbers;
* `staV_opE`: **one operation of the program**;
* `staV_newS`, `staV_cutS`, `staV_tagS`: a new letter, a contraction, a contraction with a tag;
* `Good.new`, `Good.cut`, `Good.tag`, `Good.opened`, `Good.genTag`, `Good.pairTag`: the codes that
  arise, and the number of their factors.
-/

@[expose] public section

open Finset QED.FourLoop.LineTrace
open QED.FourLoop.TraceKernel (Pol El Dot force two bit step)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.Kernel

noncomputable section

variable {M : ℕ}

/-- The value of a list of codes with polynomials. -/
def staV (M : ℕ) : El → State (Lau M)
  | .nil => 0
  | .cons c p t => .single c (polV M p) + staV M t

/-- All codes have exactly the open indices `O`, and all polynomials satisfy `OkP q l`. -/
def OkE (O : Finset ℕ) (q : ℕ → Prop) (l : ℕ) : El → Prop
  | .nil => True
  | .cons c p t => Good O c ∧ OkP q l p ∧ OkE O q l t

/-- The condition `OkE` stays true if the property of the numbers is weakened and the lower bound of
the keys is lowered. -/
theorem OkE.mono {O : Finset ℕ} {q q' : ℕ → Prop} (hq : ∀ c, q c → q' c) {l l' : ℕ} (hl : l' ≤ l)
    {a : El} (h : OkE O q l a) : OkE O q' l' a := by
  induction a with
  | nil => trivial
  | cons c p t ih => exact ⟨h.1, h.2.1.mono hq hl, ih h.2.2⟩

/-- The value of a list whose codes have the open indices `O` belongs to the states with these
indices. -/
theorem OkE.mem {O : Finset ℕ} {q : ℕ → Prop} {l : ℕ} {a : El} (h : OkE O q l a) :
    staV M a ∈ Open (Lau M) O := by
  induction a with
  | nil => exact zero_mem _
  | cons c p t ih => exact add_mem (single_mem h.1 _) (ih h.2.2)

/-! ### The sum -/

/-- The sum of the empty state and `b` is `b`. -/
theorem mergeE_nil (b : El) : mergeE .nil b = b := rfl

/-- The sum of a state and the empty state is this state. -/
theorem mergeE_cons_nil (s : ℕ) (p : Pol) (t : El) : mergeE (.cons s p t) .nil = .cons s p t := rfl

/-- The sum of two states with first entries takes the smaller code first, and adds the polynomials
of equal codes. -/
theorem mergeE_cons (s : ℕ) (p : Pol) (t : El) (s' : ℕ) (p' : Pol) (t' : El) :
    mergeE (.cons s p t) (.cons s' p' t') = if s ≤ s' then
      if s = s' then .cons s (merge p p') (mergeE t t') else .cons s p (mergeE t (.cons s' p' t'))
    else .cons s' p' (mergeE (.cons s p t) t') := by
  rw [← cif_beq, ← cif_ble]
  rfl

/-- The value of the sum of two states is the sum of the values. -/
theorem staV_mergeE (a b : El) : staV M (mergeE a b) = staV M a + staV M b := by
  induction a generalizing b with
  | nil => rw [mergeE_nil, staV, zero_add]
  | cons s p t ih =>
    induction b with
    | nil => rw [mergeE_cons_nil, staV, staV, add_zero]
    | cons s' p' t' ih' =>
      rw [mergeE_cons]
      split_ifs with h1 h2
      · subst h2
        rw [staV, staV, staV, ih, polV_merge, Finsupp.single_add]
        abel
      · rw [staV, ih, staV, staV]
        abel
      · rw [staV, ih', staV, staV]
        abel

/-- The sum of two states keeps the conditions on codes, keys and numbers, for a property that every
number has. -/
theorem okE_mergeE {O : Finset ℕ} {q : ℕ → Prop} (hq : ∀ c, q c) {l : ℕ} {a b : El}
    (h : OkE O q l a) (h' : OkE O q l b) : OkE O q l (mergeE a b) := by
  induction a generalizing b with
  | nil => exact h'
  | cons s p t ih =>
    induction b with
    | nil => exact h
    | cons s' p' t' ih' =>
      rw [mergeE_cons]
      split_ifs with h1 h2
      · exact ⟨h.1, okP_merge hq h.2.1 h'.2.1, ih h.2.2 h'.2.2⟩
      · exact ⟨h.1, h.2.1, ih h.2.2 h'⟩
      · exact ⟨h'.1, h'.2.1, ih' h'.2.2⟩

/-- The value of the sum over the generators is the sum of the five values. -/
theorem staV_sum5 (f : ℕ → El) : staV M (sum5 f) = ∑ i ∈ range 5, staV M (f i) := by
  have e : ∑ i ∈ range 5, staV M (f i) = staV M (f 0) + staV M (f 1) +
      (staV M (f 2) + staV M (f 3)) + staV M (f 4) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, add_assoc]
  rw [e, ← staV_mergeE, ← staV_mergeE, ← staV_mergeE, ← staV_mergeE]
  rfl

/-- The sum over the generators keeps the conditions, if all five states satisfy them. -/
theorem okE_sum5 {O : Finset ℕ} {q : ℕ → Prop} (hq : ∀ c, q c) {l : ℕ} {f : ℕ → El}
    (h : ∀ i < 5, OkE O q l (f i)) : OkE O q l (sum5 f) :=
  okE_mergeE hq (okE_mergeE hq (okE_mergeE hq (h 0 (by omega)) (h 1 (by omega)))
    (okE_mergeE hq (h 2 (by omega)) (h 3 (by omega)))) (h 4 (by omega))

/-- The entries of a list of components. -/
def Comp.list : Comp → List (ℕ × ℕ)
  | .nil => []
  | .cons i n t => (i, n) :: t.list

/-- The value of the sum of `f` over a list of components is the sum of the values over the
entries. -/
theorem staV_sumC (f : ℕ → ℕ → El) (c : Comp) :
    staV M (sumC f c) = (c.list.map fun e => staV M (f e.1 e.2)).sum := by
  induction c with
  | nil => rfl
  | cons i n t ih =>
    rw [Comp.list, List.map_cons, List.sum_cons, ← ih]
    cases t with
    | nil => exact (add_zero _).symm
    | cons i' n' t' =>
      rw [← staV_mergeE]
      rfl

/-- The sum over a list of components keeps the conditions, if the states of all entries satisfy
them. -/
theorem okE_sumC {O : Finset ℕ} {q : ℕ → Prop} (hq : ∀ c, q c) {l : ℕ} {f : ℕ → ℕ → El} {c : Comp}
    (h : ∀ e ∈ c.list, OkE O q l (f e.1 e.2)) : OkE O q l (sumC f c) := by
  induction c with
  | nil => trivial
  | cons i n t ih =>
    have h1 := h (i, n) List.mem_cons_self
    cases t with
    | nil => exact h1
    | cons i' n' t' => exact okE_mergeE hq h1 (ih fun e he => h e (List.mem_cons_of_mem _ he))

/-! ### One operation -/

/-- On a state with a first entry one operation acts on this entry, if its code passes the
conditions on the bit and on the number of factors, and on the rest. -/
theorem opE_cons {s i v g : ℕ} (hs : s < 2) (hi : i < 11) (hv : v < 2) (hg : g < 16)
    (n x y : ℕ) (f0 f1 : Pol → Pol) (c : ℕ) (p : Pol) (t : El) :
    opE bitTable gradeTable parityTable s i v g n x y f0 f1 (.cons c p t) =
      if (c.testBit i).toNat = v ∧ grade c ≤ g then
        .cons (c + x - y) (if pas (s == 1) c i % 2 = n then f0 p else f1 p)
          (opE bitTable gradeTable parityTable s i v g n x y f0 f1 t)
      else opE bitTable gradeTable parityTable s i v g n x y f0 f1 t := by
  have e : opE bitTable gradeTable parityTable s i v g n x y f0 f1 (.cons c p t) =
      Bool.rec (motive := fun _ => El) (opE bitTable gradeTable parityTable s i v g n x y f0 f1 t)
        (Bool.rec (motive := fun _ => El)
          (.cons (c + x - y) (f1 p) (opE bitTable gradeTable parityTable s i v g n x y f0 f1 t))
          (.cons (c + x - y) (f0 p) (opE bitTable gradeTable parityTable s i v g n x y f0 f1 t))
          (Nat.beq (Nat.land (Nat.shiftRight (row parityTable (i + 11 * s)) (bl c)) 1) n))
        (Nat.beq (Nat.land (Nat.shiftRight (Nat.land (row gradeTable g)
          (row bitTable (i + 11 * v))) (bl c)) 1) 1) := rfl
  rw [e, ok_eq hi hv hg, parity_eq hi hs, cif_beq]
  by_cases h : (c.testBit i).toNat = v ∧ grade c ≤ g
  · rw [decide_eq_true h, ite_eq_left h]
    split_ifs <;> rfl
  · rw [decide_eq_false h, ite_eq_right h]

variable {O O' : Finset ℕ} {l : ℕ} {a : El}

/-- The restriction to at most `g` factors keeps a state with one code if the code has at most `g`
factors, and else gives zero. -/
theorem cutS_single (g c : ℕ) (P : Lau M) :
    cutS g (.single c P : State (Lau M)) = if grade c ≤ g then .single c P else 0 := by
  rw [cutS_eq, lift_single]
  split_ifs
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [smul_zero]

/-- **One operation of the program.** The function `f0` is the product with `(-1) ^ n * d`, the
function `f1` is its negative. -/
theorem staV_opE {s i v g g' n x y : ℕ} (hs : s < 2) (hi : i < 11) (hv : v < 2) (hg : g < 16)
    (hn : n < 2) {f0 f1 : Pol → Pol} {d : Lau M}
    (h0 : ∀ p, OkP (· ≤ M) l p → polV M (f0 p) = d * polV M p)
    (h1 : ∀ p, OkP (· ≤ M) l p → polV M (f1 p) = -d * polV M p)
    (hgr : ∀ c, Good O c → (c.testBit i).toNat = v → (grade (c + x - y) ≤ g' ↔ grade c ≤ g))
    (ha : OkE O (· ≤ M) l a) :
    staV M (opE bitTable gradeTable parityTable s i v g n x y f0 f1 a) =
      cutS g' (lift (fun c => if (c.testBit i).toNat = v then
        .single (c + x - y) ((-1) ^ (pas (s == 1) c i + n) * d) else 0) (staV M a)) := by
  induction a with
  | nil =>
    rw [staV, map_zero, map_zero]
    rfl
  | cons c p t ih =>
    obtain ⟨hc, hp, ht⟩ := ha
    rw [opE_cons hs hi hv hg, staV, map_add, map_add, ← ih ht, lift_single]
    by_cases h2 : (c.testBit i).toNat = v
    · rw [ite_eq_left h2, Finsupp.smul_single, cutS_single, smul_eq_mul]
      by_cases h3 : grade c ≤ g
      · rw [ite_eq_left ⟨h2, h3⟩, ite_eq_left ((hgr c hc h2).mpr h3), staV]
        congr 2
        have hs : ((-1 : Lau M)) ^ (pas (s == 1) c i + n) =
            if pas (s == 1) c i % 2 = n then 1 else -1 := by
          rw [neg_one_pow_eq_pow_mod_two]
          split_ifs with h4
          · rw [show (pas (s == 1) c i + n) % 2 = 0 by omega, pow_zero]
          · rw [show (pas (s == 1) c i + n) % 2 = 1 by omega, pow_one]
        rw [hs]
        split_ifs
        · rw [h0 p hp]
          ring
        · rw [h1 p hp]
          ring
      · rw [ite_eq_right fun e => h3 e.2, ite_eq_right fun e => h3 ((hgr c hc h2).mp e), zero_add]
    · rw [ite_eq_right fun e => h2 e.1, ite_eq_right h2, smul_zero, map_zero, zero_add]

/-- One operation turns codes with the open indices `O` into codes with the open indices `O'`, if
the change of the code does so. -/
theorem okE_opE {s i v g n x y : ℕ} (hs : s < 2) (hi : i < 11) (hv : v < 2) (hg : g < 16)
    {f0 f1 : Pol → Pol} {q : ℕ → Prop} (h0 : ∀ p, OkP (· ≤ M) l p → OkP q l (f0 p))
    (h1 : ∀ p, OkP (· ≤ M) l p → OkP q l (f1 p))
    (hO : ∀ c, Good O c → (c.testBit i).toNat = v → Good O' (c + x - y))
    (ha : OkE O (· ≤ M) l a) :
    OkE O' q l (opE bitTable gradeTable parityTable s i v g n x y f0 f1 a) := by
  induction a with
  | nil => trivial
  | cons c p t ih =>
    obtain ⟨hc, hp, ht⟩ := ha
    rw [opE_cons hs hi hv hg]
    split_ifs with h2 h3
    · exact ⟨hO c hc h2.1, h0 p hp, ih ht⟩
    · exact ⟨hO c hc h2.1, h1 p hp, ih ht⟩
    · exact ih ht

/-! ### The codes that arise -/

/-- A new generator. -/
theorem _root_.QED.FourLoop.LineTrace.Good.new {c i : ℕ} (h : Good O c) (hi : i < 5)
    (hc : c.testBit i = false) : Good O (c + 2 ^ i) ∧ grade (c + 2 ^ i) = grade c + 1 := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [testBit_enc hf.lt (by omega)] at hc
  have h1 := hf.add_gen hi hc
  rw [← enc_add]
  exact ⟨h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_add (by omega) hc]⟩

/-- A contraction with a generator. -/
theorem _root_.QED.FourLoop.LineTrace.Good.cut {c i : ℕ} (h : Good O c) (hi : i < 5)
    (hc : c.testBit i = true) : Good O (c - 2 ^ i) ∧ grade (c - 2 ^ i) + 1 = grade c := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [testBit_enc hf.lt (by omega)] at hc
  have h1 := hf.sub_gen hi hc
  rw [← enc_sub (two_pow_le hc)]
  exact ⟨h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_sub (by omega) hc]⟩

/-- An index of the blade gets the tag of a generator. -/
theorem _root_.QED.FourLoop.LineTrace.Good.tag {c q i : ℕ} (h : Good O c) (hq : q < 6) (hi : i < 5)
    (hc : c.testBit (5 + q) = true) :
    Good O (c + (i + 1) * 2 ^ (11 + 4 * q) - 2 ^ (5 + q)) ∧
      grade (c + (i + 1) * 2 ^ (11 + 4 * q) - 2 ^ (5 + q)) + 1 = grade c := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [testBit_enc hf.lt (by omega)] at hc
  have h1 := hf.tag hq hi hc
  rw [enc_tag hq (two_pow_le hc) (hf.of_bit hq hc).2]
  exact ⟨h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_sub (by omega) hc]⟩

/-- A new open index. -/
theorem _root_.QED.FourLoop.LineTrace.Good.opened {c q : ℕ} (h : Good O c) (hq : q < 6)
    (h0 : q ∉ O) : c.testBit (5 + q) = false ∧ Good (insert q O) (c + 2 ^ (5 + q)) ∧
      grade (c + 2 ^ (5 + q)) = grade c + 1 := by
  obtain ⟨b, t, hf, rfl⟩ := h
  have hc := (hf.of_notMem hq h0).1
  have h1 := hf.open_bit hq h0
  rw [testBit_enc hf.lt (by omega), ← enc_add]
  exact ⟨hc, h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_add (by omega) hc]⟩

/-- A new open index with the tag of a generator. -/
theorem _root_.QED.FourLoop.LineTrace.Good.genTag {c q i : ℕ} (h : Good O c) (hq : q < 6)
    (hi : i < 5) (h0 : q ∉ O) (hc : c.testBit i = true) :
    Good (insert q O) (c + (i + 1) * 2 ^ (11 + 4 * q) - 2 ^ i) ∧
      grade (c + (i + 1) * 2 ^ (11 + 4 * q) - 2 ^ i) + 1 = grade c := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [testBit_enc hf.lt (by omega)] at hc
  have h1 := hf.open_gen hq hi h0 hc
  rw [enc_tag hq (two_pow_le hc) (hf.of_notMem hq h0).2]
  exact ⟨h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_sub (by omega) hc]⟩

/-- A new open index that makes a pair with an index of the blade. -/
theorem _root_.QED.FourLoop.LineTrace.Good.pairTag {c q r : ℕ} (h : Good O c) (hq : q < 6)
    (hr : r < 6) (h0 : q ∉ O) (hc : c.testBit (5 + r) = true) :
    Good (insert q O) (c + ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) -
      2 ^ (5 + r)) ∧ grade (c + ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) -
        2 ^ (5 + r)) + 1 = grade c := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [testBit_enc hf.lt (by omega)] at hc
  obtain ⟨hb, ht⟩ := hf.of_notMem hq h0
  have hrq : r ≠ q := fun e => by rw [e, hb] at hc; exact Bool.false_ne_true hc
  have h5 : Function.update t q (8 + r) r = 0 := by
    rw [Function.update_of_ne hrq, (hf.of_bit hr hc).2]
  have h1 := hf.open_pair hq hr h0 hc
  rw [← add_assoc, ← enc_update hq ht, enc_tag hr (two_pow_le hc) h5]
  exact ⟨h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_sub (by omega) hc]⟩

/-! ### A letter -/

/-- The number of a logical value is `1` if and only if the value is true. -/
theorem toNat_one {b : Bool} : b.toNat = 1 ↔ b = true := by cases b <;> decide

/-- The number of a logical value is `0` if and only if the value is false. -/
theorem toNat_zero {b : Bool} : b.toNat = 0 ↔ b = false := by cases b <;> decide

/-- The value of the negative of a list is `-1` times its value. -/
theorem neg_apply {p : Pol} (h : OkP (· ≤ M) l p) : polV M (neg M p) = -1 * polV M p := by
  rw [polV_neg h, neg_one_mul]

/-- A new letter, if the blades with more than `g` factors are left out. -/
theorem staV_newS {s i g n : ℕ} (hs : s < 2) (hi : i < 11) (hg : g < 15) (hn : n < 2)
    (hO : ∀ c, Good O c → c.testBit i = false → grade (c + 2 ^ i) = grade c + 1)
    (ha : OkE O (· ≤ M) l a) :
    staV M (Bool.rec (motive := fun _ => El) (opS M bitTable gradeTable parityTable s i 0
      (Nat.pred g) n (two i) 0 a) .nil (Nat.beq g 0)) =
      cutS g (lift (fun c => (-1 : Lau M) ^ n • (newT (s == 1) i c : State (Lau M)))
        (staV M a)) := by
  have e : (fun c => (-1 : Lau M) ^ n • (newT (s == 1) i c : State (Lau M))) = fun c =>
      if (c.testBit i).toNat = 0 then
        .single (c + 2 ^ i - 0) ((-1) ^ (pas (s == 1) c i + n) * 1) else 0 := by
    funext c
    rw [newT]
    cases c.testBit i
    · simp only [Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false, Finsupp.smul_single,
        smul_eq_mul, Nat.sub_zero, pow_add]
      congr 1
      ring
    · simp
  rw [cif_beq, e]
  split_ifs with h0
  · subst h0
    clear e
    induction a with
    | nil =>
      rw [staV, map_zero, map_zero]
    | cons c p t ih =>
      rw [show staV M (.cons c p t) = .single c (polV M p) + staV M t from rfl, map_add, map_add,
        ← ih ha.2.2, lift_single, staV, add_zero]
      split_ifs with h1
      · rw [Finsupp.smul_single, Nat.sub_zero, cutS_single,
          ite_eq_right (by rw [hO c ha.1 (toNat_zero.mp h1)]; omega)]
      · rw [smul_zero, map_zero]
  · have h2 : two i = 2 ^ i := Nat.one_shiftLeft i
    rw [opS, h2]
    refine staV_opE (d := 1) hs hi (by omega) (by rw [Nat.pred_eq_sub_one]; omega) hn
      (fun p _ => (one_mul _).symm) (fun p hp => neg_apply hp) (fun c hc h1 => ?_) ha
    rw [Nat.sub_zero, hO c hc (toNat_zero.mp h1), Nat.pred_eq_sub_one]
    omega

/-- A new letter turns codes with the open indices `O` into codes with the open indices `O'`, if
adding the letter does so. -/
theorem okE_newS {s i g n : ℕ} (hs : s < 2) (hi : i < 11) (hg : g < 15)
    (hO : ∀ c, Good O c → c.testBit i = false → Good O' (c + 2 ^ i))
    (ha : OkE O (· ≤ M) l a) :
    OkE O' (fun _ => True) l (Bool.rec (motive := fun _ => El) (opS M bitTable gradeTable
      parityTable s i 0 (Nat.pred g) n (two i) 0 a) .nil (Nat.beq g 0)) := by
  rw [cif_beq]
  split_ifs
  · trivial
  · have h2 : two i = 2 ^ i := Nat.one_shiftLeft i
    rw [opS, h2]
    exact okE_opE hs hi (by omega) (by rw [Nat.pred_eq_sub_one]; omega)
      (fun p hp => hp.mono (fun _ _ => trivial) le_rfl) (fun p hp => okP_neg (fun _ => trivial) hp)
      (fun c hc h1 => hO c hc (toNat_zero.mp h1)) ha

/-- The contraction of a letter that leaves the tag `x`. -/
theorem staV_tagS {s j g n : ℕ} (hs : s < 2) (hj : j < 11) (hg : g < 15) (hn : n < 2) (x : ℕ)
    (hO : ∀ c, Good O c → c.testBit j = true → grade (c + x - 2 ^ j) + 1 = grade c)
    (ha : OkE O (· ≤ M) l a) :
    staV M (opS M bitTable gradeTable parityTable s j 1 (Nat.succ g) n x (two j) a) =
      cutS g (lift (fun c => (-1 : Lau M) ^ n • (tagT (s == 1) j x c : State (Lau M)))
        (staV M a)) := by
  have e : (fun c => (-1 : Lau M) ^ n • (tagT (s == 1) j x c : State (Lau M))) = fun c =>
      if (c.testBit j).toNat = 1 then
        .single (c + x - 2 ^ j) ((-1) ^ (pas (s == 1) c j + n) * 1) else 0 := by
    funext c
    rw [tagT]
    cases c.testBit j
    · simp
    · simp only [Bool.toNat_true, ite_true, Finsupp.smul_single, smul_eq_mul, pow_add]
      congr 1
      ring
  have h2 : two j = 2 ^ j := Nat.one_shiftLeft j
  rw [opS, h2, e]
  refine staV_opE (d := 1) hs hj (by omega) (by omega) hn
    (fun p _ => (one_mul _).symm) (fun p hp => neg_apply hp) (fun c hc h1 => ?_) ha
  have := hO c hc (toNat_one.mp h1)
  omega

/-- A contraction with a tag turns codes with the open indices `O` into codes with the open indices
`O'`, if the change of the code does so. -/
theorem okE_tagS {s j g n : ℕ} (hs : s < 2) (hj : j < 11) (hg : g < 15) (x : ℕ)
    (hO : ∀ c, Good O c → c.testBit j = true → Good O' (c + x - 2 ^ j))
    (ha : OkE O (· ≤ M) l a) : OkE O' (fun _ => True) l
      (opS M bitTable gradeTable parityTable s j 1 (Nat.succ g) n x (two j) a) := by
  have h2 : two j = 2 ^ j := Nat.one_shiftLeft j
  rw [opS, h2]
  exact okE_opE hs hj (by omega) (by omega) (fun p hp => hp.mono (fun _ _ => trivial) le_rfl)
    (fun p hp => okP_neg (fun _ => trivial) hp) (fun c hc h1 => hO c hc (toNat_one.mp h1)) ha

/-- The contraction with a generator. -/
theorem staV_cutE {s j g : ℕ} (hs : s < 2) (hj : j < 5) (hg : g < 15) {d : Dot} (hd : OkD d)
    (ha : OkE O (· ≤ M) l a) :
    staV M (opE bitTable gradeTable parityTable s j 1 (Nat.succ g) 0 0 (two j) (dotF M 0 d)
      (dotF M 1 d) a) = cutS g (lift (cutT (s == 1) j (dotV M d)) (staV M a)) := by
  have e : (cutT (s == 1) j (dotV M d)) = fun c => if (c.testBit j).toNat = 1 then
      .single (c + 0 - 2 ^ j) ((-1) ^ (pas (s == 1) c j + 0) * dotV M d) else 0 := by
    funext c
    rw [cutT]
    simp only [toNat_one, add_zero]
  have h2 : two j = 2 ^ j := Nat.one_shiftLeft j
  rw [h2, e]
  refine staV_opE hs (by omega) (by omega) (by omega) (by omega)
    (fun p hp => by rw [polV_dotF (by omega) hd hp, pow_zero, one_mul])
    (fun p hp => by rw [polV_dotF (by omega) hd hp, pow_one, neg_one_mul])
    (fun c hc h1 => ?_) ha
  have := (hc.cut hj (toNat_one.mp h1)).2
  rw [add_zero]
  omega

/-- A contraction with a generator keeps the open indices. -/
theorem okE_cutE {s j g : ℕ} (hs : s < 2) (hj : j < 5) (hg : g < 15) (d : Dot)
    (ha : OkE O (· ≤ M) l a) : OkE O (fun _ => True) l
      (opE bitTable gradeTable parityTable s j 1 (Nat.succ g) 0 0 (two j) (dotF M 0 d)
        (dotF M 1 d) a) := by
  have h2 : two j = 2 ^ j := Nat.one_shiftLeft j
  rw [h2]
  refine okE_opE hs (by omega) (by omega) (by omega)
    (fun p hp => okP_dotF (fun _ => trivial) _ _ hp)
    (fun p hp => okP_dotF (fun _ => trivial) _ _ hp) (fun c hc h1 => ?_) ha
  rw [add_zero]
  exact (hc.cut hj (toNat_one.mp h1)).1

end

end QED.FourLoop.LineTrace.Kernel

end
