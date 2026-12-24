/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Stuffle
public import QED.Polylog.HPL4Square
public import QED.Polylog.HPL4Mobius
public import QED.Polylog.HPLCertTable

/-!
# Certificates for linear relations among the values of words with the quarter letters

A row (`Row4`) is a linear relation among the values `hpl4 w 1`: the pullback under `y ↦ y²`, the
substitution `y ↦ (1 - y)/(1 + y)`, or the comparison of a stuffle with a shuffle product. A
certificate (`Cert4`) is a scale `D`, a list of rows with integer coefficients and multiplier
words, and a remainder in the letters `0, 1, -1`, whose values are in
`QED.Polylog.HPL.hplCertTable`. `Cert4.check` is meant to be run by `decide +kernel`; the sum of all
terms is collected in a trie.

## Main result

* `QED.Polylog.HPL4.Cert4.eval_eq`: if the check passes, the combination `t` has the value `K`.
-/

@[expose] public section

open Real QED.Polylog.HPL QED.Polylog.MZV

namespace QED.Polylog.HPL4

open Letter4

/-! ### Tries -/

/-- Integer combinations of words, as a trie. -/
inductive Trie4 where
  /-- The zero combination. -/
  | leaf
  /-- The coefficient of the empty word and the five branches. -/
  | node (c : ℤ) (t0 t1 tm ta tb : Trie4)

namespace Trie4

/-- The value of a trie when a word `w` stands for `φ w`. -/
noncomputable def val : Trie4 → (List Letter4 → ℝ) → ℝ
  | leaf, _ => 0
  | node c t0 t1 tm ta tb, φ => c * φ [] + val t0 (fun w => φ (zero :: w)) +
      val t1 (fun w => φ (one :: w)) + val tm (fun w => φ (negOne :: w)) +
      val ta (fun w => φ (qa :: w)) + val tb (fun w => φ (qb :: w))

/-- One word with a coefficient. -/
def single (c : ℤ) : List Letter4 → Trie4
  | [] => node c leaf leaf leaf leaf leaf
  | zero :: w => node 0 (single c w) leaf leaf leaf leaf
  | one :: w => node 0 leaf (single c w) leaf leaf leaf
  | negOne :: w => node 0 leaf leaf (single c w) leaf leaf
  | qa :: w => node 0 leaf leaf leaf (single c w) leaf
  | qb :: w => node 0 leaf leaf leaf leaf (single c w)

theorem val_single (c : ℤ) : ∀ (w : List Letter4) (φ : List Letter4 → ℝ),
    (single c w).val φ = c * φ w
  | [], φ => by simp [single, val]
  | a :: w, φ => by cases a <;> simp [single, val, val_single c w]

/-- The sum of two tries. -/
def add : Trie4 → Trie4 → Trie4
  | leaf, u => u
  | node c t0 t1 tm ta tb, u =>
    match u with
    | leaf => node c t0 t1 tm ta tb
    | node d u0 u1 um ua ub =>
      node (Int.add c d) (add t0 u0) (add t1 u1) (add tm um) (add ta ua) (add tb ub)

theorem val_add : ∀ (t u : Trie4) (φ : List Letter4 → ℝ), (add t u).val φ = t.val φ + u.val φ
  | leaf, u, φ => by simp [add, val]
  | node c t0 t1 tm ta tb, leaf, φ => by simp [add, val]
  | node c t0 t1 tm ta tb, node d u0 u1 um ua ub, φ => by
    have h : ((Int.add c d : ℤ) : ℝ) = c + d := Int.cast_add c d
    simp only [add, val, val_add, h]
    ring

/-- Whether an integer is zero. -/
def intZero : ℤ → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

theorem eq_zero_of_intZero {z : ℤ} (h : intZero z = true) : z = 0 := by
  cases z with
  | ofNat n => simpa using Nat.eq_of_beq_eq_true h
  | negSucc n => simp [intZero] at h

/-- Whether all coefficients vanish. -/
def isZero : Trie4 → Bool
  | leaf => true
  | node c t0 t1 tm ta tb =>
    intZero c && (isZero t0 && (isZero t1 && (isZero tm && (isZero ta && isZero tb))))

theorem val_of_isZero : ∀ {t : Trie4}, t.isZero = true → ∀ φ, t.val φ = 0
  | leaf, _, _ => rfl
  | node c t0 t1 tm ta tb, h, φ => by
    simp only [isZero, Bool.and_eq_true] at h
    obtain ⟨h, h0, h1, h2, h3, h4⟩ := h
    simp [val, eq_zero_of_intZero h, val_of_isZero h0, val_of_isZero h1, val_of_isZero h2,
      val_of_isZero h3, val_of_isZero h4]

/-- One round of pairwise addition. -/
def pairs : List Trie4 → List Trie4
  | t :: u :: l => add t u :: pairs l
  | l => l

/-- Balanced summation in `n` rounds. -/
def sum : ℕ → List Trie4 → Trie4
  | 0, l => l.foldr add leaf
  | n + 1, l =>
    match l with
    | [] => leaf
    | [t] => t
    | t :: u :: l => sum n (pairs (t :: u :: l))

theorem val_pairs (φ : List Letter4 → ℝ) : ∀ l : List Trie4,
    ((pairs l).map fun t => t.val φ).sum = (l.map fun t => t.val φ).sum
  | [] => rfl
  | [_] => rfl
  | t :: u :: l => by
    simp only [pairs, List.map_cons, List.sum_cons, val_add, val_pairs φ l]
    ring

theorem val_sum (φ : List Letter4 → ℝ) : ∀ (n : ℕ) (l : List Trie4),
    (sum n l).val φ = (l.map fun t => t.val φ).sum
  | 0, l => by
    induction l with
    | nil => rfl
    | cons t l ih =>
      simp only [sum] at ih
      simp [sum, val_add, ih]
  | n + 1, [] => rfl
  | n + 1, [t] => by simp [sum]
  | n + 1, t :: u :: l => by rw [sum, val_sum φ n, val_pairs]

/-- The trie of `k` times a list of words with coefficients. -/
def ofList (k : ℤ) (c : List (ℤ × List Letter4)) : Trie4 :=
  sum 30 (c.map fun p => single (Int.mul k p.1) p.2)

theorem val_ofList (k : ℤ) (c : List (ℤ × List Letter4)) (φ : List Letter4 → ℝ) :
    (ofList k c).val φ = k * combEval φ c := by
  rw [ofList, val_sum, List.map_map, combEval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h : ((Int.mul k p.1 : ℤ) : ℝ) = k * p.1 := Int.cast_mul k p.1
  simp only [Function.comp, val_single, h]
  ring

end Trie4

/-! ### Shuffles of combinations -/

/-- The shuffle product of two combinations. -/
def combMul (c d : List (ℤ × List Letter4)) : List (ℤ × List Letter4) :=
  c.flatMap fun p => d.flatMap fun q => (shuffle p.2 q.2).map fun w => (Int.mul p.1 q.1, w)

/-- No word starts with `1`. -/
def CombReg (c : List (ℤ × List Letter4)) : Prop := ∀ p ∈ c, p.2.head? ≠ some one

theorem combEval_flatMap {α : Type*} (φ : List Letter4 → ℝ) (f : α → List (ℤ × List Letter4))
    (l : List α) : combEval φ (l.flatMap f) = (l.map fun a => combEval φ (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, combEval_append, ih, List.map_cons, List.sum_cons]

theorem combEval_combMul {c d : List (ℤ × List Letter4)} (hc : CombReg c) (hd : CombReg d) :
    combEval (fun w => hpl4 w 1) (combMul c d) =
      combEval (fun w => hpl4 w 1) c * combEval (fun w => hpl4 w 1) d := by
  have h1 : ∀ p ∈ c, ∀ q ∈ d, combEval (fun w => hpl4 w 1)
      ((shuffle p.2 q.2).map fun w => (Int.mul p.1 q.1, w)) =
      (p.1 * hpl4 p.2 1) * (q.1 * hpl4 q.2 1) := by
    intro p hp q hq
    have h : ((Int.mul p.1 q.1 : ℤ) : ℝ) = p.1 * q.1 := Int.cast_mul p.1 q.1
    rw [combEval, List.map_map]
    simp only [Function.comp_def, h]
    rw [List.sum_map_mul_left, ← hpl4_one_mul_hpl4_one (hc p hp) (hd q hq)]
    ring
  rw [combMul, combEval_flatMap]
  have h2 : ∀ p ∈ c, combEval (fun w => hpl4 w 1) (d.flatMap fun q =>
      (shuffle p.2 q.2).map fun w => (Int.mul p.1 q.1, w)) =
      (p.1 * hpl4 p.2 1) * combEval (fun w => hpl4 w 1) d := by
    intro p hp
    rw [combEval_flatMap, List.map_congr_left (h1 p hp), List.sum_map_mul_left]
    rfl
  rw [List.map_congr_left h2, List.sum_map_mul_right]
  rfl

theorem combReg_combMul {c d : List (ℤ × List Letter4)} (hc : CombReg c) (hd : CombReg d) :
    CombReg (combMul c d) := by
  intro p hp
  simp only [combMul, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨a, ha, b, hb, w, hw, rfl⟩ := hp
  exact head_ne_of_mem_shuffle4 hw (hc a ha) (hd b hb)

/-! ### Rows -/

/-- A relation among the values at `1`. -/
inductive Row4 where
  /-- The pullback under `y ↦ y²` of a word in `0, 1, -1`. -/
  | sq (w : List Letter)
  /-- The substitution `y ↦ (1 - y)/(1 + y)`. -/
  | mob (w : List Letter4)
  /-- The stuffle product of two lists of indices minus the shuffle product. -/
  | st (u v : List (ℕ × Char4))

namespace Row4

/-- The hypotheses of the relation. -/
def ok : Row4 → Bool
  | sq w => decide (w.head? ≠ some Letter.one)
  | mob w => decide (w.head? ≠ some one) && decide (w.getLast? ≠ some zero)
  | st u v => decide (IdxValid u) && (decide (IdxValid v) && (decide (IdxConv u) &&
      decide (IdxConv v)))

/-- The combination of words that vanishes. -/
def comb : Row4 → List (ℤ × List Letter4)
  | sq w => (-1, w.map to4) :: sqImage w
  | mob w => (-1, w) :: mob4Image w
  | st u v => ((stuffle idxOp u v).flatMap fun l => (decode false l).map fun p =>
      (Int.mul (2 ^ (u.length + v.length - l.length)) p.1, p.2)) ++
      combMul ((decode false u).map fun p => (Int.neg p.1, p.2)) (decode false v)

theorem combEval_map_mul (φ : List Letter4 → ℝ) (k : ℤ) (c : List (ℤ × List Letter4)) :
    combEval φ (c.map fun p => (Int.mul k p.1, p.2)) = k * combEval φ c := by
  rw [combEval, List.map_map, combEval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h : ((Int.mul k p.1 : ℤ) : ℝ) = k * p.1 := Int.cast_mul k p.1
  simp only [Function.comp, h]
  ring

theorem combEval_map_neg (φ : List Letter4 → ℝ) (c : List (ℤ × List Letter4)) :
    combEval φ (c.map fun p => (Int.neg p.1, p.2)) = -combEval φ c := by
  rw [combEval, List.map_map, combEval, ← neg_one_mul, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h : ((Int.neg p.1 : ℤ) : ℝ) = -p.1 := Int.cast_neg p.1
  simp only [Function.comp, h]
  ring

theorem combReg_decode {l : List (ℕ × Char4)} (hv : IdxValid l) (hc : IdxConv l) :
    CombReg (decode false l) := fun _ hp => head_ne_of_mem_decode hv hc hp

theorem head_map_to4 {w : List Letter} (hw : w.head? ≠ some Letter.one) :
    (w.map to4).head? ≠ some one := by
  cases w with
  | nil => simp
  | cons a w => cases a <;> simp_all [to4]

theorem sound {R : Row4} (h : R.ok = true) :
    CombReg R.comb ∧ combEval (fun w => hpl4 w 1) R.comb = 0 := by
  cases R with
  | sq w =>
    have hw : w.head? ≠ some Letter.one := of_decide_eq_true h
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact head_map_to4 hw
      · exact head_ne_one_of_mem_sqImage hw hp
    · have h1 := hpl_one_eq_sqImage hw
      rw [hpl_eq_hpl4] at h1
      change ((-1 : ℤ) : ℝ) * hpl4 (w.map to4) 1 + hpl4Eval (sqImage w) 1 = 0
      rw [← h1]
      push_cast
      ring
  | mob w =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h.1
      · exact head_ne_one_of_mem_mob4 (by simpa [List.head?_reverse] using h.2) hp
    · have h1 := hpl4_one_eq_mob4Image h.1 h.2
      change ((-1 : ℤ) : ℝ) * hpl4 w 1 + hpl4Eval (mob4Image w) 1 = 0
      rw [← h1]
      push_cast
      ring
  | st u v =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hu, hv, hcu, hcv⟩ := h
    have ru : CombReg ((decode false u).map fun p => (Int.neg p.1, p.2)) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact combReg_decode hu hcu q hq
    have rv := combReg_decode hv hcv
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨l, hl, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact combReg_decode (valid_of_mem_stuffle hu hv hl)
          (conv_of_mem_stuffle hu hv hcu hcv hl) q hq
      · exact combReg_combMul ru rv p hp
    · rw [comb, combEval_append, combEval_combMul ru rv, combEval_map_neg, neg_mul,
        stuffleAtOne u v hu hv hcu hcv, combEval_flatMap, add_neg_eq_zero]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      rw [combEval_map_mul]
      push_cast
      rfl

end Row4

/-! ### Certificates -/

/-- Row `row` times the word `mult`, with coefficient `coef`. -/
structure Entry4 where
  /-- The coefficient. -/
  coef : ℤ
  /-- The relation. -/
  row : Row4
  /-- The multiplier, a word that does not start with `1`. -/
  mult : List Letter4 := []

namespace Entry4

/-- The hypotheses of the entry. -/
def ok (e : Entry4) : Bool := e.row.ok && decide (e.mult.head? ≠ some one)

/-- The trie of the entry. -/
def trie (e : Entry4) : Trie4 :=
  match e.mult with
  | [] => .ofList e.coef e.row.comb
  | a :: w => .ofList e.coef (combMul e.row.comb [(1, a :: w)])

theorem val_trie {e : Entry4} (h : e.ok = true) : e.trie.val (fun w => hpl4 w 1) = 0 := by
  obtain ⟨k, R, r⟩ := e
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := Row4.sound h.1
  cases r with
  | nil => simp [trie, Trie4.val_ofList, h2]
  | cons a w =>
    have h3 : CombReg [(1, a :: w)] := by
      intro p hp
      rw [List.mem_singleton.1 hp]
      exact h.2
    simp only [trie, Trie4.val_ofList, combEval_combMul h1 h3, h2, zero_mul, mul_zero]

end Entry4

/-- The value of a combination of words in `0, 1, -1` at `1`, if all words are in the table. -/
def tableVal : List (ℤ × List Letter) → Option HplCertK
  | [] => some []
  | p :: l =>
    match hplCertTable.get p.2, tableVal l with
    | some a, some b => some (HplCertK.add (HplCertK.smul ⟨p.1, 0⟩ a) b)
    | _, _ => none

theorem tableVal_sound : ∀ {l : List (ℤ × List Letter)} {K : HplCertK}, tableVal l = some K →
    combEval (fun w => hpl4 w 1) (l.map fun p => (p.1, p.2.map to4)) = K.val
  | [], K, h => by
    simp only [tableVal, Option.some.injEq] at h
    simp [← h]
  | p :: l, K, h => by
    unfold tableVal at h
    cases ha : hplCertTable.get p.2 with
    | none => simp [ha] at h
    | some a =>
      cases hb : tableVal l with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb, Option.some.injEq] at h
        have ih := tableVal_sound hb
        simp only [combEval, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, ← hpl_eq_hpl4, hplCertTable_sound ha, ← h, HplCertK.val_add, HplCertK.val_smul]
        simp [HplCertQ.val]

/-- A certificate for the value of a combination of words. -/
structure Cert4 where
  /-- The common denominator, a positive number. -/
  scale : ℕ
  /-- The rows. -/
  rows : List Entry4
  /-- The remainder in the letters `0, 1, -1`. -/
  rest : List (ℤ × List Letter)

namespace Cert4

/-- The check that `t` has the value `K`. -/
def check (C : Cert4) (t : List (ℤ × List Letter4)) (K : HplCertK) : Bool :=
  Nat.blt 0 C.scale && (C.rows.all Entry4.ok &&
    ((Trie4.sum 30 (Trie4.ofList (Int.negOfNat C.scale) t ::
      Trie4.ofList 1 (C.rest.map fun p => (p.1, p.2.map to4)) ::
      C.rows.map Entry4.trie)).isZero &&
    match tableVal C.rest with
    | none => false
    | some V => (HplCertK.add V (HplCertK.smul ⟨Int.negOfNat C.scale, 0⟩ K)).isZero))

/-- **Soundness of the check.** -/
theorem eval_eq (C : Cert4) {t : List (ℤ × List Letter4)} {K : HplCertK}
    (h : C.check t K = true) : combEval (fun w => hpl4 w 1) t = K.val := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hD, hR, hT, hK⟩ := h
  have hD' : (C.scale : ℝ) ≠ 0 := by
    have : 0 < C.scale := by simpa [Nat.blt_eq] using hD
    exact_mod_cast this.ne'
  have hn : ((Int.negOfNat C.scale : ℤ) : ℝ) = -C.scale := by
    rw [Int.negOfNat_eq]
    simp
  have h1 := Trie4.val_of_isZero hT fun w => hpl4 w 1
  have h2 : ∀ x ∈ C.rows.map Entry4.trie, x.val (fun w => hpl4 w 1) = 0 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact Entry4.val_trie (List.all_eq_true.1 hR e he)
  have h3 : ((C.rows.map Entry4.trie).map fun x => x.val fun w => hpl4 w 1).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h2 y hy
  rw [Trie4.val_sum, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h3,
    Trie4.val_ofList, Trie4.val_ofList, hn, Int.cast_one, one_mul, add_zero] at h1
  cases hV : tableVal C.rest with
  | none => simp [hV] at hK
  | some V =>
    rw [tableVal_sound hV] at h1
    simp only [hV] at hK
    have h4 := HplCertK.val_eq_zero hK
    rw [HplCertK.val_add, HplCertK.val_smul, HplCertQ.val] at h4
    simp only [hn, CharP.cast_eq_zero, zero_add, div_one] at h4
    exact mul_left_cancel₀ hD' (by linarith)

end Cert4

end QED.Polylog.HPL4
