/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Series

/-!
# The stuffle product for the values of words with the quarter letters

`QED.Polylog.HPL4.sumCoef4Decode` proves the dictionary between truncated nested sums with
period-four characters and the Taylor coefficients of words, and
`QED.Polylog.HPL4.stuffleAtOne` the stuffle product for the values `hpl4 w 1`.
-/

@[expose] public section

open Real Set Filter Topology Finset
open QED.Polylog.MZV

namespace QED.Polylog.HPL4

open Letter4 Char4

/-! ### Combinations of words -/

@[simp] theorem combEval_nil (φ : List Letter4 → ℝ) : combEval φ [] = 0 := rfl

theorem combEval_append (φ : List Letter4 → ℝ) (c d : List (ℤ × List Letter4)) :
    combEval φ (c ++ d) = combEval φ c + combEval φ d := by
  simp [combEval]

theorem combEval_sum {ι : Type*} (s : Finset ι) (f : ι → List Letter4 → ℝ)
    (c : List (ℤ × List Letter4)) :
    combEval (fun w => ∑ i ∈ s, f i w) c = ∑ i ∈ s, combEval (f i) c := by
  induction c with
  | nil => simp [combEval]
  | cons p c ih =>
    simp only [combEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, sum_add_distrib, mul_sum]

theorem combEval_mul_left (a : ℝ) (φ : List Letter4 → ℝ) (c : List (ℤ × List Letter4)) :
    combEval (fun w => a * φ w) c = a * combEval φ c := by
  unfold combEval
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun p _ => by ring)

theorem tendsto_combEval {φ : ℕ → List Letter4 → ℝ} {ψ : List Letter4 → ℝ}
    {c : List (ℤ × List Letter4)}
    (h : ∀ p ∈ c, Tendsto (fun N => φ N p.2) atTop (𝓝 (ψ p.2))) :
    Tendsto (fun N => combEval (φ N) c) atTop (𝓝 (combEval ψ c)) :=
  tendsto_list_sum _ fun p hp => (h p hp).const_mul _

/-! ### Characters -/

theorem mod_four_cases (n : ℕ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega

theorem val_mul (a b : Char4) (n : ℕ) : (a.mul b).val n = a.val n * b.val n := by
  unfold Char4.val
  rcases mod_four_cases n with h | h | h | h <;> rw [h] <;> cases a <;> cases b <;> rfl

theorem idxTerm_idxOp (x y : ℕ × Char4) (n : ℕ) :
    idxTerm (idxOp x y) n = idxTerm x n * idxTerm y n := by
  simp only [idxTerm, idxOp, val_mul, Int.cast_mul, pow_add]
  rw [div_mul_div_comm]

/-- The pending alternating sign, on residues modulo four. -/
def sgnR : Bool → ℕ → ℤ
  | false, _ => 1
  | true, 0 => 1
  | true, 1 => 1
  | true, _ => -1

/-- The pending alternating sign. -/
def sgn (b : Bool) (n : ℕ) : ℤ := sgnR b (n % 4)

/-- A character vanishes at the numbers of the other parity. -/
theorem val_eq_zero {χ : Char4} {n : ℕ} (h : n % 2 ≠ χ.odd.toNat) : χ.val n = 0 := by
  unfold Char4.val
  rcases mod_four_cases n with h' | h' | h' | h' <;> rw [h'] <;> cases χ <;>
    first
    | rfl
    | (exfalso; simp only [Char4.odd, Bool.toNat_false, Bool.toNat_true] at h; omega)

/-- The kernel coefficients of the combination of letters of a step. -/
def stepKap (B q q' : Bool) (k : ℕ) : ℤ :=
  ((stepLetters B q q').map fun p => p.1 * kap p.2 k).sum

theorem step_key {χ : Char4} (hχ : χ ≠ nul) (b q' : Bool) {m n : ℕ} (hmn : m < n)
    (hm : m % 2 = q'.toNat) :
    stepKap (b ^^ χ.alt) χ.odd q' (n - 1 - m) * sgn (b ^^ χ.alt) m = 2 * sgn b n * χ.val n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - 1 - m, by omega⟩
  rw [show m + 1 + k - 1 - m = k by omega]
  have h1 : (m + 1 + k) % 4 = (m % 4 + 1 + k % 4) % 4 := by omega
  have h2 : m % 4 % 2 = q'.toNat := by omega
  simp only [stepKap, sgn, Char4.val, kap, h1]
  have hi : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hj : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize m % 4 = i at *
  generalize k % 4 = j at *
  interval_cases i <;> interval_cases j <;> cases χ <;> cases b <;> cases q' <;>
    first
    | rfl
    | exact absurd rfl hχ
    | exact absurd h2 (by decide)

/-! ### The dictionary -/

/-- The outermost term of the nested sum of a list; `δ` at `0` for the empty list. -/
noncomputable def lead : List (ℕ × Char4) → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | x :: l, n => idxTerm x n * nestedSum idxTerm l n

theorem sum_lead (l : List (ℕ × Char4)) {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ range n, lead l m = nestedSum idxTerm l n := by
  cases l with
  | nil => simp [lead, hn]
  | cons x l => rfl

theorem lead_eq_zero {l : List (ℕ × Char4)} {m : ℕ} (h : m % 2 ≠ (headOdd l).toNat) :
    lead l m = 0 := by
  cases l with
  | nil =>
    have : m ≠ 0 := by rintro rfl; exact h rfl
    simp [lead, this]
  | cons x l => simp [lead, idxTerm, val_eq_zero (χ := x.2) h]

theorem coef4_replicate (j : ℕ) (w : List Letter4) (n : ℕ) :
    coef4 (List.replicate j zero ++ w) n = coef4 w n / (n : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.cons_append, coef4_zero_cons, ih, pow_succ, div_div]

theorem stepLetters_ne_zero {B q q' : Bool} {p : ℤ × Letter4} (hp : p ∈ stepLetters B q q') :
    p.2 ≠ zero := by
  revert p
  cases B <;> cases q <;> cases q' <;> simp [stepLetters]

theorem combEval_step (φ : List Letter4 → ℝ) (j : ℕ) (S : List (ℤ × Letter4))
    (d : List (ℤ × List Letter4)) :
    combEval φ (S.flatMap fun p => d.map fun r =>
      (p.1 * r.1, List.replicate j zero ++ p.2 :: r.2)) =
    (S.map fun p => (p.1 : ℝ) *
      combEval (fun w => φ (List.replicate j zero ++ p.2 :: w)) d).sum := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rw [List.flatMap_cons, combEval_append, ih, List.map_cons, List.sum_cons]
    congr 1
    unfold combEval
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp]
    push_cast
    ring

/-- The coefficients of the decoded words are the outermost terms of the nested sum. -/
theorem combEval_coef4_decode : ∀ (l : List (ℕ × Char4)), IdxValid l → ∀ (b : Bool) (n : ℕ),
    combEval (fun w => coef4 w n) (decode b l) = 2 ^ l.length * sgn b n * lead l n
  | [], _, b, n => by
    by_cases h : n = 0
    · subst h
      cases b <;> simp [decode, combEval, coef4, lead, sgn, sgnR]
    · simp [decode, combEval, coef4, lead, h]
  | x :: l, hv, b, n => by
    have ih := combEval_coef4_decode l fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have hs := hv x List.mem_cons_self
    by_cases hx : x.2 = nul
    · simp [decode, hx, lead, idxTerm, Char4.val, Char4.valR]
    rw [decode, ite_eq_right hx, combEval_step]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : x.1 ≠ 0 := by omega
      have h1 : lead (x :: l) 0 = 0 := by simp [lead, idxTerm, h0]
      have h2 : ∀ j (a : Letter4) w, coef4 (List.replicate j zero ++ a :: w) 0 = 0 := by
        intro j a w
        rw [coef4_replicate, coef4_cons_zero, zero_div]
      simp [h1, h2, combEval]
    set B := b ^^ x.2.alt
    have hterm : ∀ p ∈ stepLetters B x.2.odd (headOdd l), (p.1 : ℝ) *
        combEval (fun w => coef4 (List.replicate (x.1 - 1) zero ++ p.2 :: w) n) (decode B l) =
        ((n : ℝ) ^ x.1)⁻¹ * ∑ m ∈ range n, ((p.1 * kap p.2 (n - 1 - m) : ℤ) : ℝ) *
          (2 ^ l.length * sgn B m * lead l m) := by
      intro p hp
      have e : (fun w => coef4 (List.replicate (x.1 - 1) zero ++ p.2 :: w) n) = fun w =>
          ((n : ℝ) ^ x.1)⁻¹ * ∑ m ∈ range n, (kap p.2 (n - 1 - m) : ℝ) * coef4 w m := by
        funext w
        rw [coef4_replicate, coef4_cons (stepLetters_ne_zero hp), kapSum, div_div, ← pow_succ',
          Nat.sub_add_cancel hs, div_eq_inv_mul]
      rw [e, combEval_mul_left, combEval_sum, mul_left_comm, mul_sum]
      refine congrArg _ (sum_congr rfl fun m _ => ?_)
      rw [combEval_mul_left, ih]
      push_cast
      ring
    rw [List.map_congr_left hterm, List.sum_map_mul_left]
    have hswap : ∀ S : List (ℤ × Letter4), (S.map fun p => ∑ m ∈ range n,
        ((p.1 * kap p.2 (n - 1 - m) : ℤ) : ℝ) * (2 ^ l.length * sgn B m * lead l m)).sum =
        ∑ m ∈ range n, (((S.map fun p => p.1 * kap p.2 (n - 1 - m)).sum : ℤ) : ℝ) *
          (2 ^ l.length * sgn B m * lead l m) := by
      intro S
      induction S with
      | nil => simp
      | cons p S ihS =>
        rw [List.map_cons, List.sum_cons, ihS, ← sum_add_distrib]
        refine sum_congr rfl fun m _ => ?_
        rw [List.map_cons, List.sum_cons]
        push_cast
        ring
    rw [hswap]
    have hsum : ∀ m ∈ range n, (((stepLetters B x.2.odd (headOdd l)).map fun p =>
        p.1 * kap p.2 (n - 1 - m)).sum : ℝ) * (2 ^ l.length * sgn B m * lead l m) =
        2 ^ l.length * 2 * sgn b n * x.2.val n * lead l m := by
      intro m hm
      by_cases hp : m % 2 = (headOdd l).toNat
      · have := congrArg (Int.cast (R := ℝ))
          (step_key hx b (headOdd l) (Finset.mem_range.1 hm) hp)
        push_cast [stepKap] at this ⊢
        linear_combination 2 ^ l.length * lead l m * this
      · rw [lead_eq_zero hp, mul_zero, mul_zero, mul_zero]
    rw [sum_congr rfl hsum, ← mul_sum, sum_lead l hn, lead, idxTerm, List.length_cons, pow_succ]
    ring

/-- **The dictionary** between nested sums and partial sums of Taylor coefficients. -/
theorem sumCoef4Decode : SumCoef4Decode := by
  intro l hl hv N
  rw [combEval_sum]
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [combEval_coef4_decode _ hv, sgn, sgnR, Int.cast_one, mul_one, lead]
  rw [← mul_sum, nestedSum_cons]

/-! ### The end point -/

theorem last_ne_of_mem_decode : ∀ (l : List (ℕ × Char4)) (b : Bool),
    ∀ p ∈ decode b l, p.2.getLast? ≠ some zero
  | [], b, p, hp => by
    simp only [decode, List.mem_singleton] at hp
    simp [hp]
  | x :: l, b, p, hp => by
    rw [decode] at hp
    split_ifs at hp with h
    · simp at hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, r, hr, rfl⟩ := hp
    have h1 := stepLetters_ne_zero hq
    have h2 := last_ne_of_mem_decode l _ r hr
    simp only [List.getLast?_append, List.getLast?_cons]
    cases h3 : r.2.getLast? with
    | none => simpa using h1
    | some c => rw [h3] at h2; simpa using h2

theorem head_ne_of_mem_decode {l : List (ℕ × Char4)} (hv : IdxValid l) (hc : IdxConv l)
    {p : ℤ × List Letter4} (hp : p ∈ decode false l) : p.2.head? ≠ some one := by
  cases l with
  | nil => exact hc.elim
  | cons x l =>
    rw [decode] at hp
    split_ifs at hp with h
    · simp at hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, r, -, rfl⟩ := hp
    have hs := hv x List.mem_cons_self
    rcases Nat.lt_or_ge 1 x.1 with h1 | h1
    · obtain ⟨j, hj⟩ : ∃ j, x.1 - 1 = j + 1 := ⟨x.1 - 2, by omega⟩
      simp [hj, List.replicate_succ]
    · have hx : x.1 = 1 := by omega
      rw [hc hx] at hq
      simp only [hx, Nat.sub_self, List.replicate_zero, List.nil_append, List.head?_cons]
      revert hq
      cases x.2.odd <;> cases headOdd l <;> simp +contextual [stepLetters]

/-- The nested sums of a convergent list tend to the value of its decoded words. -/
theorem tendsto_nestedSum_decode {l : List (ℕ × Char4)} (hv : IdxValid l) (hc : IdxConv l) :
    Tendsto (fun N => 2 ^ l.length * nestedSum idxTerm l N) atTop
      (𝓝 (combEval (fun w => hpl4 w 1) (decode false l))) := by
  have hl : l ≠ [] := by rintro rfl; exact hc
  refine (tendsto_combEval (φ := fun N w => ∑ n ∈ range N, coef4 w n) fun p hp =>
    sumCoef4AtOne p.2 (head_ne_of_mem_decode hv hc hp) (last_ne_of_mem_decode l _ p hp)).congr
      fun N => sumCoef4Decode l hl hv N

theorem valid_of_mem_stuffle {u v w : List (ℕ × Char4)} (hu : IdxValid u) (hv : IdxValid v)
    (hw : w ∈ stuffle idxOp u v) : IdxValid w := by
  intro x hx
  rcases mem_of_mem_mem_stuffle idxOp hw x hx with h | h | ⟨a, ha, b, hb, rfl⟩
  · exact hu x h
  · exact hv x h
  · have := hu a ha
    simp only [idxOp]
    omega

theorem conv_of_mem_stuffle {u v w : List (ℕ × Char4)} (hu : IdxValid u) (hv : IdxValid v)
    (hcu : IdxConv u) (hcv : IdxConv v) (hw : w ∈ stuffle idxOp u v) : IdxConv w := by
  cases u with
  | nil => exact hcu.elim
  | cons a u =>
    cases v with
    | nil => exact hcv.elim
    | cons b v =>
      obtain ⟨c, w', rfl, hc⟩ := head_of_mem_stuffle_cons_cons idxOp hw
      rcases hc with rfl | rfl | rfl
      · exact hcu
      · exact hcv
      · have h1 := hu a List.mem_cons_self
        have h2 := hv b List.mem_cons_self
        intro h
        simp only [idxOp] at h
        omega

theorem length_le_of_mem_stuffle {α : Type*} (op : α → α → α) : ∀ {u v w : List α},
    w ∈ stuffle op u v → w.length ≤ u.length + v.length
  | [], v, w, hw => by
    rw [stuffle_nil_left, List.mem_singleton] at hw
    simp [hw]
  | a :: u, [], w, hw => by
    rw [stuffle_nil_right, List.mem_singleton] at hw
    simp [hw]
  | a :: u, b :: v, w, hw => by
    rw [stuffle_cons_cons] at hw
    simp only [List.mem_append, List.mem_map] at hw
    rcases hw with (⟨w', h, rfl⟩ | ⟨w', h, rfl⟩) | ⟨w', h, rfl⟩ <;>
      have := length_le_of_mem_stuffle op h <;> simp only [List.length_cons] at this ⊢ <;> omega

/-- **The stuffle product for the values at `1`.** -/
theorem stuffleAtOne : StuffleAtOne := by
  intro u v hu hv hcu hcv
  have h1 := (tendsto_nestedSum_decode hu hcu).mul (tendsto_nestedSum_decode hv hcv)
  have h2 : Tendsto (fun N => ((stuffle idxOp u v).map fun l =>
      (2 : ℝ) ^ (u.length + v.length - l.length) *
        (2 ^ l.length * nestedSum idxTerm l N)).sum) atTop
      (𝓝 ((stuffle idxOp u v).map fun l => (2 : ℝ) ^ (u.length + v.length - l.length) *
        combEval (fun w => hpl4 w 1) (decode false l)).sum) :=
    tendsto_list_sum _ fun l hl => (tendsto_nestedSum_decode (valid_of_mem_stuffle hu hv hl)
      (conv_of_mem_stuffle hu hv hcu hcv hl)).const_mul _
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  have h3 : ∀ l ∈ stuffle idxOp u v, (2 : ℝ) ^ (u.length + v.length - l.length) *
      (2 ^ l.length * nestedSum idxTerm l N) =
      2 ^ (u.length + v.length) * nestedSum idxTerm l N := by
    intro l hl
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (length_le_of_mem_stuffle idxOp hl)]
  rw [List.map_congr_left h3, List.sum_map_mul_left,
    ← nestedSum_mul_nestedSum idxOp idxTerm idxTerm_idxOp N u v, pow_add]
  ring

end QED.Polylog.HPL4
