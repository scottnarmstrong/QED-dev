/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkModel
public import QED.DimReg.FormalTraceMatrix

/-!
# Group IV(b): the powers of the lines in each product

Every factor of a product belongs to one line: a vector or a propagator has the momentum of the
line, up to the sign.

* `slot`: the line of a factor; `slotCount`: the number of factors of a line;
* `Fit`: the conditions that relate a product to the powers in `outerPows`, `loopPows`,
  `massPows`;
* `tally`: one number whose digits in base `64` are the numbers of the factors of each kind;
* `fit_of_check`: the conditions follow from a check of this number, `fitsNum`;
* `subCheck`, `massCheck`: the check of all products.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopB.Link

/-! ### The line of a factor -/

/-- The momentum of the line `h` as a combination. -/
def coefs (E : Fin 3) (h : Fin 12) : Mom := fun a => lineCoef E h a

/-- A number for a combination with coefficients `-1, 0, 1`. -/
def code (v : Mom) : ℤ := v 0 + 3 * v 1 + 9 * v 2 + 27 * v 3 + 81 * v 4

/-- The coefficients are `-1, 0, 1`. -/
def small (v : Mom) : Prop := (v 0).natAbs ≤ 1 ∧ (v 1).natAbs ≤ 1 ∧ (v 2).natAbs ≤ 1 ∧
  (v 3).natAbs ≤ 1 ∧ (v 4).natAbs ≤ 1

instance (v : Mom) : Decidable (small v) := by unfold small; infer_instance

theorem digit_eq {a b x y : ℤ} (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1)
    (h : a + 3 * x = b + 3 * y) : a = b ∧ x = y := by
  omega

/-- The number determines the combination. -/
theorem eq_of_code {v w : Mom} (hv : small v) (hw : small w) (h : code v = code w) : v = w := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hv
  obtain ⟨b0, b1, b2, b3, b4⟩ := hw
  have e (u : Mom) : code u = u 0 + 3 * (u 1 + 3 * (u 2 + 3 * (u 3 + 3 * u 4))) := by
    unfold code
    ring
  rw [e, e] at h
  obtain ⟨h0, h⟩ := digit_eq a0 b0 h
  obtain ⟨h1, h⟩ := digit_eq a1 b1 h
  obtain ⟨h2, h⟩ := digit_eq a2 b2 h
  obtain ⟨h3, h4⟩ := digit_eq a3 b3 h
  funext a
  fin_cases a
  exacts [h0, h1, h2, h3, h4]

/-- The line with a given number, up to the sign. -/
def codeLine (E : Fin 3) (c : ℕ) : ℕ :=
  if c = 27 then 6 else if c = 24 then 10 else if c = 9 then 11 else if c = 1 then 0 else
    if c = 3 then 2 else if c = 17 then 8 else if c = 26 then (if E = 1 then 7 else 9) else
      if c = 15 then (if E = 1 then 9 else 13) else if c = 18 then (if E = 1 then 13 else 7) else 13

/-- The line among `0, 2, 6, …, 11` with the momentum `v` up to the sign; `13` if there is none. -/
def lineOf (E : Fin 3) (v : Mom) : ℕ := if small v then codeLine E (code v).natAbs else 13

theorem codeLine_spec {E : Fin 3} {c : ℕ} (h : codeLine E c ≠ 13) :
    ∃ i : Fin 12, codeLine E c = i ∧ (code (coefs E i)).natAbs = c ∧ small (coefs E i) := by
  have key : ∀ E : Fin 3, ∀ c ∈ [27, 24, 9, 1, 3, 17, 26, 15, 18], codeLine E c ≠ 13 →
      ∃ i : Fin 12, codeLine E c = i ∧ (code (coefs E i)).natAbs = c ∧ small (coefs E i) := by
    decide +kernel
  by_cases hc : c ∈ [27, 24, 9, 1, 3, 17, 26, 15, 18]
  · exact key E c hc h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    simp [codeLine, hc] at h

theorem lineOf_spec {E : Fin 3} {v : Mom} (h : lineOf E v ≠ 13) :
    ∃ i : Fin 12, lineOf E v = i ∧ (v = coefs E i ∨ v = -coefs E i) := by
  unfold lineOf at h ⊢
  split_ifs at h ⊢ with h0
  · obtain ⟨i, h1, h2, h3⟩ := codeLine_spec h
    refine ⟨i, h1, ?_⟩
    rcases Int.natAbs_eq_natAbs_iff.1 h2 with h4 | h4
    · exact .inl (eq_of_code h0 h3 h4.symm)
    · refine .inr (eq_of_code h0 ?_ ?_)
      · simpa [small] using h3
      · rw [← neg_eq_iff_eq_neg.2 h4]
        simp only [code, Pi.neg_apply]
        ring
  · exact absurd rfl h

/-- The line of a factor; `12` for an index and for the external momentum, `13` if there is none.
A propagator must belong to the closed loop. -/
def slot (E : Fin 3) : Factor Mom → ℕ
  | .site (.idx _) => 12
  | .site (.vec v) => if v = ext then 12 else lineOf E v
  | .prop v => if 6 ≤ lineOf E v then lineOf E v else 13

/-- The number of factors of the line `h`. -/
def slotCount (E : Fin 3) (s : List (Factor Mom)) (h : ℕ) : ℕ := (s.map (slot E)).count h

/-- The powers of the lines of the closed loop that are left after the numerators. -/
def leftPow (E : Fin 3) (n : Fin 15 → ℕ) (s : List (Factor Mom)) (i : Fin 6) : ℕ :=
  2 * n (linesX (Fin.natAdd 6 i)) - slotCount E s (6 + i)

/-- The powers of the two outer momenta in a term with the exponents `e`, if `a`, `b` are those of
the word. -/
def outPow (E : Fin 3) (a b : ℕ) (e : List ℕ) : ℕ × ℕ :=
  let a' := 2 * e.getD 0 0 + e.getD 1 0 + e.getD 3 0
  let b' := 2 * e.getD 2 0 + e.getD 1 0 + e.getD 4 0
  if E = 2 then (b' + a, a' + b) else (a' + a, b' + b)

/-- **The conditions on a product**: each factor has a line, each index occurs twice, the powers of
the propagators are as expected, and the powers of the lines are in the lists. The inner photon is
there if `ph` holds. -/
structure Fit (E : Fin 3) (w : Fin 27) (ph : Bool) (n : Fin 15 → ℕ) (s : List (Factor Mom)) :
    Prop where
  len : s.length ≤ 60
  slots : ∀ z ∈ s, slot E z ≠ 13
  paired : ∀ q, countF q s = 0 ∨ countF q s = 2
  outer : n 0 = 1 ∧ n 1 = 1 ∧ n 2 = 1 ∧ n 3 = (if ph then 1 else 0) ∧ n 4 = 1 ∧ n 5 = 1
  le : ∀ i : Fin 6, slotCount E s (6 + i) ≤ 2 * n (linesX (Fin.natAdd 6 i))
  left : leftPow E n s ∈ if ph then loopPows E else if E = 0 then massPows else []
  out : ∀ c ∈ (electronWords.getD w ([], [])).2,
    outPow E (slotCount E s 0) (slotCount E s 2) c.2 ∈ outerPows E

/-! ### Digits -/

/-- The digit number `j` in base `64`. -/
def dig (T j : ℕ) : ℕ := T / 64 ^ j % 64

theorem dig_sum {f : ℕ → ℕ} (hf : ∀ j, f j < 64) (N : ℕ) :
    ∀ k, dig (∑ j ∈ Finset.range N, f j * 64 ^ j) k = if k < N then f k else 0 := by
  induction N generalizing f with
  | zero => simp [dig]
  | succ N ih =>
    intro k
    have h1 : ∑ j ∈ Finset.range (N + 1), f j * 64 ^ j =
        f 0 + 64 * ∑ j ∈ Finset.range N, f (j + 1) * 64 ^ j := by
      rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun j _ => by ring
    have h0 := hf 0
    rw [h1, dig]
    rcases k with _ | k
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt h0, zero_add]
      have := ih (f := fun j => f (j + 1)) (fun j => hf _) k
      simpa [dig] using this

/-- The kind of a factor: the line for a vector, `14 + q` for the index `q`, `20` plus the line for
a propagator, and `40` for anything else. A propagator must have the momentum of a line of the
closed loop or of the inner photon, with the sign. -/
def kind (E : Fin 3) : Factor Mom → ℕ
  | .site (.idx q) => if q < 4 then 14 + q else 40
  | .site (.vec v) => if code v = 81 then (if v = ext then 12 else 40) else
      if lineOf E v = 13 then 40 else lineOf E v
  | .prop v => if 6 ≤ lineOf E v ∧ lineOf E v ≠ 13 ∧
      (code v = -9 ∨ 0 < code v ∧ lineOf E v ≠ 11) then 20 + lineOf E v else 40

/-- The number of factors of each kind, as the digits in base `64`. -/
def tally (E : Fin 3) : List (Factor Mom) → ℕ
  | [] => 0
  | z :: s => 64 ^ kind E z + tally E s

/-- The number of factors of the kind `j`. -/
def kindCount (E : Fin 3) (s : List (Factor Mom)) (j : ℕ) : ℕ := (s.map (kind E)).count j

theorem kindCount_cons (E : Fin 3) (z : Factor Mom) (s : List (Factor Mom)) (j : ℕ) :
    kindCount E (z :: s) j = (if kind E z = j then 1 else 0) + kindCount E s j := by
  simp [kindCount, List.count_cons, add_comm]

theorem lineOf_le (E : Fin 3) (v : Mom) : lineOf E v ≤ 13 := by
  by_cases h : lineOf E v = 13
  · exact h.le
  · obtain ⟨i, h1, -⟩ := lineOf_spec h
    omega

theorem kind_le (E : Fin 3) (z : Factor Mom) : kind E z ≤ 40 := by
  rcases z with (v | q) | v
  · have := lineOf_le E v
    simp only [kind]
    split_ifs <;> omega
  · simp only [kind]
    split_ifs <;> omega
  · have := lineOf_le E v
    simp only [kind]
    split_ifs <;> omega

theorem tally_eq (E : Fin 3) (s : List (Factor Mom)) :
    tally E s = ∑ j ∈ Finset.range 41, kindCount E s j * 64 ^ j := by
  induction s with
  | nil => simp [tally, kindCount]
  | cons z s ih =>
    have h : kind E z ∈ Finset.range 41 := by
      have := kind_le E z
      simp only [Finset.mem_range]
      omega
    simp only [tally, ih, kindCount_cons, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, h, ite_true]

theorem dig_tally {E : Fin 3} {s : List (Factor Mom)} (h : s.length ≤ 60) {j : ℕ} (hj : j ≤ 40) :
    dig (tally E s) j = kindCount E s j := by
  rw [tally_eq, dig_sum fun j => ?_, ite_eq_left (by omega)]
  have h1 : kindCount E s j ≤ (s.map (kind E)).length := List.count_le_length
  rw [List.length_map] at h1
  omega

/-! ### The counts from the digits -/

theorem line_of_prop {E : Fin 3} {v : Mom} (h : kind E (.prop v) ≠ 40) :
    v = inner ∧ lineOf E v = 11 ∨ ∃ i, v = line E i ∧ lineOf E v = lineNo E i := by
  have key : ∀ E : Fin 3, ∀ c ∈ [27, 24, 9, 1, 3, 17, 26, 15, 18], codeLine E c ≠ 13 →
      6 ≤ codeLine E c → codeLine E c ≠ 11 →
        ∃ i, code (line E i) = (c : ℤ) ∧ small (line E i) ∧ codeLine E c = lineNo E i := by
    decide +kernel
  have key' : small inner ∧ code inner = -9 := by decide +kernel
  simp only [kind] at h
  split_ifs at h with h0
  · obtain ⟨h1, h2, h3⟩ := h0
    have hs : small v := by
      by_contra hs
      simp [lineOf, hs] at h2
    have h4 : lineOf E v = codeLine E (code v).natAbs := by simp [lineOf, hs]
    rcases h3 with h3 | ⟨h3, h5⟩
    · refine .inl ⟨eq_of_code hs key'.1 (h3.trans key'.2.symm), ?_⟩
      rw [h4, h3]
      rfl
    · refine .inr ?_
      rw [h4] at h1 h2 h5
      have h6 : (code v).natAbs ∈ [27, 24, 9, 1, 3, 17, 26, 15, 18] := by
        by_contra h6
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h6
        simp [codeLine, h6] at h2
      obtain ⟨i, h7, h8, h9⟩ := key E _ h6 h2 h1 h5
      refine ⟨i, eq_of_code hs h8 ?_, h4.trans h9⟩
      rw [h7]
      omega
  · exact absurd rfl h

section Counts

variable {E : Fin 3} {s : List (Factor Mom)}

theorem slotCount_eq (hs : ∀ z ∈ s, kind E z ≠ 40) {h : ℕ} (hh : h ≤ 11) :
    slotCount E s h = kindCount E s h + kindCount E s (20 + h) := by
  induction s with
  | nil => simp [slotCount, kindCount]
  | cons z s ih =>
    have h1 := hs z (by simp)
    have h2 : slotCount E (z :: s) h = (if slot E z = h then 1 else 0) + slotCount E s h := by
      simp [slotCount, List.count_cons, add_comm]
    rw [h2, kindCount_cons, kindCount_cons, ih fun y hy => hs y (by simp [hy])]
    have h3 : (if slot E z = h then 1 else 0) =
        (if kind E z = h then 1 else 0) + if kind E z = 20 + h then 1 else 0 := by
      rcases z with (v | q) | v
      · have h4 := lineOf_le E v
        by_cases h5 : v = ext
        · subst h5
          simp [slot, kind, show code ext = 81 from rfl]
          omega
        · simp only [slot, kind, h5, ite_false] at h1 ⊢
          split_ifs at h1 ⊢ <;> omega
      · by_cases h5 : q < 4
        · have e1 : ¬ 12 = h := by omega
          have e2 : ¬ 14 + q = h := by omega
          have e3 : ¬ 14 + q = 20 + h := by omega
          simp [slot, kind, h5, e1, e2, e3]
        · simp [kind, h5] at h1
      · simp only [slot, kind] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
    omega

theorem countF_eq (hs : ∀ z ∈ s, kind E z ≠ 40) (q : ℕ) :
    countF q s = if q < 4 then kindCount E s (14 + q) else 0 := by
  induction s with
  | nil => simp [countF, kindCount]
  | cons z s ih =>
    have h1 := hs z (by simp)
    have h2 := ih fun y hy => hs y (by simp [hy])
    rw [kindCount_cons]
    rcases z with (v | r) | v
    · have h3 : countF q (.site (.vec v) :: s) = countF q s := by simp [countF]
      have h4 : lineOf E v = 13 ∨ lineOf E v ≤ 11 := by
        by_cases h : lineOf E v = 13
        · exact .inl h
        · obtain ⟨i, hi, -⟩ := lineOf_spec h
          omega
      rw [h3, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · have h3 : countF q (.site (.idx r) :: s) = (if r = q then 1 else 0) + countF q s := by
        simp [countF, List.countP_cons, add_comm]
      rw [h3, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · have h3 : countF q (.prop v :: s) = countF q s := by simp [countF]
      rw [h3, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega

theorem inner_count (hs : ∀ z ∈ s, kind E z ≠ 40) :
    propCount (fun v => decide (v = inner)) s = kindCount E s 31 := by
  have key : ∀ (E : Fin 3) i, line E i ≠ inner ∧ lineNo E i ≠ 11 := by decide +kernel
  induction s with
  | nil => simp [propCount, kindCount]
  | cons z s ih =>
    have h1 := hs z (by simp)
    have h2 := ih fun y hy => hs y (by simp [hy])
    rw [kindCount_cons]
    rcases z with (v | r) | v
    · have h4 := lineOf_le E v
      rw [propCount, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · rw [propCount, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · rw [propCount, h2]
      have h5 : kind E (.prop v) = 20 + lineOf E v := by
        simp only [kind] at h1 ⊢
        split_ifs at h1 ⊢ <;> first | rfl | exact absurd rfl h1
      rcases line_of_prop h1 with ⟨h3, h4⟩ | ⟨i, h3, h4⟩
      · rw [h5, h4]
        simp [h3]
      · have h6 := key E i
        have h7 : ¬ 20 + lineNo E i = 31 := by have := h6.2; omega
        rw [h5, h4]
        simp [h3, h6.1, h7]

theorem loopPower_eq_kindCount (hs : ∀ z ∈ s, kind E z ≠ 40) {h : ℕ} (h6 : 6 ≤ h) (h10 : h ≤ 10) :
    loopPower E s h = kindCount E s (20 + h) := by
  have key : ∀ (E : Fin 3) (j : Fin 5) (k : Fin 5), (∑ i, if lineNo E i = 6 + k then
      (if line E j = line E i then 1 else 0) else 0) = if lineNo E j = 6 + k then 1 else 0 := by
    decide +kernel
  have key' : ∀ (E : Fin 3) i, inner ≠ line E i := by decide +kernel
  induction s with
  | nil => simp [loopPower, propCount, kindCount]
  | cons z s ih =>
    have h1 := hs z (by simp)
    have h2 := ih fun y hy => hs y (by simp [hy])
    rw [kindCount_cons]
    rcases z with (v | r) | v
    · have h4 : lineOf E v ≤ 13 := lineOf_le E v
      rw [show loopPower E (.site (.vec v) :: s) h = loopPower E s h from rfl, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · rw [show loopPower E (.site (.idx r) :: s) h = loopPower E s h from rfl, h2]
      simp only [kind] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · have h5 : kind E (.prop v) = 20 + lineOf E v := by
        simp only [kind] at h1 ⊢
        split_ifs at h1 ⊢ <;> first | rfl | exact absurd rfl h1
      have h7 : loopPower E (.prop v :: s) h = (∑ i, if lineNo E i = h then
          (if v = line E i then 1 else 0) else 0) + loopPower E s h := by
        simp only [loopPower, propCount, decide_eq_true_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
      rw [h7, h2, h5]
      congr 1
      rcases line_of_prop h1 with ⟨h3, h4⟩ | ⟨i, h3, h4⟩
      · rw [h4, h3]
        simp [key']
        omega
      · obtain ⟨k, rfl⟩ : ∃ k : Fin 5, h = 6 + k := ⟨⟨h - 6, by omega⟩, by simp; omega⟩
        rw [h4, h3, key E i k]
        simp

end Counts

/-! ### The check -/

/-- The numbers of the entries of `loopPows`, with the powers as digits in base `16`. -/
def loopCodes (E : Fin 3) : List ℕ := match E with
  | 0 =>
    [2297872, 2236432, 2174992, 1249552, 1188112, 1126672, 2294017, 2232577, 2171137, 2232337,
     2170897, 1184017, 1122577, 135697, 74257, 70417, 1183777, 1122337, 135457, 74017, 70177,
     69937, 2228482, 2167042, 2166802, 1118482, 70162, 1118242, 69922, 69682, 2162947]
  | 1 =>
    [2294017, 1249537, 2232337, 2228497, 1184017, 139537, 78097, 1180177, 135697, 74257, 70417,
     2166817, 2162977, 1118497, 74017, 1114657, 70177, 66337, 2101297, 2228482, 1184002, 2166802,
     2162962, 1118482, 74002, 1114642, 70162, 2101282, 2162947, 1118467, 2101267]
  | 2 =>
    [2297872, 2236432, 2174992, 2294017, 2232577, 2171137, 1184257, 1122817, 74497, 2232337,
     2170897, 1245457, 1184017, 1122577, 135697, 74257, 70417, 135457, 74017, 70177, 69937,
     2228482, 2167042, 1118722, 2166802, 1179922, 1118482, 70162, 69922, 2162947, 1114387]

/-- The numbers of the entries of `massPows`. -/
def massCodes : List ℕ :=
  [6557697, 6496257, 6434817, 6373377, 6492162, 6430722, 6369282, 6426627, 6365187, 6361092]

/-- The number of six powers. -/
def enc (u : Fin 6 → ℕ) : ℕ :=
  u 0 + 16 * (u 1 + 16 * (u 2 + 16 * (u 3 + 16 * (u 4 + 16 * u 5))))

theorem enc_loop (E : Fin 3) : (loopPows E).map enc = loopCodes E := by
  revert E
  decide +kernel

theorem enc_mass : massPows.map enc = massCodes := by decide +kernel

theorem loopPows_lt : ∀ E, ∀ u ∈ loopPows E, ∀ i, u i < 16 := by decide +kernel

theorem massPows_lt : ∀ u ∈ massPows, ∀ i, u i < 16 := by decide +kernel

theorem enc_inj {u v : Fin 6 → ℕ} (hu : ∀ i, u i < 16) (hv : ∀ i, v i < 16) (h : enc u = enc v) :
    u = v := by
  have key {a b x y : ℕ} (ha : a < 16) (hb : b < 16) (h : a + 16 * x = b + 16 * y) :
      a = b ∧ x = y := by omega
  unfold enc at h
  obtain ⟨h0, h⟩ := key (hu 0) (hv 0) h
  obtain ⟨h1, h⟩ := key (hu 1) (hv 1) h
  obtain ⟨h2, h⟩ := key (hu 2) (hv 2) h
  obtain ⟨h3, h⟩ := key (hu 3) (hv 3) h
  obtain ⟨h4, h5⟩ := key (hu 4) (hv 4) h
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

theorem mem_of_enc {L : List (Fin 6 → ℕ)} (hL : ∀ v ∈ L, ∀ i, v i < 16) {u : Fin 6 → ℕ}
    (hu : ∀ i, u i < 16) (h : enc u ∈ L.map enc) : u ∈ L := by
  obtain ⟨v, hv, h1⟩ := List.mem_map.1 h
  exact enc_inj (hL v hv) hu h1 ▸ hv

/-- The power of the line `6 + i` in a product with the number `T`. The additional line `11` has the
power with which the inner photon occurs in the loop, or `3` for a mass insertion. -/
def powNum (ph : Bool) (T : ℕ) (i : Fin 6) : ℕ :=
  if i.val < 5 then dig T (26 + i) else if ph then dig T 31 else 3

/-- The power that is left after the numerators. -/
def leftNum (ph : Bool) (T : ℕ) (i : Fin 6) : ℕ :=
  2 * powNum ph T i - (dig T (6 + i) + dig T (26 + i))

/-- **The check of a product with the number `T`.** -/
def fitsNum (E : Fin 3) (w : Fin 27) (ph : Bool) (T : ℕ) : Bool :=
  dig T 40 == 0 && (dig T 14 == 0 || dig T 14 == 2) && (dig T 15 == 0 || dig T 15 == 2) &&
    (dig T 16 == 0 || dig T 16 == 2) && (dig T 17 == 0 || dig T 17 == 2) &&
    (ph || (E == 0 && dig T 31 == 0)) &&
    decide (∀ i : Fin 6, dig T (6 + i) + dig T (26 + i) ≤ 2 * powNum ph T i ∧
      leftNum ph T i < 16) &&
    (if ph then loopCodes E else massCodes).contains (enc (leftNum ph T)) &&
    ((electronWords.getD w ([], [])).2).all fun c =>
      decide (outPow E (dig T 0 + dig T 20) (dig T 2 + dig T 22) c.2 ∈ outerPows E)

/-- The powers of the lines of a product, with or without the photon in the loop. -/
def powersOf (ph : Bool) (E : Fin 3) (s : List (Factor Mom)) : Fin 15 → ℕ :=
  if ph then powersX E s else powersMassX s

theorem powersOf_loop {ph : Bool} {E : Fin 3} {s : List (Factor Mom)} (h60 : s.length ≤ 60)
    (hs : ∀ z ∈ s, kind E z ≠ 40) (hE : ph = false → E = 0) (i : Fin 6) :
    powersOf ph E s (linesX (Fin.natAdd 6 i)) = powNum ph (tally E s) i := by
  have h1 := i.2
  obtain ⟨j, hj, hv⟩ : ∃ j, linesX (Fin.natAdd 6 i) = j ∧ j.val = 6 + i := ⟨_, rfl, rfl⟩
  rw [hj]
  by_cases h5 : i.val < 5
  · have h2 : powNum ph (tally E s) i = kindCount E s (26 + i) := by
      rw [powNum, ite_eq_left h5, dig_tally h60 (by omega)]
    have h3 : loopPower E s (6 + i) = kindCount E s (26 + i) := by
      rw [loopPower_eq_kindCount hs (by omega) (by omega)]
      congr 1
      omega
    cases ph
    · obtain rfl := hE rfl
      rw [h2, ← h3]
      simp [powersOf, powersMassX, hv, show ¬ 6 + i.val = 3 by omega,
        show ¬ 6 + i.val = 11 by omega]
    · rw [h2, ← h3]
      simp [powersOf, powersX, hv, show ¬ 6 + i.val = 11 by omega]
  · have h6 : 6 + i.val = 11 := by omega
    cases ph
    · simp [powersOf, powersMassX, hv, h6, powNum, h5]
    · simp only [powersOf, powersX, hv, h6, powNum, h5, ite_true, ite_false]
      rw [dig_tally h60 (by omega), ← inner_count hs]
      simp

/-- **The check gives the conditions.** -/
theorem fit_of_check {E : Fin 3} {w : Fin 27} {ph : Bool} {s : List (Factor Mom)}
    (h60 : s.length ≤ 60) (h : fitsNum E w ph (tally E s) = true) :
    Fit E w ph (powersOf ph E s) s := by
  simp only [fitsNum, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, c0⟩, c1⟩, c2⟩, c3⟩, hp⟩, h1⟩, h2⟩, h3⟩ := h
  have d {j : ℕ} (hj : j ≤ 40) : dig (tally E s) j = kindCount E s j := dig_tally h60 hj
  have hs : ∀ z ∈ s, kind E z ≠ 40 := by
    intro z hz h4
    rw [d le_rfl, kindCount, List.count_eq_zero] at h0
    exact h0 (h4 ▸ List.mem_map_of_mem hz)
  have hE : ph = false → E = 0 := fun h4 => by
    rcases hp with hp | hp
    · simp [h4] at hp
    · exact hp.1
  have hpw := powersOf_loop h60 hs hE
  have hsl (i : Fin 6) : slotCount E s (6 + i) =
      dig (tally E s) (6 + i) + dig (tally E s) (26 + i) := by
    rw [slotCount_eq hs (by omega), d (by omega), d (by omega)]
    congr 2
    omega
  have hle : leftPow E (powersOf ph E s) s = leftNum ph (tally E s) := by
    funext i
    rw [leftPow, hpw, hsl, leftNum]
  refine ⟨h60, fun z hz h4 => ?_, fun q => ?_, ?_, fun i => ?_, ?_, fun c hc => ?_⟩
  · refine hs z hz ?_
    rcases z with (v | q) | v
    · by_cases h5 : v = ext
      · simp [slot, h5] at h4
      · simp only [slot, h5, ite_false] at h4
        simp [kind, h4, h5]
    · simp [slot] at h4
    · simp only [slot] at h4
      split_ifs at h4 with h5
      · simp [kind, h4]
      · simp [kind, h5]
  · rw [countF_eq hs]
    split_ifs with h4
    · rw [← d (by omega)]
      interval_cases q <;> assumption
    · exact .inl rfl
  · cases ph <;> simp [powersOf, powersX, powersMassX]
  · rw [hpw, hsl]
    exact (h1 i).1
  · rw [hle]
    cases ph
    · obtain rfl := hE rfl
      exact mem_of_enc massPows_lt (fun i => (h1 i).2) (enc_mass ▸ h2)
    · exact mem_of_enc (loopPows_lt E) (fun i => (h1 i).2) (enc_loop E ▸ h2)
  · have h4 := h3 c hc
    rwa [d (by omega), d (by omega), d (by omega), d (by omega), ← slotCount_eq hs (by omega),
      ← slotCount_eq hs (by omega)] at h4

/-- The check of a product. -/
def checkOne (E : Fin 3) (w : Fin 27) (ph : Bool) (s : List (Factor Mom)) : Bool :=
  Nat.ble s.length 60 && fitsNum E w ph (tally E s)

/-- The check of the products of the subtracted loop. -/
def subCheck (E : Fin 3) (w : Fin 27) : Bool :=
  decide (∀ v : Bool, ∀ a b : Fin 5, ∀ c : Bool, a ≤ b →
    ((subWords E w ⟨v, a, b, c⟩).all fun t => checkOne E w true t.2) = true)

/-- The check of the loop with a mass insertion. -/
def massCheck (w : Fin 27) : Bool :=
  decide (∀ a b : Fin 3, ∀ i : Fin 5, ∀ c : Bool, a ≤ b →
    checkOne 0 w false (massWord w ⟨a, b, i, c⟩) = true)

theorem fit_of_checkOne {E : Fin 3} {w : Fin 27} {ph : Bool} {s : List (Factor Mom)}
    (h : checkOne E w ph s = true) : Fit E w ph (powersOf ph E s) s := by
  rw [checkOne, Bool.and_eq_true] at h
  exact fit_of_check (Nat.le_of_ble_eq_true h.1) h.2

end QED.FourLoop.LoopB.Link

end
