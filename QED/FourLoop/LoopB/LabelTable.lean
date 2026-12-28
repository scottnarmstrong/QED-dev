/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopB.LabelConv
public import QED.FourLoop.Passage.RowStored

/-!
# Tables of labels and of their decay

The functions of a system are single labels, given by a list. The exponents of their decay for
`x → ∞` are fractions `p / q`; an entry of a table of exponents is `(κ, p, q)`.

* `labelsOk`, `labelsOk_of_blocks`: the test that the labels are accepted by the reduction and
  converge at `d = 4`, also in blocks;
* `Decays`: all exponents of a table are proved; `Decays.of_list` from certificates,
  `Decays.of_bound` from bounds, `Decays.of_allIn` from tables in another order;
* `Decays.at'`: **the decay of the function `i`**, in the form that the row needs.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumberB

open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.DimReg.GaussCert (PowerCert)
open QED.FourLoop.LoopB.Families (certOk redSum theta_eq seedsOk convLab)

noncomputable section

/-! ### The labels -/

/-- The label `i` of a list. -/
def nth (T : List ℕ) (i : ℕ) : ℕ := T.getD i 0

/-- The labels are accepted by the reduction, and they pass the test `u`. -/
def labelsOk (u : ℕ → Bool) (T : List ℕ) : Bool := T.all fun κ => seedsOk (one κ) && u κ

/-- **The test in blocks** of `n` labels, if the test of one label takes the kernel long. -/
theorem labelsOk_of_blocks {u : ℕ → Bool} {T : List ℕ} {n m : ℕ} (hn : 0 < n)
    (hT : T.length ≤ n * m)
    (h : ∀ i < m, labelsOk u ((T.drop (n * i)).take n) = true) : labelsOk u T = true := by
  refine List.all_eq_true.2 fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  have h1 : i / n < m := Nat.div_lt_of_lt_mul (hi.trans_le hT)
  have h2 := Nat.div_add_mod i n
  have h3 := Nat.mod_lt i hn
  refine List.all_eq_true.1 (h _ h1) _ (List.mem_iff_getElem.2 ⟨i % n, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop, h2]

/-- **The label `i`** is accepted by the reduction, and it converges, if `u` accepts only labels
which converge. -/
theorem labelsOk_nth {u : ℕ → Bool} (hu : ∀ κ, u κ = true → convLab κ = true) {T : List ℕ}
    (h : labelsOk u T = true) {i : ℕ} (hi : i < T.length) :
    seedsOk (one (nth T i)) = true ∧ convLab (nth T i) = true := by
  rw [nth, List.getD_eq_getElem _ _ hi]
  have h1 := List.all_eq_true.1 h _ (List.getElem_mem hi)
  rw [Bool.and_eq_true] at h1
  exact ⟨h1.1, hu _ h1.2⟩

/-! ### The decay -/

/-- All exponents of a table are proved. -/
def Decays (T : List (ℕ × ℕ × ℕ)) : Prop := ∀ u ∈ T, DecayBy u.1 (u.2.1 / u.2.2)

theorem Decays.append {T T' : List (ℕ × ℕ × ℕ)} (h : Decays T) (h' : Decays T') :
    Decays (T ++ T') := List.forall_mem_append.2 ⟨h, h'⟩

/-- One exponent. -/
theorem Decays.single {κ p q : ℕ} (h : DecayBy κ (p / q)) : Decays [(κ, p, q)] := by
  intro u hu
  obtain rfl := List.mem_singleton.1 hu
  exact h

/-- Each exponent of `T` is at most that of a certificate in the list `l`. -/
def decaysIn (l : List PowerCert) (T : List (ℕ × ℕ × ℕ)) : Bool :=
  T.all fun u => l.any fun e => Nat.beq e.key u.1 &&
    (Nat.ble (u.2.1 * e.den) (u.2.2 * redSum e) && (Nat.blt 0 u.2.2 && Nat.blt 0 e.den))

/-- **Exponents from certificates.** -/
theorem Decays.of_list {l : List PowerCert} {T : List (ℕ × ℕ × ℕ)}
    (h : l.all certOk = true) (hT : decaysIn l T = true) : Decays T := by
  intro u hu
  obtain ⟨e, he, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 hT u hu)
  simp only [Bool.and_eq_true] at h1
  obtain ⟨h1, h2, h3, h4⟩ := h1
  have h2 : ((u.2.1 * e.den : ℕ) : ℝ) ≤ (u.2.2 * redSum e : ℕ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true h2)
  have h3 : (0 : ℝ) < u.2.2 := Nat.cast_pos.2 (by simpa using h3)
  have h4 : (0 : ℝ) < e.den := Nat.cast_pos.2 (by simpa using h4)
  refine .cert (List.all_eq_true.1 h e he) (Nat.eq_of_beq_eq_true h1) ?_
  rw [theta_eq, div_le_div_iff₀ h3 h4]
  push_cast at h2
  linarith

/-- **An exponent from the bound** `B * x ^ (-pw)`. -/
theorem Decays.of_bound {κ p q pw : ℕ} {B : ℝ} (h : BoundBy κ B pw)
    (hp : (Nat.ble p (q * pw) && Nat.blt 0 q) = true) : Decays [(κ, p, q)] := by
  rw [Bool.and_eq_true] at hp
  have h3 : (0 : ℝ) < q := Nat.cast_pos.2 (by simpa using hp.2)
  refine .single (.bound h ((div_le_iff₀ h3).2 ?_))
  rw [mul_comm]
  exact_mod_cast Nat.le_of_ble_eq_true hp.1

/-- All entries of `T` occur in `l`. -/
def allIn (T l : List (ℕ × ℕ × ℕ)) : Bool :=
  T.all fun u => l.any fun v => Nat.beq u.1 v.1 && (Nat.beq u.2.1 v.2.1 && Nat.beq u.2.2 v.2.2)

/-- **A table in another order.** -/
theorem Decays.of_allIn {T l : List (ℕ × ℕ × ℕ)} (hl : Decays l) (h : allIn T l = true) :
    Decays T := fun u hu => by
  obtain ⟨v, hv, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 h u hu)
  simp only [Bool.and_eq_true] at h1
  have h2 : u = v := Prod.ext (Nat.eq_of_beq_eq_true h1.1)
    (Prod.ext (Nat.eq_of_beq_eq_true h1.2.1) (Nat.eq_of_beq_eq_true h1.2.2))
  exact h2 ▸ hl v hv

theorem at'_map (T : List (ℕ × ℕ × ℕ)) {i : ℕ} (h : i < T.length) :
    Leg.at' (0, 1) (T.map Prod.snd) i = T[i].2 := by
  induction T generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons r T ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

/-- **The decay of the function `i`**, for a table in the order of the labels. -/
theorem Decays.at' {T : List (ℕ × ℕ × ℕ)} (h : Decays T) {l : List ℕ}
    (hl : T.map Prod.fst = l) {i : ℕ} (hi : i < l.length) :
    DecayBy (nth l i) ((Leg.Stored.decOf (T.map Prod.snd) i 0).1 /
      (Leg.Stored.decOf (T.map Prod.snd) i 0).2) := by
  subst hl
  have h1 : i < T.length := by simpa using hi
  rw [Leg.Stored.decOf, at'_map T h1, nth, List.getD_eq_getElem _ _ hi, List.getElem_map]
  exact h _ (List.getElem_mem h1)

/-- The denominators are positive. -/
theorem decOf_pos {T : List (ℕ × ℕ × ℕ)} (h : (T.all fun u => Nat.blt 0 u.2.2) = true) {i : ℕ}
    (hi : i < T.length) : 0 < (Leg.Stored.decOf (T.map Prod.snd) i 0).2 := by
  rw [Leg.Stored.decOf, at'_map T hi]
  simpa using List.all_eq_true.1 h _ (List.getElem_mem hi)

end

end QED.FourLoop.LoopB.NumberB
