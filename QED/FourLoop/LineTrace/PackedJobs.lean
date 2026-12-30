/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedFactors

/-! # The contributions of a block as a list of jobs

A job is a sign and a number `T`: the lanes of the block with this sign, and `T` is added to their
keys.

* `cjobs`, `sjobs`, `mjobs`: the jobs of `copies`, `sweep` and `moves`, as pure functions;
* `Rep`: an array consists of the lanes of a list of jobs;
* `moves_spec`: **the array of `moves` consists of the lanes of its jobs.** -/

@[expose] public section

open Finset QED.FourLoop.LineTrace.Packed

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (NL DL Tab KN)

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E

/-- The sign and what is added to the key. -/
abbrev Job := Bool × ℕ

/-- The jobs of a list of changes; `a` is the part that comes from the head. -/
def cjobs (a : ℕ) (b : Bool) : DL → List Job → List Job
  | .nil, J => J
  | .up d tl, J => cjobs a b tl ((b, a + d / 2 ^ PackedTest.V) :: J)
  | .dn d tl, J => cjobs a b tl ((b, a - d / 2 ^ PackedTest.V) :: J)

/-- The jobs of a table. -/
def sjobs (a c : ℕ) (nw : Bool) : Tab → Bool → List Job → List Job
  | .nil, _, J => J
  | .cons bt cut new tl, b, J =>
    if c &&& bt = 0 then sjobs a c nw tl b (if nw then cjobs a b new J else J)
    else sjobs a c nw tl (!b) (cjobs a b cut J)

/-- The jobs of a table up to the grade `g`, with the block itself if `one` holds. -/
def mjobs (g gr c : ℕ) (one : Bool) (t : Tab) : List Job :=
  if gr ≤ g + 1 then
    if one = true ∧ gr ≤ g then (true, c * 2 ^ PackedTest.E) :: sjobs (c * 2 ^ PackedTest.E) c
        (Nat.ble (gr + 1) g) t true []
    else sjobs (c * 2 ^ PackedTest.E) c (Nat.ble (gr + 1) g) t true []
  else []

/-- The changes are multiples of `2 ^ V`, and they are not too large. -/
def DLok (a : ℕ) : DL → Prop
  | .nil => True
  | .up d tl => (∃ δ, d = δ * 2 ^ PackedTest.V ∧ δ ≤ 2 ^ (PackedTest.K - 1)) ∧ DLok a tl
  | .dn d tl => (∃ δ, d = δ * 2 ^ PackedTest.V ∧ δ ≤ a) ∧ DLok a tl
def TabOk (a c : ℕ) : Tab → Prop
  | .nil => True
  | .cons bt cut new tl => (c &&& bt ≠ 0 → DLok a cut) ∧ DLok a new ∧ TabOk a c tl

/-- **The array `z` of `m` lanes consists of the lanes of the jobs.** -/
structure Rep (x : Bool → ℕ) (J : List Job) (m z : ℕ) : Prop where
  lt : z < 2 ^ (PackedTest.w * m)
  sum : ∀ {M : Type} [AddCommMonoid M] (G : ℕ → ℕ → M), (∀ k, G k 0 = 0) →
    laneSum (fun l => G (key l) (value l)) z =
      (J.map fun j => laneSum (fun l => G (key l + j.2) (value l)) (x j.1)).sum

/-- What is known about the two arrays of a block. -/
structure Ctx (N n a : ℕ) (x : Bool → ℕ) : Prop where
  hn : n ≤ N
  lt : ∀ b, x b < 2 ^ (PackedTest.w * n)
  room : ∀ b, ∀ i < n, key (lane (x b) i) + a < 2 ^ (PackedTest.K - 1)

theorem two_half : 2 ^ PackedTest.K = 2 ^ (PackedTest.K - 1) + 2 ^ (PackedTest.K - 1) := by
  rw [← two_mul, ← pow_succ', Nat.sub_add_cancel K_pos]

/-- One copy. -/
theorem piece {N n a T : ℕ} {x : Bool → ℕ} (h : Ctx N n a x) (hT : T ≤ a + 2 ^ (PackedTest.K - 1))
    (b : Bool) :
    let y := x b + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (T * 2 ^ PackedTest.V)
    y < 2 ^ (PackedTest.w * n) ∧ ∀ {M : Type} [AddCommMonoid M] (G : ℕ → ℕ → M), (∀ k, G k 0 = 0) →
      laneSum (fun l => G (key l) (value l)) y = laneSum (fun l => G (key l + T) (value l)) (x b) :=
          by
  intro y
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h0 : x b = 0 := by simpa using h.lt b
    have h1 : y = 0 := by
      change x b + (PackedTest.low (PackedTest.len 0) &&& PackedTest.U N) * _ = 0
      rw [h0, low_len]; simp [full]
    rw [h1, h0]
    exact ⟨by positivity, fun G _ => by rw [laneSum_zero, laneSum_zero]⟩
  have hr (i) (hi : i < n) : key (lane (x b) i) + T < 2 ^ PackedTest.K := by
    have := h.room b i hi; rw [two_half]; omega
  have hm := move_up h.hn (h.lt b) hr (by have := hr 0 hpos; omega)
  refine ⟨hm.lt, fun G hG => ?_⟩
  rw [laneSum_eq (by simp only [value_zero, hG]) hm.lt, laneSum_eq (by simp only [value_zero, hG])
      (h.lt b)]
  refine sum_congr rfl fun i hi => ?_
  have h1 := hm.key i (mem_range.mp hi)
  rw [add_zero] at h1
  rw [h1, hm.value]

/-- One more job. -/
theorem Rep.cons {N n a T m z : ℕ} {x : Bool → ℕ} {J : List Job} (h : Ctx N n a x) (hT : T ≤ a +
    2 ^ (PackedTest.K - 1))
    (b : Bool) (hR : Rep x J m z) :
    Rep x ((b, T) :: J) (m + n) (x b + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (T * 2 ^ PackedTest.V) + z <<< PackedTest.len n) := by
  obtain ⟨h1, h2⟩ := piece h hT b
  refine ⟨by rw [add_comm m]; exact append_lt h1 hR.lt, fun G hG => ?_⟩
  rw [laneSum_append (by simp only [value_zero, hG]) h1, h2 G hG, hR.sum G hG, List.map_cons,
      List.sum_cons]

theorem Rep.nil (x : Bool → ℕ) : Rep x [] 0 0 := ⟨by positivity, fun _ _ => laneSum_zero⟩

/-- The result of a function with a continuation: the number of lanes is right, and if the block is
in order, the array consists of the lanes of the jobs. -/
def Gives (N n a : ℕ) (x : Bool → ℕ) (J : List Job) (z : ℕ) : Prop :=
  (J = [] → z = 0) ∧ (Ctx N n a x → Rep x J (n * J.length) z)

theorem Gives.cons {N n a T z : ℕ} {x : Bool → ℕ} {J : List Job} (hT : T ≤ a +
    2 ^ (PackedTest.K - 1)) (b : Bool)
    (hR : Gives N n a x J z) :
    Gives N n a x ((b, T) :: J) (x b + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (T * 2 ^ PackedTest.V) + z <<< PackedTest.len n) :=
  ⟨fun h => absurd h (List.cons_ne_nil _ _), fun h => by
    rw [List.length_cons, Nat.mul_succ]; exact Rep.cons h hT b (hR.2 h)⟩

theorem copies_spec {N n a : ℕ} {x : Bool → ℕ} {b : Bool} {l : DL} (hl : DLok a l) {J : List Job}
    {z : ℕ} {k : KN}
    (h : PackedTest.copies n (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) (x b +
        (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (a * 2 ^ PackedTest.V)) l
      (n * J.length) z k = true) (hR : Gives N n a x J z) :
    ∃ z', k (n * (cjobs a b l J).length) z' = true ∧ Gives N n a x (cjobs a b l J) z' := by
  induction l generalizing J z with
  | nil => exact ⟨z, h, hR⟩
  | up d tl ih =>
    obtain ⟨⟨δ, rfl, hδ⟩, hl⟩ := hl
    have e : δ * 2 ^ PackedTest.V / 2 ^ PackedTest.V = δ := Nat.mul_div_cancel _ (by positivity)
    refine ih hl (J := (b, a + δ * 2 ^ PackedTest.V / 2 ^ PackedTest.V) :: J) ?_
        (by rw [e]; exact hR.cons (by omega) b)
    rw [List.length_cons, Nat.mul_succ, add_mul, mul_add, ← add_assoc]
    exact h
  | dn d tl ih =>
    obtain ⟨⟨δ, rfl, hδ⟩, hl⟩ := hl
    have e : δ * 2 ^ PackedTest.V / 2 ^ PackedTest.V = δ := Nat.mul_div_cancel _ (by positivity)
    refine ih hl (J := (b, a - δ * 2 ^ PackedTest.V / 2 ^ PackedTest.V) :: J) ?_
      (by rw [e]; exact hR.cons ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)) b)
    rw [List.length_cons, Nat.mul_succ, Nat.sub_mul, Nat.mul_sub,
      ← Nat.add_sub_assoc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hδ))]
    exact h

theorem sweep_spec {N n a c : ℕ} {x : Bool → ℕ} {nw : Bool} {t : Tab} (ht : TabOk a c t) {b : Bool}
    {J : List Job}
    {z : ℕ} {k : KN}
    (h : PackedTest.sweep c n (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) nw t (x b +
        (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (a * 2 ^ PackedTest.V))
      (x (!b) + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (a * 2 ^ PackedTest.V))
          (n * J.length) z k = true) (hR : Gives N n a x J z) :
    ∃ z', k (n * (sjobs a c nw t b J).length) z' = true ∧ Gives N n a x (sjobs a c nw t b J) z' :=
        by
  induction t generalizing J z b with
  | nil => exact ⟨z, h, hR⟩
  | cons bt cut new tl ih =>
    obtain ⟨h1, h2, h3⟩ := ht
    rw [sjobs]
    change Nat.rec (motive := fun _ => Bool) _ _ (c &&& bt) = true at h
    generalize c &&& bt = s at h h1 ⊢
    cases s with
    | zero =>
      rw [ite_eq_left rfl]
      cases nw with
      | true =>
        obtain ⟨z', h4, h5⟩ := copies_spec h2 h hR
        exact ih h3 h4 h5
      | false => exact ih h3 h hR
    | succ s =>
      rw [ite_eq_right (Nat.succ_ne_zero s)]
      obtain ⟨z', h4, h5⟩ := copies_spec (h1 (Nat.succ_ne_zero s)) h hR
      exact ih h3 (b := !b) (by rw [Bool.not_not]; exact h4) h5

/-- **The array of `moves` consists of the lanes of its jobs.** -/
theorem moves_spec {N g gr c n : ℕ} {x : Bool → ℕ} {one : Bool} {t : Tab}
    (ht : TabOk (c * 2 ^ PackedTest.E) c t) {k : KN}
    (h : PackedTest.moves N g gr c n (x true) (x false) one t k = true) :
    ∃ z, k (n * (mjobs g gr c one t).length) z = true ∧ Gives N n (c * 2 ^ PackedTest.E) x
        (mjobs g gr c one t) z := by
  have h0 : Gives N n (c * 2 ^ PackedTest.E) x [] 0 := ⟨fun _ => rfl, fun _ => Rep.nil x⟩
  change PackedTest.cif (Nat.ble gr (g + 1))
      (PackedTest.sweep c n (PackedTest.low (PackedTest.len n) &&& PackedTest.U N)
      (Nat.ble (gr + 1) g) t
    (x true + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (c <<< (PackedTest.E + PackedTest.V)))
    (x false + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (c <<< (PackedTest.E + PackedTest.V))) 0 0 fun m z =>
      PackedTest.cif one (PackedTest.cif (Nat.ble gr g)
          (k (m + n) (x true + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
          (c <<< (PackedTest.E + PackedTest.V)) +
        z <<< PackedTest.len n)) (k m z)) (k m z)) (k 0 0) = true at h
  have e0 : c <<< (PackedTest.E + PackedTest.V) = c * 2 ^ PackedTest.E * 2 ^ PackedTest.V := by
    rw [Nat.shiftLeft_eq, pow_add, mul_assoc]
  rw [e0] at h
  rw [mjobs]
  by_cases h1 : gr ≤ g + 1
  · rw [Nat.ble_eq.mpr h1] at h
    obtain ⟨z, h2, h3⟩ := sweep_spec ht (b := true) (J := []) h h0
    rw [ite_eq_left h1]
    cases one with
    | true =>
      by_cases h4 : gr ≤ g
      · rw [ite_eq_left ⟨rfl, h4⟩]
        rw [Nat.ble_eq.mpr h4] at h2
        exact ⟨_, by rw [List.length_cons, Nat.mul_succ]; exact h2, h3.cons (Nat.le_add_right _
            _) true⟩
      · rw [ite_eq_right fun h => h4 h.2]
        rw [show Nat.ble gr g = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h4] at h2
        exact ⟨z, h2, h3⟩
    | false => rw [ite_eq_right fun h => Bool.false_ne_true h.1]; exact ⟨z, h2, h3⟩
  · rw [show Nat.ble gr (g + 1) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h1] at h
    rw [ite_eq_right h1]
    exact ⟨0, h, h0⟩

/-- If the array has at most `N` lanes, then so has the block, unless there is no job. -/
theorem Gives.rep {N n a z : ℕ} {x : Bool → ℕ} {J : List Job} (h : Gives N n a x J z)
    (hN : n * J.length ≤ N)
    (hC : n ≤ N → Ctx N n a x) : Rep x J (n * J.length) z := by
  rcases J with _ | ⟨j, J⟩
  · rw [h.1 rfl]; exact Rep.nil x
  · exact h.2 (hC ((Nat.le_mul_of_pos_right n (Nat.succ_pos _)).trans hN))

end QED.FourLoop.LineTrace.PackedSound
