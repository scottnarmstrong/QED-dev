/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanArith
public import QED.Algebra.RatCert.MeanRow
public import QED.Algebra.RatCert.MeanWalk
import Mathlib.Tactic.LinearCombination

/-!
# The meaning of a relation: an accepted row is true

`checkSource_sound`: a row that passes the test holds for the values `F` of the labels, if the
relations, the changes of the momenta and the zero sectors are true for `F`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open QED.Algebra.RowCert (ev)

/-- Positive parts of two lists of contributions together. -/
theorem Contributions.p_append (L L' : Contributions) : Contributions.p (L ++ L') = L.p + L'.p := by
    simp [Contributions.p]
/-- Negative parts of two lists of contributions together. -/
theorem Contributions.n_append (L L' : Contributions) : Contributions.n (L ++ L') = L.n + L'.n := by
    simp [Contributions.n]
/-- The values of two lists of contributions together. -/
theorem Contributions.val_append (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (L L' : Contributions) :
    Contributions.val F z e K (L ++ L') = L.val F z e K + L'.val F z e K := by
        simp [Contributions.val]
/-- The bounds of two lists of contributions add. -/
theorem Contributions.Ok.append {L L' : Contributions} {S S' : ℕ} (h : L.Ok S) (h' : L'.Ok S') :
    Contributions.Ok (L ++ L') (S + S') := by
  refine ⟨fun u hu => (List.mem_append.1 hu).elim (h.1 u) (h'.1 u), ?_⟩
  rw [List.map_append, List.sum_append]
  exact Nat.add_le_add h.2 h'.2

/-- `al` times the contributions, as positive or as negative parts. -/
def Contributions.sc (al : ℕ) (b : Bool) (L : Contributions) : Contributions :=
  List.map (fun u => (u.1, cond b (al * u.2.1) 0, cond b 0 (al * u.2.1), al * u.2.2.2)) L

/-- `atPlace` as a multiplication. -/
theorem atPlace_eq (x i : ℕ) : atPlace x i = x * 2 ^ (640 * i) := Nat.shiftLeft_eq _ _

/-- The bounds of scaled contributions. -/
theorem Contributions.sc_sum (al : ℕ) (b : Bool) (L : Contributions) : (L.sc al b).p = cond b
    (al * L.p) 0 ∧
    (L.sc al b).n = cond b 0 (al * L.p) := by
  have h0 (f : ℕ × ℕ × ℕ × ℕ → ℕ) (hf : ∀ u, f u = 0) : (List.map f L).sum = 0 := by
      simp [funext hf]
  have h1 : (List.map (fun u => al * u.2.1 * 2 ^ (640 * u.1)) L).sum = al * L.p := by
    rw [Contributions.p, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun u _ => by rw [atPlace_eq, mul_assoc])
  rw [Contributions.p, Contributions.n, Contributions.sc, List.map_map, List.map_map]
  cases b
  · exact ⟨h0 _ fun u => (atPlace_eq _ _).trans (Nat.zero_mul _),
      (congrArg _ (List.map_congr_left fun u _ => atPlace_eq _ _)).trans h1⟩
  · exact ⟨(congrArg _ (List.map_congr_left fun u _ => atPlace_eq _ _)).trans h1,
      h0 _ fun u => (atPlace_eq _ _).trans (Nat.zero_mul _)⟩

/-- Scaled contributions are small. -/
theorem Contributions.sc_ok (A : FieldArithmetic) {al : ℕ} (hal : al ≤ 255) (b : Bool)
    {L : Contributions} {S : ℕ} (h : L.Ok S) (hS : S ≤ 65535) :
    (L.sc al b).Ok (al * S) := by
  have h2 : (L.sc al b |>.map fun u => u.2.2.2).sum = al * (L.map fun u => u.2.2.2).sum := by
    rw [Contributions.sc, List.map_map, ← List.sum_map_mul_left]
    rfl
  refine ⟨fun u hu => ?_, h2 ▸ Nat.mul_le_mul_left _ h.2⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  have h3 : v.2.2.2 ≤ S := (List.single_le_sum (by simp) _ (List.mem_map_of_mem hv)).trans h.2
  have h4 : al * v.2.2.2 < 2 ^ 40 := (Nat.mul_le_mul hal (h3.trans hS)).trans_lt (by norm_num)
  have h5 := (A.mul 0 0 al _ _ _ (h.1 v hv).1 h4).1
  have h6 : SmallFields 0 (al * v.2.2.2) 7 := A.mono _ _ _ _ _ (A.zero 0 0).1 (Nat.zero_le _)
      (Nat.zero_le _)
  cases b
  exacts [⟨h6, h5⟩, ⟨h5, h6⟩]

/-- The value of scaled contributions. -/
theorem Contributions.sc_val (A : FieldArithmetic) (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) {al : ℕ}
    (hal : al ≤ 255) (b : Bool) {L : Contributions} {S : ℕ}
    (h : L.Ok S) (hS : S ≤ 65535) (h0 : ∀ u ∈ L, u.2.2.1 = 0) :
    (L.sc al b).val F z e K = cond b 1 (-1) * al * L.val F z e K := by
  rw [Contributions.val, Contributions.val, Contributions.sc, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun v hv => ?_)
  have h3 : v.2.2.2 ≤ S := (List.single_le_sum (by simp) _ (List.mem_map_of_mem hv)).trans h.2
  have h4 : al * v.2.2.2 < 2 ^ 40 := (Nat.mul_le_mul hal (h3.trans hS)).trans_lt (by norm_num)
  have h5 := (A.mul z e al _ _ _ (h.1 v hv).1 h4).2.2
  simp only [Function.comp_apply]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, h5, h0 v hv, (A.zero z e).2] <;> ring

/-- The theorem from the rules for coefficients, the terms of a row and the terms of a relation. -/
theorem checkSourceSound_of (A : FieldArithmetic) (R : RowSound) (W : WalkSound) :
    CheckSourceSound := by
  intro F z e T M Z hT hM hZ m h
  obtain ⟨⟨p, n, g⟩, t, x, h', K, ps, ns, al, be, sw⟩ := m
  have h1 : lazyAnd (lazyAnd (validSeed x) (lazyAnd (Nat.ble 1 al) (lazyAnd (Nat.ble al 255)
      (Nat.ble be 15))))
    (lazyAnd (Nat.ble (termNorm p + termNorm n) 65535) (rowSum K p ps 0 fun a => rowSum K n ns 0
        fun b =>
      lazyAnd (Nat.beq (Nat.shiftRight x 56) (T t).h) (walk M Z K x be (T t).t h' 0 0 (compareSides
          al a b sw)))) = true := h
  simp only [lazyAnd_eq, Bool.and_eq_true] at h1
  obtain ⟨⟨hx, a1, a2, a3⟩, a4, h2⟩ := h1
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  replace a3 := Nat.le_of_ble_eq_true a3
  replace a4 := Nat.le_of_ble_eq_true a4
  obtain ⟨Lp, p1, twoPow, p3, p4⟩ := R F z e K p ps 0 _ (by omega) h2
  obtain ⟨PlainLanes, n1, n2, n3, n4⟩ := R F z e K n ns 0 _ (by omega) p3
  simp only [Bool.and_eq_true] at n3
  obtain ⟨b1, b2⟩ := n3
  have hh : x / 2 ^ 56 = (T t).h := by
    have := Nat.eq_of_beq_eq_true b1
    rwa [show Nat.shiftRight x 56 = x / 2 ^ 56 from Nat.shiftRight_eq_div_pow _ _] at this
  obtain ⟨L, l1, l2, l3⟩ := W F z e M Z hM hZ K x be (T t).t h' 0 0 _ a3 (hT t).small
    (hT t).budget ((hT t).good x hx hh) b2
  rw [(hT t).val x hx hh, mul_zero] at l3
  have key : Lp.val F z e K - PlainLanes.val F z e K = 0 := by
    have hal : (al : ℂ) ≠ 0 := by exact_mod_cast (by omega : al ≠ 0)
    have hS : 15 * 2500 * 300 ^ 3 + al * termNorm n + al * termNorm p < 2 ^ 40 := by
      have := Nat.mul_le_mul a2 a4
      rw [Nat.mul_add] at this
      omega
    cases sw with
    | false =>
      have e1 : (0 + L.p) + al * (0 + PlainLanes.p) = (0 + L.n) + al * (0 + Lp.p) :=
          Nat.eq_of_beq_eq_true l2
      have h3 := A.bal F z e K (L ++ PlainLanes.sc al true ++ Lp.sc al false) _
        ((l1.append (Contributions.sc_ok A a2 true n1 (by omega))).append (Contributions.sc_ok A a2
            false p1 (by omega))) hS (by
          rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add] at e1
          simp only [Contributions.p_append, Contributions.n_append, (Contributions.sc_sum _ _ _).1,
              (Contributions.sc_sum _ _ _).2, Bool.cond_true, Bool.cond_false]
          omega)
      rw [Contributions.val_append, Contributions.val_append, l3, Contributions.sc_val A F z e K a2
          true n1 (by omega) n2,
        Contributions.sc_val A F z e K a2 false p1 (by omega) twoPow] at h3
      simp only [Bool.cond_true, Bool.cond_false] at h3
      refine (mul_eq_zero.1 ?_).resolve_left hal
      linear_combination -h3
    | true =>
      have e1 : (0 + L.n) + al * (0 + PlainLanes.p) = (0 + L.p) + al * (0 + Lp.p) :=
          Nat.eq_of_beq_eq_true l2
      have h3 := A.bal F z e K (L ++ PlainLanes.sc al false ++ Lp.sc al true) _
        ((l1.append (Contributions.sc_ok A a2 false n1 (by omega))).append (Contributions.sc_ok A a2
            true p1 (by omega))) hS (by
          rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add] at e1
          simp only [Contributions.p_append, Contributions.n_append, (Contributions.sc_sum _ _ _).1,
              (Contributions.sc_sum _ _ _).2, Bool.cond_true, Bool.cond_false]
          omega)
      rw [Contributions.val_append, Contributions.val_append, l3, Contributions.sc_val A F z e K a2
          false n1 (by omega) n2,
        Contributions.sc_val A F z e K a2 true p1 (by omega) twoPow] at h3
      simp only [Bool.cond_true, Bool.cond_false] at h3
      refine (mul_eq_zero.1 ?_).resolve_left hal
      linear_combination h3
  rw [p4, n4] at key
  change ((Relation.list ⟨p, n, g⟩).map _).sum = 0
  rw [Relation.list, List.map_append, List.sum_append, List.map_map, List.map_map, ← key,
      sub_eq_add_neg,
    ← neg_one_mul (List.sum _), ← List.sum_map_mul_left]
  congr 2 <;> refine List.map_congr_left fun u _ => ?_ <;> simp

/-- **An accepted row is true.** -/
theorem checkSource_sound : CheckSourceSound := checkSourceSound_of fieldArithmetic
    (rowSound fieldArithmetic) (walkSound fieldArithmetic)

end QED.Algebra.RatCert.Replay

end
