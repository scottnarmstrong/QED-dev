/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeRow
public import QED.FourLoop.SetFourA.Num.NodeValueHolds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The meaning of the test of a row

`rowTest_sound`: if the test of a row succeeds, the two given numbers bound the sum of the
contributions `shapeTerm` of the shapes of the row, in the form of `NodeChunk.Between`. The
hypothesis `ClosedForm` is the equality of the integrand and its closed form.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeRow
open Eval NodeSpan NodeParts NodeRule NodePiece NodeGrid NodeChunk NodeShape NodeTable NodeValue
  Finset

/-! ### Nodes and weights -/

theorem pick_sound (b : ℕ) : ∀ (l : List Pair) (i : ℕ) (k : ℕ → ℕ → ℕ), pick b l i k ≠ 0 →
    ∃ s w : ℕ, pick b l i k = k s w ∧ 0 < s ∧ s < 2 ^ (b + 1) ∧
      (l.flatMap (Pair.points b))[i]? = some ((s : ℝ) / 2 ^ b - 1, (w : ℝ) / 2 ^ b)
  | [], _, _, h => absurd rfl h
  | p :: l, i, k, h => by
    have hb : (0 : ℝ) < 2 ^ b := by positivity
    have hb' : 0 < 2 ^ b := Nat.two_pow_pos b
    have e : pick b (p :: l) i k = bif Nat.beq p.node 0 then
        bif Nat.beq i 0 then k (Nat.pow 2 b) (Nat.mul 2 p.weight)
        else force (Nat.sub i 1) fun i => pick b l i k
      else bif Nat.beq i 0 then guard (Nat.blt p.node (Nat.pow 2 b)) <|
        k (Nat.add (Nat.pow 2 b) p.node) p.weight
      else bif Nat.beq i 1 then guard (Nat.blt p.node (Nat.pow 2 b)) <|
        k (Nat.sub (Nat.pow 2 b) p.node) p.weight
      else force (Nat.sub i 2) fun i => pick b l i k := rfl
    rw [e] at h ⊢
    simp only [force_eq] at h ⊢
    rw [List.flatMap_cons]
    by_cases h₀ : p.node = 0
    · have e₀ : Pair.points b p = [(0, 2 * (p.weight : ℝ) / 2 ^ b)] := by
        rw [Pair.points, ite_eq_left h₀]
      rw [e₀]
      have t : Nat.beq p.node 0 = true := by rw [h₀]; rfl
      rw [t, Bool.cond_true] at h ⊢
      rcases i with _ | i
      · refine ⟨2 ^ b, 2 * p.weight, rfl, hb', ?_, ?_⟩
        · rw [pow_succ]; omega
        · rw [List.singleton_append, List.getElem?_cons_zero]
          push_cast
          rw [div_self hb.ne', sub_self]
      · obtain ⟨s, w, h₁, h₂, h₃, h₄⟩ := pick_sound b l i k h
        exact ⟨s, w, h₁, h₂, h₃, by rw [List.singleton_append, List.getElem?_cons_succ, h₄]⟩
    · have e₀ : Pair.points b p = [((p.node : ℝ) / 2 ^ b, (p.weight : ℝ) / 2 ^ b),
          (-((p.node : ℝ) / 2 ^ b), (p.weight : ℝ) / 2 ^ b)] := by
        rw [Pair.points, ite_eq_right h₀]
      rw [e₀]
      have t : Nat.beq p.node 0 = false := by
        rw [Bool.eq_false_iff]; exact fun t => h₀ (Nat.eq_of_beq_eq_true t)
      rw [t, Bool.cond_false] at h ⊢
      rcases i with _ | _ | i
      · obtain ⟨h₁, h₂⟩ := guard_ne (b := Nat.blt p.node (Nat.pow 2 b)) h
        have h₃ : p.node < 2 ^ b := Nat.le_of_ble_eq_true h₁
        refine ⟨2 ^ b + p.node, p.weight, h₂, by omega, by rw [pow_succ]; omega, ?_⟩
        rw [List.cons_append, List.getElem?_cons_zero]
        push_cast
        rw [add_div, div_self hb.ne', add_sub_cancel_left]
      · obtain ⟨h₁, h₂⟩ := guard_ne (b := Nat.blt p.node (Nat.pow 2 b)) h
        have h₃ : p.node < 2 ^ b := Nat.le_of_ble_eq_true h₁
        refine ⟨2 ^ b - p.node, p.weight, h₂, by omega, by rw [pow_succ]; omega, ?_⟩
        rw [List.cons_append, List.getElem?_cons_succ, List.cons_append, List.getElem?_cons_zero,
          Nat.cast_sub h₃.le]
        push_cast
        rw [sub_div, div_self hb.ne', sub_sub_cancel_left]
      · obtain ⟨s, w, h₁, h₂, h₃, h₄⟩ := pick_sound b l i k h
        exact ⟨s, w, h₁, h₂, h₃, by
          rw [List.cons_append, List.getElem?_cons_succ, List.cons_append, List.getElem?_cons_succ,
            List.nil_append, h₄]⟩

theorem pickPair_sound : ∀ (l : List Pair) (i : ℕ) (k : ℕ → ℕ → ℕ), pickPair l i k ≠ 0 →
    ∃ p : Pair, pickPair l i k = k p.node p.weight ∧ l[i]? = some p
  | [], _, _, h => absurd rfl h
  | p :: _, 0, _, _ => ⟨p, rfl, rfl⟩
  | p :: l, i + 1, k, h => by
    have e : pickPair (p :: l) (i + 1) k = force i fun i => pickPair l i k := rfl
    rw [e, force_eq] at h ⊢
    exact pickPair_sound l i k h

theorem div_lower (p d : ℕ) : ((p / d : ℕ) : ℝ) ≤ (p : ℝ) / d := Nat.cast_div_le

theorem div_upper (p : ℕ) {d : ℕ} (hd : 0 < d) : (p : ℝ) / d ≤ ((p / d + 1 : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd', ← Nat.cast_mul, Nat.cast_le, mul_comm]
  exact (Nat.lt_mul_div_succ p hd).le

theorem times_holds {P a b : ℕ} {s : Span} {x : ℝ} (h : s.Holds P x) (hb : 0 < b) :
    (times s a b).Holds P (x * a / b) := by
  have hP := Eval.two_pos P
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have e (n : ℕ) : scaled P n * a / b = ((n * a : ℕ) : ℝ) / b / 2 ^ P := by
    rw [scaled, Nat.cast_mul]; field_simp
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.lower ha) hb'.le)
    rw [e]
    exact div_le_div_of_nonneg_right (div_lower _ _) hP.le
  · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.upper ha) hb'.le) ?_
    rw [e]
    exact div_le_div_of_nonneg_right (div_upper _ hb) hP.le

/-- The ratio and its weight. -/
theorem ratioAt_sound (F : ℕ → Rule) (X m N : ℕ) (c : Cell) (i : ℕ)
    (k : Span → Span → ℕ → ℕ → ℕ) (h : ratioAt F X m N c i k ≠ 0) :
    ∃ (r e : Span) (a b : ℕ) (ρ ε : ℝ), ratioAt F X m N c i k = k r e a b ∧ r.Holds X ρ ∧
      e.Holds X ε ∧ 0 < b ∧ ρ ∈ Set.Ioo 0 1 ∧
        (ratioPoints F c).getD i 0 = (ρ, ε * a / b) := by
  unfold ratioAt at h ⊢
  simp only [force_eq] at h ⊢
  obtain ⟨s, w, h₁, h₂, h₃, h₄⟩ := pick_sound _ _ _ _ h
  rw [h₁] at h ⊢
  have hq : 0 < 2 ^ ((F c.ratioOrder).bits + 1) := Nat.two_pow_pos _
  have hq' : (0 : ℝ) < 2 ^ (F c.ratioOrder).bits := by positivity
  have hs : (0 : ℝ) < s := by exact_mod_cast h₂
  have hs' : (s : ℝ) < 2 ^ (F c.ratioOrder).bits * 2 := by
    rw [← pow_succ]; exact_mod_cast h₃
  have e₁ : (ratioPoints F c).getD i 0 = if c.long then
      (Real.exp (-(c.cut / 2 * (1 + ((s : ℝ) / 2 ^ (F c.ratioOrder).bits - 1)))),
        c.cut / 2 * ((w : ℝ) / 2 ^ (F c.ratioOrder).bits) *
          Real.exp (-(c.cut / 2 * (1 + ((s : ℝ) / 2 ^ (F c.ratioOrder).bits - 1)))))
      else (Real.exp (-c.cut) / 2 * (1 + ((s : ℝ) / 2 ^ (F c.ratioOrder).bits - 1)),
        Real.exp (-c.cut) / 2 * ((w : ℝ) / 2 ^ (F c.ratioOrder).bits)) := by
    rw [List.getD_eq_getElem?_getD, ratioPoints, List.getElem?_map, Rule.points, h₄]
    rfl
  rw [e₁]
  cases hl : c.long
  · rw [hl] at h
    have key : Gives X (Real.exp (-((c.cut : ℝ) / (1 : ℕ))))
        (bif Nat.beq c.cut 0 then bind (Span.one X) else expNeg X m N c.cut 1) := by
      cases h₀ : Nat.beq c.cut 0
      · exact expNeg_gives X m N c.cut 1
      · rw [Nat.eq_of_beq_eq_true h₀]
        refine fun f _ => ⟨Span.one X, ?_, bind_eq _ _⟩
        refine Eq.mp (congrArg _ ?_) (Span.one_holds X)
        simp
    obtain ⟨e, h₅, h₆⟩ := key _ h
    refine ⟨times e s (2 ^ ((F c.ratioOrder).bits + 1)), e, w, 2 ^ ((F c.ratioOrder).bits + 1),
      _, _, h₆.trans (bind_eq _ _), times_holds h₅ hq, h₅, hq, ⟨?_, ?_⟩, ?_⟩
    · have := Real.exp_pos (-((c.cut : ℝ) / (1 : ℕ)))
      push_cast
      positivity
    · have h₇ : Real.exp (-((c.cut : ℝ) / (1 : ℕ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      push_cast
      rw [pow_succ, div_lt_one (by positivity)]
      push_cast at h₇
      nlinarith
    · rw [ite_eq_right (by simp)]
      push_cast
      rw [pow_succ, div_one]
      refine Prod.ext ?_ ?_ <;> (simp only; field_simp; try ring)
  · rw [hl] at h
    obtain ⟨h₇, h₈⟩ := guard_ne (b := Nat.ble 1 c.cut) h
    change guard _ _ ≠ 0 at h
    rw [h₈] at h
    have hc : (1 : ℝ) ≤ c.cut := by exact_mod_cast Nat.le_of_ble_eq_true h₇
    obtain ⟨e, h₅, h₆⟩ := expNeg_gives X m N (c.cut * s) (2 ^ ((F c.ratioOrder).bits + 1)) _ h
    refine ⟨e, e, c.cut * w, 2 ^ ((F c.ratioOrder).bits + 1), _, _, h₈.trans h₆, h₅, h₅, hq,
      ⟨Real.exp_pos _, ?_⟩, ?_⟩
    · rw [Real.exp_lt_one_iff, neg_lt_zero]
      push_cast
      positivity
    · rw [ite_eq_left rfl]
      have e₂ : (c.cut : ℝ) / 2 * (1 + ((s : ℝ) / 2 ^ (F c.ratioOrder).bits - 1)) =
          ((c.cut * s : ℕ) : ℝ) / (2 ^ ((F c.ratioOrder).bits + 1) : ℕ) := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [e₂]
      refine Prod.ext rfl ?_
      simp only
      push_cast
      rw [pow_succ]
      field_simp

/-- The node in `y` and its weight. -/
theorem angleAt_sound (F : ℕ → Rule) (n : ℕ) (P : Panel) (i : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : angleAt F n P i k ≠ 0) : ∃ a b w q : ℕ, angleAt F n P i k = k a b w q ∧ 0 < b ∧ 0 < q ∧
      (anglePoints F n P).getD i 0 = ((a : ℝ) / b, (w : ℝ) / q) := by
  rcases P with _ | p | p
  · have e : angleAt F n .full i k = force (Nat.pow 2 (F (2 * n)).bits) fun q =>
      pickPair (F (2 * n)).pairs i fun v w => k v q w q := rfl
    rw [e, force_eq] at h ⊢
    obtain ⟨p, h₁, h₂⟩ := pickPair_sound _ _ _ h
    refine ⟨p.node, 2 ^ (F (2 * n)).bits, p.weight, 2 ^ (F (2 * n)).bits, h₁, Nat.two_pow_pos _,
      Nat.two_pow_pos _, ?_⟩
    rw [List.getD_eq_getElem?_getD, anglePoints, List.getElem?_map, h₂]
    push_cast
    rfl
  · have e : angleAt F n (.step p) i k = force (F n).bits fun b => force (5 ^ (p + 1) * 2 ^ b)
      fun q => pick b (F n).pairs i fun s w => k (2 ^ b + 2 * s) q (2 * w) q := rfl
    rw [e, force_eq, force_eq] at h ⊢
    obtain ⟨s, w, h₁, _, _, h₂⟩ := pick_sound _ _ _ _ h
    have hq : 0 < 5 ^ (p + 1) * 2 ^ (F n).bits := by positivity
    refine ⟨_, _, _, _, h₁, hq, hq, ?_⟩
    rw [List.getD_eq_getElem?_getD, anglePoints, List.getElem?_map, Rule.points, h₂]
    change ((1 / 5 : ℝ) ^ (p + 1) * (3 + 2 * ((s : ℝ) / 2 ^ (F n).bits - 1)),
      2 * (1 / 5 : ℝ) ^ (p + 1) * ((w : ℝ) / 2 ^ (F n).bits)) = _
    push_cast
    rw [one_div, inv_pow]
    refine Prod.ext ?_ ?_ <;> (simp only; field_simp; try ring)
  · have e : angleAt F n (.last p) i k = force (F n).bits fun b => force (2 * 5 ^ p * 2 ^ b)
      fun q => pick b (F n).pairs i fun s w => k s q w q := rfl
    rw [e, force_eq, force_eq] at h ⊢
    obtain ⟨s, w, h₁, _, _, h₂⟩ := pick_sound _ _ _ _ h
    have hq : 0 < 2 * 5 ^ p * 2 ^ (F n).bits := by positivity
    refine ⟨_, _, _, _, h₁, hq, hq, ?_⟩
    rw [List.getD_eq_getElem?_getD, anglePoints, List.getElem?_map, Rule.points, h₂]
    change ((1 / 5 : ℝ) ^ p / 2 * (1 + ((s : ℝ) / 2 ^ (F n).bits - 1)),
      (1 / 5 : ℝ) ^ p / 2 * ((w : ℝ) / 2 ^ (F n).bits)) = _
    push_cast
    rw [one_div, inv_pow]
    refine Prod.ext ?_ ?_ <;> (simp only; field_simp; try ring)

/-! ### The scales -/

theorem quotient_holds (X t : ℕ) {b : ℕ} (hb : 0 < b) :
    (⟨t * 2 ^ X / b, t * 2 ^ X / b + 1⟩ : Span).Holds X ((t : ℝ) / b) := by
  have hX := Eval.two_pos X
  have e : ((t : ℝ) / b) = ((t * 2 ^ X : ℕ) : ℝ) / b / 2 ^ X := by
    push_cast; field_simp
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (div_lower _ _) hX.le,
    div_le_div_of_nonneg_right (div_upper _ hb) hX.le⟩

theorem upperScale_yields (X m N a k : ℕ) {b : ℕ} (hb : 0 < b) :
    Yields (fun S : Scale => S.Holds X ((k : ℝ) * (a / b))) (upperScale X m N a b k) :=
  fun f hf => by
  unfold upperScale at hf ⊢
  rw [force_eq] at hf ⊢
  obtain ⟨e, h₁, h₂⟩ := expNeg_gives X m N _ b _ hf
  rw [h₂]
  simp only [force_eq, bind_eq]
  have t : ((Nat.mul 2 (Nat.mul k a) : ℕ) : ℝ) = 2 * (k * a) := by
    change ((2 * (k * a) : ℕ) : ℝ) = _
    push_cast; ring
  refine ⟨_, ⟨?_, ?_, Span.one_holds X, ?_⟩, rfl⟩
  · rw [ite_eq_left rfl]; positivity
  · rw [ite_eq_left rfl]
    refine Eq.mp (congrArg _ (congrArg Real.exp ?_)) h₁
    rw [t]; ring
  · rw [ite_eq_left rfl]
    refine Eq.mp (congrArg _ ?_) (quotient_holds X (Nat.mul 2 (Nat.mul k a)) hb)
    rw [t]; ring

theorem lowerScale_yields (X m N a k b : ℕ) :
    Yields (fun S : Scale => S.Holds X (-((k : ℝ) * (a / b)))) (lowerScale X m N a b k) :=
  fun f hf => by
  unfold lowerScale at hf ⊢
  rw [force_eq] at hf ⊢
  obtain ⟨e, h₁, h₂⟩ := expNeg_gives X m N _ b _ hf
  rw [h₂]
  simp only [bind_eq]
  have t : ((Nat.mul k a : ℕ) : ℝ) / b = k * (a / b) := by
    change ((k * a : ℕ) : ℝ) / b = _
    push_cast; ring
  rw [t] at h₁
  have hf₀ : ¬ (false = true) := Bool.false_ne_true
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [ite_eq_right hf₀, neg_nonpos]; positivity
  · rw [ite_eq_right hf₀]
    refine Eq.mp (congrArg _ ?_) (h₁.mul h₁)
    rw [← Real.exp_add]; ring_nf
  · rw [ite_eq_right hf₀]; exact h₁
  · rw [ite_eq_right hf₀]; exact ⟨by simp [scaled], by simp [scaled]⟩

theorem scaleList_yields (X m N a u v : ℕ) {b : ℕ} (hb : 0 < b) : ∀ n i : ℕ,
    Yields (fun l : List Scale => List.Forall₂ (fun S x => S.Holds X x) l
      ((List.range' i n).map fun j : ℕ => ((u : ℝ) - v + j) * (a / b)))
        (scaleList X m N a b u v n i)
  | 0, i => fun f _ => ⟨[], List.Forall₂.nil, rfl⟩
  | n + 1, i => fun f hf => by
    have e : scaleList X m N a b u v (n + 1) i f =
        (bif Nat.ble v (Nat.add u i) then upperScale X m N a b (Nat.sub (Nat.add u i) v)
          else lowerScale X m N a b (Nat.sub v (Nat.add u i))) fun S =>
            force (Nat.add i 1) fun i => scaleList X m N a b u v n i fun l => f (S :: l) := rfl
    have key : Yields (fun S : Scale => S.Holds X (((u : ℝ) - v + i) * (a / b)))
        (bif Nat.ble v (Nat.add u i) then upperScale X m N a b (Nat.sub (Nat.add u i) v)
          else lowerScale X m N a b (Nat.sub v (Nat.add u i))) := by
      by_cases h : v ≤ u + i
      · have h₁ : Nat.ble v (Nat.add u i) = true := Nat.ble_eq_true_of_le h
        rw [h₁, Bool.cond_true]
        have e₁ : ((u : ℝ) - v + i) = ((u + i - v : ℕ) : ℝ) := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [e₁]
        exact upperScale_yields X m N a (u + i - v) hb
      · have h₁ : Nat.ble v (Nat.add u i) = false := by
          rw [Bool.eq_false_iff]; exact fun t => h (Nat.le_of_ble_eq_true t)
        rw [h₁, Bool.cond_false]
        have e₁ : ((u : ℝ) - v + i) * (a / b) = -(((v - (u + i) : ℕ) : ℝ) * (a / b)) := by
          rw [Nat.cast_sub (not_le.mp h).le]; push_cast; ring
        rw [e₁]
        exact lowerScale_yields X m N a (v - (u + i)) b
    rw [e] at hf ⊢
    obtain ⟨S, h₁, h₂⟩ := key _ hf
    rw [h₂, force_eq] at hf ⊢
    obtain ⟨l, h₃, h₄⟩ := scaleList_yields X m N a u v hb n (Nat.add i 1) _ hf
    refine ⟨S :: l, ?_, h₄⟩
    rw [List.range'_succ, List.map_cons]
    exact List.Forall₂.cons h₁ h₃

theorem sum_range' (f : ℕ → ℝ) : ∀ n i : ℕ,
    ((List.range' i n).map f).sum = ∑ j ∈ range n, f (i + j)
  | 0, _ => rfl
  | n + 1, i => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, sum_range' f n (i + 1), sum_range_succ',
      add_comm, Nat.add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega]

/-! ### The row -/

theorem inversePi_gives {T : Table} (hT : T.Valid) (X : ℕ) :
    Gives X (1 / (48 * Real.pi)) (inversePi T X) := fun k hk => by
  unfold inversePi at hk ⊢
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  rw [h₂, force_eq, bind_eq]
  have h₃ : 4096 < T.halfPi := Nat.le_of_ble_eq_true h₁
  obtain ⟨h₄, h₅⟩ := abs_le.mp hT.halfPi
  have hX := Eval.two_pos X
  have hY := Eval.two_pos (T.bits + 24)
  have hπ := Real.pi_pos
  have h₃' : (4096 : ℝ) < T.halfPi := by exact_mod_cast h₃
  have e : (((2 ^ (X + (T.bits + 24)) : ℕ) : ℝ)) = 2 ^ X * 2 ^ (T.bits + 24) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · have h₆ := div_lower (2 ^ (X + (T.bits + 24))) (96 * (T.halfPi + 4096))
    rw [e] at h₆
    have h₇ : ((96 * (T.halfPi + 4096) : ℕ) : ℝ) = 96 * (T.halfPi + 4096) := by push_cast; rfl
    rw [h₇] at h₆
    refine (div_le_div_of_nonneg_right h₆ hX.le).trans ?_
    generalize (2 : ℝ) ^ (T.bits + 24) = Y at *
    generalize (T.halfPi : ℝ) = H at *
    rw [div_right_comm, mul_div_cancel_left₀ _ hX.ne', div_le_div_iff₀ (by linarith)
      (by positivity)]
    linarith
  · have hd : 0 < 96 * (T.halfPi - 4096) := by omega
    have h₆ := div_upper (2 ^ (X + (T.bits + 24))) hd
    rw [e] at h₆
    have h₇ : ((96 * (T.halfPi - 4096) : ℕ) : ℝ) = 96 * (T.halfPi - 4096) := by
      rw [Nat.cast_mul, Nat.cast_sub h₃.le]; norm_num
    rw [h₇] at h₆
    refine le_trans ?_ (div_le_div_of_nonneg_right h₆ hX.le)
    generalize (2 : ℝ) ^ (T.bits + 24) = Y at *
    generalize (T.halfPi : ℝ) = H at *
    rw [div_right_comm, mul_div_cancel_left₀ _ hX.ne', div_le_div_iff₀ (by positivity)
      (by linarith)]
    linarith

/-- The contribution of one shape. -/
theorem shapeAt_sound {F : ℕ → Rule} {C : Constants} (hC : C.Valid) (hF : ClosedForm) {E : Format}
    (hE : C.bits ≤ E.shape) {c : Cell} {hints : ℕ} {L : List NodeTable.Layer} {l : List Scale}
    {xs : List ℝ} {r e : Span} {g q j : ℕ} {ρ ε : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (hq : 0 < q)
    (hr : r.Holds E.shape ρ) (hL : LayersHold E.shape E.large ρ L)
    (hl : List.Forall₂ (fun S x => S.Holds (C.bits + E.scale) x) l xs)
    (he : e.Holds (E.shape + E.ratio) (ε * (1 / (48 * Real.pi))))
    (h : shapeAt F C E c hints L l r e g q j ≠ 0) :
    ((shapeAt F C E c hints L l r e g q j % 2 ^ E.digits : ℕ) : ℝ) ≤
        ε * g / q * ((anglePoints F c.order c.panel).getD j 0).2 *
          (xs.map fun x => edge x ρ ((anglePoints F c.order c.panel).getD j 0).1).sum *
            2 ^ E.places + E.offset ∧
      ε * g / q * ((anglePoints F c.order c.panel).getD j 0).2 *
          (xs.map fun x => edge x ρ ((anglePoints F c.order c.panel).getD j 0).1).sum *
            2 ^ E.places + E.offset ≤
        ((shapeAt F C E c hints L l r e g q j / 2 ^ E.digits : ℕ) : ℝ) := by
  unfold shapeAt at h ⊢
  obtain ⟨a, b, w, q', h₁, hb, hq', h₂⟩ := angleAt_sound _ _ _ _ _ h
  rw [h₁] at h ⊢
  simp only [force_eq, bind_eq] at h ⊢
  obtain ⟨h₃, h₄⟩ := guard_ne h
  rw [h₄] at h ⊢
  rw [Bool.and_eq_true] at h₃
  have ha : 0 < a := Nat.le_of_ble_eq_true h₃.1
  have hab : a < b := Nat.le_of_ble_eq_true h₃.2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq₁ : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₂ : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hπ := Real.pi_pos
  have hy : (a : ℝ) / b ∈ Set.Ioo 0 1 := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    exact ⟨by positivity, (div_lt_one hb').mpr (by exact_mod_cast hab)⟩
  rw [h₂]
  simp only
  have hw : 1 - ((a : ℝ) / b) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨hy₀, hy₁⟩ := hy
    constructor <;> nlinarith
  have e₁ : (xs.map fun x => edge x ρ ((a : ℝ) / b)).sum =
      2 * ((a : ℝ) / b) * (xs.map fun x => closed x ρ (1 - ((a : ℝ) / b) ^ 2)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun x _ => by rw [edge, hF x ρ _ hρ hw]
  rw [e₁]
  generalize hn : lane 10 hints (Nat.mul 2 j) = n at *
  generalize hz : lane 10 hints (Nat.add (Nat.mul 2 j) 1) = z at *
  have hγ : ((times e (Nat.mul (Nat.mul g w) (Nat.mul (Nat.mul 2 a) (Nat.pow 2 (Nat.add n z))))
      (Nat.mul (Nat.mul q q') b)).drop (Nat.sub (Nat.add E.shape E.ratio) C.bits)).Holds C.bits
        (ε * g / q * (w / q') * (2 * (a / b)) * 2 ^ n / (48 * Real.pi) * 2 ^ z) := by
    have h₅ := times_holds (a := g * w * (2 * a * 2 ^ (n + z))) he
      (show 0 < q * q' * b by positivity)
    refine Eq.mp (congrArg _ ?_) (holds_drop (hE.trans (Nat.le_add_right _ _)) h₅)
    push_cast
    rw [pow_add]
    field_simp
  obtain ⟨h₆, h₇⟩ := shapeValue_sound hC hρ hy hr (quotient_holds E.shape a hb) hL hl hγ h
  have e₂ (S : ℝ) : ε * g / q * (w / q') * (2 * (a / b)) * 2 ^ n / (48 * Real.pi) *
      (48 * Real.pi / 2 ^ n * S) = ε * g / q * (w / q') * (2 * (a / b) * S) := by
    field_simp
  rw [e₂] at h₆ h₇
  exact ⟨h₆, h₇⟩

theorem shift_between {P C : ℕ} {S : ℕ → ℝ} {A a b lo hi : ℕ}
    (h : Between P C (fun t => S (A + t)) a b lo hi) : Between P C S (A + a) (A + b) lo hi where
  le := Nat.add_le_add_left h.le A
  lower := by
    have := h.lower
    rwa [Finset.sum_Ico_add (fun t => S t * 2 ^ P + (C : ℝ)), add_comm a, add_comm b] at this
  upper := by
    have := h.upper
    rwa [Finset.sum_Ico_add (fun t => S t * 2 ^ P + (C : ℝ)), add_comm a, add_comm b] at this

/-- **The test of a row is sound.** -/
theorem rowTest_sound {F : ℕ → Rule} {a b : ℕ} {C : Constants} (hC : C.Valid) (hF : ClosedForm)
    {E : Format} {p : Piece Cell} {i j m hints lo hi : ℕ}
    (h : rowTest F a b C E p i j m hints lo hi ≠ 0) :
    Between E.places E.offset (shapeTerm F ((a : ℝ) / b) p)
      (i * angleCount F p.cell.order p.cell.panel + j)
      (i * angleCount F p.cell.order p.cell.panel + (j + m)) lo hi := by
  unfold rowTest at h
  obtain ⟨h₁, h₂⟩ := guard_ne h
  rw [h₂] at h
  simp only [Bool.and_eq_true] at h₁
  have hb : 0 < b := Nat.le_of_ble_eq_true h₁.1
  have hE : C.bits ≤ E.shape := Nat.le_of_ble_eq_true h₁.2.1
  have hj : j + m ≤ angleCount F p.cell.order p.cell.panel := Nat.le_of_ble_eq_true h₁.2.2
  rw [force_eq] at h
  obtain ⟨r, e, g, q, ρ, ε, h₃, hr, he, hq, hρ, h₄⟩ := ratioAt_sound _ _ _ _ _ _ _ h
  rw [h₃] at h
  simp only [force_eq] at h
  obtain ⟨h₅, h₆⟩ := guard_ne h
  rw [h₆] at h
  obtain ⟨π, h₇, h₈⟩ := inversePi_gives hC.table (Nat.add E.shape E.ratio) _ h
  rw [h₈, bind_eq] at h
  obtain ⟨l, h₉, h₁₀⟩ := scaleList_yields _ _ _ a _ _ hb _ _ _ h
  rw [h₁₀] at h
  set r₀ := Nat.shiftRight r.lo E.ratio with hr₀
  have hr₁ := holds_ends hr
  have hX := Eval.two_pos E.ratio
  have hD := Eval.two_pos E.shape
  have eX : (2 : ℝ) ^ (Nat.add E.shape E.ratio) = 2 ^ E.shape * 2 ^ E.ratio := pow_add _ _ _
  rw [eX] at hr₁
  have h₁₁ : (r₀ : ℝ) ≤ 2 ^ E.shape * ρ := by
    have h₁₂ : ((r₀ * 2 ^ E.ratio : ℕ) : ℝ) ≤ r.lo := by
      rw [hr₀]
      change ((r.lo >>> E.ratio * 2 ^ E.ratio : ℕ) : ℝ) ≤ _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
    push_cast at h₁₂
    refine le_of_mul_le_mul_right ?_ hX
    linarith [hr₁.1]
  have h₁₂ : 2 ^ E.shape * ρ ≤ r₀ + 1 := by
    have h₁₃ : (r.hi : ℝ) ≤ (((r₀ + 1) * 2 ^ E.ratio : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true h₅)
    push_cast at h₁₃
    refine le_of_mul_le_mul_right ?_ hX
    linarith [hr₁.2]
  obtain ⟨L, hL, h₁₃⟩ := layers_hold (W := E.large) h₁₁ h₁₂ hρ.1.le hρ.2.le fun L =>
    bif chunk E.digits (shapeAt F C E p.cell hints L l ⟨r₀, Nat.add r₀ 1⟩
      (e.mul (Nat.add E.shape E.ratio) π) g q) j m lo hi then 1 else 0
  replace h := fun t => h (Eq.trans h₁₃ t)
  have hr₂ : (⟨r₀, Nat.add r₀ 1⟩ : Span).Holds E.shape ρ := by
    constructor
    · change (r₀ : ℝ) / 2 ^ E.shape ≤ ρ
      rw [div_le_iff₀ hD, mul_comm]; exact h₁₁
    · change ρ ≤ ((r₀ + 1 : ℕ) : ℝ) / 2 ^ E.shape
      rw [le_div_iff₀ hD, mul_comm]; push_cast; exact h₁₂
  have ht : chunk E.digits (shapeAt F C E p.cell hints L l ⟨r₀, Nat.add r₀ 1⟩
      (e.mul (Nat.add E.shape E.ratio) π) g q) j m lo hi = true := by
    by_contra ht
    rw [Bool.not_eq_true] at ht
    rw [ht] at h
    exact h rfl
  refine shift_between (chunk_sound (fun t ht₁ ht₂ ht₃ => ?_) ht)
  have h₁₄ := shapeAt_sound (j := t) hC hF hE hρ hq hr₂ hL h₉ (he.mul h₇) ht₃
  have hw := width_eq F p.cell
  have ht₄ : t < angleCount F p.cell.order p.cell.panel := ht₂.trans_le hj
  have e₁ : shapeTerm F ((a : ℝ) / b) p (i * angleCount F p.cell.order p.cell.panel + t) =
      ε * g / q * ((anglePoints F p.cell.order p.cell.panel).getD t 0).2 *
        (((List.range' 0 p.count).map fun j : ℕ => ((p.first.toNat : ℝ) - (Int.neg p.first).toNat +
          j) * ((a : ℝ) / b)).map fun x =>
            edge x ρ ((anglePoints F p.cell.order p.cell.panel).getD t 0).1).sum := by
    rw [shapeTerm, hw, mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht₄,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ht₄, Nat.add_zero, h₄, List.map_map, sum_range']
    simp only
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have h₁₅ : ((p.first.toNat : ℝ) - ((Int.neg p.first).toNat : ℕ)) = (p.first : ℝ) := by
      have := Int.toNat_sub_toNat_neg p.first
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    simp only [Function.comp_apply]
    rw [h₁₅]
    push_cast
    rw [zero_add]
  rw [e₁]
  exact h₁₄

end QED.FourLoop.SetFourA.Num.NodeRow
end
