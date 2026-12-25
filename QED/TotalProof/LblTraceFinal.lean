/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceParts
public import QED.TotalProof.LblTraceData
import QED.TotalProof.LblTraceSubst
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sum of the six slots

`partFinal : PartFinal slotPoly`, from the kernel evaluations of `LblTraceSubst` and the soundness
of the substitution `comp`.
-/

public section

open Complex MvPolynomial
open QED.ChainProof.SetDModel
open QED.ThreeLoopD.SetDTrace

namespace QED.TotalProof.Lbl.Tr

/-! ### Evaluation of packed polynomials -/

variable (w : Fin 11 → ℂ)

/-- The value of a packed monomial. -/
private noncomputable def mon (m : ℕ) : ℂ := ∏ k : Fin 11, w k ^ domDigit k m

private theorem aeval_mono (m : ℕ) : aeval w (domMono m) = mon w m := by
  simp [domMono, mon]

theorem pev_nil : pev w [] = 0 := by simp [pev]

private theorem pev_cons (s : ℕ × ℤ) (p : DomPoly) :
    pev w (s :: p) = (s.2 : ℂ) * mon w s.1 + pev w p := by
  simp [pev, aeval_mono]

theorem pev_add (p q : DomPoly) : pev w (domAdd p q) = pev w p + pev w q := by
  simp [pev, domToPoly_add]

theorem pev_sum (n : ℕ) (l : List DomPoly) : pev w (domSum n l) = (l.map (pev w)).sum := by
  induction l with
  | nil => simp [pev, domToPoly_sum]
  | cons p l ih =>
    simp only [pev, domToPoly_sum, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih]

theorem pev_mulO {p q r : DomPoly} (h : domMulO p q = some r) :
    pev w r = pev w p * pev w q := by
  rw [domMulO] at h
  cases hv : domValid p && domValid q
  · simp [hv] at h
  · rw [hv, Bool.cond_true, Option.some.injEq] at h
    rw [Bool.and_eq_true] at hv
    rw [← h, pev, domToPoly_mul hv.1 hv.2, map_mul, pev, pev]

private theorem pev_shift {t : ℕ × ℤ} (ht : domSmall t.1 = true) {p : DomPoly}
    (hp : domValid p = true) : pev w (domShift t p) = t.2 * mon w t.1 * pev w p := by
  rw [pev, domToPoly_shift ht hp, map_mul, map_mul, aeval_mono, pev]
  simp

private theorem mon_add {m n : ℕ} (hm : domSmall m = true) (hn : domSmall n = true) :
    mon w (m + n) = mon w m * mon w n := by
  rw [← aeval_mono, domMono_add hm hn, map_mul, aeval_mono, aeval_mono]

private theorem mon_var (k : Fin 11) : mon w (domVar k) = w k := by
  rw [← aeval_mono, domMono_var, aeval_X]

private theorem mon_zero : mon w 0 = 1 := by
  have h : ∀ k < 11, domDigit k 0 = 0 := by decide +kernel
  exact Finset.prod_eq_one fun k _ => by rw [h k k.2, pow_zero]

/-! ### Substitution -/

private theorem split_spec (k : Fin 11) : ∀ {p h l : DomPoly}, split k p = some (h, l) →
    pev w p = w k * pev w h + pev w l
  | [], h, l, e => by
    simp only [split, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp [pev_nil]
  | s :: p, h, l, e => by
    rw [split] at e
    split at e
    · simp at e
    · rename_i h' l' e'
      have ih := split_spec k e'
      cases h1 : Nat.beq (domDigit k s.1) 0
      · rw [h1, Bool.cond_false] at e
        dsimp only at e
        cases h2 : domSmall (Nat.sub s.1 (domVar k)) &&
            Nat.beq (Nat.add (Nat.sub s.1 (domVar k)) (domVar k)) s.1
        · simp only [h2, Bool.cond_false, reduceCtorEq] at e
        · rw [h2, Bool.cond_true] at e
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rw [Bool.and_eq_true] at h2
          have h3 : Nat.sub s.1 (domVar k) + domVar k = s.1 := Nat.eq_of_beq_eq_true h2.2
          rw [pev_cons, pev_cons, ih, ← mon_var w k]
          conv_lhs => rw [← h3, mon_add w h2.1 (domVar_small k k.2)]
          ring
      · rw [h1, Bool.cond_true] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [pev_cons, pev_cons, ih]
        ring

/-- Soundness of the substitution of `z` by polynomials in `w`. -/
private theorem comp_spec (z : Fin 11 → ℂ) : ∀ {n : ℕ} {vs : List (ℕ × DomPoly)} {p r : DomPoly},
    (∀ v ∈ vs, ∃ k : Fin 11, (k : ℕ) = v.1 ∧ pev w v.2 = z k) → comp n vs p = some r →
      pev z p = pev w r
  | n, vs, [], r, _, h => by
    cases n <;> cases vs <;> (simp only [comp, Option.some.injEq] at h; rw [← h, pev_nil, pev_nil])
  | 0, _, _ :: _, _, _, h => by simp [comp] at h
  | n + 1, [], s :: p, r, _, h => by
    rw [comp] at h
    cases h1 : Nat.beq s.1 0 && p.isEmpty
    · simp [h1] at h
    · rw [h1, Bool.cond_true, Option.some.injEq] at h
      rw [Bool.and_eq_true, List.isEmpty_iff] at h1
      rw [← h, h1.2, pev_cons, pev_cons, Nat.eq_of_beq_eq_true h1.1, mon_zero, mon_zero, pev_nil,
        pev_nil]
  | n + 1, (k, v) :: vs, s :: p, r, hv, h => by
    obtain ⟨k', hk, hz⟩ := hv (k, v) List.mem_cons_self
    dsimp only at hk hz
    subst hk
    rw [comp] at h
    split at h
    · simp at h
    · rename_i h' l' h1
      split at h
      · rename_i a b h2 h3
        split at h
        · simp at h
        · rename_i t h4
          rw [Option.some.injEq] at h
          rw [split_spec z k' h1, comp_spec z hv h2,
            comp_spec z (fun u hu => hv u (List.mem_cons_of_mem _ hu)) h3, ← h, pev_add,
            pev_mulO w h4, hz]
      · simp at h

/-! ### The variables of the result -/

/-- The values of `t₁, t₃, k₁², k₃², k₁ · k₃, m, x, y`. -/
private noncomputable def resE (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) : Fin 11 → ℂ :=
  ![I * k₁ 0, I * k₃ 0, (sqE k₁ : ℂ), (sqE k₃ : ℂ), ((∑ μ, k₁ μ * k₃ μ : ℝ) : ℂ), m, x, y, 1, 1, 1]

private theorem dotVals_spec (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) :
    ∀ v ∈ dotVals, ∃ k : Fin 11, (k : ℕ) = v.1 ∧
      pev (resE m k₁ k₃ x y) v.2 = dotE k₁ k₃ x y k := by
  simp only [dotVals, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨8, rfl, ?_⟩, ⟨7, rfl, ?_⟩, ⟨6, rfl, ?_⟩, ⟨5, rfl, ?_⟩, ⟨4, rfl, ?_⟩, ⟨3, rfl, ?_⟩,
    ⟨2, rfl, ?_⟩, ⟨1, rfl, ?_⟩, ⟨0, rfl, ?_⟩⟩ <;>
  · simp [pev_cons, pev_nil, mon, Fin.prod_univ_succ, domDigit_eq, resE, dotE, lineE, sqE,
      Fin.sum_univ_four]
    ring

private theorem weight_spec (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (i : Fin 6) :
    pev (resE m k₁ k₃ x y) (slotWeight i) =
      2 * (sdTraceRouteSign (slotA i).1 * (loopWeight (slotA i).1 (slotA i).2 x y : ℂ)) := by
  have hm : ∀ q, loopMult (slotA i).1 (slotA i).2 q =
      (![![2, 1, 2], ![2, 2, 1], ![3, 1, 1], ![1, 3, 1], ![1, 2, 2], ![1, 1, 3]] :
        Fin 6 → Fin 3 → ℕ) i q := by
    revert i
    decide
  simp only [loopWeight, hm, Fin.prod_univ_three]
  fin_cases i <;>
  · simp [slotWeight, slotA, sdTraceRouteSign, pev_cons, pev_nil, mon, Fin.prod_univ_succ,
      domDigit_eq, resE]
    try ring

private theorem slotTerm_spec {d : ℤ} {i : Fin 6} {F : DomPoly × DomPoly} {r : DomPoly} (m : ℝ)
    (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (h : slotTerm d (slotWeight i) F = some r) :
    pev (resE m k₁ k₃ x y) r = d * pev (resE m k₁ k₃ x y) (slotWeight i) *
      (m * pev (dotE k₁ k₃ x y) F.1 + (m : ℂ) ^ 2 * pev (dotE k₁ k₃ x y) F.2) := by
  have hw : ∀ i, domValid (slotWeight i) = true := by decide +kernel
  have s0 : domSmall 0 = true := by decide +kernel
  have s1 : domSmall 33554432 = true := by decide +kernel
  have s2 : domSmall 67108864 = true := by decide +kernel
  have h1 : mon (resE m k₁ k₃ x y) 33554432 = m := mon_var _ 5
  have h2 : mon (resE m k₁ k₃ x y) 67108864 = (m : ℂ) ^ 2 := by
    rw [show (67108864 : ℕ) = domVar 5 + domVar 5 from rfl,
      mon_add _ (domVar_small 5 (by decide)) (domVar_small 5 (by decide)), pow_two, ← h1]
    rfl
  rw [slotTerm] at h
  split at h
  · rename_i a b ha hb
    cases hv : domValid a && domValid b
    · simp [hv] at h
    · rw [hv, Bool.cond_true] at h
      rw [Bool.and_eq_true] at hv
      rw [pev_mulO _ h, pev_shift _ (t := (0, d)) s0 (hw i), pev_add,
        pev_shift _ (t := (33554432, 1)) s1 hv.1, pev_shift _ (t := (67108864, 1)) s2 hv.2,
        mon_zero, h1, h2, comp_spec _ _ (dotVals_spec m k₁ k₃ x y) ha,
        comp_spec _ _ (dotVals_spec m k₁ k₃ x y) hb]
      push_cast
      ring
  · simp at h

/-! ### The result -/

private theorem digit_five : ∀ q < 16, ∀ j < 11,
    domDigit j (33554432 * q) = if j = 5 then q else 0 := by decide +kernel

private theorem small_five : ∀ q < 16, domSmall (33554432 * q) = true := by decide +kernel

private theorem lift_spec (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) : ∀ {p r : DomPoly},
    lift p = some r → pev (resE m k₁ k₃ x y) r = 4 * startEval (axisPow m k₁ k₃)
      (fun k => (startPoint (sqE k₁) (sqE k₃) (∑ μ, k₁ μ * k₃ μ) m x y k : ℂ)) p
  | [], r, h => by
    simp only [lift, Option.some.injEq] at h
    rw [← h, pev_nil, startEval, List.map_nil, List.sum_nil, mul_zero]
  | s :: p, r, h => by
    rw [lift] at h
    set q := Nat.add (domDigit 0 s.1) (Nat.add (domDigit 1 s.1) (domDigit 5 s.1)) with hq
    cases h1 : domSmall s.1 && Nat.ble q 15
    · simp only [h1, Bool.cond_false, reduceCtorEq] at h
    · rw [h1, Bool.cond_true] at h
      rw [Bool.and_eq_true] at h1
      have hq15 : q < 16 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1.2)
      split at h
      · simp at h
      · rename_i t ht
        rw [Option.some.injEq] at h
        have h3 : mon (resE m k₁ k₃ x y) (33554432 * q) = (m : ℂ) ^ q := by
          rw [mon, Finset.prod_eq_single 5]
          · rw [digit_five q hq15 _ (by decide)]
            rfl
          · intro j _ hj
            have hj' : (j : ℕ) ≠ 5 := fun h => hj (Fin.ext h)
            rw [digit_five q hq15 j j.2, ite_eq_right hj', pow_zero]
          · simp
        have h4 : mon (resE m k₁ k₃ x y) (Nat.add s.1 (Nat.mul 33554432 q)) =
            mon (resE m k₁ k₃ x y) s.1 * (m : ℂ) ^ q :=
          (mon_add _ h1.1 (small_five q hq15)).trans (by rw [h3])
        have h5 : q = domDigit 0 s.1 + (domDigit 1 s.1 + domDigit 5 s.1) := hq
        have hm : Int.mul 4 s.2 = 4 * s.2 := rfl
        rw [← h, pev_cons, lift_spec m k₁ k₃ x y ht, startEval, startEval, List.map_cons,
          List.sum_cons, mul_add]
        congr 1
        rw [h4, h5, hm]
        simp only [startTerm, axisPow, startPoint, mon, resE, Fin.prod_univ_succ,
          Fin.prod_univ_zero]
        simp
        ring

private theorem final_of_check {n : Fin 3} {d : ℤ} (hd : (d : ℂ) = 4 * degCoef n)
    (h : finalCheck d (fun i => slotPoly i n) (startPolys n) = true) (m : ℝ) (k₁ k₃ : Fin 4 → ℝ)
    (x y : ℝ) :
    2 * degCoef n * ∑ i, sdTraceRouteSign (slotA i).1 *
        (loopWeight (slotA i).1 (slotA i).2 x y : ℂ) * ((m : ℂ) ^ 2 *
          (pev (dotE k₁ k₃ x y) (slotPoly i n).1 +
            m * pev (dotE k₁ k₃ x y) (slotPoly i n).2)) =
      -(m : ℂ) * startEval (axisPow m k₁ k₃)
        (fun k => (startPoint (sqE k₁) (sqE k₃) (∑ μ, k₁ μ * k₃ μ) m x y k : ℂ))
        (startPolys n) := by
  rw [finalCheck] at h
  split at h
  · rename_i a b c e f g r ha hb hc he hf hg hr
    have hl : ∀ l : DomPoly, pev (resE m k₁ k₃ x y) (domSum 40 (l.map fun s => [s])) =
        pev (resE m k₁ k₃ x y) l := by
      intro l
      rw [pev_sum]
      induction l with
      | nil => simp [pev_nil]
      | cons s l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, pev_cons, pev_cons, pev_nil, add_zero]
    have h0 := congrArg (pev (resE m k₁ k₃ x y)) (List.isEmpty_iff.1 h)
    simp only [pev_sum _ _ [a, b, c, e, f, g, _], List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hl, pev_nil, slotTerm_spec m k₁ k₃ x y ha, slotTerm_spec m k₁ k₃ x y hb,
      slotTerm_spec m k₁ k₃ x y hc, slotTerm_spec m k₁ k₃ x y he, slotTerm_spec m k₁ k₃ x y hf,
      slotTerm_spec m k₁ k₃ x y hg, lift_spec m k₁ k₃ x y hr, weight_spec, hd] at h0
    simp only [Fin.sum_univ_six]
    linear_combination ((m : ℂ) / 4) * h0
  · simp at h

/-- **The sum of the six slots is the polynomial of `TraceForm`.** -/
theorem partFinal : PartFinal slotPoly := by
  intro n m k₁ k₃ x y
  fin_cases n
  · exact final_of_check (n := 0) (d := 8) (by simp [degCoef]; norm_num) finalCheck_zero m k₁ k₃ x y
  · exact final_of_check (n := 1) (d := 2) (by simp [degCoef]; norm_num) finalCheck_one m k₁ k₃ x y
  · exact final_of_check (n := 2) (d := 1) (by simp [degCoef]) finalCheck_two m k₁ k₃ x y

end QED.TotalProof.Lbl.Tr

end
