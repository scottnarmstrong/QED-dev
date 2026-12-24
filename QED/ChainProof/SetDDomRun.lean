/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomGood
public import QED.ChainProof.SetDDomPolySound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the packed letters

The packed multipliers and derivations denote the operators of
`QED/ChainProof/SetDDomOperator.lean`.
-/

public section

open MvPolynomial

namespace QED.ChainProof.SetDModel

/-- The exponents of a packed monomial. -/
@[expose] def domExps (m : ℕ) : Fin 11 → ℕ := fun k => domDigit k m

theorem domMono_eq_power (m : ℕ) : domMono m = domPower (domExps m) := rfl

private theorem den_zero : domToPoly (domDen 0) = domMult 0 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult]
private theorem den_one : domToPoly (domDen 1) = domMult 1 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult]
private theorem den_two : domToPoly (domDen 2) = domMult 2 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult]
  ring
private theorem den_three : domToPoly (domDen 3) = domMult 3 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult]
private theorem den_four : domToPoly (domDen 4) = domMult 4 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult]
  ring
private theorem den_five : domToPoly (domDen 5) = domMult 5 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult, domSquare]
  ring
private theorem den_six : domToPoly (domDen 6) = domMult 6 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult, domSquare]
  ring
private theorem den_seven : domToPoly (domDen 7) = domMult 7 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult, domSquare]
  ring
private theorem den_eight : domToPoly (domDen 8) = domMult 8 := by
  simp [domDen, domMono, Fin.prod_univ_succ, domDigit_eq, domMult, domSquare]
  ring

theorem domToPoly_den (k : Fin 11) (hk : k < 9) : domToPoly (domDen k) = domMult k := by
  fin_cases k
  exacts [den_zero, den_one, den_two, den_three, den_four, den_five, den_six, den_seven, den_eight,
    absurd hk (by decide), absurd hk (by decide)]

private theorem den_valid : ∀ k < 9, domValid (domDen k) = true := by decide +kernel

/-! ### The derivations -/

private theorem exps_var (k : Fin 11) : domExps (domVar k) = Pi.single k 1 := by
  funext j
  rw [domExps, domDigit_var k k.2 j j.2, Pi.single_apply]
  simp only [Fin.ext_iff]

private theorem le_of_digit {m : ℕ} {k : Fin 11} (h : domDigit k m ≠ 0) : domVar k ≤ m := by
  by_contra hlt
  apply h
  rw [domDigit_eq, Nat.div_eq_of_lt (show m < 32 ^ (k : ℕ) from not_le.mp hlt)]

/-- Removing one variable from a packed monomial. -/
theorem domExps_sub {m : ℕ} {k : Fin 11} (h : domDigit k m ≠ 0)
    (hs : domSmall (Nat.sub m (domVar k)) = true) :
    domExps m = domExps (Nat.sub m (domVar k)) + Pi.single k 1 := by
  have he : Nat.sub m (domVar k) + domVar k = m := Nat.sub_add_cancel (le_of_digit h)
  funext j
  conv_lhs => rw [← he]
  rw [Pi.add_apply, ← exps_var]
  exact domDigit_add hs (domVar_small k k.2) j.2

theorem domMono_sub {m : ℕ} {k : Fin 11} (h : domDigit k m ≠ 0)
    (hs : domSmall (Nat.sub m (domVar k)) = true) :
    domMono m = X k * domMono (Nat.sub m (domVar k)) := by
  rw [domMono_eq_power, domExps_sub h hs, ← domPower_mul, domPower_single, mul_comm]
  rfl

private theorem mono_lower {m : ℕ} {k : Fin 11} (h : domDigit k m ≠ 0)
    (hs : domSmall (Nat.sub m (domVar k)) = true) :
    domPower (domLowerExp (domExps m) k) = domMono (Nat.sub m (domVar k)) := by
  rw [domMono_eq_power]
  congr 1
  rw [domExps_sub h hs]
  funext j
  by_cases hj : j = k
  · subst hj; simp [domLowerExp]
  · simp [domLowerExp, Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- The contribution of `∂/∂X v` to a derivation. -/
private noncomputable def part (v : Fin 11) (m : ℕ) : DomRing :=
  domDigit v m • domPower (domLowerExp (domExps m) v)

private theorem part_mul (v : Fin 11) (m : ℕ) : part v m * X v = domDigit v m • domMono m := by
  rw [part, smul_mul_assoc]
  by_cases h : domDigit v m = 0
  · rw [h, zero_smul, zero_smul]
  · rw [← domPower_split (domExps m) v (Nat.one_le_iff_ne_zero.mpr h)]
    rfl

private theorem deriv_mono (k : Fin 11) (m : ℕ) : domDeriv k (domMono m) =
    part 5 m * domSlope k 0 + part 6 m * domSlope k 1 + part 7 m * domSlope k 2 +
      part 8 m * domSlope k 3 := by
  rw [domMono_eq_power, domDeriv_power, Fin.sum_univ_def,
    show List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, domDeriv_X,
    Matrix.cons_val, mul_zero, zero_add, add_zero, ← smul_mul_assoc]
  simp only [part, add_assoc]
  rfl

private theorem euler_sound : ∀ {p : DomPoly}, domValid p = true →
    domToPoly (domEuler p) = (p.map fun s => C s.2 * ((part 5 s.1 * X 5 + part 6 s.1 * X 6 +
      part 7 s.1 * X 7 + part 8 s.1 * X 8) * X 5)).sum
  | [], _ => rfl
  | s :: p, h => by
    simp only [domValid, List.all_cons, Bool.and_eq_true] at h
    have ih := euler_sound (p := p) h.2
    have hm : domMono (Nat.add s.1 (domVar 5)) = domMono s.1 * X 5 := by
      rw [← domMono_var 5]; exact domMono_add h.1 (domVar_small 5 (by norm_num))
    set n := Nat.add (Nat.add (domDigit 5 s.1) (domDigit 6 s.1))
      (Nat.add (domDigit 7 s.1) (domDigit 8 s.1)) with hn
    have hs : part 5 s.1 * X 5 + part 6 s.1 * X 6 + part 7 s.1 * X 7 + part 8 s.1 * X 8 =
        n • domMono s.1 := by
      rw [part_mul, part_mul, part_mul, part_mul, ← add_smul, ← add_smul, ← add_smul, hn]
      congr 1
      change _ = (domDigit 5 s.1 + domDigit 6 s.1) + (domDigit 7 s.1 + domDigit 8 s.1)
      ring_nf
      rfl
    rw [List.map_cons, List.sum_cons, hs, ← ih, domEuler, List.filterMap_cons]
    simp only [← hn]
    by_cases h0 : n = 0
    · simp only [h0, show Nat.beq 0 0 = true from rfl, Bool.cond_true, zero_smul, zero_mul,
        mul_zero, zero_add]
      rfl
    · have hb : Nat.beq n 0 = false := by
        cases hc : Nat.beq n 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) h0
      simp only [hb, Bool.cond_false, domToPoly_cons, hm]
      have hc : (C (Int.mul s.2 (Int.ofNat n)) : DomRing) = C s.2 * (n : DomRing) := by
        change C (s.2 * (n : ℤ)) = _
        rw [C_mul]
        congr 1
      rw [hc, nsmul_eq_mul]
      change _ = _ + domToPoly (domEuler p)
      rw [domEuler]
      ring

private theorem lowOk_cons {ks : List ℕ} {s : ℕ × ℤ} {p : DomPoly}
    (h : domLowOk ks (s :: p) = true) : domLowOk ks p = true ∧ ∀ k ∈ ks, domDigit k s.1 ≠ 0 →
      domSmall (Nat.sub s.1 (domVar k)) = true := by
  simp only [domLowOk, List.all_cons, Bool.and_eq_true] at h
  refine ⟨h.2, fun k hk h0 => ?_⟩
  have := List.all_eq_true.mp h.1 k hk
  rw [Bool.or_eq_true] at this
  exact this.resolve_left fun hc => h0 (Nat.eq_of_beq_eq_true hc)

private theorem lower_sound (k : Fin 11) (c : ℤ) {ks : List ℕ} (hk : (k : ℕ) ∈ ks) :
    ∀ {p : DomPoly}, domLowOk ks p = true →
      domToPoly (domLower k c p) = (p.map fun s => C s.2 * (C c * part k s.1 * X 5)).sum
  | [], _ => rfl
  | s :: p, h => by
    obtain ⟨h1, h2⟩ := lowOk_cons h
    have ih := lower_sound k c hk h1
    rw [List.map_cons, List.sum_cons, ← ih, domLower, List.filterMap_cons]
    by_cases h0 : domDigit k s.1 = 0
    · simp only [h0, show Nat.beq 0 0 = true from rfl, Bool.cond_true, part, zero_smul, zero_mul,
        mul_zero, zero_add]
      rfl
    · have hs := h2 k hk h0
      have hb : Nat.beq (domDigit k s.1) 0 = false := by
        cases hc : Nat.beq (domDigit k s.1) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) h0
      have hm : domMono (Nat.add (Nat.sub s.1 (domVar k)) (domVar 5)) =
          domMono (Nat.sub s.1 (domVar k)) * X 5 := by
        rw [← domMono_var 5]; exact domMono_add hs (domVar_small 5 (by norm_num))
      have hc : (C (Int.mul s.2 (Int.mul c (Int.ofNat (domDigit k s.1)))) : DomRing) =
          C s.2 * (C c * (domDigit k s.1 : DomRing)) := by
        change C (s.2 * (c * (domDigit k s.1 : ℤ))) = _
        rw [C_mul, C_mul]
        congr 2
      simp only [hb, Bool.cond_false, domToPoly_cons, hm, hc]
      rw [part, mono_lower h0 hs, nsmul_eq_mul]
      change _ = _ + domToPoly (domLower k c p)
      rw [domLower]
      ring

private theorem deriv_toPoly (k : Fin 11) (p : DomPoly) :
    domDeriv k (domToPoly p) = (p.map fun s => C s.2 * domDeriv k (domMono s.1)).sum := by
  induction p with
  | nil => simp
  | cons s p ih =>
    have hC : domDeriv k (C s.2) = 0 := by
      rw [← algebraMap_eq]; exact (domDeriv k).map_algebraMap _
    rw [domToPoly_cons, map_add, domDeriv_mul, hC, mul_zero, add_zero, ih, List.map_cons,
      List.sum_cons]

private theorem sum_map_congr {α : Type*} {f g : α → DomRing} {l : List α} (h : ∀ a, f a = g a) :
    (l.map f).sum = (l.map g).sum := by rw [funext h]

private theorem der_sound {k : Fin 11} (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) {p : DomPoly}
    (hv : domValid p = true) (hl : domLowOk [6, 7, 8] p = true) :
    domToPoly (domDer k p) = domDeriv k (domToPoly p) := by
  rw [deriv_toPoly]
  have he := euler_sound hv
  have h6 (c : ℤ) := lower_sound 6 c (ks := [6, 7, 8]) (by decide) hl
  have h7 (c : ℤ) := lower_sound 7 c (ks := [6, 7, 8]) (by decide) hl
  have h8 (c : ℤ) := lower_sound 8 c (ks := [6, 7, 8]) (by decide) hl
  have hC : (C (-1) : DomRing) = -1 := by simp
  have hC' : (C 1 : DomRing) = 1 := C_1
  rcases hk with rfl | rfl | rfl | rfl
  · change domToPoly (domAdd (domEuler p) (domLower 6 (-1) p)) = _
    refine (domToPoly_add _ _).trans ((congrArg₂ (· + ·) he (h6 (-1))).trans ?_)
    rw [← List.sum_map_add]
    refine sum_map_congr fun s => ?_
    rw [deriv_mono]
    simp only [domSlope, Matrix.cons_val, hC]
    ring
  · change domToPoly (domEuler p) = _
    refine he.trans (sum_map_congr fun s => ?_)
    rw [deriv_mono]
    simp only [domSlope, Matrix.cons_val]
    ring
  · change domToPoly (domAdd (domEuler p) (domLower 7 (-1) p)) = _
    refine (domToPoly_add _ _).trans ((congrArg₂ (· + ·) he (h7 (-1))).trans ?_)
    rw [← List.sum_map_add]
    refine sum_map_congr fun s => ?_
    rw [deriv_mono]
    simp only [domSlope, Matrix.cons_val, hC]
    ring
  · change domToPoly (domAdd (domLower 6 1 p) (domLower 8 (-1) p)) = _
    refine (domToPoly_add _ _).trans ((congrArg₂ (· + ·) (h6 1) (h8 (-1))).trans ?_)
    rw [← List.sum_map_add]
    refine sum_map_congr fun s => ?_
    rw [deriv_mono]
    simp only [domSlope, Matrix.cons_val, hC, hC']
    ring

/-- The packed operator of a closed-loop letter is sound. -/
theorem domToPoly_op {k : Fin 11} (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) {p : DomPoly}
    (hv : domValid p = true) (hl : domLowOk [6, 7, 8] p = true) :
    domToPoly (domOp k p) = domLetter k (domToPoly p) := by
  have h9 : k < 9 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  rw [domOp, domToPoly_add, domToPoly_mul (den_valid k h9) hv, domToPoly_den k h9,
    der_sound hk hv hl, domLetter_apply]

end QED.ChainProof.SetDModel
