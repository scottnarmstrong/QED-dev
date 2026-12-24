/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The numerator as a word in the letters

A list of numerator terms accepted by `domCheck` gives a polynomial in the nine original lines
whose word, applied to `1`, lies in the accepted span.
-/

public section

open MvPolynomial
open QED.Algebra.IBPCert (Poly intIsZero eq_zero_of_intIsZero)

namespace QED.ChainProof.SetDModel

/-- The nine original lines in terms of the letters. -/
@[expose] noncomputable def domLineVar : Fin 9 → DomRing :=
  ![X 0, X 1, X 2, X 3 + X 0, X 4 + X 2, X 5, X 6, X 7, X 8 + X 5]

private theorem pair_var (a b : ℕ) (j k : Fin 11) (ha : a = domVar j) (hb : b = domVar k) :
    domToPoly [(a, 1), (b, 1)] = X j + X k := by
  subst ha hb
  rw [domToPoly_cons, domToPoly_cons, domMono_var, domMono_var, domToPoly_nil, C_1, one_mul,
    one_mul, add_zero]

private theorem one_var (k : Fin 11) : domToPoly [(domVar k, 1)] = X k := by
  rw [domToPoly_cons, domMono_var, domToPoly_nil, C_1, one_mul, add_zero]

private theorem line_sound (i : Fin 9) : domToPoly (domLine i) = domLineVar i := by
  fin_cases i
  exacts [one_var 0, one_var 1, one_var 2,
    (pair_var 1 32768 0 3 (by decide +kernel) (by decide +kernel)).trans (add_comm _ _),
    (pair_var 1024 1048576 2 4 (by decide +kernel) (by decide +kernel)).trans (add_comm _ _),
    one_var 5, one_var 6, one_var 7,
    (pair_var 33554432 1099511627776 5 8 (by decide +kernel) (by decide +kernel)).trans
      (add_comm _ _)]

private theorem mono_ten : ∀ n < 32, domMono (Nat.mul n (domVar 10)) = X 10 ^ n := by
  intro n hn
  have h (k : Fin 11) : domDigit k (Nat.mul n (domVar 10)) = if k = 10 then n else 0 := by
    have key : ∀ n < 32, ∀ k : Fin 11,
      domDigit k (Nat.mul n (domVar 10)) = if k = 10 then n else 0 := by decide +kernel
    exact key n hn k
  unfold domMono
  rw [Finset.prod_eq_single 10]
  · rw [h, ite_eq_left rfl]
  · intro j _ hj
    rw [h, ite_eq_right hj, pow_zero]
  · simp

private theorem coeff_sound : ∀ (c : Poly) (n : ℕ), n + c.length ≤ 32 →
    domToPoly (domCoeff n c) = X 10 ^ n * Poly.eval (X 10) c
  | [], n, _ => by simp [domCoeff]
  | a :: c, n, h => by
    rw [List.length_cons] at h
    have ih := coeff_sound c (n + 1) (by omega)
    rw [domCoeff, Poly.eval_cons]
    cases ha : intIsZero a
    · rw [Bool.cond_false, domToPoly_cons, mono_ten n (by omega)]
      change _ + domToPoly (domCoeff (n + 1) c) = _
      rw [ih, pow_succ, show (C a : DomRing) = (a : DomRing) from map_intCast C a]
      ring
    · rw [Bool.cond_true]
      change domToPoly (domCoeff (n + 1) c) = _
      rw [ih, pow_succ, eq_zero_of_intIsZero ha, Int.cast_zero]
      ring

private theorem zipWith_ofFn {α β γ : Type*} {n : ℕ} (f : α → β → γ) (a : Fin n → α)
    (b : Fin n → β) : List.zipWith f (List.ofFn a) (List.ofFn b) =
      List.ofFn fun i => f (a i) (b i) := by
  apply List.ext_getElem <;> simp

private theorem term_sound (π : Fin 9 → Fin 9) (t : (Fin 9 → ℕ) × Poly) {q : DomPoly}
    (h : domTerm (List.ofFn fun i => (π i : ℕ)) (List.ofFn t.1) t.2 = some q) :
    domToPoly q = Poly.eval (X 10) t.2 * ∏ i, domLineVar (π i) ^ t.1 i := by
  unfold domTerm at h
  cases hc : Nat.ble t.2.length 16 <;> rw [hc] at h
  · exact absurd h (by simp)
  rw [Bool.cond_true, zipWith_ofFn] at h
  rw [Nat.ble_eq] at hc
  rw [domPowersO_sound h, coeff_sound _ _ (by omega), pow_zero, one_mul, List.map_ofFn,
    List.prod_ofFn, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, line_sound]

/-- An accepted list of terms gives an accepted polynomial. -/
theorem domCheck_sound (π : Fin 9 → Fin 9) (l : List ((Fin 9 → ℕ) × Poly))
    (h : domCheck (List.ofFn fun i => (π i : ℕ)) (l.map fun t => (List.ofFn t.1, t.2)) = true) :
    domWord (l.map fun t => Poly.eval (X 10) t.2 * ∏ i, domLineVar (π i) ^ t.1 i).sum 1 ∈
      domGood 0 := by
  unfold domCheck at h
  rw [List.map_map] at h
  cases h1 : domAllO (l.map ((fun t : List ℕ × Poly =>
      domTerm (List.ofFn fun i => (π i : ℕ)) t.1 t.2) ∘ fun t => (List.ofFn t.1, t.2))) with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some r =>
    rw [h1] at h
    dsimp only at h
    cases h2 : domRun 14 [8, 7, 6, 5] [(0, 1)] (domSum 40 r) [] with
    | none => rw [h2] at h; exact absurd h (by simp)
    | some b =>
      rw [h2] at h
      cases b with
      | cons s b => exact absurd h (by simp)
      | nil =>
        obtain ⟨g, hg, he⟩ := domRun_sound _ _ _ _ _ _ h2
        have hone : domToPoly [(0, 1)] = 1 := by
          rw [domToPoly_cons, domMono_zero, domToPoly_nil, C_1, one_mul, add_zero]
        rw [hone, domToPoly_nil, add_zero, zero_add, domToPoly_sum,
          domAllO_sound h1 fun t _ q hq => term_sound π t hq] at he
        rw [he]
        exact hg

end QED.ChainProof.SetDModel
