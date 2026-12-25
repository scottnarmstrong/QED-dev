/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertCheck
import Mathlib.Tactic.FieldSimp

/-!
# The values of the checked expressions

At the point `certPt s₁ s₂ g x y` the expressions `pairX, pairA, pairO` of `LblCertCheck` are
`16 s₁² s₂² D³` times the three integrands of `CertZero`.
-/

public section

open QED.ChainProof.SetDModel

namespace QED.TotalProof.Lbl.Cert

open CertExpr

/-- The point at which the expressions are evaluated. -/
@[expose] def certPt (s₁ s₂ g x y : ℝ) : Fin 11 → ℝ := ![0, 0, s₁, s₂, g, 0, x, y, 0, 0, 0]

variable (r₁ r₂ h u w : ℝ)

theorem ev_s₁ : ev (certPt r₁ r₂ h u w) s₁ = r₁ := by simp [s₁, ev, certPt]
theorem ev_s₂ : ev (certPt r₁ r₂ h u w) s₂ = r₂ := by simp [s₂, ev, certPt]
theorem ev_g : ev (certPt r₁ r₂ h u w) g = h := by simp [g, ev, certPt]
theorem ev_x : ev (certPt r₁ r₂ h u w) x = u := by simp [x, ev, certPt]
theorem ev_y : ev (certPt r₁ r₂ h u w) y = w := by simp [y, ev, certPt]

theorem denA_swap : denA (r₂ + r₁ - 2 * h) r₂ r₁ w u = denA (r₁ + r₂ - 2 * h) r₁ r₂ u w := by
  unfold denA; ring

theorem ev_den : ev (certPt r₁ r₂ h u w) den = denA (r₁ + r₂ - 2 * h) r₁ r₂ u w := by
  rw [den, ev_denExpr, ev_s₁, ev_s₂, ev_g, ev_x, ev_y]

/-! ### Extraction of a coefficient -/

private theorem digit_lt (k m : ℕ) : domDigit k m < 32 := by
  rw [domDigit_eq]; exact Nat.mod_lt _ (by norm_num)

private theorem digits_pick (m : ℕ) :
    domDigit 0 (pickMono m) = 0 ∧ domDigit 1 (pickMono m) = 0 ∧
    domDigit 2 (pickMono m) = domDigit 2 m ∧ domDigit 3 (pickMono m) = domDigit 3 m ∧
    domDigit 4 (pickMono m) = domDigit 4 m ∧ domDigit 5 (pickMono m) = 0 ∧
    domDigit 6 (pickMono m) = domDigit 6 m ∧ domDigit 7 (pickMono m) = domDigit 7 m ∧
    domDigit 8 (pickMono m) = 0 ∧ domDigit 9 (pickMono m) = 0 ∧ domDigit 10 (pickMono m) = 0 := by
  have h2 := digit_lt 2 m
  have h3 := digit_lt 3 m
  have h4 := digit_lt 4 m
  have h6 := digit_lt 6 m
  have h7 := digit_lt 7 m
  have e : pickMono m = domDigit 2 m * 1024 + (domDigit 3 m * 32768 + (domDigit 4 m * 1048576 +
    (domDigit 6 m * 1073741824 + domDigit 7 m * 34359738368))) := rfl
  generalize domDigit 2 m = a at *
  generalize domDigit 3 m = b at *
  generalize domDigit 4 m = c at *
  generalize domDigit 6 m = d at *
  generalize domDigit 7 m = f at *
  rw [e]
  simp only [domDigit_eq]
  norm_num
  omega

private theorem pick_cons (i j : ℕ) (s : ℕ × ℤ) (p : DomPoly) : pick i j (s :: p) =
    bif Nat.beq (domDigit 0 s.1) i && Nat.beq (domDigit 1 s.1) j then
      (pickMono s.1, s.2) :: pick i j p else pick i j p := by
  cases c : (Nat.beq (domDigit 0 s.1) i && Nat.beq (domDigit 1 s.1) j) <;>
    simp only [pick, List.filterMap_cons, c, Bool.cond_true, Bool.cond_false]

theorem startEval_pick (i j : ℕ) : ∀ p : DomPoly,
    startEval (fun a b => if a = i ∧ b = j then (1 : ℝ) else 0) ![r₁, r₂, h, 1, u, w] p =
      polyEv (pick i j p) (certPt r₁ r₂ h u w)
  | [] => by simp [startEval, pick, polyEv_nil]
  | s :: p => by
    have ih := startEval_pick i j p
    rw [startEval, List.map_cons, List.sum_cons, ← startEval, ih, startTerm, pick_cons]
    cases c : (Nat.beq (domDigit 0 s.1) i && Nat.beq (domDigit 1 s.1) j) with
    | false =>
      have hn : ¬(domDigit 0 s.1 = i ∧ domDigit 1 s.1 = j) := by
        rintro ⟨h1, h2⟩
        simp [h1, h2] at c
      simp [hn]
    | true =>
      rw [Bool.and_eq_true] at c
      have hn : domDigit 0 s.1 = i ∧ domDigit 1 s.1 = j :=
        ⟨Nat.eq_of_beq_eq_true c.1, Nat.eq_of_beq_eq_true c.2⟩
      obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := digits_pick s.1
      simp only [Bool.cond_true, polyEv_cons, hn, and_self, ite_true, mul_one]
      congr 2
      simp [monoEv, certPt, Fin.prod_univ_succ, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]

theorem ev_swapVar (p : DomPoly) :
    ev (certPt r₁ r₂ h u w) (subst swapVar p) = polyEv p (certPt r₂ r₁ h w u) := by
  rw [ev_subst]
  congr 1
  funext k
  fin_cases k <;> simp [swapVar, ev_s₁, ev_s₂, ev_x, ev_y] <;> simp [ev, certPt]

variable {r₁ r₂ h u w}

theorem ev_coefE (hD : denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ≠ 0) (i j : ℕ) :
    ev (certPt r₁ r₂ h u w) (coefE i j) =
      denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 * startCoef i j r₁ r₂ h u w := by
  simp only [coefE, ev_add', ev_mul', ev_data, ev_den, startCoef, startSum, startEval_pick]
  field_simp

theorem ev_coefS (hD : denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ≠ 0) (i j : ℕ) :
    ev (certPt r₁ r₂ h u w) (coefS i j) =
      denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 * startCoef i j r₂ r₁ h w u := by
  simp only [coefS, ev_add', ev_mul', ev_swapVar, ev_den, startCoef, startSum, startEval_pick,
    denA_swap]
  field_simp

theorem ev_sumE (v : Fin 11 → ℝ) (e : Fin 12 → CertExpr) : ev v (sumE e) = ∑ i, ev v (e i) := by
  simp only [sumE, ev_add', Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Fin.succ]
  ring

/-! ### The three integrands -/

/-- The sum of twelve terms at the point and at the reflected point. -/
theorem sum_stdEq {e : CertExpr → CertExpr → CertExpr → CertExpr → CertExpr → Fin 12 → CertExpr}
    {c : ℝ → ℝ → ℝ → Fin 12 → ℝ}
    (H : ∀ i, StdEq (certPt r₁ r₂ h u w) s₁ s₂ g x y e c i) :
    ev (certPt r₁ r₂ h u w) (sumE (e s₁ s₂ g x y)) =
      16 * r₁ ^ 2 * r₂ ^ 2 * denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 * stdSum c r₁ r₂ h u w := by
  rw [ev_sumE, stdSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := H i
  simp only [StdEq, ev_s₁, ev_s₂, ev_g, ev_x, ev_y] at k
  rw [k]; ring

theorem sum_stdEq_swap
    {e : CertExpr → CertExpr → CertExpr → CertExpr → CertExpr → Fin 12 → CertExpr}
    {c : ℝ → ℝ → ℝ → Fin 12 → ℝ}
    (H : ∀ i, StdEq (certPt r₁ r₂ h u w) s₂ s₁ g y x e c i) :
    ev (certPt r₁ r₂ h u w) (sumE (e s₂ s₁ g y x)) =
      16 * r₁ ^ 2 * r₂ ^ 2 * denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 * stdSum c r₂ r₁ h w u := by
  rw [ev_sumE, stdSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := H i
  simp only [StdEq, ev_s₁, ev_s₂, ev_g, ev_x, ev_y, denA_swap] at k
  rw [k]; ring

section
variable (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (h₃ : r₁ + r₂ - 2 * h ≠ 0)
  (hD : denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ≠ 0)
include h₁ h₂ h₃ hD

private theorem side : ev (certPt r₁ r₂ h u w) s₁ ≠ 0 ∧ ev (certPt r₁ r₂ h u w) s₂ ≠ 0 ∧
    ev (certPt r₁ r₂ h u w) s₁ + ev (certPt r₁ r₂ h u w) s₂ -
      2 * ev (certPt r₁ r₂ h u w) g ≠ 0 ∧
    denA (ev (certPt r₁ r₂ h u w) s₁ + ev (certPt r₁ r₂ h u w) s₂ -
      2 * ev (certPt r₁ r₂ h u w) g) (ev (certPt r₁ r₂ h u w) s₁) (ev (certPt r₁ r₂ h u w) s₂)
        (ev (certPt r₁ r₂ h u w) x) (ev (certPt r₁ r₂ h u w) y) ≠ 0 := by
  simp only [ev_s₁, ev_s₂, ev_g, ev_x, ev_y]
  exact ⟨h₁, h₂, h₃, hD⟩

private theorem side' : ev (certPt r₁ r₂ h u w) s₂ ≠ 0 ∧ ev (certPt r₁ r₂ h u w) s₁ ≠ 0 ∧
    ev (certPt r₁ r₂ h u w) s₂ + ev (certPt r₁ r₂ h u w) s₁ -
      2 * ev (certPt r₁ r₂ h u w) g ≠ 0 ∧
    denA (ev (certPt r₁ r₂ h u w) s₂ + ev (certPt r₁ r₂ h u w) s₁ -
      2 * ev (certPt r₁ r₂ h u w) g) (ev (certPt r₁ r₂ h u w) s₂) (ev (certPt r₁ r₂ h u w) s₁)
        (ev (certPt r₁ r₂ h u w) y) (ev (certPt r₁ r₂ h u w) x) ≠ 0 := by
  simp only [ev_s₁, ev_s₂, ev_g, ev_x, ev_y, denA_swap]
  exact ⟨h₂, h₁, by rwa [add_comm r₂ r₁], hD⟩

theorem ev_pairX : ev (certPt r₁ r₂ h u w) pairX =
    16 * r₁ ^ 2 * r₂ ^ 2 * denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 *
      ((startCoef 0 0 r₁ r₂ h u w - stdSum certX r₁ r₂ h u w) +
        (startCoef 0 0 r₂ r₁ h w u - stdSum certX r₂ r₁ h w u)) := by
  obtain ⟨a1, a2, a3, a4⟩ := side h₁ h₂ h₃ hD
  obtain ⟨b1, b2, b3, b4⟩ := side' h₁ h₂ h₃ hD
  simp only [pairX, ev_sub', ev_add', ev_mul', ev_pow', ev_int, ev_s₁, ev_s₂, ev_coefE hD,
    ev_coefS hD, sum_stdEq (ev_stdExprX a1 a2 a3 a4), sum_stdEq_swap (ev_stdExprX b1 b2 b3 b4)]
  push_cast; ring

theorem ev_pairA : ev (certPt r₁ r₂ h u w) pairA =
    16 * r₁ ^ 2 * r₂ ^ 2 * denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 *
      ((startA r₁ r₂ h u w - stdSum certA r₁ r₂ h u w) +
        (startB r₂ r₁ h w u - stdSum certB r₂ r₁ h w u)) := by
  obtain ⟨a1, a2, a3, a4⟩ := side h₁ h₂ h₃ hD
  obtain ⟨b1, b2, b3, b4⟩ := side' h₁ h₂ h₃ hD
  simp only [pairA, ev_sub', ev_add', ev_mul', ev_pow', ev_int, ev_s₁, ev_s₂, ev_g, ev_coefE hD,
    ev_coefS hD, sum_stdEq (ev_stdExprA a1 a2 a3 a4), sum_stdEq_swap (ev_stdExprB b1 b2 b3 b4),
    startA, startB]
  push_cast; ring

theorem ev_pairO : ev (certPt r₁ r₂ h u w) pairO =
    16 * r₁ ^ 2 * r₂ ^ 2 * denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 *
      ((startO r₁ r₂ h u w - stdSum certO r₁ r₂ h u w) +
        (startO r₂ r₁ h w u - stdSum certO r₂ r₁ h w u)) := by
  obtain ⟨a1, a2, a3, a4⟩ := side h₁ h₂ h₃ hD
  obtain ⟨b1, b2, b3, b4⟩ := side' h₁ h₂ h₃ hD
  simp only [pairO, ev_sub', ev_add', ev_mul', ev_int, ev_s₁, ev_s₂, ev_g, ev_coefE hD, ev_coefS hD,
    sum_stdEq (ev_stdExprO a1 a2 a3 a4), sum_stdEq_swap (ev_stdExprO b1 b2 b3 b4),
    startO]
  push_cast; field_simp; ring

end

end QED.TotalProof.Lbl.Cert

end
