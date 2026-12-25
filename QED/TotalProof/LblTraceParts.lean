/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomPolySound
public import QED.TotalProof.LblRedStatements
public import QED.TotalProof.LblTraceWire
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The parts of the light-by-light trace identity

Statements which together give `TraceForm`:

* `PartWords`: the degree `2 n` part of the closed loop is the sum of chiral words `loopSum`;
* `PartReverse`: reversing the closed loop pairs the twelve terms, with `u` and `ρ` exchanged;
* `PartElectron`: the contraction with the electron line is computed by `parts`;
* `PartTrace`: a sum of products of traces is the polynomial `value` in scalar products;
* `PartSlots`, `PartFinal`: the polynomials of the six slots, and their sum after the substitution
  of the Feynman parameters.

`traceForm_of_parts` is the composition.
-/

@[expose] public section

open Matrix Complex
open QED.ThreeLoopD.SetDTrace
open QED.ChainProof.SetDModel (DomPoly domToPoly)

namespace QED.TotalProof.Lbl.Tr

/-! ### Matrices and numbers attached to the letters -/

/-- The upper right block of the Euclidean slash of a real vector. -/
noncomputable def blk (v : Fin 4 → ℝ) : M2 := ∑ μ, (v μ : ℂ) • sig μ

/-- The momentum of the loop line `q`; `loopNumerator` is `1` minus its slash. -/
def lineE (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (q : Fin 3) : Fin 4 → ℝ :=
  (![0, k₁, k₃] : Fin 3 → Fin 4 → ℝ) q - x • k₁ - y • k₃

/-- The matrices of the letters which are not summation indices. -/
noncomputable def vecE (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) : ℕ → M2
  | 7 => blk k₁
  | 8 => blk k₃
  | 9 => blk (lineE k₁ k₃ x y 0)
  | 10 => blk (lineE k₁ k₃ x y 1)
  | 11 => blk (lineE k₁ k₃ x y 2)
  | _ => 0

/-- The value of a sum of products of traces. -/
noncomputable def tVal (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (l : TSum) : ℂ :=
  (l.map fun t => (t.2 : ℂ) * trP ε A φ t.1).sum

/-- The value of a packed polynomial. -/
noncomputable def pev (v : Fin 11 → ℂ) (p : DomPoly) : ℂ := MvPolynomial.aeval v (domToPoly p)

/-- The scalar products in the order of `dots`: with the axis `(i, 0, 0, 0)`, then among the loop
lines. -/
noncomputable def dotE (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) : Fin 11 → ℂ :=
  let V := lineE k₁ k₃ x y
  let d := fun q r => ((∑ μ, V q μ * V r μ : ℝ) : ℂ)
  ![I * V 0 0, I * V 1 0, I * V 2 0, d 0 0, d 0 1, d 0 2, d 1 1, d 1 2, d 2 2, 0, 0]

/-! ### The tensors -/

/-- The part of degree `2 n` in the loop momentum, for `n = 0, 1, 2`. -/
noncomputable def loopTens (σ : Fin 6) (j : Fin 4) (n : Fin 3) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  let H := loopVertex σ j a u ρ
  let S := fun i => loopNumerator k₁ k₃ x y (loopLine σ j i)
  (![loopNum₀ H S, loopNum₂ H S, loopNum₄ H S] : Fin 3 → ℂ) n

/-- The electron line without its denominators. -/
noncomputable def lineNum (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  trace (gammaE (a 0) * numE m (restE m - castE k₁) * gammaE (a 1) *
    numE m (restE m - castE k₃) * gammaE (a 2) * pauliE m u ρ)

/-! ### The parts -/

/-- The loop as a sum of chiral words, for both assignments of the flags. -/
def PartWords : Prop :=
  ∀ (σ : Fin 6) (j : Fin 4) (n : Fin 3) (l : TSum), loopSum σ j n = some l →
    ∀ (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (ε : ℕ) (φ : ℕ → Fin 4),
      loopTens σ j n k₁ k₃ x y ![φ 0, φ 1, φ 2] (φ 3) (φ 4) = tVal ε (vecE k₁ k₃ x y) φ l

/-- The six slots which are computed. -/
def slotA : Fin 6 → Fin 6 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 3), (2, 2), (2, 3)]

/-- Their partners under reversal of the loop. -/
def slotB : Fin 6 → Fin 6 × Fin 4 := ![(2, 1), (1, 2), (5, 3), (3, 3), (3, 2), (4, 3)]

/-- Reversal of the closed loop. -/
def PartReverse : Prop :=
  ∀ (i : Fin 6) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4),
    loopTerm (slotB i).1 (slotB i).2 k₁ k₃ x y a u ρ =
      loopTerm (slotA i).1 (slotA i).2 k₁ k₃ x y a ρ u

/-- The contraction of the electron line with any tensor given by chiral words. -/
def PartElectron : Prop :=
  ∀ (l p q : TSum), parts l = some (p, q) →
    ∀ (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (A : ℕ → M2), A 7 = blk k₁ → A 8 = blk k₃ →
      ∀ T : (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ,
        (∀ (ε : ℕ) (φ : ℕ → Fin 4), T ![φ 0, φ 1, φ 2] (φ 3) (φ 4) = tVal ε A φ l) →
          ∀ φ : ℕ → Fin 4,
            ∑ a : Fin 3 → Fin 4, ∑ u, ∑ ρ, lineNum m k₁ k₃ a u ρ * T a u ρ =
              (m : ℂ) ^ 2 / 2 * ((tVal 0 A φ p + m * tVal 0 A φ q) +
                (tVal 1 A φ p + m * tVal 1 A φ q))

/-- Traces of words in the vectors are polynomials in the scalar products, for both assignments of
the flags. -/
def PartTrace : Prop :=
  ∀ (l : TSum) (p : DomPoly), value l = some p →
    ∀ (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (ε : ℕ) (φ : ℕ → Fin 4),
      tVal ε (vecE k₁ k₃ x y) φ l = pev (dotE k₁ k₃ x y) p

/-- The polynomials of the six slots. -/
def PartSlots (F : Fin 6 → Fin 3 → DomPoly × DomPoly) : Prop :=
  ∀ (i : Fin 6) (n : Fin 3), slot (slotA i).1 (slotA i).2 n = some (F i n)

/-- The three polynomials of the result. -/
def startPolys : Fin 3 → DomPoly := ![startPoly₀, startPoly₁, startPoly₂]

/-- The coefficients of the three degrees. -/
noncomputable def degCoef : Fin 3 → ℂ := ![2, 1 / 2, 1 / 4]

/-- The sum of the six slots after substitution of the Feynman parameters. -/
def PartFinal (F : Fin 6 → Fin 3 → DomPoly × DomPoly) : Prop :=
  ∀ (n : Fin 3) (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ),
    2 * degCoef n * ∑ i, sdTraceRouteSign (slotA i).1 *
        (loopWeight (slotA i).1 (slotA i).2 x y : ℂ) * ((m : ℂ) ^ 2 *
          (pev (dotE k₁ k₃ x y) (F i n).1 + m * pev (dotE k₁ k₃ x y) (F i n).2)) =
      -(m : ℂ) * startEval (axisPow m k₁ k₃)
        (fun k => (startPoint (sqE k₁) (sqE k₃) (∑ μ, k₁ μ * k₃ μ) m x y k : ℂ)) (startPolys n)

/-! ### The composition -/

theorem slot_eq_some {σ j n : ℕ} {F : DomPoly × DomPoly} (h : slot σ j n = some F) :
    ∃ l p q, loopSum σ j n = some l ∧ parts l = some (p, q) ∧ value p = some F.1 ∧
      value q = some F.2 := by
  rw [slot] at h
  split at h
  · simp at h
  · rename_i l hl
    split at h
    · simp at h
    · rename_i p q hp
      split at h
      · rename_i G₁ G₂ h1 h2
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨l, p, q, hl, hp, h1, h2⟩
      · simp at h

theorem lineNum_swap (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineNum m k₁ k₃ a ρ u = -lineNum m k₁ k₃ a u ρ := by
  have h : pauliE m ρ u = -pauliE m u ρ := by
    rw [pauliE, pauliE, ← neg_sub (gammaE ρ * gammaE u), Matrix.mul_neg, Matrix.neg_mul]
  rw [lineNum, lineNum, h, Matrix.mul_neg, trace_neg]

/-- The contraction of the electron line with one term of the loop. -/
noncomputable def slotSum (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (s : Fin 6 × Fin 4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u, ∑ ρ, lineNum m k₁ k₃ a u ρ * loopTerm s.1 s.2 k₁ k₃ x y a u ρ

theorem slotSum_partner (hR : PartReverse) (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (i : Fin 6) :
    slotSum m k₁ k₃ x y (slotB i) = -slotSum m k₁ k₃ x y (slotA i) := by
  simp only [slotSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [hR, lineNum_swap, neg_mul]

theorem slotSum_eq {F : Fin 6 → Fin 3 → DomPoly × DomPoly} (hW : PartWords) (hE : PartElectron)
    (hT : PartTrace) (hS : PartSlots F) (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (i : Fin 6) :
    slotSum m k₁ k₃ x y (slotA i) = (loopWeight (slotA i).1 (slotA i).2 x y : ℂ) *
      ∑ n : Fin 3, degCoef n / (loopDen k₁ k₃ x y : ℂ) ^ (3 - (n : ℕ)) * ((m : ℂ) ^ 2 *
        (pev (dotE k₁ k₃ x y) (F i n).1 + m * pev (dotE k₁ k₃ x y) (F i n).2)) := by
  have key : ∀ n : Fin 3, ∑ a : Fin 3 → Fin 4, ∑ u, ∑ ρ, lineNum m k₁ k₃ a u ρ *
      loopTens (slotA i).1 (slotA i).2 n k₁ k₃ x y a u ρ = (m : ℂ) ^ 2 *
        (pev (dotE k₁ k₃ x y) (F i n).1 + m * pev (dotE k₁ k₃ x y) (F i n).2) := by
    intro n
    obtain ⟨l, p, q, h1, h2, h3, h4⟩ := slot_eq_some (hS i n)
    rw [hE l p q h2 m k₁ k₃ (vecE k₁ k₃ x y) rfl rfl _
      (fun ε φ => hW _ _ n l h1 k₁ k₃ x y ε φ) (fun _ => 0)]
    simp only [hT _ _ h3, hT _ _ h4]
    ring
  simp only [← key, slotSum, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [Fin.sum_univ_three, loopTerm, loopTens, degCoef, cons_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.sub_zero, Nat.reduceSub, pow_one, div_eq_mul_inv, mul_inv]
  ring

/-- **The trace identity from its parts.** -/
theorem traceForm_of_parts {F : Fin 6 → Fin 3 → DomPoly × DomPoly} (hW : PartWords)
    (hR : PartReverse) (hE : PartElectron) (hT : PartTrace) (hS : PartSlots F)
    (hF : PartFinal F) : TraceForm := by
  intro m k₁ k₃ x y
  set B := slotSum m k₁ k₃ x y with hB
  have h1 : ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      electronLine m k₁ k₃ a u ρ * loopParam k₁ k₃ x y a u ρ =
        (∑ σ : Fin 6, sdTraceRouteSign σ * ((sdTraceActiveSlots σ).map fun j => B (σ, j)).sum) /
          (electronDen m k₁ * electronDen m k₃) := by
    have hl : ∀ a u ρ, electronLine m k₁ k₃ a u ρ =
        lineNum m k₁ k₃ a u ρ / (electronDen m k₁ * electronDen m k₃) := fun _ _ _ => rfl
    simp only [hl, hB, slotSum, loopParam, Fin.sum_univ_six, sdTraceActiveSlots, cons_val,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_div, add_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => ?_
    ring
  have h2 : ∑ σ : Fin 6, sdTraceRouteSign σ *
      ((sdTraceActiveSlots σ).map fun j => B (σ, j)).sum =
        2 * ∑ i, sdTraceRouteSign (slotA i).1 * B (slotA i) := by
    have h := slotSum_partner hR m k₁ k₃ x y
    have b0 : B (2, 1) = -B (0, 1) := h 0
    have b1 : B (1, 2) = -B (0, 2) := h 1
    have b2 : B (5, 3) = -B (0, 3) := h 2
    have b3 : B (3, 3) = -B (1, 3) := h 3
    have b4 : B (3, 2) = -B (2, 2) := h 4
    have b5 : B (4, 3) = -B (2, 3) := h 5
    simp only [Fin.sum_univ_six, sdTraceActiveSlots, sdTraceRouteSign, slotA, cons_val,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b0, b1, b2, b3, b4, b5]
    ring
  rw [h1, h2]
  congr 1
  simp only [hB, slotSum_eq hW hE hT hS]
  have h3 := fun n => hF n m k₁ k₃ x y
  set D : ℂ := (loopDen k₁ k₃ x y : ℂ)
  set st := fun n => startEval (axisPow m k₁ k₃)
    (fun k => (startPoint (sqE k₁) (sqE k₃) (∑ μ, k₁ μ * k₃ μ) m x y k : ℂ)) (startPolys n) with hst
  have h4 : -(m : ℂ) * startSum (axisPow m k₁ k₃)
      (fun k => (startPoint (sqE k₁) (sqE k₃) (∑ μ, k₁ μ * k₃ μ) m x y k : ℂ)) D =
        ∑ n : Fin 3, (-(m : ℂ) * st n) / D ^ (3 - (n : ℕ)) := by
    simp only [startSum, hst, startPolys, Fin.sum_univ_three, cons_val, Fin.val_zero, Fin.val_one,
      Fin.val_two, Nat.sub_zero, Nat.reduceSub, pow_one]
    ring
  rw [h4]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hst, ← h3 n, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end QED.TotalProof.Lbl.Tr

end
