/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestAnchor
public import QED.ChainProof.SetDWardPropDeriv

/-! # The four propagator slots of each anchored box -/

public section

open scoped Matrix.Norms.Operator
open Complex

namespace QED.ChainProof.SetDNest

open QED.OneLoop (electronPropagator)

/-- For each gap, the four slots in trace order, with the row number and the flag that indicates
whether the slot carries the added external momentum. -/
@[expose] def sdSlots (j : Fin 3) : Fin 4 → Fin 3 × Bool :=
  (![ ![(2, true), (1, true), (0, true), (0, false)],
      ![(2, true), (1, true), (1, false), (0, false)],
      ![(2, true), (2, false), (1, false), (0, false)]] : Fin 3 → Fin 4 → _) j

/-- The constant matrices before the slots, in trace order. -/
@[expose] def sdSlotGammas (A B C G : SetDSpinMatrix) (j : Fin 3) : Fin 4 → SetDSpinMatrix :=
  (![![C, B, A, G], ![C, B, G, A], ![C, G, B, A]] : Fin 3 → _) j

/-- A trace with one matrix preceding each of the four propagator slots. -/
@[expose] noncomputable def sdSlotTrace (H S : Fin 4 → SetDSpinMatrix) : ℂ :=
  (H 0 * S 0 * H 1 * S 1 * H 2 * S 2 * H 3 * S 3).trace

/-- The momentum in a slot of one of the gap terms. -/
@[expose] def sdSlotMomentum (j : Fin 3) (L a b q : Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  (![L, L - a, L - a - b] : Fin 3 → _) (sdSlots j i).1 +
    if (sdSlots j i).2 then q else 0

/-- Re-express a gap as a four-slot matrix word. -/
theorem sd_anchoredBox_eq_slotTrace (M ε : ℝ) (A B C G : SetDSpinMatrix)
    (L a b q : Fin 4 → ℝ) (j : Fin 3) :
    sdAnchoredBox M ε A B C G L a b q j =
      sdSlotTrace (sdSlotGammas A B C G j)
        (fun i => electronPropagator M ε (sdSlotMomentum j L a b q i)) := by
  fin_cases j <;>
    simp [sdAnchoredBox, sdTriangleWord, sdSlotTrace, sdSlotGammas, sdSlotMomentum, sdSlots,
      Matrix.mul_assoc, add_comm]

/-- The product rule for the four propagators of a trace. -/
theorem sd_hasDerivAt_slotTrace (H : Fin 4 → SetDSpinMatrix)
    (S : ℝ → Fin 4 → SetDSpinMatrix) (S' : Fin 4 → SetDSpinMatrix) (x : ℝ)
    (hS : ∀ i, HasDerivAt (fun h => S h i) (S' i) x) :
    HasDerivAt (fun h => sdSlotTrace H (S h))
      (∑ i : Fin 4, sdSlotTrace H (Function.update (S x) i (S' i))) x := by
  let T : SetDSpinMatrix →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 4) ℝ ℂ).toContinuousLinearMap
  have h₀ := (hS 0).const_mul (H 0)
  have h₁ := (h₀.mul_const (H 1)).mul (hS 1)
  have h₂ := (h₁.mul_const (H 2)).mul (hS 2)
  have hh := (h₂.mul_const (H 3)).mul (hS 3)
  refine (T.hasFDerivAt.comp_hasDerivAt x hh).congr_deriv ?_
  change Matrix.trace (_ : SetDSpinMatrix) = _
  simp [sdSlotTrace, Fin.sum_univ_four, Function.update, Matrix.add_mul,
    Matrix.trace_add]

/-- Differentiation for an individual anchored ordering. The varying slots get one differentiated
propagator each, while the independent momenta and the constant matrices stay fixed. -/
theorem sd_deriv_anchoredBox (M ε : ℝ) (hε : 0 < ε) (A B C G : SetDSpinMatrix)
    (L a b q v : Fin 4 → ℝ) (j : Fin 3) :
    deriv (fun h : ℝ => sdAnchoredBox M ε A B C G L a b (q + h • v) j) 0 =
      ∑ i : Fin 4, sdSlotTrace (sdSlotGammas A B C G j)
        (Function.update
          (fun k => electronPropagator M ε (sdSlotMomentum j L a b q k)) i
          (if (sdSlots j i).2 then sdPropDerivative M ε (sdSlotMomentum j L a b q i) v
            else 0)) := by
  let S (h : ℝ) (i : Fin 4) := electronPropagator M ε (sdSlotMomentum j L a b (q + h • v) i)
  let S' (i : Fin 4) :=
    if (sdSlots j i).2 then sdPropDerivative M ε (sdSlotMomentum j L a b q i) v else 0
  have hS (i : Fin 4) : HasDerivAt (fun h => S h i) (S' i) 0 := by
    let p : Fin 4 → ℝ := (![L, L - a, L - a - b] : Fin 3 → _) (sdSlots j i).1
    by_cases h : (sdSlots j i).2
    · have he (t : ℝ) : sdSlotMomentum j L a b (q + t • v) i = (p + q) + t • v := by
        simp [sdSlotMomentum, p, h, add_assoc]
      have hq : sdSlotMomentum j L a b q i = p + q := by simp [sdSlotMomentum, p, h]
      simpa only [S, S', he, h, ite_true, zero_smul, add_zero, hq] using
        sd_hasDerivAt_propagator M ε hε (p + q) v 0
    · have he (t : Fin 4 → ℝ) : sdSlotMomentum j L a b t i = p := by
        simp [sdSlotMomentum, p, h]
      have hz : S' i = 0 := by simp [S', h]
      rw [hz, show (fun t => S t i) = (fun _ => electronPropagator M ε p) from
        funext fun _ => congrArg (electronPropagator M ε) (he _)]
      exact hasDerivAt_const (0 : ℝ) (electronPropagator M ε p)
  simp only [sd_anchoredBox_eq_slotTrace]
  exact (sd_hasDerivAt_slotTrace _ S S' 0 hS).deriv.trans (by simp [S, S'])

end QED.ChainProof.SetDNest

end
