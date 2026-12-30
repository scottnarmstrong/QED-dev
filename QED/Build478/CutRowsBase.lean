/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsSound
public import QED.FourLoop.GroupV.Rows.DerivativeRows

/-! # Binding the initial Laurent rows to their exact change-of-basis identities -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

variable {N n : ℕ}

/-- Check the cross products of a base Laurent row against an exact row of the physical function. -/
def baseRange (K s v : ℕ) (exactRow : Further) (r : ℕ → FracPoly) (a n : ℕ) : Bool :=
  (List.range' a n).all fun j => sumTest (K+v) (r j).den
    [(r j, exactRow.1), (⟨1, exactRow.get j⟩, shiftL s [-1])]

/-- The checked cross products imply the Laurent base representation. -/
theorem checked_base {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s K v : ℕ}
    {exactRow : Further} {r : ℕ → FracPoly}
    (hExact : IsCombination (𝓝[>] (0 : ℝ)) H Y exactRow)
    (hLead : leadTest v v exactRow.1 = true)
    (hBase : baseRange K s v exactRow r 0 N = true) :
    Rep H Y s K (fun j => (r j).poly) := by
  obtain ⟨_, hfact, hu⟩ := leadTest_sound hLead
  refine base (L := intPoly exactRow.1) (D := unitLead v exactRow.1)
    (g := fun j => intPoly (exactRow.get j)) ?_ hfact hu (fun j => ?_)
  · simpa only [eval_intPoly, IsCombination] using hExact
  · have h := List.all_eq_true.mp hBase j.val (by simp [← List.range_eq_range'])
    have hh := sumTest_sound h
    change X^(K+v) ∣ (r j).poly * intPoly exactRow.1 +
      ((FracPoly.mk 1 (exactRow.get j)).poly * intPoly (shiftL s [-1]) + 0) at hh
    rw [intPoly_shift, intPoly_neg_one] at hh
    simp only [FracPoly.poly, Nat.cast_one, inv_one, C_1, one_mul, add_zero] at hh
    convert hh using 1
    simp only [FracPoly.poly]
    ring

/-- The exact base test binds the row to the indicated physical function under the change. -/
theorem exact_base_of_test {l : MatrixRows} {g : ℕ → List (ℕ × ℕ × List ℤ)}
    {G : ℝ → Fin n → ℝ} {i : Fin n} {X : Further} {B D d : ℕ}
    (hl : (List.range N).map g = l) (hb : baseTest g N B D d i X = true) :
    IsCombination (𝓝[>] (0 : ℝ))
      (fun t (j : Fin N) => ∑ a : Fin n, aeval t (storedMatrix N n l j a) * G t a)
      (fun t => G t i) X := by
  have hbase := baseTest_sound (i := i) hl hb
  refine .of_forall fun x => ?_
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hbase, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

end

end QED.FourLoop.GroupV.CutRows
