/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointFunctions
public import QED.FourLoop.GroupV.OtherFive.JointSystem
public import QED.FourLoop.GroupV.OtherFive.JointIdentity
public import QED.FourLoop.SetThree.Num.AssemblyPairs
import QED.FourLoop.Passage.RowUpTo

/-!
# The optional differential system for the joint row

Only identities between the normalized functions in dimension four
enter the interface. Their proof is independent of any record format.
The directional estimate can avoid this system altogether.
-/

open Filter QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The nonzero leading coefficients only need checking off the listed singular points. -/
def GoodLead {n : ℕ} (e : Fin n → Polynomial ℤ) (bad : Finset ℝ) : Prop :=
  ∀ i, ∀ t : ℝ, 0 < t → t ∉ bad → (e i).aeval t ≠ 0

/-- Each leading polynomial is nonzero at some positive argument. -/
theorem GoodLead.ne_zero {n : ℕ} {e : Fin n → Polynomial ℤ} {bad : Finset ℝ}
    (h : GoodLead e bad) (i : Fin n) : e i ≠ 0 := by
  intro h0
  obtain ⟨t, h2, h3⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset bad
  exact h i t h2 h3 (by rw [h0, map_zero])

/-- The holomorphic extension needed for each row, including auxiliary rows. -/
def Regular (S : QED.Algebra.RowCert.Side) : Prop :=
  ∀ z₀ < 1, QED.DimReg.Ext toFour z₀ 0 fun x => Path.sideVal S x.1 x.2

/-- Zero rows used to pad the column count have the required extension. -/
theorem regular_nil : Regular [] := fun _ _ =>
  (QED.DimReg.Ext.zero (m := 0)).congr (.of_forall fun x => by simp [Path.sideVal])

/-- A system usable by the existing numerical tests. -/
structure Equations {n : ℕ} (D : Family n) where
  e : Fin n → Polynomial ℤ
  m : Fin n → Fin n → Polynomial ℤ
  bad : Finset ℝ
  good : GoodLead e bad
  solution : Solution (fun i (t : ℝ) => (e i).aeval t)
    (fun i j (t : ℝ) => (m i j).aeval t) D.value

/-- It suffices to check the equations on the positive axis on any
set with a positive accumulation point for each equation. -/
def Equations.ofIdentities {n : ℕ} {D : Family n} {G : ℝ → Fin n → ℝ}
    {e : Fin n → Polynomial ℤ} {m : Fin n → Fin n → Polynomial ℤ}
    {bad : Finset ℝ} (good : GoodLead e bad)
    (ha : ∀ i, AnalyticOnNhd ℝ (fun t => G t i) (Set.Ioi 0))
    (agree : ∀ t : ℝ, 0 < t → ∀ i, D.value t i = G t i)
    (h : Identities G e m) : Equations D where
  e := e
  m := m
  bad := bad
  good := good
  solution := solution_congr (h.solution ha) fun t ht => funext (agree t ht)

end QED.FourLoop.GroupV.OtherFive
