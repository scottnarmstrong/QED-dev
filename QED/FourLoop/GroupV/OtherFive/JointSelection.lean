/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointPath

/-!
# The 857 equations used by the numerical row

One can prove only these equations or retain all 884 functions until
after the limit. In the latter case the 27 deleted columns have to vanish
in all 857 retained equations.
-/

open QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Place the selected functions in the system proved by the path certificates. -/
structure Selection {n : ℕ} {D : Family n} (P : Equations D) where
  f : Fin 857 → Fin n
  inj : Function.Injective f
  powers : ∀ i, D.power (f i) = degree i
  closed : ∀ i j, j ∉ Set.range f → P.m (f i) j = 0

namespace Selection

/-- The path has already been restricted to the required functions. -/
def direct {D : Family 857} (P : Equations D) (h : ∀ i, D.power i = degree i) :
    Selection P where
  f := id
  inj := Function.injective_id
  powers := h
  closed _ j hj := (hj ⟨j, rfl⟩).elim

/-- Restriction in the order of `path884.closed`, after the limit in the dimension. -/
def ofFull {D : Family 884} (P : Equations D) (h : ∀ i, D.power (fullSlot i) = degree i)
    (hc : Closed P.m) : Selection P where
  f := fullSlot
  inj := fullSlot_injective
  powers := h
  closed := hc

variable {n : ℕ} {D : Family n} {P : Equations D} (S : Selection P)

/-- These are the same factors as in the shell coefficients. -/
theorem den_eq (i : Fin 857) : D.den (S.f i) = divisor i := by
  rw [Family.den, S.powers, divisor]

/-- The denominator of a squared numerator is four. -/
theorem square_den {i : Fin 857} (hi : degree i = 2) : D.den (S.f i) = 4 := by
  rw [S.den_eq, divisor, hi]

/-- The leading polynomials in the selected system. -/
def lead (i : Fin 857) : Polynomial ℤ := P.e (S.f i)

/-- Matrix entries on the retained indices. -/
def coeff (i j : Fin 857) : Polynomial ℤ := P.m (S.f i) (S.f j)

/-- The leading coefficient at a real argument. -/
noncomputable def e (i : Fin 857) (t : ℝ) := (S.lead i).aeval t

/-- The matrix coefficient at a real argument. -/
noncomputable def m (i j : Fin 857) (t : ℝ) := (S.coeff i j).aeval t

/-- The normalized functions in the order used for transport. -/
noncomputable def G (t : ℝ) (i : Fin 857) : ℝ := D.value t (S.f i)

/-- Restriction preserves the test off the singular points. -/
theorem good : GoodLead S.lead P.bad := fun i => P.good (S.f i)

/-- All selected coefficients are continuous polynomials. -/
theorem continuous : Coeffs S.e S.m P.bad :=
  ⟨fun i => (S.lead i).continuous_aeval, fun i j => (S.coeff i j).continuous_aeval, S.good⟩

/-- Restriction only uses a support check on the polynomial matrix. -/
theorem restrict (sol : Solution (fun i (t : ℝ) => (P.e i).aeval t)
    (fun i j (t : ℝ) => (P.m i j).aeval t) D.value) : Solution S.e S.m S.G :=
  solution_restrict sol S.inj fun i j hj t _ => by simp only [S.closed i j hj, map_zero]

/-- The checked tables give the selected solution. -/
theorem solution : Solution S.e S.m S.G := S.restrict P.solution

end Selection

end QED.FourLoop.GroupV.OtherFive
