/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointSelection
public import QED.FourLoop.GroupV.OtherFive.JointBounds
public import QED.FourLoop.GroupV.OtherFive.JointEndTests

/-!
# Constructing the two pieces of the single row from their tests

All leg intervals, endpoint rates, and derivative tests refer to the
same selected solution. The shell and infinity tests may use different
changes of coordinates.
-/

open QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Inputs of the leg checks. `growth` is fixed by the numerator degree. -/
structure RowTests {n : ℕ} {D : Family n} {P : Equations D} (S : Selection P) where
  edge : Fin 857 → ℕ
  B : Fin 857 → ℚ
  bounds : Estimates S.G edge degree B
  zero : SizesAtZero S.G
  infinity : SizesAtInfinity S.G
  r : RowFunctions (n := 857)
  r' : RowFunctions (n := 857)
  lower : RowFromZeroTests S.G r S.e S.m P.bad zero edge (fun _ => B)
  upper : IntervalTests S.G r' S.e S.m P.bad infinity
    (fun k i => B i * r'.D.x (k + 1) ^ degree i) degree B

namespace RowTests

variable {n : ℕ} {D : Family n} {P : Equations D} {S : Selection P} (T : RowTests S)

/-- Successive strict inequalities compare any two cuts of the same finite row. -/
private theorem cut_mono {m : ℕ} {p : ℕ → ℝ} (h : ∀ j < m, p j < p (j + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : p i ≤ p j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (h j (by omega)).le

/-- The lower tests already imply that every cut is between zero and one. -/
theorem before (k : ℕ) (hk : k ≤ T.lower.l) :
    0 ≤ T.r.D.x k ∧ T.r.D.x (k + 1) ≤ 1 := by
  have mono : ∀ j < T.lower.l + 1, (T.r.D.row T.r.N).p j < (T.r.D.row T.r.N).p (j + 1) :=
    fun j hj => T.lower.legs.mono j (by omega)
  have h1 := T.lower.legs.pos.trans (cut_mono mono (Nat.zero_le k) (by omega))
  have h2 := (cut_mono mono (Nat.succ_le_succ hk) le_rfl).trans_eq T.lower.last
  change (0 : ℝ) ≤ (T.r.D.x k : ℝ) at h1
  change (T.r.D.x (k + 1) : ℝ) ≤ 1 at h2
  exact_mod_cast And.intro h1 h2

/-- Every cut of the upper tests is at least one. -/
theorem after (k : ℕ) (hk : k < T.r'.D.K) : 1 ≤ T.r'.D.x k := by
  have h := cut_mono T.upper.legs.mono (Nat.zero_le k) hk.le
  rw [T.upper.first] at h
  change (1 : ℝ) ≤ (T.r'.D.x k : ℝ) at h
  exact_mod_cast h

/-- The lower leg tests include the matching of the constants at zero. -/
noncomputable def first : RowFromZero S.e S.m P.bad S.G T.r :=
  T.lower.row S.solution S.continuous fun k hk =>
    T.bounds.before (T.before k hk).1 (T.before k hk).2

/-- The upper leg tests include the weights and enclosures at infinity. -/
noncomputable def last : IntervalRow S.e S.m P.bad S.G T.r' :=
  T.upper.row S.solution S.continuous (fun k hk => T.bounds.after (T.after k hk))
    (T.bounds.last T.upper.one)

end RowTests

end QED.FourLoop.GroupV.OtherFive
