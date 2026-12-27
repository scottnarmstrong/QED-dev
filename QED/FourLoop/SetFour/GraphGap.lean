/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphPower

/-!
# One shift of the energies for all graphs of a group

`ProjLines.Gap b` says that after the shift `b` of the energies of the loop momenta every line has
at rest an energy smaller than its mass. For the graphs of IV(b), IV(c) and IV(d) the shifts
`β • b₀` have this property for all small `β > 0`, with one vector `b₀` for the group:

* `gap_chordB`, `gap_massB`, `gap_plain`: `b₀ = (1, 0, …, 0)`;
* `gap_chordC`: `b₀ = (1, 0, 0, -1)`, `gap_massC`: `b₀ = (1, 0, 0)`;
* `gap_graphD`: `b₀ = (1, 0, 0, 0)`.

The open electron has the energy `m` at rest, equal to its mass, so `β = 0` is excluded.
-/

@[expose] public section

open QED.PowerCounting
open QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.FourLoop.Ring

/-- The change of the energy of a line under the shift `b`. -/
def rise (H : Host) (b : Fin H.l → ℤ) (j : Fin (lineCount H)) : ℤ := ∑ s, lineRow H j s * b s

/-- The coefficient of the rest energy in the energy of a line. -/
def restCoeff (H : Host) (j : Fin (lineCount H)) : ℤ :=
  lineMomentum H j (.inr false) + lineMomentum H j (.inr true)

/-- The shift `b` lowers every line of the open electron and changes no line by more than `3`. -/
def Lowers (H : Host) (b : Fin H.l → ℤ) : Prop :=
  (∀ j : Fin H.m, let k := (j.castAdd (H.c + 1)).castAdd H.w
    restCoeff H k = 1 ∧ rise H b k < 0 ∧ -3 ≤ rise H b k) ∧
  (∀ j : Fin (H.c + 1), restCoeff H (loopLine H j) = 0 ∧ |rise H b (loopLine H j)| ≤ 3) ∧
  ∀ j : Fin H.w, restCoeff H (j.natAdd (H.m + (H.c + 1))) = 0 ∧
    |rise H b (j.natAdd (H.m + (H.c + 1)))| ≤ 3

instance (H : Host) (b : Fin H.l → ℤ) : Decidable (Lowers H b) := by
  unfold Lowers
  infer_instance

/-- **All small shifts in the direction `b` are admissible.** -/
theorem Lowers.gap {H : Host} {b : Fin H.l → ℤ} (h : Lowers H b) {m M μ Λ β : ℝ}
    (hβ : 0 < β) (hm : 3 * β < m) (hM : 3 * β < M) (hμ : 3 * β < μ) (hΛ : 3 * β < Λ) :
    (hostLines H m M μ Λ).Gap fun s => β * b s := by
  have hoff (j) : (hostLines H m M μ Λ).off (fun s => β * b s) j =
      β * rise H b (denLine H j) + restCoeff H (denLine H j) * m := by
    simp only [ProjLines.off, hostLines, rise, restCoeff, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => by ring) ?_
    simp [restMomentum]
  have small {x : ℤ} {A : ℝ} (hx : |x| ≤ 3) (hA : 3 * β < A) :
      (β * x + (0 : ℤ) * m) ^ 2 < A ^ 2 := by
    have h1 : |(x : ℝ)| ≤ 3 := by exact_mod_cast hx
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    refine sq_lt_sq' ?_ ?_ <;> · push_cast; nlinarith
  rintro (j | j | ⟨j, s⟩)
  · obtain ⟨h1, h2, h3⟩ := h.1 j
    rw [hoff]
    change (β * (rise H b ((j.castAdd (H.c + 1)).castAdd H.w) : ℝ) +
      (restCoeff H ((j.castAdd (H.c + 1)).castAdd H.w) : ℝ) * m) ^ 2 < m ^ 2
    rw [h1]
    have h4 : (rise H b ((j.castAdd (H.c + 1)).castAdd H.w) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt h2
    have h5 : (-3 : ℝ) ≤ rise H b ((j.castAdd (H.c + 1)).castAdd H.w) := by exact_mod_cast h3
    refine sq_lt_sq' ?_ ?_ <;> · push_cast; nlinarith
  · obtain ⟨h1, h2⟩ := h.2.1 j
    rw [hoff]
    change (β * (rise H b (loopLine H j) : ℝ) + (restCoeff H (loopLine H j) : ℝ) * m) ^ 2 < M ^ 2
    rw [h1]
    exact small h2 hM
  · obtain ⟨h1, h2⟩ := h.2.2 j
    rw [hoff]
    change (β * (rise H b (j.natAdd (H.m + (H.c + 1))) : ℝ) +
      (restCoeff H (j.natAdd (H.m + (H.c + 1))) : ℝ) * m) ^ 2 < (if s then Λ else μ) ^ 2
    rw [h1]
    exact small h2 (by split_ifs <;> assumption)

theorem gap_chordB : ∀ i a, Lowers (chordB i a) ![1, 0, 0, 0] := by decide +kernel

theorem gap_massB : ∀ i v, Lowers (massB i v) ![1, 0, 0] := by decide +kernel

theorem gap_plain : ∀ i, Lowers (plain i) ![1, 0, 0] := by decide +kernel

theorem gap_chordC : ∀ i a, Lowers (chordC i a) ![1, 0, 0, -1] := by decide +kernel

theorem gap_massC : ∀ i v, Lowers (massC i v) ![1, 0, 0] := by decide +kernel

theorem gap_graphD : ∀ i a, Lowers (graphD i a) ![1, 0, 0, 0] := by decide +kernel

end QED.FourLoop.Ring

end
