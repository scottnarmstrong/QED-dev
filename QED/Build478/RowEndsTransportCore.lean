/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedEndFlow
public import QED.FourLoop.Passage.PathRowChange

/-! # Rational residual charges and regular finite endpoints -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset Filter Topology Matrix Set
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- The rational residual charge for one component of a far block. -/
noncomputable def blockFarErrorQ {N : ℕ} (B : Block) (A : ℕ) (j : Ord (fun _ : Fin N => 0)) : ℚ :=
  (2 ^ B.P)⁻¹ * (B.L.n / (B.L.h * B.L.Q ^ B.L.D) *
    ((B.L.Q / B.L.R : ℚ) ^ (1 + B.k j - A : ℤ) * ∑ t ∈ range B.L.es.length,
      (2 * (t : ℚ) / ((B.s + 2 * (B.L.κ t + A) - (2 * B.a + 2) : ℕ) : ℚ)) ^ t *
        2 ^ (B.L.es.getD t (0, 0)).2))

/-- The rational residual charge equals the real residual charge. -/
theorem cast_blockFarErrorQ {N : ℕ} (B : Block) (A : ℕ) (j : Ord (fun _ : Fin N => 0)) :
    (blockFarErrorQ B A j : ℝ) = B.farErr A j := by
  unfold blockFarErrorQ Block.farErr logBound
  push_cast
  rfl

/-- An order-zero sum has just one term for each function. -/
theorem orderZeroSum {N : ℕ} (f : Ord (fun _ : Fin N => 0) → ℝ) :
    (∑ j, f j) = ∑ i : Fin N, f ⟨i, 0⟩ := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Fin.sum_univ_one _

/-- Nonzero leading polynomials give continuous coefficients with a finite exceptional set. -/
theorem coeffsOfLeads {N : ℕ} {S : List Col}
    (h : ∀ i : Fin N, (eqLead S i).any (fun c => c != 0) = true) :
    ∃ bad, Coeffs (eqE (N := N) S) (eqM S) bad := by
  let leads := (List.finRange N).map fun (i : Fin N) => eqLead S i
  obtain ⟨bad, hbad⟩ := exists_finite_zeros leads (by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp (h i)
    exact ⟨c, hc, by simpa using hn⟩)
  exact ⟨bad, coeffs_eq fun i x _ hx => hbad _ (List.mem_map.mpr ⟨i, by simp, rfl⟩) x hx⟩

/-- The finite row pairing is continuous wherever the individual blocks are regular. -/
theorem finitePairContinuous {N : ℕ} {S : List Col} {Bs : List Block} {x : ℝ}
    {G : ℝ → Fin N → ℝ}
    (hc : ∀ B ∈ Bs, Off B.s B.a B.L.es.length (B.L.z x)) (hG : ContinuousAt G x) :
    ContinuousAt (fun t => ∑ j : Fin N, finRow Bs S (fun _ => 0) t ⟨j, 0⟩ * G t j) x := by
  have hU := (hasDerivAt_finRow (S := S) (o := fun _ : Fin N => 0) hc).continuousAt
  exact tendsto_finsetSum _ fun j _ =>
    ((continuousAt_pi.mp hU) ⟨j, 0⟩).mul ((continuousAt_pi.mp hG) j)

end QED.FourLoop.GroupV.LegsGraded.Feed478
