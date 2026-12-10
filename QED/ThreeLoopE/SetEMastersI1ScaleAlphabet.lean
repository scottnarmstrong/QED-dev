/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleCollision
public import QED.ThreeLoopE.SetEMastersI1ScaleFactors

/-!
# The finite radial alphabet at a fixed shape

All affine factors that occur in the grouped photon endpoint have no
positive roots except possibly at the single collision scale. A positive
split point can be chosen even when there is no collision.
-/

public section

open Set

namespace QED.ThreeLoopE

/-- All roots of the homogeneous atoms on a fixed shape, including scale zero. -/
@[expose] noncomputable def i1ScaleRootSet (w u v : ℝ) : Finset ℝ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun i : Fin 30 =>
    (i1ScaleMonicRow (i1ScaleAtomRow w u v i)).2.toFinset)

private theorem i1ScaleRootSet_notMem {s w u v : ℝ} (hs : 0 < s) (hd : u^2-v^2 ≠ 0)
    (h : ∀ i, i1ScaleAtom (i1ScaleUnitPoint s w u v) i ≠ 0) :
    s ∉ i1ScaleRootSet w u v := by
  classical
  intro hx
  simp only [i1ScaleRootSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset, hs.ne', false_or] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hi
  let p := i1ScaleAtomRow w u v i
  have hn := h i
  have hrow : i1ScaleAffineProduct p s = i1ScaleAtom (i1ScaleUnitPoint s w u v) i := by
    rw [i1ScaleAtom_unit s w u v hd]
    simp only [p, i1ScaleAtomRow, i1ScaleAffineProduct]
    ring
  apply hn
  rw [← hrow, i1ScaleMonicRow_eval]
  have hz : (∏ k : Fin (i1ScaleMonicRow p).2.length, (s-(i1ScaleMonicRow p).2[k.1])) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : Fin (i1ScaleMonicRow p).2.length)) ?_
    exact sub_eq_zero.mpr he.symm
  rw [hz, mul_zero]

/-- Every radial letter and every photon collision is excluded by one positive split point. -/
theorem exists_i1Scale_splitPoint {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 < s → s ≠ t →
      s ∉ i1ScaleRootSet (w 0) (w 1) (w 2) ∧
        Function.Injective (i1LastRoot (i1ScaleUnitPoint s (w 0) (w 1) (w 2))) := by
  obtain ⟨q,hq⟩ := exists_i1ScaleAtom_exception hw
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  let t := if 0 < q then q else 1
  have ht : 0 < t := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact zero_lt_one
  refine ⟨t,ht,fun s hs hst => ?_⟩
  have hsq : s ≠ q := by
    by_cases h : 0 < q
    · simpa only [t, ite_eq_left h] using hst
    · exact ne_of_gt ((le_of_not_gt h).trans_lt hs)
  obtain ⟨hy,hz⟩ := hq s hs hsq
  exact ⟨i1ScaleRootSet_notMem hs hd hz,
    i1LastRoot_injective (hy 0) (hy 1) (hy 2) (hy 3) (hy 4) (hz 21) (hz 22)⟩


private theorem i1ScaleMonicTail_append (A B : List (ℝ × ℝ)) :
    (i1ScaleMonicTail (A++B)).2 = (i1ScaleMonicTail A).2++(i1ScaleMonicTail B).2 := by
  induction A with
  | nil => simp [i1ScaleMonicTail]
  | cons ap A ih =>
    obtain ⟨a,p⟩ := ap
    by_cases h : p = 0 <;> simp [i1ScaleMonicTail, h, ih]

/-- Every factor of a certified source polynomial belongs to the same finite alphabet. -/
theorem i1ScaleSourceRow_roots (w u v : ℝ) (p : ℝ × List (Fin 30)) :
    ∀ a ∈ (i1ScaleMonicRow (i1ScaleSourceRow w u v p)).2, a ∈ i1ScaleRootSet w u v := by
  classical
  obtain ⟨c,L⟩ := p
  induction L with
  | nil => simp [i1ScaleMonicRow, i1ScaleSourceRow, i1ScaleMonicTail]
  | cons i L ih =>
    intro a ha
    change a ∈ (i1ScaleMonicTail ((i1ScaleAtomRow w u v i).2 ++
      (i1ScaleSourceRow w u v (c,L)).2)).2 at ha
    rw [i1ScaleMonicTail_append] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ha⟩
    · exact ih a ha


/-- Away from the finite alphabet every atom has its ordinary nonzero value. -/
theorem i1ScaleAtom_ne_zero_of_notMem {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {s : ℝ} (hs : s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) (i : Fin 30) :
    i1ScaleAtom (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) i ≠ 0 := by
  classical
  let p := i1ScaleAtomRow (w 0) (w 1) (w 2) i
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  have he (t : ℝ) :
      i1ScaleAtom (i1ScaleUnitPoint t (w 0) (w 1) (w 2)) i = i1ScaleAffineProduct p t := by
    rw [i1ScaleAtom_unit t _ _ _ hd]
    simp only [p, i1ScaleAtomRow, i1ScaleAffineProduct]
    ring
  obtain ⟨q,hq⟩ := exists_i1ScaleAtom_exception hw
  let t := max q 0 + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have htq : t ≠ q := by
    exact ne_of_gt ((le_max_left q 0).trans_lt (by dsimp [t]; linarith))
  have hne := (hq t ht htq).2 i
  have hp : (i1ScaleMonicRow p).1 ≠ 0 := by
    intro hz
    exact hne (by rw [he, i1ScaleMonicRow_eval, hz, zero_mul])
  rw [he, i1ScaleMonicRow_eval]
  refine mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr ?_)
  intro h
  apply hs
  rw [h]
  exact Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.getElem_mem _)⟩

end QED.ThreeLoopE
