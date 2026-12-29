/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HostTarget

/-!
# Sum of a stored target on the hosts
-/

open Finset QED.DimReg.GaussCert

@[expose] public section

namespace QED.FourLoop.GroupV

open Word

/-- **The value of a stored target.** Sixteen times the sum over the hosts of the values of its
parts is the sum over its labels. The hypothesis `hK` says that each label belongs to one of the
hosts. -/
theorem sum_labelValue_targetOnHost {K : Finset ℕ} {num den : ℕ → List ℤ}
    (hK : ∀ y ∈ K, y / 16 ^ 14 < 17) (d : ℝ) :
    16 * ∑ k : Fin 17, labelValue (sectorForm 7 3 (prob.sec k) 1) d (targetOnHost K num den k d) =
      ∑ y ∈ K, Relations.ev (num y) ((d : ℂ) - 4) / Relations.ev (den y) ((d : ℂ) - 4) *
        Relations.val d y := by
  have h0 (E : QED.DimReg.GaussForm 4 (4 + 7 + 3)) : labelValue E d 0 = 0 := by
    simpa using (labelValue_add_smul E d 0 0 0).2
  have hsum (E : QED.DimReg.GaussForm 4 (4 + 7 + 3)) (T : Finset ℕ)
      (f : ℕ → LabelSum (4 + 7 + 3)) :
      labelValue E d (∑ y ∈ T, f y) = ∑ y ∈ T, labelValue E d (f y) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp [h0]
    | insert a T ha ih =>
      rw [sum_insert ha, sum_insert ha, (labelValue_add_smul E d _ _ 0).1, ih]
  have h5 (k : Fin 17) :
      labelValue (sectorForm 7 3 (prob.sec k) 1) d (targetOnHost K num den k d) =
        ∑ y ∈ K with y / 16 ^ 14 = (k : ℕ),
          Relations.ev (num y) ((d : ℂ) - 4) / Relations.ev (den y)
              ((d : ℂ) - 4) / 16 * Relations.val d y := by
    rw [targetOnHost, hsum]
    refine sum_congr rfl fun y hy => ?_
    rw [(labelValue_add_smul _ d (labelMonomial (labelPowers y)) 0 _).2,
      labelValue_labelPowers (mem_filter.1 hy).2]
    push_cast [ofReal_realPolynomial]
    rfl
  simp only [h5]
  rw [mul_sum, ← sum_fiberwise_of_maps_to (s := K) (t := range 17) (g := fun y => y / 16 ^ 14)
    fun y hy => mem_range.2 (hK y hy),
    sum_range fun k => ∑ y ∈ K with y / 16 ^ 14 = (k : ℕ), _]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

end QED.FourLoop.GroupV
