/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.SumBound1
public import QED.FourLoop.LoopD.NumD.SumBound2
public import QED.FourLoop.LoopD.NumD.SumBound3
public import QED.FourLoop.LoopD.NumD.SumBound4
public import QED.FourLoop.LoopD.NumD.SumBound5

/-!
# The decay of combinations of labels with nine to eleven lines

* `sumBounds`: eleven labels with the constants of their bounds;
* `sumBounds_le`: **the bound of each of them that converges**, with the power `3 / 4` of `1 / x`;
* `labBound_sum`, `labDecays_sum`: the same as a bound without a power, and as a decay;
* `sideDecays_sum`: **each combination of these labels tends to zero** at least like `x ^ (-3 / 4)`.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopD.NumD

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Passage
open QED.Algebra.RowCert (Side)


/-- Labels with the constants of their bounds. -/
def sumBounds : List (ℕ × ℕ) :=
  [(0x66567777777777, 598593883),
   (0x56676777777777, 47330981831741),
   (0x56677767777777, 76208760131900),
   (0x166576777777777, 989705308),
   (0x156676777777777, 45548790555864),
   (0x65577777777777, 2204433654),
   (0x156577777777777, 141632855101),
   (0x266477777777777, 18734767876),
   (0x265577777777777, 4457328584),
   (0x264677777777777, 15068056554),
   (0x246677777777777, 12977120763615046)]

/-- **The bound of each label of the list.** -/
theorem sumBounds_le : ∀ u ∈ sumBounds, Conv u.1 → ∀ x : ℝ, 1 ≤ x →
    |labVal x u.1| ≤ u.2 * x ^ (-(((3 : ℕ) : ℝ) / (4 : ℕ))) := by
  simp only [sumBounds, List.forall_mem_cons]
  exact ⟨fun hc _ => le1 hc,
    fun hc _ => le2 hc,
    fun hc _ => le3 hc,
    fun hc _ => le4 hc,
    fun hc _ => le5 hc,
    fun hc _ => le6 hc,
    fun hc _ => le7 hc,
    fun hc _ => le8 hc,
    fun hc _ => le9 hc,
    fun hc _ => le10 hc,
    fun hc _ => le11 hc,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The bound without a power. -/
theorem labBound_sum : ∀ u ∈ sumBounds, Conv u.1 → LabBound u.1 u.2 0 :=
  fun u hu hc => .of_le (sumBounds_le u hu hc) (by positivity) le_rfl

/-- The decay of each label. -/
theorem labDecays_sum : ∀ u ∈ sumBounds, Conv u.1 → LabDecays u.1 (3 / 4) :=
  fun u hu hc => .of_le (sumBounds_le u hu hc) (by norm_num)

/-- **The decay of a combination** of these labels with numbers as coefficients. -/
theorem sideDecays_sum {S : Side} (hc : ∀ u ∈ S, Conv u.1)
    (h : ∀ u ∈ S, u.1 ∈ sumBounds.map Prod.fst) (h0 : ∀ u ∈ S, ∀ t ∈ u.2, t.1 = 0) :
    SideDecays S (3, 4) := by
  refine .of_labels (θ := fun _ => 3 / 4) (fun u hu => ?_) fun u hu t ht _ => ?_
  · obtain ⟨v, hv, h1⟩ := List.mem_map.1 (h u hu)
    exact h1 ▸ labDecays_sum v hv (h1 ▸ hc u hu)
  · rw [h0 u hu t ht]
    norm_num

end QED.FourLoop.LoopD.NumD

end
