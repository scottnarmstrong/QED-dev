/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleDilog
public import QED.ThreeLoopE.SetEMastersI1RadialWordOn

/-!
# Word expansions of factored scalar functions

Convert the normalized logarithmic and dilogarithmic endpoint
expressions to the finite expansions consumed by the radial recurrence.
-/

public section

open Set Real
open QED.TwoLoop.UnitXClose (dilogI)
open scoped BigOperators

namespace QED.ThreeLoopE

private theorem i1ScaleQuotientRoot_mem (S : Finset ℝ) (P Q : ℝ × List (ℝ × ℝ))
    (hP : ∀ a ∈ (i1ScaleMonicRow P).2, a ∈ S)
    (hQ : ∀ a ∈ (i1ScaleMonicRow Q).2, a ∈ S) :
    ∀ i, i1ScaleQuotientRoot P Q i ∈ S := by
  intro i
  cases i with
  | inl i => exact hP _ (List.getElem_mem _)
  | inr i => exact hQ _ (List.getElem_mem _)

/-- The certified affine source row contributes only letters from the radial alphabet. -/
theorem i1ScaleDilogProductRoots (w u v : ℝ) (row : I1ScaleCrossRow) :
    let S := i1ScaleRootSet w u v
    let P := (i1ScaleDilogProducts w u v row).1
    let Q := (i1ScaleDilogProducts w u v row).2.1
    let R := (i1ScaleDilogProducts w u v row).2.2
    (∀ a ∈ (i1ScaleMonicRow P).2, a ∈ S) ∧ (∀ a ∈ (i1ScaleMonicRow Q).2, a ∈ S) ∧
      (∀ a ∈ (i1ScaleMonicRow R).2, a ∈ S) :=
  ⟨i1ScaleSourceRow_roots w u v (i1ScaleDilogAtoms row).1,
    i1ScaleSourceRow_roots w u v (i1ScaleDilogAtoms row).2.1,
    i1ScaleSourceRow_roots w u v (i1ScaleDilogAtoms row).2.2⟩

/-- A factored log quotient has a radial word expansion of length at most one. -/
theorem i1ScaleLogQuotient_wordOn {S : Finset ℝ} {l u b : ℝ} (hb : b ∈ Ioo l u)
    (hS : ∀ r ∈ S, r ∉ Ioo l u) (P Q : ℝ × List (ℝ × ℝ))
    (hP : ∀ a ∈ (i1ScaleMonicRow P).2, a ∈ S)
    (hQ : ∀ a ∈ (i1ScaleMonicRow Q).2, a ∈ S)
    (hPb : i1ScaleAffineProduct P b ≠ 0) (hQb : i1ScaleAffineProduct Q b ≠ 0) :
    i1RadialWordOn S (Ioo l u) b 1
      (fun s => log (i1ScaleAffineProduct P s/i1ScaleAffineProduct Q s)) := by
  have hr := i1ScaleQuotientRoot_mem S P Q hP hQ
  have he := i1ScaleAffineProduct_log_div hb P Q hPb hQb (fun i => hS _ (hr i))
  refine (i1RadialWordOn.rational (i1RadialRationalOn.constant
    (log (i1ScaleAffineProduct P b/i1ScaleAffineProduct Q b))) |>.add
      (i1RadialWordOn.sum Finset.univ _ fun i _ => i1RadialWordOn.const_mul
        (i1ScaleQuotientSign i) (i1RadialWordOn.word _ (by simp)
          (fun r hr' => (List.mem_singleton.mp hr') ▸ hr i)))).congr he.symm

/-- Each normalized dilogarithm expansion is a finite sum of words of length at most two. -/
theorem i1ScaleDilogExpansion_wordOn {S : Finset ℝ} {D : Set ℝ} (b : ℝ) (P Q R : ℝ × List (ℝ × ℝ))
    (hP : ∀ a ∈ (i1ScaleMonicRow P).2, a ∈ S)
    (hQ : ∀ a ∈ (i1ScaleMonicRow Q).2, a ∈ S)
    (hR : ∀ a ∈ (i1ScaleMonicRow R).2, a ∈ S) :
    i1RadialWordOn S D b 2 (i1ScaleDilogExpansion b P Q R) := by
  have hr := i1ScaleQuotientRoot_mem S P Q hP hQ
  have hs := i1ScaleQuotientRoot_mem S R Q hR hQ
  unfold i1ScaleDilogExpansion
  refine (i1RadialWordOn.rational
    (i1RadialRationalOn.constant (dilogI (i1ScaleAffineProduct P b/i1ScaleAffineProduct Q b)))).sub
      (i1RadialWordOn.sum Finset.univ _ fun i _ => i1RadialWordOn.const_mul _ ?_)
  refine (i1RadialWordOn.const_mul _ (i1RadialWordOn.word _ (by simp)
    (fun r h => (List.mem_singleton.mp h) ▸ hr i))).add ?_
  refine i1RadialWordOn.sum Finset.univ _ fun j _ =>
    i1RadialWordOn.const_mul _ (i1RadialWordOn.word _ (by simp) ?_)
  intro r h
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ hr i
  · exact (List.mem_singleton.mp h) ▸ hs j


/-- The quotient of two source products supplies a one-letter expansion of its logarithm. -/
theorem i1ScaleSourceLogQuot_wordOn {u v l r b : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (hb : b ∈ Ioo l r) (hD : ∀ s ∈ Ioo l r, s ∉ i1ScaleRootSet w u v)
    (P Q : ℝ × List (Fin 30))
    (hP : i1ScaleAtomProduct (i1ScaleUnitPoint b w u v) P ≠ 0)
    (hQ : i1ScaleAtomProduct (i1ScaleUnitPoint b w u v) Q ≠ 0) :
    i1RadialWordOn (i1ScaleRootSet w u v) (Ioo l r) b 1
      (fun s => log (i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) P /
        i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) Q)) := by
  let A := i1ScaleSourceRow w u v P
  let B := i1ScaleSourceRow w u v Q
  have heA (s : ℝ) : i1ScaleAffineProduct A s =
      i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) P := i1ScaleSourceRow_eval hd s w P
  have heB (s : ℝ) : i1ScaleAffineProduct B s =
      i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) Q := i1ScaleSourceRow_eval hd s w Q
  have hA : i1ScaleAffineProduct A b ≠ 0 := by rwa [heA]
  have hB : i1ScaleAffineProduct B b ≠ 0 := by rwa [heB]
  refine (i1ScaleLogQuotient_wordOn hb (fun s hs hm => hD s hm hs) A B
    (i1ScaleSourceRow_roots w u v P) (i1ScaleSourceRow_roots w u v Q) hA hB).congr ?_
  intro s _
  dsimp only
  rw [heA, heB]

/-- The logarithm of one certified source polynomial. -/
theorem i1ScaleSourceLog_wordOn {u v l r b : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (hb : b ∈ Ioo l r) (hD : ∀ s ∈ Ioo l r, s ∉ i1ScaleRootSet w u v)
    (P : ℝ × List (Fin 30))
    (hP : i1ScaleAtomProduct (i1ScaleUnitPoint b w u v) P ≠ 0) :
    i1RadialWordOn (i1ScaleRootSet w u v) (Ioo l r) b 1
      (fun s => log (i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) P)) := by
  apply (i1ScaleSourceLogQuot_wordOn hd w hb hD P (1,[]) hP (by
    simp [i1ScaleAtomProduct])).congr
  intro s _
  simp [i1ScaleAtomProduct]

end QED.ThreeLoopE
