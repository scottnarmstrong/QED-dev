/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ClosedMarked

/-!
# A spatial translation of one closed cycle on the imaginary-energy contour
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.Textbook.Insertion QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 1 κ}

private theorem translated_move (r : Fin (n C) → ℤ) (x : Loops (n C)) (s : ℝ) :
    move 0 I (times (x + s • (fun j => r j • direction 2)))
      (spaces (x + s • (fun j => r j • direction 2))) =
    fun j => move 0 I (times x) (spaces x) j + s • ((r j : ℂ) • cv (direction 2)) := by
  funext j i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [direction, Minkowski.metric, move, times, spaces, QED.ChainProof.RepsIntBB.mk, cv,
      zsmul_eq_mul]
  · simp only [move, QED.ChainProof.RepsIntBB.mk, Fin.cons_succ, spaces, Fin.tail,
      cv, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Complex.real_smul]
    fin_cases i <;> norm_num [direction, Minkowski.metric, Pi.single_apply]

private theorem lc_translate {L : ℕ} (a r : Row L) (q : Vec)
    (w : CLoops L) (v : CVec) (s : ℝ) :
    lc a q (fun j => w j + s • ((r j : ℂ) • v)) =
      lc a q w + s • (((∑ j, a j * r j : ℤ) : ℂ) • v) := by
  unfold lc
  simp only [smul_add, Finset.sum_add_distrib]
  rw [add_right_comm]
  congr 1
  calc
    ∑ j, (a j : ℂ) • (s • ((r j : ℂ) • v)) =
        ∑ j, s • (((a j : ℂ) * (r j : ℂ)) • v) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (a j : ℂ) s, smul_smul]
    _ = s • (((∑ j, a j * r j : ℤ) : ℂ) • v) := by
      rw [← Finset.smul_sum, ← Finset.sum_smul]
      push_cast
      rfl

/-- The spatial cycle routing with integer coefficients gives a real translation
of the loop coordinates on the imaginary-energy contour. -/
theorem closed_shift_of_routing (h : CycleRouting (nf := 0) (na := 1) (κ := κ))
    (z : ClosedLoop C) :
    ∃ d : Loops (n C), ∀ x (s : ℝ),
      imaginaryLines 0 0 0 C 0 (x+s • d) =
        shiftLines C (some z) (imaginaryLines 0 0 0 C 0 x) 2 s := by
  obtain ⟨r, hr⟩ := h C z
  refine ⟨fun j => r j • direction 2, fun x s => ?_⟩
  funext i
  unfold imaginaryLines shiftLines
  rw [translated_move (C := C) r x s]
  rw [lc_translate, hr i]
  cases i with
  | inl f =>
    by_cases hf : onPath C (some z) f.1 <;> simp [hf]
  | inr u => simp

end

end QED.Textbook

end
