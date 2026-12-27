/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramContract
public import QED.DimReg.GaussSub

/-!
# Subsets of the lines, for several external momenta

The condition on the determinant in `GramForm.Lines` says that the lines span the space of the loop
momenta (`lines_of_span`, `Lines.eq_zero`). So it passes to larger sets of lines (`Lines.mono`).

A label whose powers are at most `0` on some lines has the same value for the remaining lines
(`Valued.val_sub`), in any order. This repeats `IsVal.contract` for one line after the other.
-/

@[expose] public section

open Set Matrix QED.DimReg.ThreeLoop QED.DimReg.DilVal
open QED.DimReg.GaussForm (Off Lift range_reindex)

namespace QED.DimReg

namespace GramForm

variable {L Z K N M : ℕ} {E : GramForm L Z K} {g : Fin N ↪ Fin K} {g' : Fin M ↪ Fin K} {d : ℝ}
  {G : Matrix (Fin Z) (Fin Z) ℝ}

/-! ### The determinant and the span of the lines -/

/-- The loop momentum `v` as a vector of all momenta. -/
def loopVec {L : ℕ} (Z : ℕ) (v : Fin L → ℝ) : Fin L ⊕ Fin Z → ℝ := Sum.elim v 0

theorem dotProduct_loopVec (u : Fin L ⊕ Fin Z → ℝ) (v : Fin L → ℝ) :
    u ⬝ᵥ loopVec Z v = ∑ j : Fin L, u (.inl j) * v j := by
  simp [dotProduct, loopVec]

/-- The quadratic form of the lines at a loop momentum. -/
theorem quad_extend {u : Fin N → Fin L ⊕ Fin Z → ℝ} (hu : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (x : Fin N → ℝ) (v : Fin L → ℝ) :
    v ⬝ᵥ (E.Q (mellinZeroExtend g x)).toBlocks₁₁.mulVec v =
      ∑ i, x i * (u i ⬝ᵥ loopVec Z v) ^ 2 := by
  have h1 : (E.Q (mellinZeroExtend g x)).toBlocks₁₁ = ∑ i, x i • (E.B (g i)).toBlocks₁₁ := by
    rw [Q_extend]
    refine Matrix.ext fun a c => ?_
    simp [toBlocks₁₁, Matrix.sum_apply]
  rw [h1, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hu, dotProduct_loopVec, sq]
  congr 1
  have h2 : (vecMulVec (u i) (u i)).toBlocks₁₁ =
      vecMulVec (fun j : Fin L => u i (.inl j)) fun j : Fin L => u i (.inl j) := rfl
  rw [h2, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm v]
  rfl

/-- **The lines span the loop momenta.** -/
theorem Lines.eq_zero (h : E.Lines g) {v : Fin L → ℝ}
    (hv : ∀ i, (E.B (g i)).mulVec (loopVec Z v) = 0) : v = 0 := by
  choose u hu using fun i => (h.line i).imp fun _ => And.left
  obtain ⟨x, -, hx⟩ := h.det
  have h1 : (E.Q (mellinZeroExtend g x)).toBlocks₁₁.mulVec v = 0 := by
    have h2 : (E.Q (mellinZeroExtend g x)).toBlocks₁₁ = ∑ i, x i • (E.B (g i)).toBlocks₁₁ := by
      rw [Q_extend]
      refine Matrix.ext fun a c => ?_
      simp [toBlocks₁₁, Matrix.sum_apply]
    rw [h2, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mulVec]
    have h3 : (E.B (g i)).toBlocks₁₁.mulVec v = 0 := by
      funext a
      have h4 := congrFun (hv i) (.inl a)
      rw [mulVec, dotProduct_loopVec] at h4
      exact h4
    rw [h3, smul_zero]
  by_contra hv0
  exact hx (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, h1⟩)

/-- The conditions on the lines, with the determinant replaced by the span. -/
theorem lines_of_span (h1 : ∀ h, (E.B h).IsSymm)
    (h2 : ∀ i, ∃ u : Fin L ⊕ Fin Z → ℝ, E.B (g i) = vecMulVec u u ∧ ∃ j : Fin L, u (.inl j) ≠ 0)
    (h3 : ∀ i, 0 ≤ E.m (g i))
    (h5 : ∀ v : Fin L → ℝ, (∀ i, (E.B (g i)).mulVec (loopVec Z v) = 0) → v = 0) : E.Lines g where
  symm := h1
  line := h2
  mass := h3
  det := by
    choose u hu using fun i => (h2 i).imp fun _ => And.left
    refine ⟨fun _ => 1, fun _ => one_pos, fun h => ?_⟩
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hv (h5 v fun i => ?_)
    have h6 := quad_extend hu (fun _ => 1) v
    rw [hv', dotProduct_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h6
    have h7 := h6 i (Finset.mem_univ i)
    have h8 : u i ⬝ᵥ loopVec Z v = 0 := by simpa using h7
    rw [hu, vecMulVec_mulVec, h8]
    simp

/-- The conditions pass to a set of lines between two sets for which they hold. -/
theorem Lines.mono (h : E.Lines g) (h' : E.Lines g') {M' : ℕ} {f : Fin M' ↪ Fin K}
    (h1 : range f ⊆ range g) (h2 : range g' ⊆ range f) : E.Lines f := by
  refine lines_of_span h.symm (fun i => ?_) (fun i => ?_) fun v hv => h'.eq_zero fun i => ?_
  · obtain ⟨j, hj⟩ := h1 ⟨i, rfl⟩
    rw [← hj]
    exact h.line j
  · obtain ⟨j, hj⟩ := h1 ⟨i, rfl⟩
    rw [← hj]
    exact h.mass j
  · obtain ⟨j, hj⟩ := h2 ⟨i, rfl⟩
    rw [← hj]
    exact hv j

/-! ### Order of the lines -/

/-- The order of the lines does not matter. -/
theorem IsVal.reindex (π : Fin M ≃ Fin N) {n : Fin K → ℤ} {v : ℂ} (h : E.IsVal g d G n v) :
    E.IsVal (π.toEmbedding.trans g) d G n v := by
  intro k hk
  have hk' : Lift g n k := by
    refine ⟨fun i => ?_, fun b hb => hk.off b (by rwa [range_reindex])⟩
    have := hk.one_le (π.symm i)
    simpa using this
  refine ((h k hk').comp_equiv π.symm).congr fun x _ => ?_
  simp only [dens, mellinZeroExtend_reindex]
  congr 1
  rw [← Equiv.prod_comp π]
  simp

/-! ### Subsets of the lines -/

/-- **A label with powers at most `0` on some lines** has the same value for the other lines. -/
theorem IsVal.sub (hd : 0 < d) (h' : E.Lines g') {n : Fin K → ℤ} {v : ℂ}
    (hn : ∀ b ∉ range g', n b ≤ 0) : ∀ {N : ℕ} {g : Fin N ↪ Fin K}, E.Lines g →
      range g' ⊆ range g → E.IsVal g d G n v → E.IsVal g' d G n v := by
  intro N
  induction N with
  | zero =>
    intro g hl hr hv
    have hM : IsEmpty (Fin M) := ⟨fun i => (hr ⟨i, rfl⟩).elim fun j _ => j.elim0⟩
    let π : Fin M ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
    have h1 : π.toEmbedding.trans g = g' := by
      ext i
      exact hM.elim i
    exact h1 ▸ hv.reindex π
  | succ N ih =>
    intro g hl hr hv
    by_cases hs : range g ⊆ range g'
    · choose σ hσ using fun i : Fin M => hr ⟨i, rfl⟩
      have h1 : Function.Bijective σ := by
        refine ⟨fun i j hij => g'.injective (by rw [← hσ, ← hσ, hij]), fun i => ?_⟩
        obtain ⟨j, hj⟩ := hs ⟨i, rfl⟩
        exact ⟨j, g.injective (by rw [hσ, hj])⟩
      have h2 : (Equiv.ofBijective σ h1).toEmbedding.trans g = g' := by
        ext i
        exact congrArg Fin.val (hσ i)
      exact h2 ▸ hv.reindex (Equiv.ofBijective σ h1)
    · obtain ⟨b, ⟨i, rfl⟩, hb⟩ := not_subset.1 hs
      have h1 : range g' ⊆ range (i.succAboveEmb.trans g) := by
        intro b hb'
        obtain ⟨j, rfl⟩ := hr hb'
        have hj : j ≠ i := fun h => hb (h ▸ hb')
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨j', rfl⟩
      have h2 : range (i.succAboveEmb.trans g) ⊆ range g := by
        rintro _ ⟨j, rfl⟩
        exact ⟨_, rfl⟩
      have h3 := hl.mono h' h2 h1
      exact ih h3 h1 (hv.contract hd hl h3 (hn _ hb))

/-- **The value of a label with powers at most `0` on some lines.** -/
theorem Valued.val_sub (hv : E.Valued g d G) (hd : 0 < d) (h : E.Lines g) (h' : E.Lines g')
    (hr : range g' ⊆ range g) {n : Fin K → ℤ} (hn : Off g' n) :
    E.val g d G n = E.val g' d G n ∧ E.IsVal g' d G n (E.val g d G n) := by
  have h1 := (hv.isVal fun b hb => hn b fun hb' => hb (hr hb')).sub hd h' hn h hr
  exact ⟨(h1.val_eq hn).symm, h1⟩

end GramForm

end QED.DimReg
