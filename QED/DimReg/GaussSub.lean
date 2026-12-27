/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussChange
public import QED.DimReg.GaussContract
import QED.DimReg.ThreeLoopVal8MellinCoords

/-!
# Integrals with numerators: subsets of the lines

The condition on the determinant in `GaussForm.Lines` says that the lines span the space of the loop
momenta (`lines_of_span`, `Lines.eq_zero`). So it passes to larger sets of lines (`Lines.mono`) and
to a change of the momenta (`Change.lines`).

A label whose powers are at most `0` on some lines has the same value for the remaining lines
(`Valued.val_sub`), in any order. This repeats `IsVal.contract` for one line after the other.
-/

@[expose] public section

open Set Matrix QED.DimReg.ThreeLoop QED.DimReg.DilVal

namespace QED.DimReg

namespace GaussForm

variable {L K N M : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {g' : Fin M ↪ Fin K} {d s : ℝ}

/-! ### The determinant and the span of the lines -/

/-- The loop momentum `v` as a vector of all momenta. -/
def loopVec {L : ℕ} (v : Fin L → ℝ) : Fin (L + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) v 0

theorem dotProduct_loopVec (u : Fin (L + 1) → ℝ) (v : Fin L → ℝ) :
    u ⬝ᵥ loopVec v = ∑ j : Fin L, u j.castSucc * v j := by
  simp [dotProduct, Fin.sum_univ_castSucc, loopVec]

/-- The quadratic form of the lines at a loop momentum. -/
theorem quad_extend {u : Fin N → Fin (L + 1) → ℝ} (hu : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (x : Fin N → ℝ) (v : Fin L → ℝ) :
    v ⬝ᵥ (loopBlock (E.Q (mellinZeroExtend g x))).mulVec v =
      ∑ i, x i * (u i ⬝ᵥ loopVec v) ^ 2 := by
  have h1 : loopBlock (E.Q (mellinZeroExtend g x)) = ∑ i, x i • loopBlock (E.B (g i)) := by
    rw [Q_extend]
    refine Matrix.ext fun a c => ?_
    simp [loopBlock, Matrix.sum_apply]
  rw [h1, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hu, dotProduct_loopVec, sq]
  congr 1
  have h2 : loopBlock (vecMulVec (u i) (u i)) =
      vecMulVec (fun j : Fin L => u i j.castSucc) fun j : Fin L => u i j.castSucc := rfl
  rw [h2, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm v]
  rfl

/-- **The lines span the loop momenta.** -/
theorem Lines.eq_zero (h : E.Lines g s) {v : Fin L → ℝ}
    (hv : ∀ i, (E.B (g i)).mulVec (loopVec v) = 0) : v = 0 := by
  choose u hu using fun i => (h.line i).imp fun _ => And.left
  obtain ⟨x, -, hx⟩ := h.det
  have h1 : (loopBlock (E.Q (mellinZeroExtend g x))).mulVec v = 0 := by
    have h2 : loopBlock (E.Q (mellinZeroExtend g x)) = ∑ i, x i • loopBlock (E.B (g i)) := by
      rw [Q_extend]
      refine Matrix.ext fun a c => ?_
      simp [loopBlock, Matrix.sum_apply]
    rw [h2, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mulVec]
    have h3 : (loopBlock (E.B (g i))).mulVec v = 0 := by
      funext a
      have h4 := congrFun (hv i) a.castSucc
      rw [mulVec, dotProduct_loopVec] at h4
      exact h4
    rw [h3, smul_zero]
  by_contra hv0
  exact hx (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, h1⟩)

/-- The conditions on the lines, with the determinant replaced by the span. -/
theorem lines_of_span (h1 : ∀ h, (E.B h).IsSymm)
    (h2 : ∀ i, ∃ u : Fin (L + 1) → ℝ, E.B (g i) = vecMulVec u u ∧ ∃ j : Fin L, u j.castSucc ≠ 0)
    (h3 : ∀ i, 0 ≤ E.m (g i)) (h4 : 0 ≤ s)
    (h5 : ∀ v : Fin L → ℝ, (∀ i, (E.B (g i)).mulVec (loopVec v) = 0) → v = 0) : E.Lines g s where
  symm := h1
  line := h2
  mass := h3
  sq := h4
  det := by
    choose u hu using fun i => (h2 i).imp fun _ => And.left
    refine ⟨fun _ => 1, fun _ => one_pos, fun h => ?_⟩
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hv (h5 v fun i => ?_)
    have h6 := quad_extend hu (fun _ => 1) v
    rw [hv', dotProduct_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h6
    have h7 := h6 i (Finset.mem_univ i)
    have h8 : u i ⬝ᵥ loopVec v = 0 := by simpa using h7
    rw [hu, vecMulVec_mulVec, h8]
    simp

/-- The conditions pass to a set of lines between two sets for which they hold. -/
theorem Lines.mono (h : E.Lines g s) (h' : E.Lines g' s) {M' : ℕ} {f : Fin M' ↪ Fin K}
    (h1 : range f ⊆ range g) (h2 : range g' ⊆ range f) : E.Lines f s := by
  refine lines_of_span h.symm (fun i => ?_) (fun i => ?_) h.sq fun v hv => h'.eq_zero fun i => ?_
  · obtain ⟨j, hj⟩ := h1 ⟨i, rfl⟩
    rw [← hj]
    exact h.line j
  · obtain ⟨j, hj⟩ := h1 ⟨i, rfl⟩
    rw [← hj]
    exact h.mass j
  · obtain ⟨j, hj⟩ := h2 ⟨i, rfl⟩
    rw [← hj]
    exact hv j

/-- **The conditions pass to a change of the momenta.** -/
theorem Change.lines {K' : ℕ} {E' : GaussForm L K'} {f : Fin N ↪ Fin K'}
    {A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {Λ : Fin K → Fin K' → ℝ} {e m : Fin K → ℝ}
    (C : Change E E' g f A Λ e m) (h' : E'.Lines f s) (h1 : ∀ h, (E.B h).IsSymm)
    (h2 : ∀ i, ∃ u : Fin (L + 1) → ℝ, E.B (g i) = vecMulVec u u ∧ ∃ j : Fin L, u j.castSucc ≠ 0) :
    E.Lines g s := by
  have hB (i : Fin N) : E.B (g i) = Aᵀ * E'.B (f i) * A := by
    rw [C.form, C.faceE, zero_smul, add_zero]
    simp only [C.face, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine lines_of_span h1 h2 (fun i => ?_) h'.sq fun v hv => ?_
  · rw [C.mass, C.faceM, add_zero]
    simp only [C.face, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h'.mass i
  · have hd : (loopBlock A).det ≠ 0 := fun h => by
      have := C.det
      rw [h, abs_zero] at this
      exact zero_ne_one this
    have hA : A.mulVec (loopVec v) = loopVec ((loopBlock A).mulVec v) := by
      funext a
      rw [mulVec, dotProduct_loopVec]
      refine Fin.lastCases ?_ (fun a => ?_) a
      · simp [C.last, loopVec]
      · simp only [loopVec, Fin.snoc_castSucc]
        rfl
    have h3 : (loopBlock A).mulVec v = 0 := by
      refine h'.eq_zero fun i => ?_
      obtain ⟨u, hu, -⟩ := h'.line i
      have h4 : (u ⬝ᵥ A.mulVec (loopVec v)) ^ 2 = 0 := by
        have h5 := congrArg (loopVec v ⬝ᵥ ·) (hv i)
        simp only [dotProduct_zero] at h5
        rw [hB, hu, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
          vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
          dotProduct_comm (A.mulVec _)] at h5
        rw [sq, h5]
      rw [← hA, hu, vecMulVec_mulVec, pow_eq_zero_iff two_ne_zero |>.1 h4]
      simp
    by_contra hv0
    exact hd (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, h3⟩)

/-! ### Order of the lines -/

theorem range_reindex (π : Fin M ≃ Fin N) : range (π.toEmbedding.trans g) = range g := by
  ext b
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨π i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨π.symm i, by simp⟩

/-- The order of the lines does not matter. -/
theorem IsVal.reindex (π : Fin M ≃ Fin N) {n : Fin K → ℤ} {v : ℂ} (h : E.IsVal g d s n v) :
    E.IsVal (π.toEmbedding.trans g) d s n v := by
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
theorem IsVal.sub (hd : 0 < d) (h' : E.Lines g' s) {n : Fin K → ℤ} {v : ℂ}
    (hn : ∀ b ∉ range g', n b ≤ 0) : ∀ {N : ℕ} {g : Fin N ↪ Fin K}, E.Lines g s →
      range g' ⊆ range g → E.IsVal g d s n v → E.IsVal g' d s n v := by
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
theorem Valued.val_sub (hv : E.Valued g d s) (hd : 0 < d) (h : E.Lines g s) (h' : E.Lines g' s)
    (hr : range g' ⊆ range g) {n : Fin K → ℤ} (hn : Off g' n) :
    E.val g d s n = E.val g' d s n ∧ E.IsVal g' d s n (E.val g d s n) := by
  have h1 := (hv.isVal fun b hb => hn b fun hb' => hb (hr hb')).sub hd h' hn h hr
  exact ⟨(h1.val_eq hn).symm, h1⟩

end GaussForm

end QED.DimReg
