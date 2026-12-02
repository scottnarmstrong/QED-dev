/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Cert
public import QED.DimReg.ThreeLoopVal8Overlap

/-!
# The seven-variable overlap for the dotted reduction

Three of the five masters have both suppressed indices zero. Their
seven- and eight-variable continuations give the same values. The finite
data checks establish the contour hypotheses for these three labels.
-/

@[expose] public section

open Complex Filter MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (atRe Irr)

namespace QED.ThreeLoopD.SetDCertI3

open SetDCertFull

private noncomputable def i3OverlapBases : List (List ℤ × List (ℕ × List ℤ)) :=
  [(sdM12.1, [
    (13, [0, (-2), 0, 0, (-1), (-1), (-1), 0, 0]),
    (15, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
    (16, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
    (19, [0, 1, 0, 0, 1, 0, 0, 0, 0]),
    (84, [0, 1, 0, 0, 0, 0, 0, 0, 0])]),
   (sdM14.1, [
    (58, [0, (-2), (-1), 0, 0, (-1), (-1), 0, 0]),
    (60, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
    (61, [0, 1, 1, 0, 0, 1, 0, 0, 0]),
    (84, [0, 0, (-1), 0, 0, 0, 0, 0, 0]),
    (128, [0, 1, 1, 0, 0, 0, 0, 0, 0])]),
   (sdM18.1, [
    (38, [0, 0, 0, (-1), (-1), (-1), 0, 0, 0]),
    (41, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
    (45, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
    (52, [0, 0, 0, 1, 0, 0, 0, 0, 0])])]

private theorem i3OverlapBases_ok :
    ∀ p ∈ i3OverlapBases, face8BasisOk (face8Active p.1) p.2 = true ∧
      face8HasLinearTerms p.1 = true ∧
      (∀ i : Fin 9, 0 ≤ p.1.getD i 0) ∧ p.1.getD 7 0 = 0 ∧ p.1.getD 8 0 = 0 := by
  decide +kernel

private theorem i3Overlap_eq_of_basis (p : List ℤ × List (ℕ × List ℤ)) (hp : p ∈ i3OverlapBases)
    {d : ℂ} (hd : Irr d) :
    val8 (toVec 9 p.1) d = val3 (toVec 9 p.1) d := by
  classical
  obtain ⟨hb, hl, hnon, h7, h8⟩ := i3OverlapBases_ok p hp
  let n := toVec 9 p.1
  let A := {i : Fin 7 // 0 < n (mellinFirstSeven i)}
  let M := Fintype.card A
  let e : Fin M ≃ A := (Fintype.equivFin A).symm
  let g₇ : Fin M ↪ Fin 7 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let g := g₇.trans mellinFirstSeven
  have ha (j : Fin 9) : j ∈ Set.range g ↔ 0 < n j := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hj
      have hj' : j.val < 7 := by
        by_contra ht
        have h9 := j.isLt
        have he : j = 7 ∨ j = 8 := by
          have hv : j.val = 7 ∨ j.val = 8 := by omega
          exact hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
        rcases he with rfl | rfl
        · exact (not_lt.mpr h7.le) hj
        · exact (not_lt.mpr h8.le) hj
      let i : Fin 7 := ⟨j.val, hj'⟩
      have hi : mellinFirstSeven i = j := Fin.ext rfl
      have hpos : 0 < n (mellinFirstSeven i) := by rwa [hi]
      exact ⟨e.symm ⟨i, hpos⟩, (congrArg (fun x : A => mellinFirstSeven x.val)
        (e.apply_symm_apply ⟨i, hpos⟩)).trans hi⟩
  obtain ⟨K₇, σ₇, hg₇⟩ := exists_equiv_mellinActiveEmb g₇
  obtain ⟨K₈, σ₈, hg₈⟩ := exists_equiv_mellinActiveEmb8 g
    (fun i h => not_lt.mpr h8.le ((ha 8).1 ⟨i, h⟩))
  have hbg (i : Fin 9) : i.val ∈ face8Active p.1 ↔ i ∈ Set.range g := by
    rw [ha]
    simp [face8Active, i.isLt, n, toVec]
  let v := face8BasisSlope p.2
  let h := face8BasisDim p.2
  have hv (i : Fin 9) (hi : i ∉ Set.range g) : v i = 0 :=
    face8BasisSlope_off hb (mt (hbg i).1 hi)
  have hc (b : Fin M → ℝ) (c : ℝ) :
      ∀ᶠ l in atRe, IntegrableOn
        (fun x => (∏ i, x i ^ (b i + (v (g i) : ℝ) * l.re - 1)) *
          lpPoly.eval (mellinZeroExtend g x) ^ (-(c + h * l.re))) (posOrthant M) := by
    rw [lpPoly_eq_lit]
    exact eventually_integrableOn_of_face8Basis _ _ hb g hbg _ (measurable_mellinZeroExtend g)
      (fun x hx => mellinZeroExtend_nonneg g (fun i => (mem_posOrthant.mp hx i).le))
      (mellinZeroExtend_apply g) b c
  exact val8_eq_val3_on_active_face n hnon h7 h8 hd σ₇ σ₈ g₇ hg₇ g rfl hg₈ ha
    (face8Basis_eval_pos hb g hbg) (face8_linear_witness p.1 hl g ha) v hv h
    (face8BasisDim_pos hb) hc

/-- Agreement of the two continuations on each dotted master in the seven-variable face. -/
theorem val8_eq_val3_I3_overlap {d : ℂ} (hd : Irr d) :
    ∀ n ∈ [sdM12.1, sdM14.1, sdM18.1], val8 (toVec 9 n) d = val3 (toVec 9 n) d := by
  intro n hn
  have h : n ∈ i3OverlapBases.map Prod.fst := hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact i3Overlap_eq_of_basis p hp hd

end QED.ThreeLoopD.SetDCertI3
