/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinPolyBoundary
public import QED.DimReg.ThreeLoopVal8MellinTransfer
import QED.DimReg.ThreeLoopPerm

/-!
# Relabelling the coordinates of the eight-dimensional slice

Ordering the active coordinates first allows the boundary integrations
to proceed in reverse order through the other coordinates. The word
counts record the extra derivative at a single negative index.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

variable {N M K : ℕ}

theorem mellinFaceWord_trans (f : Fin (M + K) ↪ Fin N) {N' : ℕ} (g : Fin N ↪ Fin N') :
    mellinFaceWord K (f.trans g) = (mellinFaceWord K f).map g := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [mellinFaceWord, mellinFaceWord, List.map_append, ← ih]
    rfl

theorem mem_posOrthant_reindex (σ : Fin M ≃ Fin N) (x : Fin N → ℝ) :
    x ∘ σ ∈ posOrthant M ↔ x ∈ posOrthant N := by
  simp only [mem_posOrthant, Function.comp_apply]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

private theorem measurePreserving_reindex (σ : Fin M ≃ Fin N) :
    MeasurePreserving (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ))
      (volume : Measure (Fin N → ℝ)) volume :=
  volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)

theorem integral_posOrthant_reindex (σ : Fin M ≃ Fin N) (F : (Fin N → ℝ) → ℂ) :
    (∫ x in posOrthant M, F (x ∘ σ.symm)) = ∫ x in posOrthant N, F x := by
  let e := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
  have he : e ⁻¹' posOrthant M = posOrthant N := by
    ext x
    exact mem_posOrthant_reindex σ x
  have H := (measurePreserving_reindex σ).setIntegral_preimage_emb e.measurableEmbedding
    (g := fun x : Fin M → ℝ => F (x ∘ σ.symm)) (s := posOrthant M)
  rw [he] at H
  rw [← H]
  apply setIntegral_congr_fun (measurableSet_posOrthant _)
  intro x _
  exact congrArg F (funext fun i => congrArg x (σ.apply_symm_apply i))

theorem lpConvergent_reindex (σ : Fin M ≃ Fin N) (G : (Fin N → ℝ) → ℝ)
    (ν : Fin N → ℂ) (d : ℂ) :
    LPConvergent (fun x => G (x ∘ σ.symm)) (ν ∘ σ) d ↔ LPConvergent G ν d := by
  let e := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
  have he : e ⁻¹' posOrthant M = posOrthant N := by
    ext x
    exact mem_posOrthant_reindex σ x
  have H := (measurePreserving_reindex σ).integrableOn_comp_preimage e.measurableEmbedding
    (f := lpIntegrand (fun x => G (x ∘ σ.symm)) (ν ∘ σ) d) (s := posOrthant M)
  rw [he] at H
  refine H.symm.trans ?_
  have heq : lpIntegrand (fun x => G (x ∘ σ.symm)) (ν ∘ σ) d ∘ e = lpIntegrand G ν d := by
    funext x
    change lpIntegrand (fun y => G (y ∘ σ.symm)) (ν ∘ σ) d (x ∘ σ) = _
    simp only [Function.comp_apply, lpIntegrand]
    congr 1
    · exact Equiv.prod_comp σ (fun i => (x i : ℂ) ^ (ν i - 1))
    · exact congrArg (fun y => (G y : ℂ) ^ (-(d / 2)))
        (funext fun j => congrArg x (σ.apply_symm_apply j))
  change IntegrableOn (lpIntegrand (fun x => G (x ∘ σ.symm)) (ν ∘ σ) d ∘ e) _ ↔ _
  rw [heq]
  rfl

theorem mellinZeroExtend_reindex (σ : Fin M ≃ Fin N) {L : ℕ}
    (f : Fin N ↪ Fin L) (x : Fin M → ℝ) :
    mellinZeroExtend (σ.toEmbedding.trans f) x = mellinZeroExtend f (x ∘ σ.symm) := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    rw [mellinZeroExtend_apply]
    have ee := mellinZeroExtend_apply (σ.toEmbedding.trans f) x (σ.symm i)
    simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply,
      Function.comp_apply] using ee
  · rw [mellinZeroExtend_off f _ hj, mellinZeroExtend_off]
    rintro ⟨i, hi⟩
    exact hj ⟨σ i, hi⟩

/-- The extra word at a negative index in the first eight coordinates. -/
def mellinJetWord8 (b : Option (Fin 9)) : List (Fin 8) :=
  match b with
  | none => []
  | some i => if h : i.val < 8 then [⟨i.val, h⟩] else []

private theorem count_mellinJetWord8 (b : Option (Fin 9)) (i : Fin 8) :
    (mellinJetWord8 b).count i = if b = some i.castSucc then 1 else 0 := by
  cases b with
  | none => rfl
  | some j =>
    induction j using Fin.lastCases with
    | last =>
      have hn : (8 : Fin 9) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      simp [mellinJetWord8, hn]
    | cast j =>
      have hj : (j.castSucc : Fin 9).val < 8 := j.isLt
      simp only [mellinJetWord8, hj, dite_eq_left, List.count_singleton, beq_iff_eq,
        Option.some.injEq, Fin.castSucc_inj]
      rfl

/-- Word that shifts each inactive coordinate to exponent one. -/
def mellinShiftWord8 (σ : Fin (M + K) ≃ Fin 8) (b : Option (Fin 9)) : List (Fin 8) :=
  mellinJetWord8 b ++ mellinFaceWord K σ.toEmbedding

theorem mellinShiftWord8_count (σ : Fin (M + K) ≃ Fin 8)
    (n : Fin 9 → ℤ) (b : Option (Fin 9)) (hmin : ∀ i, -1 ≤ n i)
    (hneg : ∀ i, n i = -1 ↔ b = some i)
    (hg : ∀ i : Fin 8, i ∈ Set.range (mellinActiveEmb K σ.toEmbedding) ↔ 0 < n i.castSucc)
    (i : Fin 8) :
    n i.castSucc + ((mellinShiftWord8 σ b).count i : ℤ) = max 1 (n i.castSucc) := by
  unfold mellinShiftWord8
  rw [List.count_append, count_mellinJetWord8, count_mellinFaceWord]
  have hi : i ∈ Set.range σ.toEmbedding := ⟨σ.symm i, σ.apply_symm_apply i⟩
  simp only [hi, true_and, hg, ← hneg]
  have h := hmin i.castSucc
  split_ifs <;> omega

theorem mellinShiftWord8_word (σ : Fin (M + K) ≃ Fin 8)
    (n : Fin 9 → ℤ) (b : Option (Fin 9)) (hmin : ∀ i, -1 ≤ n i)
    (hneg : ∀ i, n i = -1 ↔ b = some i) (h8 : n 8 ≤ 0) :
    mellinLastWord8 n ++ (mellinShiftWord8 σ b).map Fin.castSucc =
      b.toList ++ mellinFaceWord K (σ.toEmbedding.trans Fin.castSuccEmb) := by
  have h0 : ord8 n = (if b = some 8 then 1 else 0) := by
    have H := hmin 8
    simp only [← hneg]
    unfold ord8
    split_ifs <;> omega
  rw [mellinLastWord8, h0, mellinShiftWord8, List.map_append, mellinFaceWord_trans,
    ← List.append_assoc]
  congr 1
  cases b with
  | none => rfl
  | some i =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast i =>
      have h : (Fin.castSucc i : Fin 9) ≠ 8 := Fin.castSucc_ne_last i
      have hi : (i.castSucc : Fin 9).val < 8 := i.isLt
      simp only [Option.some.injEq, h, ↓reduceIte, List.replicate_zero, List.nil_append,
        mellinJetWord8, hi, dite_eq_left, List.map_singleton, Option.toList_some]
      rfl

end QED.DimReg.ThreeLoop
