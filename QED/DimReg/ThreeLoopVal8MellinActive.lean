/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8MellinCoords

/-!
# Active-face representation of the continued value

A label with at most one negative unit index leaves a zero-order or first-order
polynomial-power jet. The Gamma factor is written over the full label so it
is manifestly invariant under relabelling.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr)

namespace QED.DimReg.ThreeLoop

/-- Symmetric endpoint factor for a zero-order or first-order face jet. -/
noncomputable def mellinActiveFactor8 (n : Fin 9 → ℤ) (d : ℂ) : ℂ :=
  Gamma (d / 2) * (Gamma (2 * d - ∑ i, (n i : ℂ)))⁻¹ *
    ∏ i, (Gamma (max 1 (n i) : ℤ))⁻¹

private theorem mellinSliceFactor8_eq_activeFactor8
    (n : Fin 9 → ℤ) (h8 : n 8 ≤ 0) (d : ℂ) (u : List (Fin 8))
    (hu : ∀ i : Fin 8, n i.castSucc + (u.count i : ℤ) = max 1 (n i.castSucc))
    (v : Fin 8 → ℕ) (h : ℕ) :
    mellinSliceFactor8 n d u v h 0 = mellinActiveFactor8 n d := by
  rw [mellinSliceFactor8_zero, mellinActiveFactor8,
    Fin.sum_univ_castSucc (n := 8), Fin.prod_univ_castSucc (n := 8)]
  have h8' : max 1 (n (Fin.last 8)) = 1 := max_eq_left (by exact h8.trans (by decide))
  rw [h8', Int.cast_one, Gamma_one, inv_one, mul_one, sub_add_eq_sub_sub]
  rw [show ((n (Fin.last 8) : ℤ) : ℂ) = -(ord8 n : ℂ) from intCast_eq_neg_ord8 h8,
    sub_neg_eq_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hu, Int.cast_add, Int.cast_natCast]

private theorem mellinActive_emb_iff {M K : ℕ} (σ : Fin (M + K) ≃ Fin 8)
    (n : Fin 9 → ℤ)
    (hg : ∀ j, j ∈ Set.range (mellinActiveEmb K (σ.toEmbedding.trans Fin.castSuccEmb)) ↔ 0 < n j)
    (i : Fin 8) :
    i ∈ Set.range (mellinActiveEmb K σ.toEmbedding) ↔ 0 < n i.castSucc := by
  rw [← hg]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Fin.castSucc_injective _ hj⟩

private theorem mellinActive_generic {M K : ℕ} (σ : Fin (M + K) ≃ Fin 8)
    (n : Fin 9 → ℤ) (b : Option (Fin 9)) (hmin : ∀ i, -1 ≤ n i)
    (hneg : ∀ i, n i = -1 ↔ b = some i) (h8 : n 8 ≤ 0) {d : ℂ} (hd : Irr d)
    (v : Fin 9 → ℕ) (h : ℕ) (hh : 0 < h)
    (g : Fin M ↪ Fin 9) (hg : g = mellinActiveEmb K (σ.toEmbedding.trans Fin.castSuccEmb))
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hp : ∀ x ∈ posOrthant M, 0 < lpPoly.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (hv : ∀ j ∉ Set.range g, v j = 0)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v (g i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
      val8 n d = (-1) ^ b.toList.length * mellinActiveFactor8 n d * J 0 ∧
      ∀ᶠ l in atRe, J l =
        ∫ x in posOrthant M, mellinWeightIter (lineNu (v ∘ g) (n ∘ g) l) x *
          powFamily lpPoly.toMv id b.toList (lineD h d l / 2) (mellinZeroExtend g x) := by
  let f := σ.toEmbedding.trans Fin.castSuccEmb
  let u := mellinShiftWord8 σ b
  let ν : Fin 9 → ℤ := fun i => max 1 (n i)
  let v8 : Fin 8 → ℕ := fun i => v i.castSucc
  have hk : ord8 n ≤ 1 := by unfold ord8; have := hmin 8; omega
  have hc : ∀ i : Fin 8, n i.castSucc + (u.count i : ℤ) = ν i.castSucc :=
    mellinShiftWord8_count σ n b hmin hneg
      (mellinActive_emb_iff σ n (hg ▸ ha))
  have hupos (i : Fin 8) : 1 ≤ lbl8 n [] i + (u.count i : ℤ) := by
    simp only [lbl8, List.getD_nil, Nat.cast_zero, Int.add_zero]
    rw [hc]
    exact le_max_left _ _
  have hν (l : ℂ) :
      mellinShiftIter (lineNu v8 (lbl8 n []) l) u = lineNu v8 (fun i => ν i.castSucc) l := by
    funext i
    have H := congrArg (fun a : ℤ => (a : ℂ)) (hc i)
    push_cast at H
    simp only [mellinShiftIter, lineNu, lbl8, List.getD_nil, Nat.cast_zero, Int.add_zero]
    linear_combination H
  have hν1 (i : Fin 9) (hi : i ∉ Set.range g) : ν i = 1 :=
    max_eq_left (by have := mt (ha i).2 hi; omega)
  have he (m : Fin 8 → ℤ) (d' : ℂ) (hm : ∀ i, 1 ≤ m i) :
      ∀ᶠ l in atRe, LPConvergent (fun x => F8.S.G.eval x) (lineNu v8 m l) (lineD h d' l) := by
    have hC := eventually_lpConvergent_nPoly_linear_face lpPoly g hp hlin v hv hh hbase K f hg
      (m ∘ σ) d' (fun i _ => (hm (σ i)).trans_lt' (by decide))
    filter_upwards [hC] with l hl
    have hG (x : Fin (M + K) → ℝ) : lpPoly.eval (mellinZeroExtend f x) =
        F8.S.G.eval (x ∘ σ.symm) := by
      rw [mellinZeroExtend_reindex, ← eval_toMv_slice8, NPoly.eval_toMv]
    refine (lpConvergent_reindex σ (fun x => F8.S.G.eval x) _ _).mp ?_
    have hE : lineNu (v ∘ f) (m ∘ σ) l = lineNu v8 m l ∘ σ := rfl
    simpa only [hE, hG] using hl
  obtain ⟨J, hJ, hCJ, hV, hF⟩ := exists_mellinSliceLine_val8 n hk u hupos hd v8 h
    (fun t _ α _ => he _ (d + 2 * t.j) (fun i =>
      (hupos i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))))
  let Y : ℂ → ℂ := fun l => (-1) ^ K * J l
  have hw := mellinShiftWord8_word σ n b hmin hneg h8
  have hlw := congrArg List.length hw
  simp only [List.length_append, List.length_map, length_mellinFaceWord, mellinLastWord8,
    List.length_replicate] at hlw
  refine ⟨Y, fun l hl => (MeromorphicAt.const _ _).fun_mul (hJ l hl),
    continuousAt_const.fun_mul hCJ, ?_, ?_⟩
  · rw [hV, mellinSliceFactor8_eq_activeFactor8 n h8 d u hc, hlw, pow_add]
    unfold Y
    ring
  · filter_upwards [hF, eventually_integral_nPoly_linear_face_deriv lpPoly g hp hlin
      v hv hh hbase K f hg ν d hν1 b.toList] with l hF' hB
    rw [show (ν ∘ g) = n ∘ g from funext fun i =>
      max_eq_right (by have := (ha (g i)).1 ⟨i, rfl⟩; omega)] at hB
    have hCh : (∫ x in posOrthant 8, mellinWeightIter (lineNu v8 (fun i => ν i.castSucc) l) x *
        powFamily lpPoly.toMv id (b.toList ++ mellinFaceWord K f) (lineD h d l / 2)
          (Fin.snoc x 0)) =
        ∫ x in posOrthant (M + K), mellinWeightIter (lineNu (v ∘ f) (ν ∘ f) l) x *
          powFamily lpPoly.toMv id (b.toList ++ mellinFaceWord K f) (lineD h d l / 2)
            (mellinZeroExtend f x) := by
      rw [← integral_posOrthant_reindex σ]
      apply setIntegral_congr_fun (measurableSet_posOrthant _)
      intro x _
      have hW : mellinWeightIter (lineNu v8 (fun i => ν i.castSucc) l) (x ∘ σ.symm) =
          mellinWeightIter (lineNu (v ∘ f) (ν ∘ f) l) x := by
        unfold mellinWeightIter
        rw [← Equiv.prod_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      simp only [hW, ← mellinZeroExtend_castSucc8, mellinZeroExtend_reindex, f]
    unfold Y
    rw [hF', hν, hw, hCh, hB, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-- The continued value is a normalized jet on the active face, represented
along any contour with the stated convergence on that face. -/
theorem exists_mellinActiveLine_val8 {M K : ℕ} (σ : Fin (M + K) ≃ Fin 8)
    (n : Fin 9 → ℤ) (b : Option (Fin 9)) (hmin : ∀ i, -1 ≤ n i)
    (hneg : ∀ i, n i = -1 ↔ b = some i) (h8 : n 8 ≤ 0) {d : ℂ} (hd : Irr d)
    (v : Fin 9 → ℕ) (h : ℕ) (hh : 0 < h)
    (g : Fin M ↪ Fin 9) (hg : g = mellinActiveEmb K (σ.toEmbedding.trans Fin.castSuccEmb))
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hp : ∀ x ∈ posOrthant M, 0 < lpPoly.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (hv : ∀ j ∉ Set.range g, v j = 0)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v (g i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
      val8 n d = (-1) ^ b.toList.length * mellinActiveFactor8 n d * J 0 ∧
      ∀ᶠ l in atRe, J l =
        ∫ x in posOrthant M, mellinWeightIter (lineNu (v ∘ g) (n ∘ g) l) x *
          powFamily lpPoly.toMv id b.toList (lineD h d l / 2) (mellinZeroExtend g x) :=
  mellinActive_generic σ n b hmin hneg h8 hd v h hh g hg ha hp hlin hv hbase

end QED.DimReg.ThreeLoop
