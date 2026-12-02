/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8ActiveNonneg
public import QED.DimReg.ThreeLoopVal8MellinActive

/-!
# Agreement on a common active face

When both suppressed indices are zero, the seven- and eight-variable
representations reduce to the same active integral. The normalization is
the same, since the omitted labels contribute factors of `Γ(1) = 1`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe Irr eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

namespace QED.DimReg.ThreeLoop

/-- Embedding of the first seven coordinates into the nine-variable family. -/
def mellinFirstSeven : Fin 7 ↪ Fin 9 := Fin.castLEEmb (by decide)

theorem mellinZeroExtend_trans {N M K : ℕ} (a : Fin M ↪ Fin N) (b : Fin N ↪ Fin K)
    (x : Fin M → ℝ) :
    mellinZeroExtend (a.trans b) x = mellinZeroExtend b (mellinZeroExtend a x) := by
  funext j
  by_cases hj : j ∈ Set.range b
  · obtain ⟨i, rfl⟩ := hj
    rw [mellinZeroExtend_apply]
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      exact (mellinZeroExtend_apply (a.trans b) x k).trans (mellinZeroExtend_apply a x k).symm
    · rw [mellinZeroExtend_off a _ hi, mellinZeroExtend_off]
      rintro ⟨k, hk⟩
      exact hi ⟨k, b.injective hk⟩
  · rw [mellinZeroExtend_off b _ hj, mellinZeroExtend_off]
    rintro ⟨k, hk⟩
    exact hj ⟨a k, hk⟩

private theorem mellinZeroExtend_firstSeven (x : Fin 7 → ℝ) :
    mellinZeroExtend mellinFirstSeven x = ext7 x := by
  funext i
  unfold ext7
  split_ifs with h
  · exact mellinZeroExtend_apply mellinFirstSeven x ⟨i.val, h⟩
  · apply mellinZeroExtend_off
    rintro ⟨j, rfl⟩
    exact h j.isLt

theorem val3_eq_F7_of_zero78 (n : Fin 9 → ℤ) (h7 : n 7 = 0) (h8 : n 8 = 0) (d : ℂ) :
    val3 n d = F7.val (n ∘ mellinFirstSeven) d := by
  have hk7 : ord7 n = 0 := by simp [ord7, h7]
  have hk8 : ord8 n = 0 := by simp [ord8, h8]
  have ht : terms3 n = [(0, [], 1)] := by
    unfold terms3
    rw [hk7, hk8]
    rfl
  have hc : coef3 n d 0 [] 1 0 = 1 := by
    simp [coef3, hk7, hk8, TwoLoopSESector.poch]
  have hl : lbl3 n [] = n ∘ mellinFirstSeven := by
    funext i
    simp only [lbl3, List.getD_nil, Nat.cast_zero, Int.add_zero]
    rfl
  simp only [val3, ht, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, hl,
    Nat.cast_zero, mul_zero, add_zero, one_mul]

private theorem face7_linear_witness {M : ℕ} (g : Fin M ↪ Fin 7)
    (hlin : ∀ j ∉ Set.range (g.trans mellinFirstSeven),
      ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
        ∀ i ∉ Set.range (g.trans mellinFirstSeven), i ≠ j → t.1.getD i 0 = 0) :
    ∀ j ∉ Set.range g, ∃ t ∈ F7.S.G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0 := by
  intro j hj
  have hoff (i : Fin 7) (hi : i ∉ Set.range g) :
      mellinFirstSeven i ∉ Set.range (g.trans mellinFirstSeven) := by
    rintro ⟨a, ha⟩
    exact hi ⟨a, mellinFirstSeven.injective ha⟩
  obtain ⟨t, ht, hp, h1, h0⟩ := hlin (mellinFirstSeven j) (hoff j hj)
  have he (k : Fin 9) (hk : 7 ≤ k.val) : t.1.getD k 0 = 0 := by
    apply h0 k
    · rintro ⟨a, rfl⟩
      exact (not_lt.mpr hk) (g a).isLt
    · intro heq
      have ht' := congrArg Fin.val heq
      exact (not_lt.mpr hk) (ht' ▸ j.isLt)
  have h7 : t.1.getD 7 0 = 0 := he 7 (by decide)
  have h8 : t.1.getD 8 0 = 0 := he 8 (by decide)
  have hG : F7.S.G = g7 := S7_G
  refine ⟨(t.1.take 7, t.2), ?_, hp, ?_, ?_⟩
  · rw [hG, g7, faceRestrict]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr
      ⟨lpPoly_eq_lit ▸ ht, by simp only [h7, h8, beq_self_eq_true, Bool.and_self]⟩, rfl⟩
  · rw [getD_take_of_lt _ j.isLt]
    exact h1
  · intro i hi hij
    change (t.1.take 7).getD i 0 = 0
    rw [getD_take_of_lt _ i.isLt]
    exact h0 (mellinFirstSeven i) (hoff i hi) (mellinFirstSeven.injective.ne hij)

private theorem activeFactor7_eq_activeFactor8 (n : Fin 9 → ℤ)
    (h7 : n 7 = 0) (h8 : n 8 = 0) (d : ℂ) :
    Gamma (d / 2) * (Gamma (F7.Lp * d / 2 - ∑ i, ((n ∘ mellinFirstSeven) i : ℂ)))⁻¹ *
        (∏ i, (Gamma (max 1 ((n ∘ mellinFirstSeven) i) : ℤ))⁻¹) =
      mellinActiveFactor8 n d := by
  unfold mellinActiveFactor8
  rw [Fin.sum_univ_castSucc (n := 8), Fin.sum_univ_castSucc (n := 7),
    Fin.prod_univ_castSucc (n := 8), Fin.prod_univ_castSucc (n := 7)]
  simp only [show (Fin.last 8 : Fin 9) = 8 from rfl,
    show (Fin.last 7 : Fin 8).castSucc = 7 from rfl, h7, h8, Int.cast_zero, add_zero,
    max_eq_left (show (0 : ℤ) ≤ 1 by decide), Int.cast_one, Gamma_one, inv_one, mul_one, F7_Lp]
  have he (i : Fin 7) : mellinFirstSeven i = i.castSucc.castSucc := Fin.ext rfl
  simp only [Function.comp_apply, he]
  rw [show ((4 : ℕ) : ℂ) * d / 2 = 2 * d by push_cast; ring]

/-- The two continued values agree at nonnegative labels with seventh and
eighth indices zero, on any common active contour with the certified linear terms. -/
theorem val8_eq_val3_on_active_face {M K₇ K₈ : ℕ}
    (n : Fin 9 → ℤ) (hn : ∀ i, 0 ≤ n i) (h7 : n 7 = 0) (h8 : n 8 = 0)
    {d : ℂ} (hd : Irr d) (σ₇ : Fin (M + K₇) ≃ Fin 7) (σ₈ : Fin (M + K₈) ≃ Fin 8)
    (g₇ : Fin M ↪ Fin 7) (hg₇ : g₇ = mellinActiveEmb K₇ σ₇.toEmbedding)
    (g : Fin M ↪ Fin 9) (hg : g = g₇.trans mellinFirstSeven)
    (hg₈ : g = mellinActiveEmb K₈ (σ₈.toEmbedding.trans Fin.castSuccEmb))
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hp : ∀ x ∈ posOrthant M, 0 < lpPoly.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin 9 → ℕ) (hv : ∀ j ∉ Set.range g, v j = 0) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v (g i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M)) :
    val8 n d = val3 n d := by
  let v₇ := v ∘ mellinFirstSeven
  let n₇ := n ∘ mellinFirstSeven
  have hP (x : Fin M → ℝ) : F7.S.G.eval (mellinZeroExtend g₇ x) =
      lpPoly.eval (mellinZeroExtend g x) := by
    rw [hg, mellinZeroExtend_trans, mellinZeroExtend_firstSeven, lpPoly_eval_ext7]
    exact congrFun F7_G _
  have hv7 (i : Fin 7) (hi : i ∉ Set.range g₇) : v₇ i = 0 := by
    apply hv
    rw [hg]
    rintro ⟨j, hj⟩
    exact hi ⟨j, mellinFirstSeven.injective hj⟩
  have ha7 (i : Fin 7) : i ∈ Set.range g₇ ↔ 0 < n₇ i := by
    rw [show n₇ i = n (mellinFirstSeven i) by rfl, ← ha, hg]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, congrArg mellinFirstSeven hj⟩,
      fun ⟨j, hj⟩ => ⟨j, mellinFirstSeven.injective hj⟩⟩
  have hnv : v₇ ∘ g₇ = v ∘ g := by rw [hg]; rfl
  have hnn : n₇ ∘ g₇ = n ∘ g := by rw [hg]; rfl
  obtain ⟨J7, hJ7, hC7, hV7, hF7⟩ :=
    F7.exists_mellinActiveLine_nonneg σ₇ n₇ (fun i => hn _) hd v₇ h hh g₇ hg₇ ha7
      (fun x hx => by rw [hP]; exact hp x hx)
      (face7_linear_witness g₇ (hg ▸ hlin)) hv7
      (fun c s => by
        have he (i : Fin M) : v₇ (g₇ i) = v (g i) := congrFun hnv i
        simpa only [hP, he] using hbase c s)
  obtain ⟨J8, hJ8, hC8, hV8, hF8⟩ := exists_mellinActiveLine_val8 σ₈ n none
    (fun i => by have := hn i; omega)
    (fun i => by have hi := hn i; simp [ne_of_gt (by omega : -1 < n i)])
    h8.le hd v h hh g hg₈ ha hp hlin hv hbase
  have he : J7 =ᶠ[atRe] J8 := by
    filter_upwards [hF7, hF8] with l hl7 hl8
    rw [hl7, hl8, hnv, hnn]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
      lpIntegrand, mellinWeightIter, hP]
  have hz := tendsto_nhds_unique
    ((hC7.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hJ7 hJ8 he zero_mem_halfPlane))
    (hC8.tendsto.mono_left nhdsWithin_le_nhds)
  rw [val3_eq_F7_of_zero78 n h7 h8, hV8, hV7, hz, activeFactor7_eq_activeFactor8 n h7 h8]
  simp

end QED.DimReg.ThreeLoop
