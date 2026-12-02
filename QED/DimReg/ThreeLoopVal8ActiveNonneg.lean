/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8MellinCoords
public import QED.DimReg.ThreeLoopFace8MellinTransfer

/-!
# Active-face continuation for nonnegative labels

At a zero exponent the shifted derivative and its boundary integration
contribute two cancelling minus signs. This applies to any line family
with linear terms in the omitted coordinates.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr)

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N M K : ℕ}

/-- An undifferentiated active-face representation at a nonnegative label. -/
theorem LineFamily.exists_mellinActiveLine_nonneg (F : LineFamily N)
    (σ : Fin (M + K) ≃ Fin N)
    (n : Fin N → ℤ) (hn : ∀ i, 0 ≤ n i) {d : ℂ} (hd : Irr d)
    (v : Fin N → ℕ) (h : ℕ) (hh : 0 < h)
    (g : Fin M ↪ Fin N) (hg : g = mellinActiveEmb K σ.toEmbedding)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hp : ∀ x ∈ posOrthant M, 0 < F.S.G.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ F.S.G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (hv : ∀ j ∉ Set.range g, v j = 0)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (v (g i) : ℝ) * l.re - 1)) *
        F.S.G.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
      F.val n d = (Gamma (d / 2) * (Gamma (F.Lp * d / 2 - ∑ i, (n i : ℂ)))⁻¹ *
        ∏ i, (Gamma (max 1 (n i) : ℤ))⁻¹) * J 0 ∧
      ∀ᶠ l in atRe, J l =
        lpIntegral (fun x => F.S.G.eval (mellinZeroExtend g x))
          (lineNu (v ∘ g) (n ∘ g) l) (lineD h d l) := by
  let f := σ.toEmbedding
  let P := F.S.G
  let w := mellinFaceWord K f
  let ν : Fin N → ℤ := fun i => max 1 (n i)
  have hc (i : Fin N) : n i + (w.count i : ℤ) = ν i := by
    have hi : i ∈ Set.range f := ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hcount := count_mellinFaceWord K f i
    rw [← hg] at hcount
    simp only [w, ν, hcount, hi, true_and, ha]
    have := hn i
    split_ifs <;> omega
  have hν1 (i : Fin N) (hi : i ∉ Set.range g) : ν i = 1 :=
    max_eq_left (by have := mt (ha i).2 hi; omega)
  have hν (l : ℂ) : mellinShiftIter (lineNu v n l) w = lineNu v ν l := by
    funext i
    have H := congrArg (fun a : ℤ => (a : ℂ)) (hc i)
    push_cast at H
    simp only [mellinShiftIter, lineNu]
    linear_combination H
  have he (m : Fin N → ℤ) (d' : ℂ) (hm : ∀ i, 1 ≤ m i) :
      ∀ᶠ l in atRe, LPConvergent (fun x => P.eval x) (lineNu v m l) (lineD h d' l) := by
    have hC := eventually_lpConvergent_nPoly_linear_face P g hp hlin v hv hh hbase K f hg
      (m ∘ σ) d' (fun i _ => (hm (σ i)).trans_lt' (by decide))
    filter_upwards [hC] with l hl
    have hG (x : Fin (M + K) → ℝ) : P.eval (mellinZeroExtend f x) = P.eval (x ∘ σ.symm) := by
      congr 1
      funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      have he : mellinZeroExtend f x (σ j) = x j := mellinZeroExtend_apply f x j
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using he
    refine (lpConvergent_reindex σ (fun x => P.eval x) _ _).mp ?_
    have hE : lineNu (v ∘ f) (m ∘ σ) l = lineNu v m l ∘ σ := rfl
    simpa only [hE, hG] using hl
  obtain ⟨J, hJ, hCJ, hV, hF⟩ := F.exists_mellinDerivativeLine (P.toMv (N := N))
    (NPoly.eval_toMv P) w n (fun i => (hc i).symm ▸ le_max_left _ _) hd v h
    (fun t _ α _ => he _ (d + 2 * t.j) (fun i => by
      unfold mellinTermLabel
      rw [hc]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))))
  let Y : ℂ → ℂ := fun l => (-1) ^ K * J l
  have hw : w.length = K := length_mellinFaceWord K f
  refine ⟨Y, fun l hl => (MeromorphicAt.const _ _).fun_mul (hJ l hl),
    continuousAt_const.fun_mul hCJ, ?_, ?_⟩
  · have hfac : F.mellinPowerFactor n d w 0 =
          Gamma (d / 2) * (Gamma (F.Lp * d / 2 - ∑ i, (n i : ℂ)))⁻¹ *
            ∏ i, (Gamma (max 1 (n i) : ℤ))⁻¹ := by
      unfold LineFamily.mellinPowerFactor
      have hs : mellinShiftIter (lineNu F.w n 0) w = fun i => (ν i : ℂ) := by
        funext i
        simp only [mellinShiftIter, lineNu, mul_zero, add_zero]
        exact_mod_cast hc i
      rw [hs]
      simp only [lineD, lineNu, mul_zero, add_zero, ν]
    rw [hV, hw, hfac]
    unfold Y
    ring
  · filter_upwards [hF, eventually_integral_nPoly_linear_face_deriv P g hp hlin
      v hv hh hbase K f hg ν d hν1 []] with l hF' hB
    rw [List.nil_append, show (ν ∘ g) = n ∘ g from funext fun i =>
      max_eq_right (by have := (ha (g i)).1 ⟨i, rfl⟩; omega)] at hB
    have hCh : (∫ x in posOrthant N, mellinWeightIter (lineNu v ν l) x *
        powFamily P.toMv (fun z => lineD h d z / 2) w l x) =
        ∫ x in posOrthant (M + K), mellinWeightIter (lineNu (v ∘ f) (ν ∘ f) l) x *
          powFamily P.toMv id w (lineD h d l / 2) (mellinZeroExtend f x) := by
      rw [← integral_posOrthant_reindex σ]
      apply setIntegral_congr_fun (measurableSet_posOrthant _)
      intro x _
      have hW : mellinWeightIter (lineNu v ν l) (x ∘ σ.symm) =
          mellinWeightIter (lineNu (v ∘ f) (ν ∘ f) l) x := by
        unfold mellinWeightIter
        rw [← Equiv.prod_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      have hX : mellinZeroExtend f x = x ∘ σ.symm := by
        funext i
        obtain ⟨j, rfl⟩ := σ.surjective i
        have he : mellinZeroExtend f x (σ j) = x j := mellinZeroExtend_apply f x j
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using he
      dsimp only
      rw [hW, hX, powFamily_comp_param]
    unfold Y
    rw [hF', hν, hCh, hB, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
    simp only [lpIntegral, lpIntegrand, mellinWeightIter, powFamily_nil, NPoly.eval_toMv, id, P]

end QED.DimReg.LineCont
