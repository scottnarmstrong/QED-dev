/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8MellinCoords
public import QED.DimReg.ThreeLoopFace8MellinTransfer

/-!
# Active-face Mellin representation

For one index equal to minus one, the shifted integral retains one derivative
after integrating out the inactive coordinates.
-/

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr)

public section

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N M K : ℕ}

/-- (A0-0) The symmetric endpoint factor of a label with entries `≥ -1`
(generic `mellinActiveFactor8`). -/
@[expose] noncomputable def LineFamily.activeFactor (F : LineFamily N)
    (n : Fin N → ℤ) (d : ℂ) : ℂ :=
  Gamma (d / 2) * (Gamma (F.Lp * d / 2 - ∑ i, (n i : ℂ)))⁻¹ *
    ∏ i, (Gamma (max 1 (n i) : ℤ))⁻¹

/-- (A0-1) Generic first-order jet: the analogue of `exists_mellinActiveLine_val8` for the value
`F.val` of any line family (at most one entry `-1`, at `b`). For `b = none` this is
`LineFamily.exists_mellinActiveLine_nonneg` in the integral form. -/
theorem LineFamily.exists_mellinActiveLine_jet (F : LineFamily N)
    (σ : Fin (M + K) ≃ Fin N)
    (n : Fin N → ℤ) (b : Option (Fin N)) (hmin : ∀ i, -1 ≤ n i)
    (hneg : ∀ i, n i = -1 ↔ b = some i) {d : ℂ} (hd : Irr d)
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
      F.val n d = (-1) ^ b.toList.length * F.activeFactor n d * J 0 ∧
      ∀ᶠ l in atRe, J l =
        ∫ x in posOrthant M, mellinWeightIter (lineNu (v ∘ g) (n ∘ g) l) x *
          powFamily (F.S.G.toMv (N := N)) id b.toList (lineD h d l / 2)
            (mellinZeroExtend g x) := by
  let f := σ.toEmbedding
  let P := F.S.G
  let w := b.toList ++ mellinFaceWord K f
  let ν : Fin N → ℤ := fun i => max 1 (n i)
  have hc (i : Fin N) : n i + (w.count i : ℤ) = ν i := by
    have hi : i ∈ Set.range f := ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hcount := count_mellinFaceWord K f i
    rw [← hg] at hcount
    have hbc : b.toList.count i = if n i = -1 then 1 else 0 := by
      cases b with
      | none => simp [hneg i]
      | some j =>
        by_cases hij : j = i
        · subst j
          simp [hneg i]
        · have hni : n i ≠ -1 := fun hn => hij (Option.some.inj ((hneg i).1 hn))
          simp [hni, hij]
    simp only [w, ν, List.count_append, hcount, hi, true_and, ha, hbc]
    have := hmin i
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
  have hw : w.length = b.toList.length + K := by
    simp only [w, List.length_append, length_mellinFaceWord]
  refine ⟨Y, fun l hl => (MeromorphicAt.const _ _).fun_mul (hJ l hl),
    continuousAt_const.fun_mul hCJ, ?_, ?_⟩
  · have hfac : F.mellinPowerFactor n d w 0 = F.activeFactor n d := by
      unfold LineFamily.mellinPowerFactor LineFamily.activeFactor
      have hs : mellinShiftIter (lineNu F.w n 0) w = fun i => (ν i : ℂ) := by
        funext i
        simp only [mellinShiftIter, lineNu, mul_zero, add_zero]
        exact_mod_cast hc i
      rw [hs]
      simp only [lineD, lineNu, mul_zero, add_zero, ν]
    rw [hV, hw, hfac, pow_add]
    unfold Y
    ring
  · filter_upwards [hF, eventually_integral_nPoly_linear_face_deriv P g hp hlin
      v hv hh hbase K f hg ν d hν1 b.toList] with l hF' hB
    rw [show (ν ∘ g) = n ∘ g from funext fun i =>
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
    rfl

/-- An undifferentiated active-face representation at a nonnegative label. -/
theorem LineFamily.exists_mellinActiveLine_jet_none (F : LineFamily N)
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
      F.val n d = F.activeFactor n d * J 0 ∧
      ∀ᶠ l in atRe, J l =
        lpIntegral (fun x => F.S.G.eval (mellinZeroExtend g x))
          (lineNu (v ∘ g) (n ∘ g) l) (lineD h d l) := by
  obtain ⟨J, hJ, hC, hval, hfar⟩ := F.exists_mellinActiveLine_jet σ n none
    (fun i => by have := hn i; omega) (fun i => by simp; have := hn i; omega)
    hd v h hh g hg ha hp hlin hv hbase
  refine ⟨J, hJ, hC, by simpa using hval, ?_⟩
  simpa only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
    lpIntegrand, mellinWeightIter] using hfar

end QED.DimReg.LineCont

end
