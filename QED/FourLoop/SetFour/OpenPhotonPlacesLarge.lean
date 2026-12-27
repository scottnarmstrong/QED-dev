/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonAround

/-!
# Group IV(c): five places of the inner photon for a large parameter

`places_large` bounds the five places of the inner photon which are neither a self-energy nor
around all three vertices, for the photon parameter `s ≥ 1`. On the shifted path every propagator
with the inner photon has a denominator which is at least the shift. One of them keeps in addition
its own denominator, and `step_power` turns this into an integrable power of `s`.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.TotalProof.Lbl (electronDen sqE)

namespace QED.FourLoop.OpenPhoton

/-! ### The segments on the shifted path -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The size of a segment without the inner photon. -/
private noncomputable def bareBound (κ : Fin 4 → E4) (r : Fin 4) : ℝ :=
  if r = 0 ∨ r = 3 then 1 else lineRatio (κ r)

/-- The size of a segment with the inner photon on the shifted path. -/
private noncomputable def segBound (η : ℝ) (κ : Fin 4 → E4) (i j r : Fin 4) : ℝ :=
  if r < i ∨ j < r then bareBound κ r else
    (if r = i then bareBound κ r else 1) * softSize η (κ r) * (if r = j then bareBound κ r else 1)

private theorem bareBound_nonneg (κ : Fin 4 → E4) (r : Fin 4) : 0 ≤ bareBound κ r := by
  unfold bareBound
  split
  · exact zero_le_one
  · exact lineRatio_nonneg _

private theorem segBound_nonneg {η : ℝ} (h0 : 0 < η) (κ : Fin 4 → E4) (i j r : Fin 4) :
    0 ≤ segBound η κ i j r := by
  have h1 := bareBound_nonneg κ r
  have h2 := softSize_nonneg h0.le (κ r)
  unfold segBound
  split
  · exact h1
  · refine mul_nonneg (mul_nonneg ?_ h2) ?_ <;> split <;> first | exact h1 | exact zero_le_one

private theorem norm_bare_le (κ : Fin 4 → E4) (r : Fin 4) :
    ‖bare κ r‖ ≤ 8 * gammaSize * bareBound κ r := by
  have hg := one_le_gammaSize
  unfold bare bareBound
  split
  · have h1 : ‖(1 : Mat)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      simp [Matrix.one_apply, apply_ite]
    linarith
  · exact norm_lineProp_le _

private theorem norm_seg_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (κ : Fin 4 → E4) (l : E4)
    (ν i j r : Fin 4) : ‖dressedAt κ (lower η l) ν i j r‖ ≤
      10240 * gammaSize ^ 5 * segBound η κ i j r * (1 + ratio η l) ^ 2 := by
  have hg := one_le_gammaSize
  have hb := norm_bare_le κ r
  have hb0 := bareBound_nonneg κ r
  have hR : 1 ≤ (1 + ratio η l) ^ 2 := one_le_pow₀ (by linarith [ratio_nonneg η l])
  have hp := norm_propAt_le h0 h1 (κ r) l
  have hs := softSize_nonneg h0.le (κ r)
  have g2 : 1 ≤ gammaSize ^ 2 := one_le_pow₀ hg
  have g5 : gammaSize ≤ gammaSize ^ 5 := le_self_pow₀ hg (by norm_num)
  refine (norm_dressedAt_le κ _ ν i j r).trans ?_
  unfold segBound
  split
  · calc _ ≤ 8 * gammaSize * bareBound κ r := hb
      _ ≤ 10240 * gammaSize ^ 5 * bareBound κ r := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
  · have e (q : Prop) [Decidable q] {x : ℝ} (hx : x ≤ 8 * gammaSize ^ 2 * bareBound κ r) :
        (if q then x else 1) ≤ 8 * gammaSize ^ 2 * (if q then bareBound κ r else 1) := by
      split
      · exact hx
      · linarith
    have p (q : Prop) [Decidable q] : 0 ≤ (if q then bareBound κ r else 1) := by
      split
      · exact hb0
      · exact zero_le_one
    have e1 := e (r = i) (x := ‖bare κ r‖ * gammaSize)
      ((mul_le_mul_of_nonneg_right hb (by linarith)).trans_eq (by ring))
    have e2 := e (r = j) (x := gammaSize * ‖bare κ r‖)
      ((mul_le_mul_of_nonneg_left hb (by linarith)).trans_eq (by ring))
    have p1 := p (r = i)
    have p2 := p (r = j)
    have p3 : 0 ≤ (if r = j then gammaSize * ‖bare κ r‖ else 1) := by split <;> positivity
    calc _ ≤ (8 * gammaSize ^ 2 * (if r = i then bareBound κ r else 1)) *
          (160 * gammaSize * softSize η (κ r) * (1 + ratio η l) ^ 2) *
            (8 * gammaSize ^ 2 * (if r = j then bareBound κ r else 1)) :=
          mul_le_mul (mul_le_mul e1 hp (norm_nonneg _) (by positivity)) e2 p3 (by positivity)
      _ = _ := by ring

/-- The integrand of a place on the shifted path. -/
private theorem norm_wordAt_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 →
    ∀ (c : Fin 4 × Fin 4) (κ : Fin 4 → E4) a u ρ l, ‖wordAt c κ a u ρ (lower η l)‖ ≤
      C * (segBound η κ c.1 c.2 0 * segBound η κ c.1 c.2 1 * segBound η κ c.1 c.2 2 *
        segBound η κ c.1 c.2 3) * (1 + ratio η l) ^ 8 := by
  obtain ⟨C, hC, h⟩ := norm_lineWord_le
  have hg := one_le_gammaSize
  refine ⟨4 * (C * (10240 * gammaSize ^ 5) ^ 4), by positivity, fun η h0 h1 c κ a u ρ l => ?_⟩
  have hs := norm_seg_le h0 h1 κ l
  have b := segBound_nonneg h0 κ c.1 c.2
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have hR := ratio_nonneg η l
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C *
    ((10240 * gammaSize ^ 5 * segBound η κ c.1 c.2 0 * (1 + ratio η l) ^ 2) *
      (10240 * gammaSize ^ 5 * segBound η κ c.1 c.2 1 * (1 + ratio η l) ^ 2) *
      (10240 * gammaSize ^ 5 * segBound η κ c.1 c.2 2 * (1 + ratio η l) ^ 2) *
      (10240 * gammaSize ^ 5 * segBound η κ c.1 c.2 3 * (1 + ratio η l) ^ 2)))
    fun ν _ => (h _ a u ρ).trans (mul_le_mul_of_nonneg_left ?_ hC)).trans_eq ?_)
  · exact mul_le_mul (mul_le_mul (mul_le_mul (hs ν _ _ 0) (hs ν _ _ 1) (norm_nonneg _)
      (by positivity)) (hs ν _ _ 2) (norm_nonneg _) (by positivity)) (hs ν _ _ 3) (norm_nonneg _)
        (by positivity)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-! ### The five places -/

private theorem seg_prod_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) {k₁ k₃ : E4} (hk₁ : k₁ ≠ 0)
    (hk₃ : k₃ ≠ 0) {c : Fin 4 × Fin 4}
    (hc : c ∈ ({(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    segBound η (segment k₁ k₃) c.1 c.2 0 * segBound η (segment k₁ k₃) c.1 c.2 1 *
      segBound η (segment k₁ k₃) c.1 c.2 2 * segBound η (segment k₁ k₃) c.1 c.2 3 ≤
        16 * lineSize k₁ k₃ * (η⁻¹ * (η + soft k₁)⁻¹ + η⁻¹ * (η + soft k₃)⁻¹) := by
  have p1 := lineRatio_nonneg k₁
  have p3 := lineRatio_nonneg k₃
  have s1 := softSize_nonneg h0.le k₁
  have s3 := softSize_nonneg h0.le k₃
  have l1 := softSize_le_lineRatio h0.le hk₁
  have l3 := softSize_le_lineRatio h0.le hk₃
  have d1 : 0 ≤ soft k₁ := le_min zero_le_one (norm_nonneg _)
  have d3 : 0 ≤ soft k₃ := le_min zero_le_one (norm_nonneg _)
  have t1 : softSize η k₁ ≤ 4 * (η + soft k₁)⁻¹ := (softSize_le h0 h1 k₁).trans_eq (by ring)
  have t3 : softSize η k₃ ≤ 4 * (η + soft k₃)⁻¹ := (softSize_le h0 h1 k₃).trans_eq (by ring)
  have t0 : softSize η k₃ ≤ 4 * η⁻¹ :=
    t3.trans (mul_le_mul_of_nonneg_left (inv_anti₀ h0 (by linarith)) (by norm_num))
  have z : softSize η 0 = η⁻¹ := by simp [softSize, electronDen, sqE]
  have hL : lineSize k₁ k₃ = lineRatio k₁ * lineRatio k₃ := lineSize_eq k₁ k₃
  have i0 : 0 < η⁻¹ := inv_pos.2 h0
  have i1 : 0 ≤ (η + soft k₁)⁻¹ := by positivity
  have i3 : 0 ≤ (η + soft k₃)⁻¹ := by positivity
  rw [hL]
  have q1 : 0 ≤ lineRatio k₁ * lineRatio k₃ * (η⁻¹ * (η + soft k₁)⁻¹) := by positivity
  have q3 : 0 ≤ lineRatio k₁ * lineRatio k₃ * (η⁻¹ * (η + soft k₃)⁻¹) := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · calc _ = η⁻¹ * softSize η k₁ * (lineRatio k₁ * lineRatio k₃) := by
          simp [segBound, bareBound, segment, z]; ring
      _ ≤ η⁻¹ * (4 * (η + soft k₁)⁻¹) * (lineRatio k₁ * lineRatio k₃) := by gcongr
      _ ≤ _ := by linarith
  · calc _ = η⁻¹ * softSize η k₃ * (softSize η k₁ * lineRatio k₃) := by
          simp [segBound, bareBound, segment, z]; ring
      _ ≤ η⁻¹ * (4 * (η + soft k₃)⁻¹) * (lineRatio k₁ * lineRatio k₃) := by gcongr
      _ ≤ _ := by linarith
  · calc _ = softSize η k₃ * softSize η k₁ * (lineRatio k₁ * lineRatio k₃) := by
          simp [segBound, bareBound, segment]; ring
      _ ≤ 4 * η⁻¹ * (4 * (η + soft k₁)⁻¹) * (lineRatio k₁ * lineRatio k₃) := by gcongr
      _ ≤ _ := by linarith
  · calc _ = η⁻¹ * softSize η k₁ * (lineRatio k₁ * softSize η k₃) := by
          simp [segBound, bareBound, segment, z]; ring
      _ ≤ η⁻¹ * (4 * (η + soft k₁)⁻¹) * (lineRatio k₁ * lineRatio k₃) := by gcongr
      _ ≤ _ := by linarith
  · calc _ = η⁻¹ * softSize η k₃ * (lineRatio k₁ * lineRatio k₃) := by
          simp [segBound, bareBound, segment, z]; ring
      _ ≤ η⁻¹ * (4 * (η + soft k₃)⁻¹) * (lineRatio k₁ * lineRatio k₃) := by gcongr
      _ ≤ _ := by linarith

/-- **The five places at `s ≥ 1`.** -/
theorem places_large : ∃ C : ℝ, 0 ≤ C ∧
    ∀ c ∈ ({(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
    ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ, ∀ s : ℝ, 1 ≤ s → ‖chordLine s c k₁ k₃ a u ρ‖ ≤
      C * lineSize k₁ k₃ * (soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ) := by
  obtain ⟨A, hA, hw⟩ := norm_wordAt_le
  obtain ⟨D, hD, hp⟩ := step_power
  have hm := moment_nonneg 8
  refine ⟨moment 8 * (A * 16) * (2 * D), by positivity,
    fun c hc k₁ k₃ hk₁ hk₃ a u ρ s hs => ?_⟩
  have h0 := step_pos hs
  have h1 := step_le hs
  have hL : 0 ≤ lineSize k₁ k₃ := by unfold lineSize; positivity
  have hc' : c ∈ chords := (by decide :
    ∀ c ∈ ({(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)), c ∈ chords) c hc
  have hd (l : E4) := (hw (step s) h0 h1 c (segment k₁ k₃) a u ρ l).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (seg_prod_le h0 h1 hk₁ hk₃ hc) hA)
      (pow_nonneg (by linarith [ratio_nonneg (step s) l]) 8))
  refine (norm_chordLine_le hs 8 (integrable_chord (by linarith) hk₁ hk₃ hc' a u ρ) hd).trans ?_
  have m1 := soft_mem hk₁
  have m3 := soft_mem hk₃
  have hs0 : 0 ≤ s ^ (-(17 / 16) : ℝ) := by positivity
  -- each soft denominator costs at most the common power
  have g (x y : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
      (s ^ 2)⁻¹ * ((step s)⁻¹ * (step s + x)⁻¹) ≤
        D * ((x * y) ^ (-(1 / 8) : ℝ)) * s ^ (-(17 / 16) : ℝ) := by
    refine (hp s hs x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hD) hs0)
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hx.1 hy.1) (mul_le_of_le_one_right hx.1.le hy.2)
      (by norm_num)
  have g1 := g _ _ m1 m3
  have g3 := g _ _ m3 m1
  rw [mul_comm (soft k₃)] at g3
  calc _ = moment 8 * (A * 16) * lineSize k₁ k₃ *
        ((s ^ 2)⁻¹ * ((step s)⁻¹ * (step s + soft k₁)⁻¹) +
          (s ^ 2)⁻¹ * ((step s)⁻¹ * (step s + soft k₃)⁻¹)) := by ring
    _ ≤ moment 8 * (A * 16) * lineSize k₁ k₃ *
        (D * ((soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ)) * s ^ (-(17 / 16) : ℝ) +
          D * ((soft k₁ * soft k₃) ^ (-(1 / 8) : ℝ)) * s ^ (-(17 / 16) : ℝ)) := by gcongr
    _ = _ := by ring

end QED.FourLoop.OpenPhoton

end
