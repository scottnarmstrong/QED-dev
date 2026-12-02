/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6Photon
public import QED.ThreeLoopD.SetDMastersI3FValPhoton

/-!
# Two photon integrations at zero regulator

In the chart with the dotted parameter fixed to one, integrate in the
photon parameters on lines six and seven. The determinant for the
first integration is a strictly positive square. This makes the
remaining combination of four logarithms an instance of the same
integration formula used in set (d).
-/

public section

open MeasureTheory Set Real QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

private theorem i6_twoPhoton_polynomials (a c l m n : ℝ) :
    let t := c + n
    let C := t + c ^ 2
    let W := a * t + C
    i6U a 1 c l m n = ((t + 1) * m + t) * l + ((a * (t + 1) + t) * m + a * t) ∧
    i6F a 1 c l m n = ((c + 1) ^ 2 * m + C) * l + ((a + 1) * (W + a) * m + a * W) := by
  dsimp only
  constructor
  · unfold i6U
    ring
  · unfold i6F
    ring

private theorem i6_twoPhoton_det (a c m n : ℝ) :
    let t := c + n
    let C := t + c ^ 2
    let W := a * t + C
    ((t + 1) * m + t) * ((a + 1) * (W + a) * m + a * W) -
      ((c + 1) ^ 2 * m + C) * ((a * (t + 1) + t) * m + a * t) =
        ((a * (t + 1) + n) * m + a * t) ^ 2 := by
  dsimp only
  ring

/-- The value kernel after the two photon integrations, expressed using affine logarithms. -/
@[expose] noncomputable def i6TwoPhotonZero (a c n : ℝ) : ℝ :=
  let t := c + n
  let C := t + c ^ 2
  let W := a * t + C
  let γ := a * (t + 1) + n
  let δ := a * t
  i3VLI (t + 1) t γ δ + i3VLI ((a + 1) * (W + a)) (a * W) γ δ -
    i3VLI ((c + 1) ^ 2) C γ δ - i3VLI (a * (t + 1) + t) δ γ δ

/-- The nonnegative double integral at fixed positive massive parameters. -/
theorem i6_lintegral_twoPhotonZero {a c n : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) :
    (∫⁻ m in Ioi (0 : ℝ), ∫⁻ l in Ioi (0 : ℝ),
      ENNReal.ofReal ((i6U a 1 c l m n * i6F a 1 c l m n)⁻¹)) =
      ENNReal.ofReal (i6TwoPhotonZero a c n) := by
  let t := c + n
  let C := t + c ^ 2
  let W := a * t + C
  let γ := a * (t + 1) + n
  let δ := a * t
  let α₁ := t + 1
  let β₁ := t
  let α₂ := (a + 1) * (W + a)
  let β₂ := a * W
  let α₃ := (c + 1) ^ 2
  let β₃ := C
  let α₄ := a * (t + 1) + t
  let β₄ := δ
  have ht : 0 < t := by unfold t; positivity
  have hC : 0 < C := by unfold C; positivity
  have hW : 0 < W := by unfold W; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hα₁ : 0 < α₁ := by unfold α₁; positivity
  have hβ₁ : 0 < β₁ := ht
  have hα₂ : 0 < α₂ := by unfold α₂; positivity
  have hβ₂ : 0 < β₂ := by unfold β₂; positivity
  have hα₃ : 0 < α₃ := by unfold α₃; positivity
  have hβ₃ : 0 < β₃ := hC
  have hα₄ : 0 < α₄ := by unfold α₄; positivity
  have hβ₄ : 0 < β₄ := hδ
  have hK₁ : α₁ * δ - β₁ * γ = -(n * t) := by unfold α₁ β₁ γ δ; ring
  have hK₂ : α₂ * δ - β₂ * γ = a * c * (a * n + C) := by
    unfold α₂ β₂ γ δ W C t
    ring
  have hK₃ : α₃ * δ - β₃ * γ = -(n * (a * n + C)) := by
    unfold α₃ β₃ γ δ C t
    ring
  have hK₄ : α₄ * δ - β₄ * γ = a * t * c := by unfold α₄ β₄ γ δ t; ring
  have he (m : ℝ) : (α₁ * m + β₁) * (α₂ * m + β₂) -
      (α₃ * m + β₃) * (α₄ * m + β₄) = (γ * m + δ) ^ 2 :=
    i6_twoPhoton_det a c m n
  have hpos (m : ℝ) (hm : 0 < m) :
      0 ≤ log (α₁ * m + β₁) + log (α₂ * m + β₂) -
        log (α₃ * m + β₃) - log (α₄ * m + β₄) := by
    rw [sub_sub, ← log_mul (by positivity) (by positivity),
      ← log_mul (by positivity) (by positivity), sub_nonneg]
    exact log_le_log (by positivity) (sub_nonneg.mp ((he m).symm ▸ sq_nonneg (γ * m + δ)))
  calc
    _ = ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal
        ((log (α₁ * m + β₁) + log (α₂ * m + β₂) - log (α₃ * m + β₃) -
          log (α₄ * m + β₄)) / (γ * m + δ) ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
      have hm0 : 0 < m := hm
      have hu' (l : ℝ) : i6U a 1 c l m n =
          (α₁ * m + β₁) * l + (α₄ * m + β₄) := (i6_twoPhoton_polynomials a c l m n).1
      have hf' (l : ℝ) : i6F a 1 c l m n =
          (α₃ * m + β₃) * l + (α₂ * m + β₂) := (i6_twoPhoton_polynomials a c l m n).2
      simp_rw [hu', hf', ← one_div]
      rw [i3V_lintegral_rat (by positivity) (by positivity) (by positivity) (by positivity)
        (by rw [he]; positivity), he]
    _ = _ := i3V_lintegral_log4 hα₁ hβ₁ hα₂ hβ₂ hα₃ hβ₃ hα₄ hβ₄ hγ hδ
      (by rw [hK₁]; exact neg_ne_zero.mpr (mul_pos hn ht).ne') (by rw [hK₂]; positivity)
      (by rw [hK₃]; exact neg_ne_zero.mpr (mul_pos hn (by positivity)).ne')
      (by rw [hK₄]; positivity) hpos

private theorem i6_orthant_lintegral_split {k : ℕ} (j : Fin (k + 1))
    (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w in {w : Fin (k + 1) → ℝ | ∀ i, 0 < w i}, g w) =
      ∫⁻ w in {w : Fin k → ℝ | ∀ i, 0 < w i}, ∫⁻ r in Ioi (0 : ℝ),
        g (@Fin.insertNth k (fun _ => ℝ) j r w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm e
  have hes (q : ℝ × (Fin k → ℝ)) : e.symm q = @Fin.insertNth k (fun _ => ℝ) j q.1 q.2 :=
    rfl
  have hw : e.symm ⁻¹' {w : Fin (k + 1) → ℝ | ∀ i, 0 < w i} =
      Ioi (0 : ℝ) ×ˢ {w : Fin k → ℝ | ∀ i, 0 < w i} := by
    ext q
    change (∀ i, 0 < e.symm q i) ↔ 0 < q.1 ∧ ∀ i, 0 < q.2 i
    rw [hes, j.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding, hw]
  change (∫⁻ q in Ioi (0 : ℝ) ×ˢ {w : Fin k → ℝ | ∀ i, 0 < w i},
    g (e.symm q) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod_symm (fun q => g (e.symm q)) (hg.comp e.symm.measurable).aemeasurable]
  simp only [hes]

/-- At zero regulator only a three-dimensional logarithmic kernel remains. -/
theorem setEI6F_zero_eq_twoPhoton :
    setEI6F 0 = ((∫⁻ w in {w : Fin 3 → ℝ | ∀ i, 0 < w i},
      ENNReal.ofReal (i6TwoPhotonZero (w 0) (w 2) (w 1))).toReal : ℂ) := by
  rw [setEI6F_zero_eq_projective]
  congr 1
  let f (w : Fin 5 → ℝ) := (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1) *
      i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))⁻¹
  have hf : Measurable f := by unfold f i6U i6F; fun_prop
  have hs : MeasurableSet {w : Fin 5 → ℝ | ∀ i, 0 < w i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hn : 0 ≤ᵐ[volume.restrict {w : Fin 5 → ℝ | ∀ i, 0 < w i}] f := by
    refine ae_restrict_of_forall_mem hs fun w hw => ?_
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    have h4 := hw 4
    unfold f i6U i6F
    positivity
  change (∫ w in {w : Fin 5 → ℝ | ∀ i, 0 < w i}, f w) = _
  rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
  rw [ofReal_integral_eq_lintegral_ofReal integrableOn_i6_zero_projective hn]
  congr 1
  rw [i6_orthant_lintegral_split (3 : Fin 5) (fun w => ENNReal.ofReal (f w)) hf.ennreal_ofReal]
  let g (w : Fin 4 → ℝ) (l : ℝ) :=
    ENNReal.ofReal (f (@Fin.insertNth 4 (fun _ => ℝ) 3 l w))
  change (∫⁻ w in {w : Fin 4 → ℝ | ∀ i, 0 < w i}, ∫⁻ l in Ioi (0 : ℝ), g w l) = _
  have hg (q : (Fin 4 → ℝ) × ℝ) :
      @Fin.insertNth 4 (fun _ => ℝ) 3 q.2 q.1 =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 3).symm q.swap :=
    rfl
  have hg' : Measurable (fun q : (Fin 4 → ℝ) × ℝ => g q.1 q.2) := by
    simp only [g, hg]
    exact hf.ennreal_ofReal.comp
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 3).symm.measurable.comp measurable_swap)
  rw [i6_orthant_lintegral_split (Fin.last 3) _ (hg'.lintegral_prod_right')]
  have hm : MeasurableSet {w : Fin 3 → ℝ | ∀ i, 0 < w i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  refine setLIntegral_congr_fun hm fun w hw => ?_
  simp only [g, f, Fin.insertNth_last',
    show (0 : Fin 5) = (3 : Fin 5).succAbove (0 : Fin 4) from rfl,
    show (1 : Fin 5) = (3 : Fin 5).succAbove (1 : Fin 4) from rfl,
    show (2 : Fin 5) = (3 : Fin 5).succAbove (2 : Fin 4) from rfl,
    show (4 : Fin 5) = (3 : Fin 5).succAbove (3 : Fin 4) from rfl,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
    show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
    show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
    show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last, Fin.snoc_castSucc]
  exact i6_lintegral_twoPhotonZero (hw 0) (hw 2) (hw 1)

end QED.ThreeLoopE
