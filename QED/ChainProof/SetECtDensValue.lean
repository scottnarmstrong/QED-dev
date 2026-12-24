/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtMassValue
import all QED.ChainProof.SetECtMassValue
public import QED.ThreeLoopE.SetECtDensOneInt

/-!
# The integral of the counterterm density against the regulator

`integral_ctDens`: the integral of `ctDens 4` against `setERegulator` is the polynomial of `ctDens`
in the integrals `regOne`, `regTwo` of its factors. **Conditional** on `CtTwoInt` for the four
two-loop factors, as `integrableOn_ctDens_of_two`.
-/

public section

open Complex MeasureTheory Set
open QED.WickModel (Params)
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEShp
open QED.ChainProof.SetEThree

namespace QED.ChainProof.SetECtProj

/-- The polynomial of `ctDens` in the integrals of its factors. -/
@[expose] noncomputable def regCt (Q : Params) : ℂ :=
  -(regOne Q (ctS₁ 4) * regTwo Q (ctV1Two 4)) - regOne Q (ctF₁ 4) * regTwo Q (ctV0Two 4)
    - regTwo Q (ctF₂ 4) * regOne Q (ctV0One 4) - regTwo Q (ctS₂ 4) * regOne Q (ctV1One 4)
    + regOne Q (ctS₁ 4) * regOne Q (ctS₁' 4) * regOne Q (ctV1One 4)
    + regOne Q (ctS₁ 4) * regOne Q (ctS₁ 4) * regOne Q (ctV2One 4)
    + regOne Q (ctF₁ 4) * regOne Q (ctS₁ 4) * regOne Q (ctV1One 4)
    + (regOne Q (ctF₁ 4) * regOne Q (ctF₁ 4) + regOne Q (ctS₁ 4) * regOne Q (ctF₁' 4)) *
      regOne Q (ctV0One 4)

private theorem orth_split (i : Fin 3) : orth (Fin 3) =
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹' (Ioi 0 ×ˢ orth (Fin 2)) := by
  ext a
  simp only [mem_orth, mem_preimage, mem_prod, mem_Ioi]
  exact Fin.forall_iff_succAbove i

private theorem orth_two :
    orth (Fin 2) = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi 0) := by
  ext x; simp [mem_orth, Fin.forall_fin_two]

/-- The integral of a product of functions of one and of the two other variables. -/
private theorem integral_split (i : Fin 3) (f : ℝ → ℂ) (g : ℝ × ℝ → ℂ) :
    ∫ a in orth (Fin 3), f (a i) * g (a (i.succAbove 0), a (i.succAbove 1)) =
      (∫ x in Ioi 0, f x) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p := by
  have h2 : ∫ y in orth (Fin 2), g (y 0, y 1) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p := by
    rw [orth_two]
    exact (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) g _
  rw [orth_split i, ← h2]
  refine ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
      (fun p : ℝ × (Fin 2 → ℝ) => f p.1 * g (p.2 0, p.2 1)) _).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_mul f fun y : Fin 2 → ℝ => g (y 0, y 1)

private theorem integrableOn_split (i : Fin 3) {f : ℝ → ℂ} {g : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0 ×ˢ Ioi 0)) :
    IntegrableOn (fun a : Fin 3 → ℝ => f (a i) * g (a (i.succAbove 0), a (i.succAbove 1)))
      (orth (Fin 3)) := by
  have hg' : IntegrableOn (fun y : Fin 2 → ℝ => g (y 0, y 1)) (orth (Fin 2)) := by
    rw [orth_two]
    exact ((volume_preserving_finTwoArrow ℝ).integrableOn_comp_preimage
      (MeasurableEquiv.measurableEmbedding _)).2 hg
  have h : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 * g (p.2 0, p.2 1))
      (Ioi 0 ×ˢ orth (Fin 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hf hg'
  rw [orth_split i]
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _)).2 h

/-! ### The products -/

/-- Integrable on the positive octant, with the integral `v`. -/
private def HasI (f : (Fin 3 → ℝ) → ℂ) (v : ℂ) : Prop :=
  IntegrableOn f (orth (Fin 3)) ∧ ∫ a in orth (Fin 3), f a = v

private theorem HasI.add {f g : (Fin 3 → ℝ) → ℂ} {v w : ℂ} (hf : HasI f v) (hg : HasI g w) :
    HasI (fun a => f a + g a) (v + w) :=
  ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans (congrArg₂ _ hf.2 hg.2)⟩

private theorem HasI.neg {f : (Fin 3 → ℝ) → ℂ} {v : ℂ} (hf : HasI f v) :
    HasI (fun a => -f a) (-v) :=
  ⟨hf.1.neg, (integral_neg _).trans (congrArg _ hf.2)⟩

variable {Q : Params}

/-- The regulator of three photons. -/
private noncomputable def reg3 (Q : Params) (a : Fin 3 → ℝ) : ℂ :=
  ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 0) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 1) *
    ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 2)

private theorem right {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} (hg : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) g)
    (hh : CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) h) :
    HasI (fun a => reg3 Q a * (g (a 0) * h (a 1) (a 2))) (regOne Q g * regTwo Q h) := by
  have e : ∀ a : Fin 3 → ℝ, reg3 Q a * (g (a 0) * h (a 1) (a 2)) =
      (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 0) * g (a 0)) *
        ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 1) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 2)) *
          h (a 1) (a 2)) := fun a => by rw [reg3]; ring
  simp only [HasI, e]
  exact ⟨integrableOn_split 0 hg hh, integral_split 0
    (fun x => (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) x : ℂ) * g x) (fun p : ℝ × ℝ =>
    ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * h p.1 p.2)⟩

private theorem left {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} (hh : CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) h)
    (hg : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) g) :
    HasI (fun a => reg3 Q a * (h (a 0) (a 1) * g (a 2))) (regTwo Q h * regOne Q g) := by
  have e : ∀ a : Fin 3 → ℝ, reg3 Q a * (h (a 0) (a 1) * g (a 2)) =
      (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 2) * g (a 2)) *
        ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 0) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) (a 1)) *
          h (a 0) (a 1)) := fun a => by rw [reg3]; ring
  simp only [HasI, e, mul_comm (regTwo Q h)]
  exact ⟨integrableOn_split 2 hg hh, integral_split 2
    (fun x => (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) x : ℂ) * g x) (fun p : ℝ × ℝ =>
    ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * h p.1 p.2)⟩

private theorem pair {g h : ℝ → ℂ} (hg : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) g)
    (hh : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) h) :
    CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) (fun x y => g x * h y) ∧
      regTwo Q (fun x y => g x * h y) = regOne Q g * regOne Q h := by
  have e : ∀ p : ℝ × ℝ, ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
      ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * (g p.1 * h p.2) =
        (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 * g p.1) *
          (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2 * h p.2) := fun p => by ring
  simp only [CtTwoInt, regTwo, e]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ⟨Integrable.mul_prod hg hh, integral_prod_mul
    (fun x => (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) x : ℂ) * g x)
    (fun x => (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) x : ℂ) * h x)⟩

private theorem three {f g h : ℝ → ℂ} (hf : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) f)
    (hg : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) g) (hh : CtOneInt (Q.mγ / Q.m) (Q.Λ / Q.m) h) :
    HasI (fun a => reg3 Q a * (f (a 0) * g (a 1) * h (a 2)))
      (regOne Q f * regOne Q g * regOne Q h) := by
  have := left (pair hf hg).1 hh
  rwa [(pair hf hg).2] at this

/-- **The integral of the counterterm density against the regulator** is the polynomial of `ctDens`
in the integrals of its factors. **Conditional** on the integrability `h2` of the two-loop
factors. -/
theorem integral_ctDens (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : Q.mγ < Q.Λ)
    (h2 : ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4],
      CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) g) :
    ∫ a in orth (Fin 3), (setERegulator Finset.univ Q.m (Q.mγ, Q.Λ) a : ℂ) * ctDens 4 a =
      regCt Q := by
  have h1 := ctOneInt_factors (div_pos hmγ hm) (div_lt_div_of_pos_right hΛ hm)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h1 h2
  obtain ⟨f, s, f', s', v0, v1, v2⟩ := h1
  obtain ⟨F, S, V0, V1⟩ := h2
  have h := (((((((((right s V1).neg.add (right f V0).neg).add (left F v0).neg).add
    (left S v1).neg).add (three s s' v1)).add (three s s v2)).add (three f s v1)).add
      (three f f v0)).add (three s f' v0)).2
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [setERegulator_univ, ctDens, reg3]
    push_cast
    ring
  · rw [regCt]
    ring

/-- `integral_ctDens` with the parameters `photonParams P₀ mγ Λ`. -/
theorem integral_ctDens_photonParams (P₀ : Params) {mγ Λ : ℝ} (hm : 0 < P₀.m) (hmγ : 0 < mγ)
    (hΛ : mγ < Λ) (h2 : ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4],
      CtTwoInt (mγ / P₀.m) (Λ / P₀.m) g) :
    ∫ a in orth (Fin 3), (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * ctDens 4 a =
      regCt (photonParams P₀ mγ Λ) :=
  integral_ctDens (Q := photonParams P₀ mγ Λ) hm hmγ hΛ h2

end QED.ChainProof.SetECtProj
