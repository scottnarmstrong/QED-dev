/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.GroupValue
public import QED.FourLoop.SetThree.PhotonDressed
import QED.ChainProof.SetECtDensModel
import Mathlib.Tactic.FieldSimp

/-!
# The sum over the dressed photon and the symmetrized density

* `integrableOn_mul_ctDens`: the counterterm density at `d = 4` is integrable against the product of
  three arbitrary photon weights.
* `sum_lineWeight`: summed over the dressed photon, the integrals of the weights against the bare
  densities and the counterterm density add up to the integral against `densityIII`. The density
  `densityIII` is the mean over the names of the photons; the sum over the dressed photon is
  symmetric.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.WickModel (Params)
open QED.ThreeLoopE QED.DimReg.DilVal
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.ChainProof.SetECrossDom
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.SetThree

/-! ### Comparison with equal pairs -/

/-- A photon weight is bounded by a multiple of the weight of a pair of masses. -/
theorem PhotonWeight.le_pair {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) :
    ∃ K, 0 ≤ K ∧ ∀ a, 0 < a → |w a| ≤ K * ctReg (√c / 2) (√c) a := by
  obtain ⟨C, hC, hb⟩ := h.exists_bound
  have hc := h.pos
  refine ⟨C * (3 / 4 * c)⁻¹, by positivity, fun a ha => (hb a ha).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ctReg, div_pow, Real.sq_sqrt hc.le]
  have h1 := Real.add_one_le_exp (3 / 4 * c * a)
  have h2 : Real.exp (-(c / 2 ^ 2 * a)) = Real.exp (-(c * a)) * Real.exp (3 / 4 * c * a) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  nlinarith [Real.exp_pos (-(c * a))]

theorem measurable_indicator_orth {w : Fin 3 → ℝ → ℝ}
    (hw : ∀ i, Measurable ((Ioi (0 : ℝ)).indicator (w i))) :
    AEStronglyMeasurable (fun a : Fin 3 → ℝ => (photonRegulator Finset.univ w a : ℂ))
      (volume.restrict (orth (Fin 3))) := by
  have h1 : Measurable fun a : Fin 3 → ℝ => ∏ i, (Ioi (0 : ℝ)).indicator (w i) (a i) :=
    Finset.measurable_fun_prod _ fun i _ => (hw i).comp (measurable_pi_apply i)
  refine (measurable_ofReal.comp h1).aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
  simp only [Function.comp_apply, photonRegulator]
  congr 1
  exact Finset.prod_congr rfl fun i _ => indicator_of_mem (mem_Ioi.2 (mem_orth.1 ha i)) _

/-- **The counterterm density is integrable against three photon weights.** -/
theorem integrableOn_mul_ctDens (X : Params) {c : ℝ} {w : Fin 3 → ℝ → ℝ}
    (hw : ∀ i, PhotonWeight c (w i)) :
    IntegrableOn (fun a => (photonRegulator Finset.univ w a : ℂ) * ctDens 4 a) (orth (Fin 3)) := by
  set b := min c 1
  have hb : 0 < b := lt_min (hw 0).pos one_pos
  have hw' : ∀ i, PhotonWeight b (w i) := fun i => (hw i).mono hb (min_le_left _ _)
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  have h1 : √b ≤ 1 := Real.sqrt_le_one.2 (min_le_right c 1)
  let P : Params := { X with e := 1, m := 1 }
  have hP := (QED.ChainProof.SetECtProj.isCtDensity_ctDens P one_ne_zero)
  have hi := hP.integrable (√b / 2) (√b) (half_pos hs) (half_lt_self hs)
    (by change _ < 2 * (1 : ℝ); linarith)
  choose K hK hKb using fun i => (hw' i).le_pair
  refine Integrable.mono' (hi.norm.const_mul (∏ i, K i))
    ((measurable_indicator_orth fun i => (hw i).meas).mul
      (by simpa using (hP.meas 4).aestronglyMeasurable))
    ((ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, photonRegulator, setERegulator,
    Finset.abs_prod, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  refine (hKb i (a i) (mem_orth.1 ha i)).trans (mul_le_mul_of_nonneg_left ?_ (hK i))
  simpa [ctReg, P] using le_abs_self (ctReg (√b / 2) (√b) (a i))

/-! ### Renaming the photons -/

section Perm

variable {E : Type*} [NormedAddCommGroup E] (s : Equiv.Perm (Fin 3)) (F : (Fin 3 → ℝ) → E)

private theorem rename (x : Fin 3 → ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) s.symm x = x ∘ s := by
  funext j
  obtain ⟨k, rfl⟩ := s.symm.surjective j
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply,
    Equiv.apply_symm_apply]

private theorem rename_orth :
    MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) s.symm ⁻¹' orth (Fin 3) = orth (Fin 3) := by
  ext x
  rw [mem_preimage, rename, mem_orth, mem_orth]
  exact s.forall_congr_right (q := fun j => 0 < x j)

theorem integrableOn_orth_perm {F : (Fin 3 → ℝ) → E} (h : IntegrableOn F (orth (Fin 3))) :
    IntegrableOn (fun a => F (a ∘ s)) (orth (Fin 3)) := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) s.symm
    ).restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (orth (Fin 3))
  rw [rename_orth] at hm
  have h1 := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  have e : F ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) s.symm = fun a => F (a ∘ s) :=
    funext fun x => congrArg F (rename s x)
  rwa [e] at h1

theorem integral_orth_perm [NormedSpace ℝ E] :
    ∫ a in orth (Fin 3), F (a ∘ s) = ∫ a in orth (Fin 3), F a := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) s.symm
    ).restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (orth (Fin 3))
  rw [rename_orth] at hm
  simpa only [rename] using hm.integral_comp (MeasurableEquiv.measurableEmbedding _) F

end Perm

/-- Renaming the photons renames the dressed photon. -/
theorem lineWeight_comp (X : Params) (i : Fin 3) (s : Equiv.Perm (Fin 3)) :
    lineWeight X i ∘ s = lineWeight X (s.symm i) := by
  funext c
  by_cases h : s c = i
  · have h' : c = s.symm i := (s.symm_apply_eq.2 h.symm).symm
    simp [lineWeight, h, ← h']
  · have h' : c ≠ s.symm i := fun e => h (by rw [e, s.apply_symm_apply])
    simp [lineWeight, h, h']

theorem photonRegulator_perm (w : Fin 3 → ℝ → ℝ) (s : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    photonRegulator Finset.univ w (a ∘ s) = photonRegulator Finset.univ (w ∘ s.symm) a := by
  unfold photonRegulator
  rw [← Equiv.prod_comp s.symm]
  simp

/-- The weights summed over the dressed photon. -/
noncomputable def sumWeight (X : Params) (a : Fin 3 → ℝ) : ℂ :=
  ∑ i, (photonRegulator Finset.univ (lineWeight X i) a : ℂ)

theorem sumWeight_perm (X : Params) (s : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    sumWeight X (a ∘ s) = sumWeight X a := by
  simp only [sumWeight, photonRegulator_perm, lineWeight_comp, Equiv.symm_symm]
  exact Equiv.sum_comp s fun i => (photonRegulator Finset.univ (lineWeight X i) a : ℂ)

/-- **The sum over the dressed photon.** `R f i` is an integral of the family `f`, whose photons are
named by `σ f`. -/
theorem sum_lineWeight {X : Params} (h : Physical X) (σ : Fin 10 → Equiv.Perm (Fin 3))
    (hB : ∀ f i, IntegrableOn (fun a => (photonRegulator Finset.univ (lineWeight X i ∘ σ f) a : ℂ) *
      bareRho 4 f a) (orth (Fin 3))) :
    (∑ f, ∑ i, ∫ a in orth (Fin 3),
        (photonRegulator Finset.univ (lineWeight X i ∘ σ f) a : ℂ) * bareRho 4 f a) +
      ∑ i, ∫ a in orth (Fin 3), (photonRegulator Finset.univ (lineWeight X i) a : ℂ) * ctDens 4 a =
    ((∑ i, ∫ a in orth (Fin 3), photonRegulator Finset.univ (lineWeight X i) a * densityIII a : ℝ) :
      ℂ) := by
  obtain ⟨κ, hκ, -⟩ := exists_rate_gt h
  have hC (i : Fin 3) : IntegrableOn (fun a =>
      (photonRegulator Finset.univ (lineWeight X i) a : ℂ) * ctDens 4 a) (orth (Fin 3)) := by
    refine integrableOn_mul_ctDens X (c := κ) fun c => ?_
    by_cases hc : c = i
    · subst hc
      simpa only [lineWeight, Function.update_self, metricWeight] using photonWeight_metric h hκ
    · simpa only [lineWeight, Function.update_of_ne hc] using photonWeight_plain h hκ
  have hB' (f : Fin 10) (i : Fin 3) : IntegrableOn (fun a =>
      (photonRegulator Finset.univ (lineWeight X i) a : ℂ) * bareRho 4 f a) (orth (Fin 3)) := by
    have := hB f (σ f i)
    rwa [lineWeight_comp, Equiv.symm_apply_apply] at this
  have h1 (f : Fin 10) : ∑ i, ∫ a in orth (Fin 3),
      (photonRegulator Finset.univ (lineWeight X i ∘ σ f) a : ℂ) * bareRho 4 f a =
      ∫ a in orth (Fin 3), sumWeight X a * bareRho 4 f a := by
    simp only [lineWeight_comp, sumWeight, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hB' f i]
    exact Equiv.sum_comp (σ f).symm fun i => ∫ a in orth (Fin 3),
      (photonRegulator Finset.univ (lineWeight X i) a : ℂ) * bareRho 4 f a
  have h2 : ∑ i, ∫ a in orth (Fin 3), (photonRegulator Finset.univ (lineWeight X i) a : ℂ) *
      ctDens 4 a = ∫ a in orth (Fin 3), sumWeight X a * ctDens 4 a := by
    simp only [sumWeight, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hC i]
  have iB (f : Fin 10) : IntegrableOn (fun a => sumWeight X a * bareRho 4 f a) (orth (Fin 3)) := by
    simp only [sumWeight, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hB' f i
  have iC : IntegrableOn (fun a => sumWeight X a * ctDens 4 a) (orth (Fin 3)) := by
    simp only [sumWeight, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hC i
  set g : (Fin 3 → ℝ) → ℂ := fun a => ∑ f, bareRho 4 f a + ctDens 4 a with hg
  have ig : IntegrableOn (fun a => sumWeight X a * g a) (orth (Fin 3)) := by
    simp only [hg, mul_add, Finset.mul_sum]
    exact (integrable_finsetSum _ fun f _ => iB f).add iC
  have eg : ∫ a in orth (Fin 3), sumWeight X a * g a =
      (∑ f, ∫ a in orth (Fin 3), sumWeight X a * bareRho 4 f a) +
        ∫ a in orth (Fin 3), sumWeight X a * ctDens 4 a := by
    simp only [hg, mul_add, Finset.mul_sum]
    rw [integral_add (integrable_finsetSum _ fun f _ => iB f) iC,
      integral_finsetSum _ fun f _ => iB f]
  have es (s : Equiv.Perm (Fin 3)) : (fun a => sumWeight X a * g (a ∘ s)) =
      fun a => (fun b => sumWeight X b * g b) (a ∘ s) := by
    funext a; simp only [sumWeight_perm]
  have hsym : ∫ a in orth (Fin 3), sumWeight X a * crossB ctDens 4 a =
      ∫ a in orth (Fin 3), sumWeight X a * g a := by
    have e (a : Fin 3 → ℝ) : sumWeight X a * crossB ctDens 4 a =
        1 / 6 * ∑ s : Equiv.Perm (Fin 3), sumWeight X a * g (a ∘ s) := by
      rw [crossB, photonSym, ← Finset.mul_sum]
      ring
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun s _ => by
      rw [es]; exact integrableOn_orth_perm s ig]
    simp only [es, integral_orth_perm _ fun b => sumWeight X b * g b]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
    ring
  rw [Finset.sum_congr rfl fun f _ => h1 f, h2, ← eg, ← hsym]
  push_cast
  simp only [← integral_complex_ofReal]
  rw [← integral_finsetSum _ fun i _ => by
    exact_mod_cast (integrableOn_regulatedIII h i).ofReal (𝕜 := ℂ)]
  refine setIntegral_congr_fun measurableSet_orth fun a ha => ?_
  simp only [ofReal_mul, ofReal_densityIII ha, sumWeight, Finset.sum_mul]

end QED.FourLoop.SetThree

end
