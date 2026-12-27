/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerUniform
public import QED.FourLoop.SetFour.InnerSum
import QED.GradedProof.RPi4Reduce
import Mathlib.Tactic.FinCases

/-!
# Group IV(d): the energy integral of the closed loop

`ringEnergy X ε ν ℓ w` is the integral of `ringSumAt` over the energy of the loop momentum, at the
photon momenta `ℓ₀, ℓ₁, ℓ₂, -(ℓ₀ + ℓ₁ + ℓ₂)` and the spatial loop momentum `w`.

* `ringSumAt_eq`: the integrand is a sum of words `wordAt` over the orders and the masses.
* `ringEnergy_bound`: it is integrable in `w`, and the integral of its norm is at most a constant
  times `(1 + ‖ℓ‖)⁶`.
* `ringEnergy_measurable`: it is jointly measurable.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.InnerLight

/-- The photon momenta as functions of the three loop momenta. -/
def flowR (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := ![ℓ 0, ℓ 1, ℓ 2, -(ℓ 0 + ℓ 1 + ℓ 2)]

theorem photon_real (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    photon (fun j => realE (partialSums ℓ j)) j = realE (flowR ℓ j) := by
  change photon (fun j => realHom (partialSums ℓ j)) j = realHom (flowR ℓ j)
  fin_cases j
  · rfl
  · change realHom (ℓ 0 + ℓ 1) - realHom (ℓ 0) = realHom (ℓ 1)
    rw [map_add]; abel
  · change realHom (ℓ 0 + ℓ 1 + ℓ 2) - realHom (ℓ 0 + ℓ 1) = realHom (ℓ 2)
    rw [map_add realHom (ℓ 0 + ℓ 1)]; abel
  · exact (map_neg realHom _).symm

/-- The real line momenta of the loop in the order `o`. -/
def loopR (o : Fin 4 → Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) : Fin 4 → ℝ :=
  -∑ s ∈ Finset.Ioi j, flowR ℓ (o s)

theorem ringMom_real (o : Fin 4 → Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    ringMom o (photon fun j => realE (partialSums ℓ j)) j = realE (loopR o ℓ j) := by
  change _ = realHom (-_)
  rw [ringMom, map_neg, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => photon_real ℓ (o s))

theorem norm_flowR (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) : ‖flowR ℓ j‖ ≤ 3 * ‖ℓ‖ := by
  have h (i) := norm_le_pi_norm ℓ i
  have h0 := norm_nonneg ℓ
  fin_cases j
  · exact (h 0).trans (by linarith)
  · exact (h 1).trans (by linarith)
  · exact (h 2).trans (by linarith)
  · change ‖-(ℓ 0 + ℓ 1 + ℓ 2)‖ ≤ _
    rw [norm_neg]
    exact (norm_add₃_le).trans (by linarith [h 0, h 1, h 2])

theorem norm_loopR (o : Fin 4 → Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    ‖loopR o ℓ j‖ ≤ 12 * (1 + ‖ℓ‖) := by
  rw [loopR, norm_neg]
  calc _ ≤ ∑ s ∈ Finset.Ioi j, ‖flowR ℓ (o s)‖ := norm_sum_le _ _
    _ ≤ ∑ s, ‖flowR ℓ (o s)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
    _ ≤ ∑ _s : Fin 4, 3 * ‖ℓ‖ := Finset.sum_le_sum fun s _ => norm_flowR ℓ (o s)
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast; linarith

theorem continuous_flowR (j : Fin 4) : Continuous fun ℓ => flowR ℓ j := by
  fin_cases j
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact ((continuous_apply 0).add (continuous_apply 1) |>.add (continuous_apply 2)).neg

theorem continuous_loopR (o : Fin 4 → Fin 4) (j : Fin 4) : Continuous fun ℓ => loopR o ℓ j :=
  (continuous_finsetSum _ fun s _ => continuous_flowR (o s)).neg

variable (X : Params) (ε : ℝ) (ν : Fin 4 → Fin 4)

/-- The vertices of the loop in the order `σ`. -/
noncomputable abbrev ringCorner (σ : Equiv.Perm (Fin 3)) (j : Fin 4) : Spin :=
  gammaE (ν (order σ j))

theorem ringSumAt_eq (ℓ : Fin 3 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    ringSumAt X ε (photon fun j => realE (partialSums ℓ j)) ν (realE q) =
      ∑ f, ((flavors X).coeff f : ℂ) * ∑ σ, wordAt (ringCorner ν σ) (loopR (order σ) ℓ)
        ((flavors X).mass f) ε q := by
  simp only [ringSumAt, wordAt, ringMom_real]

/-- The energy integral of the closed loop. -/
noncomputable def ringEnergy (ℓ : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → ℝ) : ℂ :=
  ∫ s : ℝ, ringSumAt X ε (photon fun j => realE (partialSums ℓ j)) ν (realE (Fin.cons s w))

variable {X ε}

theorem ringSumAt_energy (hε : 0 < ε) (ℓ : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    Integrable fun s : ℝ =>
      ringSumAt X ε (photon fun j => realE (partialSums ℓ j)) ν (realE (Fin.cons s w)) := by
  simp only [ringSumAt_eq]
  exact integrable_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ =>
    (integral_wordAt _ _ _ hε w).1).const_mul _

theorem coeff_zero (h : Physical X) : ∑ f, ((flavors X).coeff f : ℂ) = 0 := by
  have := QED.GradedProof.RPi4.leptonFlavors_sum_coeff (P := X)
    (H := (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) h.ha fun ℓ => ℓ.elim0
  exact_mod_cast this

/-- The energy integral as a sum of differences of two masses. -/
theorem ringEnergy_eq (h : Physical X) (hε : 0 < ε) (ℓ : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    ringEnergy X ε ν ℓ w = ∑ f, ((flavors X).coeff f : ℂ) * ∑ σ,
      ((∫ s : ℝ, wordAt (ringCorner ν σ) (loopR (order σ) ℓ) ((flavors X).mass f) ε
          (Fin.cons s w)) -
        ∫ s : ℝ, wordAt (ringCorner ν σ) (loopR (order σ) ℓ) 0 ε (Fin.cons s w)) := by
  have i (M : ℝ) (σ) := (integral_wordAt (ringCorner ν σ) (loopR (order σ) ℓ) M hε w).1
  simp only [ringEnergy, ringSumAt_eq]
  rw [integral_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ => i _ σ).const_mul _]
  simp only [integral_const_mul, integral_finsetSum _ fun σ _ => i _ σ, Finset.sum_sub_distrib,
    mul_sub]
  rw [← Finset.sum_mul, coeff_zero h, zero_mul, sub_zero]

private theorem sum_bound {F S : Type*} [Fintype F] [Fintype S] (c : F → ℝ)
    (d : F → S → (Fin 3 → ℝ) → ℂ) (hi : ∀ f σ, Integrable (d f σ)) (B : F → S → ℝ)
    (hb : ∀ f σ, ∫ w, ‖d f σ w‖ ≤ B f σ) :
    ∫ w, ‖∑ f, (c f : ℂ) * ∑ σ, d f σ w‖ ≤ ∑ f, |c f| * ∑ σ, B f σ := by
  have i1 (f) : Integrable fun w => |c f| * ∑ σ, ‖d f σ w‖ :=
    (integrable_finsetSum _ fun σ _ => (hi f σ).norm).const_mul _
  calc _ ≤ ∫ w, ∑ f, |c f| * ∑ σ, ‖d f σ w‖ := by
        refine integral_mono_of_nonneg (.of_forall fun w => norm_nonneg _)
          (integrable_finsetSum _ fun f _ => i1 f) (.of_forall fun w => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ f, |c f| * ∑ σ, ∫ w, ‖d f σ w‖ := by
        rw [integral_finsetSum _ fun f _ => i1 f]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hi f σ).norm]
    _ ≤ _ := Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hb f σ) (abs_nonneg _)

/-- **The bound of the energy integral**, uniform in the photon momenta up to the sixth power. -/
theorem ringEnergy_bound (h : Physical X) (hε : 0 < ε) :
    (∀ ℓ, Integrable (ringEnergy X ε ν ℓ)) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : Fin 3 → Fin 4 → ℝ,
      ∫ w, ‖ringEnergy X ε ν ℓ w‖ ≤ K * (1 + ‖ℓ‖) ^ 6 := by
  have e (ℓ) := funext (ringEnergy_eq ν h hε ℓ)
  have i (ℓ f σ) := (integral_pair (ringCorner ν σ) (loopR (order σ) ℓ) ((flavors X).mass f) 0 hε).1
  refine ⟨fun ℓ => ?_, ?_⟩
  · rw [e ℓ]
    exact integrable_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ => i ℓ f σ).const_mul _
  choose K hK hb using fun f σ => pair_uniform (ringCorner ν σ) ((flavors X).mass f) 0 hε
  refine ⟨∑ f, |(flavors X).coeff f| * ∑ σ, K f σ * 12 ^ 6, Finset.sum_nonneg fun f _ =>
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun σ _ => mul_nonneg (hK f σ) (by norm_num)),
    fun ℓ => ?_⟩
  rw [e ℓ]
  refine (sum_bound _ _ (fun f σ => i ℓ f σ) (fun f σ => K f σ * (12 * (1 + ‖ℓ‖)) ^ 6)
    fun f σ => hb f σ (loopR (order σ) ℓ) (12 * (1 + ‖ℓ‖)) (by linarith [norm_nonneg ℓ])
      fun j => norm_loopR _ ℓ j).trans (le_of_eq ?_)
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => by ring

theorem continuous_wordAt {T : Type*} [TopologicalSpace T] (H : Fin 4 → Spin) (M : ℝ)
    (hε : 0 < ε) {U : T → Fin 4 → Fin 4 → ℝ} {q : T → Fin 4 → ℝ}
    (hU : ∀ j, Continuous fun t => U t j) (hq : Continuous q) :
    Continuous fun t => wordAt H (U t) M ε (q t) := by
  refine continuous_word H fun j => ?_
  have hc : Continuous fun t => q t + U t j := hq.add (hU j)
  simp only [propAt, ← realE_add, sqC_realE]
  have h1 : Continuous fun t => (sqM (q t + U t j) : ℂ) + (((M ^ 2 : ℝ) : ℂ) - ε * I) :=
    (continuous_ofReal.comp (continuous_sqM.comp hc)).add continuous_const
  refine (h1.inv₀ fun p h0 => ?_).smul (continuous_numE M (continuous_realE.comp hc))
  have h2 := congrArg im h0
  simp [-ofReal_pow] at h2
  linarith

/-- The parameters of the energy integral: the photon momenta, the spatial loop momentum and the
energy. -/
abbrev Place : Type := ((Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ

theorem continuous_place : Continuous fun p : Place => (Fin.cons p.2 p.1.2 : Fin 4 → ℝ) :=
  Continuous.finCons (A := fun _ : Fin 4 => ℝ) continuous_snd
    (continuous_snd.comp continuous_fst)

theorem continuous_placed (hε : 0 < ε) (M : ℝ) (σ : Equiv.Perm (Fin 3)) :
    Continuous fun p : Place =>
      wordAt (ringCorner ν σ) (loopR (order σ) p.1.1) M ε (Fin.cons p.2 p.1.2 : Fin 4 → ℝ) := by
  have hU (j : Fin 4) : Continuous fun p : Place => loopR (order σ) p.1.1 j :=
    (continuous_loopR (order σ) j).comp (continuous_fst.comp continuous_fst)
  exact continuous_wordAt (ringCorner ν σ) M hε (U := fun p : Place => loopR (order σ) p.1.1)
    hU continuous_place

theorem continuous_ring (hε : 0 < ε) : Continuous fun p : Place =>
    ringSumAt X ε (photon fun j => realE (partialSums p.1.1 j)) ν
      (realE (Fin.cons p.2 p.1.2 : Fin 4 → ℝ)) := by
  have h1 (f) : Continuous fun p : Place => ((flavors X).coeff f : ℂ) * ∑ σ,
      wordAt (ringCorner ν σ) (loopR (order σ) p.1.1) ((flavors X).mass f) ε
        (Fin.cons p.2 p.1.2 : Fin 4 → ℝ) :=
    continuous_const.mul (continuous_finsetSum _ fun σ _ =>
      continuous_placed ν hε ((flavors X).mass f) σ)
  have h2 := continuous_finsetSum Finset.univ fun f _ => h1 f
  have e : (fun p : Place => ringSumAt X ε (photon fun j => realE (partialSums p.1.1 j)) ν
      (realE (Fin.cons p.2 p.1.2 : Fin 4 → ℝ))) = fun p : Place => ∑ f,
        ((flavors X).coeff f : ℂ) * ∑ σ, wordAt (ringCorner ν σ) (loopR (order σ) p.1.1)
          ((flavors X).mass f) ε (Fin.cons p.2 p.1.2 : Fin 4 → ℝ) := by
    funext p
    rw [ringSumAt_eq]
  rw [e]
  exact h2

/-- The energy integral is jointly measurable in the photon momenta and the spatial loop
momentum. -/
theorem ringEnergy_measurable (hε : 0 < ε) :
    StronglyMeasurable fun p : (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ) => ringEnergy X ε ν p.1 p.2 :=
  (continuous_ring (X := X) ν hε).stronglyMeasurable.integral_prod_right' (ν := volume)

end QED.FourLoop.InnerLight

end
