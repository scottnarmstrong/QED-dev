/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerPair
public import QED.FourLoop.SetFour.InnerOrders
public import QED.FourLoop.SetFour.InnerAnalytic
public import QED.FourLoop.SetFour.InnerEpsTilt
import QED.FourLoop.SetFour.InnerTerm
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Group IV(d): the closed loop at a positive prescription and at the prescription zero

* `integral_ringSumAt`: the energy-first integral over the loop momentum of the light-by-light
  tensor, summed over the six orders and the electron with its two regulator masses, is
  `i π² boxAt`, for real momenta and `ε > 0`;
* `integrable_ringSumAt_energy`, `integrable_ringSumAt_space`: both stages converge absolutely;
* `boxAt_zero`: at `ε = 0` the function `boxAt` is the subtracted tensor `box` of `InnerLoop`,
  summed over the masses.

The sum of the coefficients of the masses is zero. So a constant common to all masses drops out:
the single terms diverge logarithmically, and only the differences of two masses are integrated.
At `ε = 0` the logarithm of the mass drops out in the sum over the orders (`sum_ringWord₄`).
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.InnerLight

/-! ### The sum over masses and orders -/

section Sum

variable {F S : Type*} [Fintype F] [Fintype S] (c m : F → ℝ) (H : S → Fin 4 → Spin)
  (U : S → Fin 4 → Fin 4 → ℝ) {ε : ℝ}

/-- The energy integral of the sum converges at every spatial momentum. -/
theorem integrable_sum_words (hε : 0 < ε) (v : Fin 3 → ℝ) :
    Integrable fun t : ℝ => ∑ f, (c f : ℂ) * ∑ σ,
      wordAt (H σ) (U σ) (m f) ε (Fin.cons t v) :=
  integrable_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ =>
    (integral_wordAt (H σ) (U σ) (m f) hε v).1).const_mul _

/-- The energy-first integral of a sum over masses, whose coefficients have the sum zero, and over
orders. The integral over the spatial momentum converges absolutely. -/
theorem integral_sum_words (hc : ∑ f, c f = 0) (f₀ : F) (hε : 0 < ε) :
    Integrable (fun v : Fin 3 → ℝ => ∫ t : ℝ, ∑ f, (c f : ℂ) * ∑ σ,
      wordAt (H σ) (U σ) (m f) ε (Fin.cons t v)) ∧
    QED.OneLoop.energyFirstIntegral (fun q => ∑ f, (c f : ℂ) * ∑ σ,
      wordAt (H σ) (U σ) (m f) ε q) = I * (Real.pi : ℂ) ^ 2 * ∑ f, (c f : ℂ) *
        ∫ x in simplex, ∑ σ, valueAt (H σ) (U σ) (m f) ε x := by
  have hc' : ∑ f, (c f : ℂ) = 0 := by exact_mod_cast hc
  -- the energy integral, as a sum of differences of two masses
  have ht (v : Fin 3 → ℝ) : ∫ t : ℝ, ∑ f, (c f : ℂ) * ∑ σ,
      wordAt (H σ) (U σ) (m f) ε (Fin.cons t v) = ∑ f, (c f : ℂ) * ∑ σ,
        ((∫ t : ℝ, wordAt (H σ) (U σ) (m f) ε (Fin.cons t v)) -
          ∫ t : ℝ, wordAt (H σ) (U σ) (m f₀) ε (Fin.cons t v)) := by
    have i (f : F) (σ : S) := (integral_wordAt (H σ) (U σ) (m f) hε v).1
    rw [integral_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ => i f σ).const_mul _]
    simp only [integral_const_mul, integral_finsetSum _ fun σ _ => i _ σ, Finset.sum_sub_distrib,
      mul_sub]
    rw [← Finset.sum_mul, hc', zero_mul, sub_zero]
  have hi (f : F) (σ : S) := integral_pair (H σ) (U σ) (m f) (m f₀) hε
  have hx (f : F) : IntegrableOn (fun x => ∑ σ, valueAt (H σ) (U σ) (m f) ε x) simplex :=
    (continuous_finsetSum _ fun σ _ =>
      continuous_valueAt (H σ) (U σ) (m f) hε).continuousOn.integrableOn_compact isCompact_simplex
  have hx' (f : F) (σ : S) : IntegrableOn (fun x => valueAt (H σ) (U σ) (m f) ε x -
      valueAt (H σ) (U σ) (m f₀) ε x) simplex :=
    ((continuous_valueAt (H σ) (U σ) (m f) hε).sub
      (continuous_valueAt (H σ) (U σ) (m f₀) hε)).continuousOn.integrableOn_compact
        isCompact_simplex
  unfold QED.OneLoop.energyFirstIntegral
  simp only [ht]
  refine ⟨integrable_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ =>
    (hi f σ).1).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun f _ => (integrable_finsetSum _ fun σ _ => (hi f σ).1).const_mul _]
  have e (f : F) : ∫ v : Fin 3 → ℝ, (c f : ℂ) * ∑ σ,
      ((∫ t : ℝ, wordAt (H σ) (U σ) (m f) ε (Fin.cons t v)) -
        ∫ t : ℝ, wordAt (H σ) (U σ) (m f₀) ε (Fin.cons t v)) =
      I * (Real.pi : ℂ) ^ 2 * ((c f : ℂ) * ∫ x in simplex, ∑ σ, valueAt (H σ) (U σ) (m f) ε x) -
        (c f : ℂ) * (I * (Real.pi : ℂ) ^ 2 *
          ∫ x in simplex, ∑ σ, valueAt (H σ) (U σ) (m f₀) ε x) := by
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hi f σ).1]
    simp only [(hi f _).2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun σ _ => hx' f σ]
    simp only [Finset.sum_sub_distrib]
    rw [integral_sub (hx f) (hx f₀)]
    ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc', zero_mul, sub_zero, ← Finset.mul_sum]

end Sum

/-! ### Real Minkowski momenta -/

theorem realE_apply (v : Fin 4 → ℝ) (μ : Fin 4) :
    realE v μ = (if μ = 0 then -I else 1) * (v μ : ℂ) := by
  rw [realE_eq]
  fin_cases μ <;> simp

theorem ringMom_realE (o : Fin 4 → Fin 4) (κ : Fin 4 → Fin 4 → ℝ) (j : Fin 4) :
    ringMom o (fun i => realE (κ i)) j = realE (momR o κ j) := by
  funext μ
  simp [ringMom, momR, realE_apply, Finset.mul_sum]

theorem ringMean_realE (o : Fin 4 → Fin 4) (κ : Fin 4 → Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    ringMean o (fun i => realE (κ i)) (weights x) = realE (meanR (momR o κ) x) := by
  funext μ
  simp only [ringMean, ringMom_realE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realE_apply,
    meanR]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem realE_sub (q r : Fin 4 → ℝ) : realE (q - r) = realE q - realE r := by
  funext μ
  simp only [realE_apply, Pi.sub_apply]
  push_cast
  ring

theorem realE_neg (q : Fin 4 → ℝ) : realE (-q) = -realE q := by
  funext μ
  simp [realE_apply]

/-- `valueAt` is `ringTermAt` at real Minkowski momenta. -/
theorem ringTermAt_real (M ε : ℝ) (o : Fin 4 → Fin 4) (κ : Fin 4 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4)
    (x : Fin 3 → ℝ) : ringTermAt M (((M ^ 2 : ℝ) : ℂ) - ε * I) o (fun i => realE (κ i)) ν
      (weights x) = valueAt (fun j => gammaE (ν (o j))) (momR o κ) M ε x := by
  have hD : ((M ^ 2 : ℝ) : ℂ) - ε * I - 1 + ringDen o (fun i => realE (κ i)) (weights x) =
      constAt (momR o κ) M ε x := by
    simp only [ringDen, ringMean_realE, ringMom_realE, sqC_realE, constAt, gapM]
    push_cast
    ring
  simp only [ringTermAt, hD, ringMean_realE, ringMom_realE, ← realE_sub, valueAt, slitValue]

/-- The four real photon momenta. -/
def photonR (a : Fin 3 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := ![a 0, a 1 - a 0, a 2 - a 1, -a 2]

theorem photon_realE (a : Fin 3 → Fin 4 → ℝ) :
    (photon fun j => realE (a j)) = fun i => realE (photonR a i) := by
  funext i μ
  fin_cases i <;> simp only [photon, photonR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, realE_sub, realE_neg]

/-- The integrand of the loop momentum at real momenta, in terms of `wordAt`. -/
theorem ringSumAt_real (X : Params) (ε : ℝ) (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4)
    (q : Fin 4 → ℝ) : ringSumAt X ε (photon fun j => realE (a j)) ν (realE q) =
      ∑ f, ((flavors X).coeff f : ℂ) * ∑ σ : Equiv.Perm (Fin 3),
        wordAt (fun j => gammaE (ν (order σ j))) (momR (order σ) (photonR a))
          ((flavors X).mass f) ε q := by
  rw [photon_realE]
  simp only [ringSumAt, ringMom_realE, wordAt]

/-- The energy integral of the loop converges at every spatial loop momentum. -/
theorem integrable_ringSumAt_energy (X : Params) {ε : ℝ} (hε : 0 < ε) (a : Fin 3 → Fin 4 → ℝ)
    (ν : Fin 4 → Fin 4) (v : Fin 3 → ℝ) :
    Integrable fun t : ℝ => ringSumAt X ε (photon fun j => realE (a j)) ν
      (realE (Fin.cons t v)) := by
  simp only [ringSumAt_real]
  exact integrable_sum_words _ _ _ _ hε v

/-- After the energy integral, the integral over the spatial loop momentum converges absolutely. -/
theorem integrable_ringSumAt_space {X : Params} (h : Physical X) {ε : ℝ} (hε : 0 < ε)
    (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) :
    Integrable fun v : Fin 3 → ℝ => ∫ t : ℝ, ringSumAt X ε (photon fun j => realE (a j)) ν
      (realE (Fin.cons t v)) := by
  simp only [ringSumAt_real]
  exact (integral_sum_words _ _ _ _ (sum_coeff h) (.inl 0) hε).1

/-- **The loop integral at positive prescription and real momenta**, energy first, with all orders
and all masses. -/
theorem integral_ringSumAt {X : Params} (h : Physical X) {ε : ℝ} (hε : 0 < ε)
    (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) :
    let k := photon fun j => realE (a j)
    QED.OneLoop.energyFirstIntegral (fun q => ringSumAt X ε k ν (realE q)) =
      I * Real.pi ^ 2 * boxAt X ε k ν := by
  simp only [ringSumAt_real]
  rw [photon_realE]
  simp only [boxAt, ringTermAt_real]
  exact (integral_sum_words _ _ _ _ (sum_coeff h) (.inl 0) hε).2

/-! ### The prescription zero -/

theorem sqC_smul (a : ℂ) (v : Fin 4 → ℂ) : sqC (a • v) = a ^ 2 * sqC v := by
  simp [sqC, mul_pow, Finset.mul_sum]

/-- **The scale of the mass**: one order for the mass `M` at the momenta `k` is one order for the
mass `1` at `k / M`, up to the logarithm of the mass. -/
theorem ringTermAt_mass {M : ℝ} (hM : 0 < M) (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ)
    (ν : Fin 4 → Fin 4) (x : Fin 4 → ℝ) (h0 : ringDen o ((M : ℂ)⁻¹ • k) x ≠ 0) :
    ringTermAt M ((M : ℂ) ^ 2) o k ν x = ringTerm o ((M : ℂ)⁻¹ • k) ν x -
      (Real.log (M ^ 2) : ℂ) / 4 * ringWord₄ fun j => gammaE (ν (o j)) := by
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
  set k' := (M : ℂ)⁻¹ • k with hk'
  have hk : k = (M : ℂ) • k' := by rw [hk', smul_smul, mul_inv_cancel₀ hM', one_smul]
  have hD : (M : ℂ) ^ 2 - 1 + ringDen o k x = (M : ℂ) ^ 2 * ringDen o k' x := by
    rw [hk]
    simp only [ringDen, ringMom_smul, ringMean_smul, sqC_smul]
    have e : ∑ j, (x j : ℂ) * ((M : ℂ) ^ 2 * sqC (ringMom o k' j)) =
        (M : ℂ) ^ 2 * ∑ j, (x j : ℂ) * sqC (ringMom o k' j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    ring
  have hS : (fun j => numE M (ringMom o k j - ringMean o k x)) = fun j =>
      (M : ℂ) • numE 1 (ringMom o k' j - ringMean o k' x) := by
    funext j
    rw [hk]
    simp only [ringMom_smul, ringMean_smul, ← smul_sub, numE, slashE, Pi.smul_apply, smul_eq_mul,
      mul_smul, ofReal_one, one_smul]
    rw [smul_sub, Finset.smul_sum]
  have hlog : Complex.log ((M : ℂ) ^ 2 * ringDen o k' x) =
      (Real.log (M ^ 2) : ℂ) + Complex.log (ringDen o k' x) := by
    rw [← ofReal_pow, Complex.log_ofReal_mul (by positivity) h0]
  unfold ringTermAt ringTerm
  simp only [hD, hS, hlog]
  rw [ringWord_smul _ _ fun _ => (M : ℂ), ringWord₂_smul]
  generalize ringDen o k' x = D at h0 ⊢
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
  ring

/-- The sum over the orders for one mass, from the subtracted tensor. -/
theorem integral_ringTermAt_mass {M : ℝ} (hM : 0 < M) {k : Fin 4 → Fin 4 → ℂ}
    (hk : Good ((M : ℂ)⁻¹ • k)) (ν : Fin 4 → Fin 4) :
    ∫ x in simplex, ∑ σ : Equiv.Perm (Fin 3), ringTermAt M ((M : ℂ) ^ 2) (order σ) k ν
      (weights x) = box ((M : ℂ)⁻¹ • k) ν + ∫ x in simplex, ∑ σ : Equiv.Perm (Fin 3),
        ringTerm (order σ) 0 ν (weights x) := by
  have hω : Continuous fun x : Fin 3 → ℝ => weights x := continuous_pi continuous_weights
  have h0 : IntegrableOn (fun x => ∑ σ : Equiv.Perm (Fin 3), ringTerm (order σ) 0 ν (weights x))
      simplex := by
    refine ContinuousOn.integrableOn_compact isCompact_simplex ?_
    exact continuousOn_finsetSum _ fun σ _ => ringTerm_continuousOn (κ := fun _ => 0)
      continuous_const hω _ _ fun x _ => by
        rw [ringDen_zero]
        exact one_pos
  rw [box_eq, ← integral_add (hk.integrableOn ν) h0]
  refine setIntegral_congr_fun measurableSet_simplex fun x hx => ?_
  have hne (σ : Equiv.Perm (Fin 3)) : ringDen (order σ) ((M : ℂ)⁻¹ • k) (weights x) ≠ 0 := by
    intro h
    have := hk σ x hx
    rw [h] at this
    simp at this
  simp only [ringTermAt_mass hM _ k ν _ (hne _), Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ringWord₄, boxTerm]
  ring

/-- **At the prescription zero** the loop is the subtracted tensor of `InnerLoop`, summed over the
masses. The momenta are measured in units of the electron mass: `k / m` has to be in the domain of
the bounds, which contains the `Tame` momenta. -/
theorem boxAt_zero {X : Params} (h : Physical X) {k : Fin 4 → Fin 4 → ℂ}
    (hk : Wide ((X.m : ℂ)⁻¹ • k)) (ν : Fin 4 → Fin 4) : boxAt X 0 k ν =
      ∑ f, ((flavors X).coeff f : ℂ) * box ((((flavors X).mass f)⁻¹ : ℂ) • k) ν := by
  have hm := h.hm
  have hle (f) : X.m ≤ (flavors X).mass f := (mass_mem h f).1
  have hgood (f) : Good ((((flavors X).mass f : ℝ) : ℂ)⁻¹ • k) := by
    have hM := hm.trans_le (hle f)
    have h1 := hk.smul (t := X.m / (flavors X).mass f) (by positivity)
      ((div_le_one hM).mpr (hle f))
    have e : ((X.m / (flavors X).mass f : ℝ) : ℂ) • (X.m : ℂ)⁻¹ • k =
        (((flavors X).mass f : ℝ) : ℂ)⁻¹ • k := by
      have h2 : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
      rw [smul_smul]
      congr 1
      push_cast
      field_simp
    rw [e] at h1
    exact fun σ x hx => h1.ringDen_pos σ hx
  have hc : ∑ f, ((flavors X).coeff f : ℂ) = 0 := by exact_mod_cast sum_coeff h
  have hs (f) : (((flavors X).mass f ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I =
      (((flavors X).mass f : ℝ) : ℂ) ^ 2 := by
    push_cast
    ring
  unfold boxAt
  simp only [hs, integral_ringTermAt_mass (hm.trans_le (hle _)) (hgood _) ν, mul_add,
    Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hc, zero_mul, add_zero]

end QED.FourLoop.InnerLight

end
