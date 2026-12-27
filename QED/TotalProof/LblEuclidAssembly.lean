/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidProject
public import QED.TotalProof.LblPhoton
import QED.TotalProof.LblEuclidLoopSum
import QED.TotalProof.LblLoop
import QED.TotalProof.LblWord

/-!
# The Euclidean form of the light-by-light value at fixed photon regulators

`lblEuclidForm`: at electron mass `m`, loop mass `1` and photon regulators `0 < μ ≤ Λ`, the value
`sdPauliFlavour 1 m μ Λ 1` is an absolutely convergent integral over two Euclidean photon momenta.
The words are integrals over three momenta (`lbl_softTensor_eq`), their projected sums are the
contraction of the electron line with the loop integrand (`partAlgebra`), and Fubini's theorem with
the closed loop integral (`partLoop`) leaves the two photon momenta.

`massEuclid` is the same formula with a separate mass on each of the three photons.
-/

public section

open MeasureTheory Set Matrix Complex
open QED.ThreeLoopD.SetDTrace
open QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.TwoLoop.JointIntegralInvariance
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.TotalProof.Lbl

private abbrev E4 := Fin 4 → ℝ
private abbrev Ix := (Fin 3 → Fin 4) × Fin 4 × Fin 4

/-! ### The sum over the photon masses -/

/-- The product of the three regulated photon propagators. -/
private noncomputable def photons (μ Λ : ℝ) (k : E4 × E4) : ℝ :=
  photonE μ Λ (sqE k.1) * photonE μ Λ (sqE (k.2 - k.1)) * photonE μ Λ (sqE k.2)

private theorem sum_masses (μ Λ A₀ A₁ A₂ : ℝ) :
    ∑ s : Fin 3 → Bool, massSign s * ((1 / ((A₀ + sdParamPhotonMass μ Λ s 0 ^ 2) *
      (A₁ + sdParamPhotonMass μ Λ s 1 ^ 2) * (A₂ + sdParamPhotonMass μ Λ s 2 ^ 2)) : ℝ) : ℂ) =
      ((photonE μ Λ A₀ * photonE μ Λ A₁ * photonE μ Λ A₂ : ℝ) : ℂ) := by
  let f (i : Fin 3) (b : Bool) : ℂ := (if b then (-1 : ℂ) else 1) *
    ((1 / ((![A₀, A₁, A₂] : Fin 3 → ℝ) i + (if b then Λ else μ) ^ 2) : ℝ) : ℂ)
  have h := Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  have h1 (A : ℝ) : (∑ b : Bool, (if b then (-1 : ℂ) else 1) *
      ((1 / (A + (if b then Λ else μ) ^ 2) : ℝ) : ℂ)) = ((photonE μ Λ A : ℝ) : ℂ) := by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, photonE]
    push_cast
    ring
  have h2 : ∏ i, ∑ b, f i b = ((photonE μ Λ A₀ * photonE μ Λ A₁ * photonE μ Λ A₂ : ℝ) : ℂ) := by
    rw [Fin.prod_univ_three, ofReal_mul, ofReal_mul, ← h1, ← h1, ← h1]
    rfl
  rw [← h2, h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, massSign, Fin.prod_univ_three (fun i => (((1 / (
    (![A₀, A₁, A₂] : Fin 3 → ℝ) i + (if s i then Λ else μ) ^ 2) : ℝ)) : ℂ))]
  refine congrArg _ ?_
  simp only [sdParamPhotonMass, ← ofReal_mul]
  congr 1
  simp only [cons_val_zero, cons_val_one, cons_val, one_div, mul_inv]

/-! ### The integrand over three momenta -/

/-- The contraction of one order with the loop integrand. -/
private noncomputable def orderSum (m : ℝ) (σ : Fin 6) (k₁ k₃ L : E4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, electronLine m k₁ k₃ a u ρ *
    (sdTraceRouteSign σ * ((sdTraceActiveSlots σ).map fun j => loopRaw σ j k₁ k₃ L a u ρ).sum)

/-- The projected words of one order, summed over the photon masses. -/
private noncomputable def orderWord (m μ Λ : ℝ) (o : Bool) (g : Fin 3) (ℓ : Fin 3 → E4) : ℂ :=
  ∑ s : Fin 3 → Bool, massSign s *
    covariantPauliValue 1 m (wordMatrix o g (sdParamPhotonMass μ Λ s) m ℓ)

private theorem mass_pos {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (s : Fin 3 → Bool) (i : Fin 3) :
    0 < sdParamPhotonMass μ Λ s i := by
  unfold sdParamPhotonMass
  split_ifs
  exacts [hΛ, hμ]

private theorem orderWord_eq {m μ Λ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hΛ : 0 < Λ) (o : Bool)
    (g : Fin 3) (ℓ : Fin 3 → E4) (h1 : ℓ 0 ≠ 0) (h2 : ℓ 0 + ℓ 1 ≠ 0) :
    orderWord m μ Λ o g ℓ = 1 / (48 * m) * (photons μ Λ (ℓ 0, ℓ 0 + ℓ 1) : ℂ) *
      orderSum m (sigmaOf o g) (ℓ 0) (ℓ 0 + ℓ 1) (if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2) := by
  have h (s : Fin 3 → Bool) := partAlgebra o g (sdParamPhotonMass μ Λ s) m ℓ hm
    (mass_pos hμ hΛ s) h1 h2
  have h' (s : Fin 3 → Bool) :
      massSign s * covariantPauliValue 1 m (wordMatrix o g (sdParamPhotonMass μ Λ s) m ℓ) =
        (massSign s * ((1 / ((sqE (ℓ 0) + sdParamPhotonMass μ Λ s 0 ^ 2) *
          (sqE (ℓ 1) + sdParamPhotonMass μ Λ s 1 ^ 2) *
          (sqE (ℓ 0 + ℓ 1) + sdParamPhotonMass μ Λ s 2 ^ 2)) : ℝ) : ℂ)) *
        (1 / (48 * m) * orderSum m (sigmaOf o g) (ℓ 0) (ℓ 0 + ℓ 1)
          (if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2)) := by
    refine (congrArg (massSign s * ·) (h s)).trans ?_
    simp only [orderSum]
    ring
  simp only [orderWord, h', ← Finset.sum_mul, sum_masses, photons, add_sub_cancel_left]
  ring

/-! ### Coordinates `k₁`, `k₃` and the loop momentum -/

private def coordMatrix (o : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if o then !![1, 0, 0; -1, 1, 0; 0, 1, 1] else !![1, 0, 0; -1, 1, 0; 0, 0, -1]

private noncomputable def coords (o : Bool) (q : (E4 × E4) × E4) : Fin 3 → E4 :=
  matrixAct E4 (coordMatrix o) (triple (q.1.1, q.1.2, q.2))

private theorem measurePreserving_coords' (o : Bool) : MeasurePreserving (coords o) :=
  (measurePreserving_coords (coordMatrix o) (by cases o <;> decide)).comp
    (volume_preserving_prodAssoc (α₁ := E4) (β₁ := E4) (γ₁ := E4))

private theorem coords_zero (o : Bool) (q) : coords o q 0 = q.1.1 := by
  cases o <;> simp [coords, coordMatrix, triple, matrixAct_apply, Fin.sum_univ_three]

private theorem coords_one (o : Bool) (q) : coords o q 1 = q.1.2 - q.1.1 := by
  cases o <;> simp [coords, coordMatrix, triple, matrixAct_apply, Fin.sum_univ_three] <;> abel

private theorem coords_two (o : Bool) (q) :
    coords o q 2 = if o then q.1.2 + q.2 else -q.2 := by
  cases o <;> simp [coords, coordMatrix, triple, matrixAct_apply, Fin.sum_univ_three]

/-- The integrand of one order over the two photon momenta and the loop momentum, with the photon
function `G`. -/
private noncomputable def orderInt (m : ℝ) (G : E4 × E4 → ℝ) (σ : Fin 6) (q : (E4 × E4) × E4) : ℂ :=
  1 / (48 * m) * (G q.1 : ℂ) * orderSum m σ q.1.1 q.1.2 q.2

private theorem ae_nonzero : ∀ᵐ q : (E4 × E4) × E4, q.1.1 ≠ 0 ∧ q.1.2 ≠ 0 := by
  have h : ∀ᵐ k : E4, k ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have h1 : ∀ᵐ k : E4 × E4, k.1 ≠ 0 ∧ k.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  exact Measure.quasiMeasurePreserving_fst.ae h1

private theorem integral_order {m : ℝ} {G : E4 × E4 → ℝ} {F : (Fin 3 → E4) → ℂ} (o : Bool)
    (g : Fin 3) (hF : ∀ ℓ, ℓ 0 ≠ 0 → ℓ 0 + ℓ 1 ≠ 0 → F ℓ = 1 / (48 * m) *
      (G (ℓ 0, ℓ 0 + ℓ 1) : ℂ) * orderSum m (sigmaOf o g) (ℓ 0) (ℓ 0 + ℓ 1)
        (if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2)) (hI : Integrable F) :
    Integrable (orderInt m G (sigmaOf o g)) ∧
      ∫ ℓ, F ℓ = ∫ q, orderInt m G (sigmaOf o g) q := by
  have hc := measurePreserving_coords' o
  have he : (fun q => F (coords o q)) =ᵐ[volume] orderInt m G (sigmaOf o g) := by
    filter_upwards [ae_nonzero] with q hq
    have h3 : coords o q 0 + coords o q 1 = q.1.2 := by rw [coords_zero, coords_one]; abel
    have h4 : (if o then coords o q 2 - coords o q 0 - coords o q 1 else -coords o q 2) = q.2 := by
      rw [sub_sub, h3, coords_two]
      cases o <;> simp
    rw [hF _ (by rw [coords_zero]; exact hq.1) (by rw [h3]; exact hq.2),
      h3, h4, coords_zero, orderInt]
  refine ⟨(hc.integrable_comp_of_integrable hI).congr he, ?_⟩
  rw [← integral_congr_ae he]
  conv_lhs => rw [← hc.map_eq]
  exact integral_map hc.measurable.aemeasurable (by rw [hc.map_eq]; exact hI.1)

private theorem integral_orderWord {m μ Λ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hΛ : 0 < Λ) (o : Bool)
    (g : Fin 3) (hI : Integrable (orderWord m μ Λ o g)) :
    Integrable (orderInt m (photons μ Λ) (sigmaOf o g)) ∧
      ∫ ℓ, orderWord m μ Λ o g ℓ = ∫ q, orderInt m (photons μ Λ) (sigmaOf o g) q :=
  integral_order o g (orderWord_eq hm hμ hΛ o g) hI

/-! ### The value as an integral over three momenta -/

private theorem sum_sigmaOf (f : Fin 6 → ℂ) :
    ∑ o : Bool, ∑ g : Fin 3, f (sigmaOf o g) = ∑ σ, f σ := by
  simp only [Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_six, sigmaOf, ite_true,
    Bool.false_eq_true, ite_false, cons_val_zero, cons_val_one, cons_val]
  ring

private theorem projected_value {m μ Λ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hΛ : 0 < Λ) :
    Integrable (fun q => ∑ σ, orderInt m (photons μ Λ) σ q) ∧
      covariantPauliValue 1 m (sdSoftTensor 1 m μ Λ 1 (restMomentum m) (restMomentum m)) =
        (sdSoftVertexNorm 1 * I ^ 3) * ∫ q, ∑ σ, orderInt m (photons μ Λ) σ q := by
  have h := lbl_covariantPauli_integral (volume : Measure (Fin 3 → E4)) 1 m
    (sdSoftVertexNorm 1 * I ^ 3) (fun w : Bool × Fin 3 × (Fin 3 → Bool) => massSign w.2.2)
    (fun w ℓ => wordMatrix w.1 w.2.1 (sdParamPhotonMass μ Λ w.2.2) m ℓ)
    (fun w => lbl_integrable_wordMatrix m _ _ _ (mass_pos hμ hΛ w.2.2))
  have hw (o g) (s : Fin 3 → Bool) := (h.1 (o, g, s)).const_mul (massSign s)
  have hI (o g) : Integrable (orderWord m μ Λ o g) :=
    integrable_finsetSum _ fun s _ => hw o g s
  have ho (o g) := integral_orderWord hm hμ hΛ o g (hI o g)
  have hσ (σ : Fin 6) : Integrable (orderInt m (photons μ Λ) σ) := by
    have hs : ∃ o g, sigmaOf o g = σ := by revert σ; decide
    obtain ⟨o, g, rfl⟩ := hs
    exact (ho o g).1
  refine ⟨integrable_finsetSum _ fun σ _ => hσ σ, ?_⟩
  rw [lbl_softTensor_eq m hμ hΛ, h.2, integral_finsetSum _ fun σ _ => hσ σ, ← sum_sigmaOf]
  simp only [Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => ?_)
  rw [← (ho o g).2]
  simp only [orderWord]
  rw [integral_finsetSum _ fun s _ => hw o g s]
  exact Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm

/-! ### The loop momentum integral -/

private theorem list_integral {ι : Type*} (l : List ι) (f : ι → E4 → ℂ)
    (hf : ∀ i, Integrable (f i)) :
    Integrable (fun L => (l.map fun i => f i L).sum) ∧
      ∫ L, (l.map fun i => f i L).sum = (l.map fun i => ∫ L, f i L).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(hf i).add ih.1, by rw [integral_add (hf i) ih.1, ih.2]⟩

private theorem integral_orders (m : ℝ) (k₁ k₃ : E4) :
    ∫ L, ∑ σ, orderSum m σ k₁ k₃ L = (Real.pi : ℂ) ^ 2 * euclidContraction m k₁ k₃ := by
  have hl (σ : Fin 6) (p : Ix) := list_integral (sdTraceActiveSlots σ)
    (fun j L => loopRaw σ j k₁ k₃ L p.1 p.2.1 p.2.2)
    fun j => (partLoop σ j k₁ k₃ p.1 p.2.1 p.2.2).1
  have hi (σ : Fin 6) (p : Ix) := ((hl σ p).1.const_mul (sdTraceRouteSign σ)).const_mul
    (electronLine m k₁ k₃ p.1 p.2.1 p.2.2)
  have h1 (L : E4) : ∑ σ, orderSum m σ k₁ k₃ L = ∑ σ, ∑ p : Ix,
      electronLine m k₁ k₃ p.1 p.2.1 p.2.2 * (sdTraceRouteSign σ *
        ((sdTraceActiveSlots σ).map fun j => loopRaw σ j k₁ k₃ L p.1 p.2.1 p.2.2).sum) := by
    simp only [orderSum, Fintype.sum_prod_type]
  have h2 : euclidContraction m k₁ k₃ = ∑ p : Ix,
      electronLine m k₁ k₃ p.1 p.2.1 p.2.2 * loopTensor k₁ k₃ p.1 p.2.1 p.2.2 := by
    simp only [euclidContraction, Fintype.sum_prod_type]
  simp only [h1]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun p _ => hi σ p, h2,
    Finset.mul_sum]
  simp only [integral_finsetSum _ fun p _ => hi _ p, integral_const_mul, (hl _ _).2,
    (partLoop _ _ k₁ k₃ _ _ _).2, List.sum_map_mul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lbl_loopTensor_eq, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-! ### The Euclidean form -/

private theorem norm_const :
    sdSoftVertexNorm 1 * I ^ 3 = ((-(1 / (2 * Real.pi) ^ 12) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : I ^ 2 = -1 := I_sq
  have h4 : I ^ 4 = 1 := I_pow_four
  rw [sdSoftVertexNorm, one_div I, inv_I]
  push_cast
  have h : (-(-I)) * (((2 * (Real.pi : ℂ)) ^ (4 * 3))⁻¹ * ((I * 1) ^ 7 * (-I) ^ 9)) * I ^ 3 =
      -((I ^ 4) ^ 5) * ((2 * (Real.pi : ℂ)) ^ (4 * 3))⁻¹ := by ring
  rw [h, h4]
  ring

/-- From the integral over three momenta to the one over the two photon momenta. -/
private theorem euclid_of_projected {m : ℝ} (hm : 0 < m) {G : E4 × E4 → ℝ} {V : ℂ}
    (hI : Integrable fun q => ∑ σ, orderInt m G σ q)
    (hV : V = (sdSoftVertexNorm 1 * I ^ 3) * ∫ q, ∑ σ, orderInt m G σ q) :
    Integrable (fun k => G k * (euclidContraction m k.1 k.2).re) ∧
      64 * Real.pi ^ 6 * V.re = -(1 / (3072 * Real.pi ^ 4 * m)) *
        ∫ k, G k * (euclidContraction m k.1 k.2).re := by
  let Ψ (k : E4 × E4) : ℂ := ∫ L, ∑ σ, orderInt m G σ (k, L)
  have hΨ : Integrable Ψ := hI.integral_prod_left
  let c : ℝ := Real.pi ^ 2 / (48 * m)
  have hc : c ≠ 0 := by have := Real.pi_pos; positivity
  have hre (k : E4 × E4) : (Ψ k).re = c * (G k * (euclidContraction m k.1 k.2).re) := by
    have h : Ψ k = ((c * G k : ℝ) : ℂ) * euclidContraction m k.1 k.2 := by
      simp only [Ψ, orderInt, ← Finset.mul_sum]
      rw [integral_const_mul, integral_orders]
      simp only [c]
      push_cast
      ring
    rw [h, re_ofReal_mul]
    ring
  have hreI : Integrable fun k => (Ψ k).re := hΨ.re
  have hint : ∫ k, (Ψ k).re = (∫ k, Ψ k).re := integral_re hΨ
  simp only [hre] at hreI hint
  refine ⟨(integrable_const_mul_iff hc.isUnit _).mp hreI, ?_⟩
  rw [integral_const_mul] at hint
  have hF : ∫ q, ∑ σ, orderInt m G σ q = ∫ k, Ψ k := integral_prod _ hI
  rw [hV, hF, norm_const, re_ofReal_mul, ← hint]
  have hpi := Real.pi_ne_zero
  have hm' := hm.ne'
  simp only [c]
  field_simp
  ring

/-- **The light-by-light value at fixed photon regulators as a Euclidean integral.** -/
theorem lblEuclidForm : LblEuclidForm := by
  intro m μ Λ hm hμ hμΛ
  obtain ⟨hI, hV⟩ := projected_value hm hμ (hμ.trans_le hμΛ)
  have h := euclid_of_projected hm hI hV
  refine ⟨h.1, Eq.trans ?_ h.2⟩
  rw [sdPauliFlavour, one_pow, div_one]

/-! ### Three separate photon masses -/

/-- The projected words of one order at the photon masses `γ`. -/
private theorem massWord_eq {m : ℝ} (hm : 0 < m) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) (o : Bool)
    (g : Fin 3) (ℓ : Fin 3 → E4) (h1 : ℓ 0 ≠ 0) (h2 : ℓ 0 + ℓ 1 ≠ 0) :
    covariantPauliValue 1 m (wordMatrix o g γ m ℓ) = 1 / (48 * m) *
      (poles γ (sqE (ℓ 0, ℓ 0 + ℓ 1).1) (sqE ((ℓ 0, ℓ 0 + ℓ 1).2 - (ℓ 0, ℓ 0 + ℓ 1).1))
        (sqE (ℓ 0, ℓ 0 + ℓ 1).2) : ℂ) *
      orderSum m (sigmaOf o g) (ℓ 0) (ℓ 0 + ℓ 1) (if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2) := by
  refine (partAlgebra o g γ m ℓ hm hγ h1 h2).trans ?_
  simp only [add_sub_cancel_left, poles, orderSum]

/-- The projected tensor with three separate photon masses as an integral over three momenta. -/
private theorem mass_projected {m : ℝ} (hm : 0 < m) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
    Integrable (fun q => ∑ σ, orderInt m
        (fun k => poles γ (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2)) σ q) ∧
      covariantPauliValue 1 m (sdPhysicalSoftTensor 1 m 1 γ) = (sdSoftVertexNorm 1 * I ^ 3) *
        ∫ q, ∑ σ, orderInt m (fun k => poles γ (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2)) σ q := by
  have h := lbl_covariantPauli_integral (volume : Measure (Fin 3 → E4)) 1 m
    (sdSoftVertexNorm 1 * I ^ 3) (fun _ : Bool × Fin 3 => (1 : ℂ))
    (fun w ℓ => wordMatrix w.1 w.2 γ m ℓ) (fun w => lbl_integrable_wordMatrix m _ _ _ hγ)
  let G (k : E4 × E4) : ℝ := poles γ (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2)
  have ho (o g) := integral_order (m := m) (G := G) o g (massWord_eq hm hγ o g) (h.1 (o, g))
  have hσ (σ : Fin 6) : Integrable (orderInt m G σ) := by
    have hs : ∃ o g, sigmaOf o g = σ := by revert σ; decide
    obtain ⟨o, g, rfl⟩ := hs
    exact (ho o g).1
  refine ⟨integrable_finsetSum _ fun σ _ => hσ σ, ?_⟩
  rw [lbl_physicalSoftTensor_eq m hγ, h.2, integral_finsetSum _ fun σ _ => hσ σ, ← sum_sigmaOf]
  simp only [Fintype.sum_prod_type, one_mul]
  exact congrArg _ (Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => (ho o g).2)

/-- **The light-by-light value with three separate photon masses as a Euclidean integral.** -/
theorem massEuclid {m : ℝ} (hm : 0 < m) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
    Integrable (euclidWith (poles γ) m) ∧
      lblMassValue m 1 γ = -(1 / (3072 * Real.pi ^ 4 * m)) * ∫ k, euclidWith (poles γ) m k :=
  euclid_of_projected hm (mass_projected hm hγ).1 (mass_projected hm hγ).2

/-- The complex form of `massEuclid`: the projected tensor itself, before the real part is taken. -/
theorem massEuclid_complex {m : ℝ} (hm : 0 < m) {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
    Integrable (fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        (poles γ (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) : ℂ) *
        euclidContraction m k.1 k.2) ∧
      covariantPauliValue 1 m (sdPhysicalSoftTensor 1 m 1 γ) =
        ((-(1 / (64 * Real.pi ^ 6 * (3072 * Real.pi ^ 4 * m))) : ℝ) : ℂ) *
          ∫ k : (Fin 4 → ℝ) × (Fin 4 → ℝ),
            (poles γ (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) : ℂ) * euclidContraction m k.1 k.2 := by
  obtain ⟨hI, hV⟩ := mass_projected hm hγ
  let G (k : E4 × E4) : ℝ := poles γ (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2)
  let c : ℝ := Real.pi ^ 2 / (48 * m)
  have hc : (c : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact ofReal_ne_zero.mpr (by positivity)
  have hΨ (k : E4 × E4) : ∫ L, ∑ σ, orderInt m G σ (k, L) =
      (c : ℂ) * ((G k : ℂ) * euclidContraction m k.1 k.2) := by
    simp only [orderInt, ← Finset.mul_sum]
    rw [integral_const_mul, integral_orders]
    simp only [c]
    push_cast
    ring
  have h1 := hI.integral_prod_left
  have h2 := integral_prod _ hI
  change Integrable fun k => ∫ L, ∑ σ, orderInt m G σ (k, L) at h1
  change _ = ∫ k, ∫ L, ∑ σ, orderInt m G σ (k, L) at h2
  simp only [hΨ] at h1 h2
  refine ⟨(integrable_const_mul_iff hc.isUnit _).mp h1, ?_⟩
  refine hV.trans ?_
  refine (congrArg _ h2).trans ?_
  rw [integral_const_mul, norm_const, ← mul_assoc, ← ofReal_mul]
  refine congrArg (fun r : ℝ => (r : ℂ) * _) ?_
  have hpi := Real.pi_ne_zero
  have hm' := hm.ne'
  simp only [c]
  field_simp
  ring

end QED.TotalProof.Lbl

end
