/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidWordValue

/-!
# The soft tensor as a Euclidean integral

The per-flavour soft tensor is a finite combination of the Euclidean integrals of the model words,
and the Pauli projection passes under these integrals.
-/

public section

open MeasureTheory Matrix Complex
open QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.TotalProof.Lbl

/-! ### The Pauli projection is a finite linear combination of the entries -/

theorem lbl_covariantPauli_coeff (e m : ℝ) :
    ∃ c : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℂ, ∀ W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      covariantPauliValue e m W = ∑ p, c p * W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨Q, D, hQ⟩ : ∃ (Q : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (D : ℂ),
      ∀ W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, covariantPauliValue e m W =
        (m : ℂ) * (∑ a, ∑ ρ, trace (W a ρ * Q a ρ)) / D / 3 :=
    ⟨fun a ρ => _, _, fun W => covariantPauliValue_eq_transverse e m W⟩
  refine ⟨fun p => m * Q p.1 p.2.1 p.2.2.2 p.2.2.1 / D / 3, fun W => ?_⟩
  rw [hQ]
  simp only [trace, diag_apply, mul_apply, Finset.mul_sum, Finset.sum_div, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  ring

theorem lbl_covariantPauli_integral {ι X : Type*} [Fintype ι] [MeasurableSpace X] (ν : Measure X)
    (e m : ℝ) (N : ℂ) (κ : ι → ℂ) (E : ι → X → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hE : ∀ i μ ρ α β, Integrable (fun x => E i x μ ρ α β) ν) :
    (∀ i, Integrable (fun x => covariantPauliValue e m (E i x)) ν) ∧
      covariantPauliValue e m
        (fun μ ρ => Matrix.of fun α β => N * ∑ i, κ i * ∫ x, E i x μ ρ α β ∂ν) =
        N * ∑ i, κ i * ∫ x, covariantPauliValue e m (E i x) ∂ν := by
  obtain ⟨c, hc⟩ := lbl_covariantPauli_coeff e m
  have hi (i : ι) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
      Integrable (fun x => c p * E i x p.1 p.2.1 p.2.2.1 p.2.2.2) ν :=
    (hE i _ _ _ _).const_mul _
  simp only [hc, of_apply]
  refine ⟨fun i => integrable_finsetSum _ fun p _ => hi i p, ?_⟩
  simp only [integral_finsetSum _ fun p _ => hi _ p, integral_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

/-! ### The soft tensor -/

/-- The sum of the model words of one order at a Wick point. -/
@[expose] noncomputable def wordMatrix (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (μ ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β =>
    ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
      ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
        ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
          wordE o g γ m ρ bump j (sdParamSpinPairs a b)
            ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
              sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b) ℓ

/-- The sign of a choice of photon masses. -/
@[expose] noncomputable def massSign (s : Fin 3 → Bool) : ℂ := ∏ i, if s i then (-1 : ℂ) else 1

private theorem photonFactor_eq (u : Fin 3 → Fin 4) (s : Fin 3 → Bool) :
    ∏ i, sdParamPhotonFactor u i (s i) = massSign s * ∏ i, sdParamPhotonFactor u i false := by
  rw [massSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sdParamPhotonFactor, Bool.false_eq_true, ite_false, mul_one]
  ring

private theorem reorder {A B : Type*} [Fintype A] [Fintype B] (S : Fin 3 → Finset (Fin 4))
    (f : Bool → Fin 3 → (Fin 3 → Bool) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool → A → B → ℂ) :
    ∑ u₁, ∑ u₀, ∑ u₂, ∑ o, ∑ g, ∑ j ∈ S g, ∑ b, ∑ s, ∑ a, ∑ c, f o g s u₁ u₀ u₂ j b a c =
      ∑ w : Bool × Fin 3 × (Fin 3 → Bool), ∑ u₁, ∑ u₀, ∑ u₂, ∑ j ∈ S w.2.1, ∑ b, ∑ a, ∑ c,
        f w.1 w.2.1 w.2.2 u₁ u₀ u₂ j b a c := by
  have h1 (T : Fin 4 → Fin 4 → Fin 4 → Bool → Fin 3 → ℂ) :
      ∑ u₁, ∑ u₀, ∑ u₂, ∑ o, ∑ g, T u₁ u₀ u₂ o g = ∑ o, ∑ g, ∑ u₁, ∑ u₀, ∑ u₂, T u₁ u₀ u₂ o g := by
    have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (u : Fin 4 × Fin 4 × Fin 4) (w : Bool × Fin 3) => T u.1 u.2.1 u.2.2 w.1 w.2)
    simpa only [Fintype.sum_prod_type] using h
  have h2 (s' : Finset (Fin 4)) (T : (Fin 3 → Bool) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool → ℂ) :
      ∑ u₁, ∑ u₀, ∑ u₂, ∑ j ∈ s', ∑ b, ∑ s, T s u₁ u₀ u₂ j b =
        ∑ s, ∑ u₁, ∑ u₀, ∑ u₂, ∑ j ∈ s', ∑ b, T s u₁ u₀ u₂ j b := by
    have h := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)) ×ˢ
        (s' ×ˢ (Finset.univ : Finset Bool))) (t := (Finset.univ : Finset (Fin 3 → Bool)))
      (f := fun u s => T s u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2)
    simpa only [Finset.sum_product, Fintype.sum_prod_type] using h
  rw [h1]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => h2 _ _

variable (m : ℝ)

theorem lbl_integrable_wordMatrix (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (hγ : ∀ i, 0 < γ i)
    (μ ρ α β : Fin 4) : Integrable fun ℓ => wordMatrix o g γ m ℓ μ ρ α β := by
  simp only [wordMatrix, of_apply]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => (lbl_wordValue o g γ m ρ _ _ _ _ hγ).1

private theorem integral_wordMatrix (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (hγ : ∀ i, 0 < γ i)
    (μ ρ α β : Fin 4) :
    ∫ ℓ, wordMatrix o g γ m ℓ μ ρ α β =
      ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
            ∫ ℓ, wordE o g γ m ρ bump j (sdParamSpinPairs a b)
              ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
                sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                  (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b) ℓ := by
  have h (bump j rs K) := (lbl_wordValue o g γ m ρ j rs K bump hγ).1
  simp only [wordMatrix, of_apply]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => h _ _ _ _]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => h _ _ _ _]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => h _ _ _ _]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => h _ _ _ _]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => h _ _ _ _]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => h _ _ _ _]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [integral_finsetSum _ fun _ _ => h _ _ _ _]

/-- The soft tensor of the unit-mass loop at rest as a combination of Euclidean integrals. -/
theorem lbl_softTensor_eq {μ₀ Λ : ℝ} (hμ : 0 < μ₀) (hΛ : 0 < Λ) :
    sdSoftTensor 1 m μ₀ Λ 1 (restMomentum m) (restMomentum m) = fun μ ρ => Matrix.of fun α β =>
      (sdSoftVertexNorm 1 * I ^ 3) * ∑ w : Bool × Fin 3 × (Fin 3 → Bool), massSign w.2.2 *
        ∫ ℓ, wordMatrix w.1 w.2.1 (sdParamPhotonMass μ₀ Λ w.2.2) m ℓ μ ρ α β := by
  have hγ (s : Fin 3 → Bool) (i : Fin 3) : 0 < sdParamPhotonMass μ₀ Λ s i := by
    unfold sdParamPhotonMass
    split_ifs
    exacts [hΛ, hμ]
  funext μ ρ
  ext α β
  simp only [sdSoftTensor, of_apply, sub_self, sdParamFlavourDerivative, sdParamDerivGapValue,
    sdParamGapValue, one_mul]
  rw [mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  simp only [integral_wordMatrix m _ _ _ (hγ _), Finset.mul_sum]
  rw [reorder (fun g => Finset.univ.filter fun j => (sdSlots g j).2)]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₂ _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [(lbl_wordValue _ _ _ m ρ j _ _ b (hγ w.2.2)).2, photonFactor_eq, mul_assoc (massSign _)]
  simp only [wordE_mul]
  rw [integral_const_mul]

/-- The soft tensor with the photon masses `γ` as a combination of Euclidean integrals. -/
theorem lbl_physicalSoftTensor_eq {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
    sdPhysicalSoftTensor 1 m 1 γ = fun μ ρ => Matrix.of fun α β =>
      (sdSoftVertexNorm 1 * I ^ 3) * ∑ w : Bool × Fin 3, 1 *
        ∫ ℓ, wordMatrix w.1 w.2 γ m ℓ μ ρ α β := by
  funext μ ρ
  ext α β
  have h1 (T : Fin 4 → Fin 4 → Fin 4 → Bool → Fin 3 → ℂ) :
      ∑ u₁, ∑ u₀, ∑ u₂, ∑ o, ∑ g, T u₁ u₀ u₂ o g = ∑ o, ∑ g, ∑ u₁, ∑ u₀, ∑ u₂, T u₁ u₀ u₂ o g := by
    have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (u : Fin 4 × Fin 4 × Fin 4) (w : Bool × Fin 3) => T u.1 u.2.1 u.2.2 w.1 w.2)
    simpa only [Fintype.sum_prod_type] using h
  simp only [sdPhysicalSoftTensor, of_apply, one_mul]
  rw [mul_assoc, h1, Fintype.sum_prod_type]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_wordMatrix m o g γ hγ]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₀ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [(lbl_wordValue _ _ _ m ρ j _ _ b hγ).2]

end QED.TotalProof.Lbl

end
