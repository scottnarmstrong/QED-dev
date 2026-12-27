/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopLineB
public import QED.FourLoop.SetFour.LoopRealB
public import QED.FourLoop.SetFour.LoopTransverse
public import QED.FourLoop.SetFour.OuterRegB
public import QED.FourLoop.SetFour.GraphLaw
public import QED.FourLoop.SetFour.FlavourSum

/-!
# The projection at rest of group IV(b), integrated

The projected integrands of the graphs are integrated over all loop momenta, in units of the mass
of the loop. The loop at zero momentum transfer integrates to zero, so only the derivative of the
loop is left.

* `integral_chordB`, `integral_massB`: the sums over the graphs;
* `flavour_value`: the graphs with a loop of one mass give `setIVbFlavour`;
* `setIVbValue_of_linkProj`: the sum over the three masses gives `setIVbValue`.
-/

@[expose] public section

open Complex MeasureTheory Matrix
open QED.TotalProof.Lbl
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RegDecouple (pvC₁ pvC₂)
open QED.ChainProof.SetECtNumLink (linkProj)
open QED.ChainProof.SetECtProj (shiftPt)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.FourLoop.QuenchedLoop.Rows (shiftZero)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The loop momenta -/

/-- The loop momenta of a graph with an inner photon: the outer momenta are `k₁`, `k₃`. -/
def fourOf (p : (E4 × E4) × (E4 × E4)) : Fin 4 → E4 := ![p.1.1, p.1.2 - p.1.1, p.2.1, p.2.2]

/-- The loop momenta of a graph with a mass insertion. -/
def threeOf (p : (E4 × E4) × E4) : Fin 3 → E4 := ![p.1.1, p.1.2 - p.1.1, p.2]

private theorem preserving_cons (n : ℕ) :
    MeasurePreserving fun x : E4 × (Fin n → E4) => (Fin.cons x.1 x.2 : Fin (n + 1) → E4) := by
  convert (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E4) 0).symm using 1
  funext x
  exact (Fin.insertNth_zero' x.1 x.2).symm

private theorem preserving_shear :
    MeasurePreserving fun k : E4 × E4 => (k.1, k.2 - k.1) := by
  have h := measurePreserving_prod_neg_add (volume : Measure E4) (volume : Measure E4)
  simp only [neg_add_eq_sub] at h
  exact h

private theorem preserving_pair :
    MeasurePreserving fun x : E4 × E4 => (![x.1, x.2] : Fin 2 → E4) :=
  (volume_preserving_finTwoArrow E4).symm

private theorem preserving_one : MeasurePreserving fun x : E4 => (![x] : Fin 1 → E4) := by
  have e : ⇑(MeasurableEquiv.funUnique (Fin 1) E4).symm = fun x : E4 => (![x] : Fin 1 → E4) := by
    funext x j
    fin_cases j
    rfl
  exact e ▸ (volume_preserving_funUnique (Fin 1) E4).symm

private theorem preserving_two {α : Type*} [MeasureSpace α] [SFinite (volume : Measure α)] {n : ℕ}
    {g : α → Fin n → E4} (hg : MeasurePreserving g) :
    MeasurePreserving fun p : (E4 × E4) × α =>
      (Fin.cons p.1.1 (Fin.cons (p.1.2 - p.1.1) (g p.2)) : Fin (n + 2) → E4) :=
  (preserving_cons (n + 1)).comp (((MeasurePreserving.id volume).prod ((preserving_cons n).comp
    ((MeasurePreserving.id volume).prod hg))).comp
      ((measurePreserving_prodAssoc volume volume volume).comp
        (preserving_shear.prod (MeasurePreserving.id volume))))

theorem preserving_fourOf : MeasurePreserving fourOf := preserving_two preserving_pair

theorem preserving_threeOf : MeasurePreserving threeOf := preserving_two preserving_one

/-- The change to outer momenta and inner momenta, in units of the mass `M`. -/
theorem integral_units {α : Type*} [MeasureSpace α] [SFinite (volume : Measure α)] {n : ℕ}
    {T : (E4 × E4) × α → Fin n → E4} (hT : MeasurePreserving T) {M : ℝ} (hM : 0 < M)
    {F : (Fin n → E4) → ℂ} (hF : Integrable F) :
    Integrable (fun k => ∫ x, F (M • T (k, x))) ∧
      ∫ ℓ, F ℓ = (M : ℂ) ^ (4 * n) * ∫ k, ∫ x, F (M • T (k, x)) := by
  have h1 : Integrable fun ℓ => F (M • ℓ) := hF.comp_smul hM.ne'
  have h2 : Integrable fun p => F (M • T p) := (hT.integrable_comp h1.1).2 h1
  refine ⟨h2.integral_prod_left, ?_⟩
  have h3 : ∫ p, F (M • T p) = ∫ ℓ, F (M • ℓ) := by
    rw [← hT.map_eq] at h1 ⊢
    exact (integral_map hT.measurable.aemeasurable h1.1).symm
  have d : Module.finrank ℝ (Fin n → E4) = 4 * n := by
    simp [Module.finrank_pi_fintype, mul_comm]
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  rw [← integral_prod _ h2]
  change _ = _ * ∫ p, F (M • T p)
  rw [h3, Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin n → E4)) F M (hR := hM.le),
    d, real_smul]
  push_cast
  field_simp

private theorem ae_outer : ∀ᵐ k : E4 × E4, k.1 ≠ 0 ∧ k.2 ≠ 0 := by
  have h0 : ∀ᵐ k : E4, k ≠ 0 := by simp [ae_iff]
  exact (Measure.quasiMeasurePreserving_fst.ae h0).and (Measure.quasiMeasurePreserving_snd.ae h0)

/-! ### The inner integral -/

private theorem integral_lineProj {α : Type*} [MeasureSpace α] (y μ Λ : ℝ) (k₁ k₃ : E4)
    (φ : α → ℂ)
    {R₀ : α → (Fin 3 → Fin 4) → Fin 4 → ℂ} {R' : α → SoftTensor}
    (h₀ : ∀ a u, Integrable fun x => φ x * R₀ x a u)
    (h₁ : ∀ a u ρ, Integrable fun x => φ x * R' x a u ρ) :
    ∫ x, φ x * lineProj y μ Λ k₁ k₃ (R₀ x) (R' x) =
      lineProj y μ Λ k₁ k₃ (fun a u => ∫ x, φ x * R₀ x a u)
        fun a u ρ => ∫ x, φ x * R' x a u ρ := by
  have e (x : α) : φ x * lineProj y μ Λ k₁ k₃ (R₀ x) (R' x) =
      lineProj y μ Λ k₁ k₃ (fun a u => φ x * R₀ x a u) fun a u ρ => φ x * R' x a u ρ := by
    simp only [lineProj, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => by ring
  rw [integral_congr_ae (.of_forall e)]
  simp only [lineProj]
  have i₁ : Integrable fun x => ∑ a, ∑ u, ∑ ρ, electronLine y k₁ k₃ a u ρ * (φ x * R' x a u ρ) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun u _ =>
      integrable_finsetSum _ fun ρ _ => (h₁ a u ρ).const_mul _
  have i₀ : Integrable fun x => ∑ a, ∑ u, φ x * R₀ x a u * openProj y μ Λ k₁ k₃ a u :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun u _ => (h₀ a u).mul_const _
  rw [integral_add ((i₁.const_mul _).const_mul _) i₀, integral_const_mul, integral_const_mul]
  congr 3
  · rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun u _ =>
      integrable_finsetSum _ fun ρ _ => (h₁ a u ρ).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun ρ _ => (h₁ a u ρ).const_mul _]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun ρ _ => (h₁ a u ρ).const_mul _]
    exact Finset.sum_congr rfl fun ρ _ => integral_const_mul _ _
  · rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun u _ => (h₀ a u).mul_const _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun u _ => (h₀ a u).mul_const _]
    exact Finset.sum_congr rfl fun u _ => integral_mul_const _ _

private theorem lineProj_zero (y μ Λ : ℝ) (c : ℂ) (W : E4 → E4 → SoftTensor) (k : E4 × E4) :
    lineProj y μ Λ k.1 k.2 (fun _ _ => 0) (fun a u ρ => c * W k.1 k.2 a u ρ) =
      c / (48 * y) * (photonsE μ Λ k.1 k.2 * contraction y W k) := by
  simp only [lineProj, contraction, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => by ring

/-! ### The sums over the graphs -/

section Graphs

variable {X : Params} {M : ℝ}

/-- **The 60 graphs with an inner photon**: the projection at rest, integrated over all loop
momenta. -/
theorem integral_chordB (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ) (hΛ : X.mγ ≤ X.Λ)
    (he : X.e ≠ 0) (hi : ∀ i c, Integrable fun ℓ : Fin 4 → E4 =>
      linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 ℓ))) :
    Integrable (fun k : E4 × E4 => (photonsE (X.mγ / M) (X.Λ / M) k.1 k.2 : ℂ) *
        contraction (X.m / M) (innerTensor (photonE (X.mγ / M) (X.Λ / M))) k) ∧
      ∑ i, ∑ c, ∫ ℓ : Fin 4 → E4,
        linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 ℓ)) =
        Mixed.norm 4 * (I * X.e ^ 9) * ((4 * Real.pi ^ 4 : ℝ) / (48 * (X.m / M : ℝ))) *
          ∫ k : E4 × E4, (photonsE (X.mγ / M) (X.Λ / M) k.1 k.2 : ℂ) *
            contraction (X.m / M) (innerTensor (photonE (X.mγ / M) (X.Λ / M))) k := by
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hφ : Damped (photonE (X.mγ / M) (X.Λ / M)) :=
    damped_photonE (div_pos hμ hM) (div_le_div_of_nonneg_right hΛ hM.le)
  obtain ⟨h1, h2⟩ := integral_units preserving_fourOf hM
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun c _ => hi i c)
  set C : ℂ := Mixed.norm 4 * (I * X.e ^ 9) * ((4 * Real.pi ^ 4 : ℝ) / (48 * (X.m / M : ℝ)))
  have hπ : ((4 * Real.pi ^ 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have key : ∀ᵐ k : E4 × E4, ∫ x : E4 × E4, ∑ i, ∑ c, linkProj X.m (hostKer (chordB i c) X M 0
      (shiftPt I 0 (M • fourOf (k, x)))) = ((M : ℂ) ^ 16)⁻¹ * (C *
        ((photonsE (X.mγ / M) (X.Λ / M) k.1 k.2 : ℂ) *
          contraction (X.m / M) (innerTensor (photonE (X.mγ / M) (X.Λ / M))) k)) := by
    filter_upwards [ae_outer] with k hk
    have e (x : E4 × E4) := sum_linkProj_chordB hM hm hμ (hμ.trans_le hΛ) hk.1 hk.2 x.1 x.2
    refine (integral_congr_ae (.of_forall e)).trans ?_
    have e0 := integral_lineProj (X.m / M) (X.mγ / M) (X.Λ / M) k.1 k.2
      (fun x : E4 × E4 => (photonE (X.mγ / M) (X.Λ / M) (sqE x.2) : ℂ))
      (R₀ := fun x a u => ∑ i : Fin 6, ∑ c : Fin 10, ∑ ν,
        restRing (chordB i c) ![k.1, k.2 - k.1, x.1, x.2] (endsFour a ν) u)
      (R' := fun x => chordRing k.1 k.2 x.1 x.2) ?_ ?_
    · rw [integral_const_mul, e0]
      simp only [endsFour, integral_restRing_chord hφ]
      have e1 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∫ x : E4 × E4,
          (photonE (X.mγ / M) (X.Λ / M) (sqE x.2) : ℂ) * chordRing k.1 k.2 x.1 x.2 a u ρ =
            ((4 * Real.pi ^ 4 : ℝ) : ℂ) *
              innerTensor (photonE (X.mγ / M) (X.Λ / M)) k.1 k.2 a u ρ := by
        rw [innerTensor, mul_inv_cancel_left₀ hπ]
      simp only [e1]
      rw [lineProj_zero]
      ring
    · intro a u
      simp only [Finset.mul_sum]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun ν _ => integrable_restRing_chord hφ i c k.1 k.2 _ u
    · exact fun a u ρ => integrable_chordRing
        (fun i c d u ρ => integrable_chord hφ i c k.1 k.2 d u ρ) a u ρ
  have hC : C ≠ 0 := by
    have h3 : ((48 * (X.m / M : ℝ) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (mul_ne_zero (by norm_num) (div_pos hm hM).ne')
    have h4 : (Mixed.norm 4 : ℂ) ≠ 0 :=
      inv_ne_zero (ofReal_ne_zero.2 (pow_ne_zero _ (by positivity)))
    push_cast at h3
    refine mul_ne_zero (mul_ne_zero h4 (mul_ne_zero I_ne_zero
      (pow_ne_zero _ (ofReal_ne_zero.2 he)))) (div_ne_zero hπ ?_)
    push_cast
    exact h3
  constructor
  · refine ((h1.congr key).const_mul (C⁻¹ * (M : ℂ) ^ 16)).congr (.of_forall fun k => ?_)
    field_simp
  · have h3 : ∑ i, ∑ c, ∫ ℓ : Fin 4 → E4,
        linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 ℓ)) =
        ∫ ℓ : Fin 4 → E4, ∑ i, ∑ c, linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 ℓ)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => hi i c]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun c _ => hi i c).symm
    rw [h3, h2, integral_congr_ae key, integral_const_mul, integral_const_mul,
      mul_inv_cancel_left₀ (pow_ne_zero _ hM')]

/-- **The 24 graphs with a mass insertion**: the projection at rest, integrated over all loop
momenta. -/
theorem integral_massB (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ) (hΛ : X.mγ ≤ X.Λ)
    (he : X.e ≠ 0) (hi : ∀ i v, Integrable fun ℓ : Fin 3 → E4 =>
      linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 ℓ))) :
    Integrable (fun k : E4 × E4 => (photonsE (X.mγ / M) (X.Λ / M) k.1 k.2 : ℂ) *
        contraction (X.m / M) massTensor k) ∧
      ∑ i, ∑ v, ∫ ℓ : Fin 3 → E4,
        linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 ℓ)) =
        Mixed.norm 3 * (I * X.e ^ 7) * (M : ℂ)⁻¹ *
          ((Real.pi ^ 2 : ℝ) / (48 * (X.m / M : ℝ))) *
          ∫ k : E4 × E4, (photonsE (X.mγ / M) (X.Λ / M) k.1 k.2 : ℂ) *
            contraction (X.m / M) massTensor k := by
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  obtain ⟨h1, h2⟩ := integral_units preserving_threeOf hM
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun v _ => hi i v)
  set C : ℂ := Mixed.norm 3 * (I * X.e ^ 7) * (M : ℂ)⁻¹ *
    ((Real.pi ^ 2 : ℝ) / (48 * (X.m / M : ℝ)))
  have hπ : ((Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have key : ∀ᵐ k : E4 × E4, ∫ x : E4, ∑ i, ∑ v, linkProj X.m (hostKer (massB i v) X M 0
      (shiftPt I 0 (M • threeOf (k, x)))) = ((M : ℂ) ^ 12)⁻¹ * (C *
        ((photonsE (X.mγ / M) (X.Λ / M) k.1 k.2 : ℂ) *
          contraction (X.m / M) massTensor k)) := by
    filter_upwards [ae_outer] with k hk
    have e (x : E4) := sum_linkProj_massB hM hm hμ (hμ.trans_le hΛ) hk.1 hk.2 x
    refine (integral_congr_ae (.of_forall e)).trans ?_
    have e0 := integral_lineProj (X.m / M) (X.mγ / M) (X.Λ / M) k.1 k.2 (fun _ : E4 => 1)
      (R₀ := fun x a u => ∑ i : Fin 6, ∑ v : Fin 4,
        restRing (massB i v) ![k.1, k.2 - k.1, x] (Fin.append a a) u)
      (R' := fun x => massRing k.1 k.2 x)
      (fun a u => by
        simp only [one_mul]
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun v _ =>
          integrable_restRing_mass i v k.1 k.2 _ u)
      (fun a u ρ => by
        simp only [one_mul, massRing]
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun v _ =>
          integrable_mass i v k.1 k.2 _ u ρ)
    simp only [one_mul] at e0
    rw [integral_const_mul, e0]
    simp only [integral_restRing_mass]
    have e1 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∫ x : E4, massRing k.1 k.2 x a u ρ =
        ((Real.pi ^ 2 : ℝ) : ℂ) * massTensor k.1 k.2 a u ρ := by
      rw [massTensor, mul_inv_cancel_left₀ hπ]
    simp only [e1]
    rw [lineProj_zero]
    simp only [C]
    field_simp
  have hC : C ≠ 0 := by
    have h3 : ((48 * (X.m / M : ℝ) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (mul_ne_zero (by norm_num) (div_pos hm hM).ne')
    have h4 : (Mixed.norm 3 : ℂ) ≠ 0 :=
      inv_ne_zero (ofReal_ne_zero.2 (pow_ne_zero _ (by positivity)))
    push_cast at h3
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (mul_ne_zero I_ne_zero
      (pow_ne_zero _ (ofReal_ne_zero.2 he)))) (inv_ne_zero hM')) (div_ne_zero hπ ?_)
    push_cast
    exact h3
  constructor
  · refine ((h1.congr key).const_mul (C⁻¹ * (M : ℂ) ^ 12)).congr (.of_forall fun k => ?_)
    field_simp
  · have h3 : ∑ i, ∑ v, ∫ ℓ : Fin 3 → E4,
        linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 ℓ)) =
        ∫ ℓ : Fin 3 → E4, ∑ i, ∑ v, linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 ℓ)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun v _ => hi i v]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun v _ => hi i v).symm
    rw [h3, h2, integral_congr_ae key, integral_const_mul, integral_const_mul,
      mul_inv_cancel_left₀ (pow_ne_zero _ hM')]

/-- **The graphs with a loop of one mass** give `setIVbFlavour`. The number `s` is the mass
counterterm minus the wave-function counterterm of the electron, and the constant in front of the
mass insertions is the vertex of the counterterm. -/
theorem flavour_value (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ) (hΛ : X.mγ ≤ X.Λ)
    (he : X.e ≠ 0) {s : ℝ} (hs : massShiftE (X.mγ / X.m) (X.Λ / X.m) = -(4 * Real.pi ^ 2 * s))
    (hc : ∀ i c, Integrable fun ℓ : Fin 4 → E4 =>
      linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 ℓ)))
    (hv : ∀ i v, Integrable fun ℓ : Fin 3 → E4 =>
      linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 ℓ))) :
    (∑ i, ∑ c, I ^ 4 * ∫ ℓ : Fin 4 → E4,
        linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 ℓ))) +
      (-I * (X.e ^ 2 * M) * s) * ∑ i, ∑ v, I ^ 3 * ∫ ℓ : Fin 3 → E4,
        linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 ℓ)) =
      -(I * X.e ^ 9 / (256 * Real.pi ^ 8)) * (setIVbFlavour X.m X.mγ X.Λ M : ℂ) := by
  obtain ⟨i1, e1⟩ := integral_chordB hM hm hμ hΛ he hc
  obtain ⟨i2, e2⟩ := integral_massB hM hm hμ hΛ he hv
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hm' : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set δ := massShiftE (X.mγ / X.m) (X.Λ / X.m)
  set y := X.m / M
  set μ := X.mγ / M
  set Λ := X.Λ / M
  have e (k : E4 × E4) : (photonsE μ Λ k.1 k.2 : ℂ) * contraction y (regTensor μ Λ δ) k =
      (photonsE μ Λ k.1 k.2 : ℂ) * contraction y (innerTensor (photonE μ Λ)) k +
        (δ : ℂ) * ((photonsE μ Λ k.1 k.2 : ℂ) * contraction y massTensor k) := by
    have h (a : Fin 3 → Fin 4) (u ρ : Fin 4) : regTensor μ Λ δ k.1 k.2 a u ρ =
        innerTensor (photonE μ Λ) k.1 k.2 a u ρ + (δ : ℂ) * massTensor k.1 k.2 a u ρ := rfl
    simp only [contraction, h, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => by ring
  have i3 : Integrable fun k : E4 × E4 =>
      (photonsE μ Λ k.1 k.2 : ℂ) * contraction y (regTensor μ Λ δ) k := by
    simp only [e]
    exact i1.add (i2.const_mul _)
  have e3 : (setIVbFlavour X.m X.mγ X.Λ M : ℂ) = -(1 / (3072 * Real.pi ^ 4 * y)) *
      ((∫ k : E4 × E4, (photonsE μ Λ k.1 k.2 : ℂ) * contraction y (innerTensor (photonE μ Λ)) k) +
        δ * ∫ k : E4 × E4, (photonsE μ Λ k.1 k.2 : ℂ) * contraction y massTensor k) := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    simp only [← e]
    have h : setIVbFlavour X.m X.mγ X.Λ M = -(1 / (3072 * Real.pi ^ 4 * y)) *
        ∫ k : E4 × E4, photonsE μ Λ k.1 k.2 * (contraction y (regTensor μ Λ δ) k).re := rfl
    rw [integral_contraction_re _ _ _ _ i3, h]
    push_cast
    rfl
  simp only [← Finset.mul_sum]
  rw [e1, e2, e3]
  generalize (∫ k : E4 × E4, (photonsE μ Λ k.1 k.2 : ℂ) *
    contraction y (innerTensor (photonE μ Λ)) k) = A
  generalize (∫ k : E4 × E4, (photonsE μ Λ k.1 k.2 : ℂ) * contraction y massTensor k) = B
  have hy : (y : ℂ) = X.m / M := by simp [y]
  rw [hs, hy, Mixed.norm, Mixed.norm, I_pow_four, I_pow_three]
  push_cast
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  linear_combination (12582912 * X.e ^ 9 * s * Real.pi ^ 2 * B : ℂ) * hI

end Graphs

/-! ### The sum over the masses -/

/-- **The value at fixed regulators.** If the projection of a vertex function is the sum over the
graphs of the integrals of the projected integrands, it is `setIVbValue`. -/
theorem setIVbValue_of_linkProj {X : Params} {D : Ct} (h : Physical X) (hd : lower X D)
    (hc : ∀ f i c, Integrable fun ℓ : Fin 4 → E4 =>
      linkProj X.m (hostKer (chordB i c) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ)))
    (hv : ∀ f i v, Integrable fun ℓ : Fin 3 → E4 =>
      linkProj X.m (hostKer (massB i v) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ)))
    {V : VertexFun}
    (hV : linkProj X.m V = (1 / I) * ∑ f, -((flavors X).coeff f : ℂ) *
      ((∑ i, ∑ c, I ^ 4 * ∫ ℓ : Fin 4 → E4,
          linkProj X.m (hostKer (chordB i c) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ))) +
        (-I * (X.e ^ 2 * (flavors X).mass f) * shiftZero D) *
          ∑ i, ∑ v, I ^ 3 * ∫ ℓ : Fin 3 → E4,
            linkProj X.m (hostKer (massB i v) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ)))) :
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m V / X.e) =
      (setIVbValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ) := by
  have hM (f : Fields) : 0 < (flavors X).mass f := mass_pos h.toRegulated f
  have hs := massShiftE_eq_shiftZero h hd
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e (f : Fields) := flavour_value (hM f) h.hm h.hγ h.hL.le h.he hs (hc f) (hv f)
  rw [hV]
  simp only [e]
  rw [setIVbValue, ← sum_flavors_ofReal_eq_pvValue h (setIVbFlavour X.m)]
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  field_simp

end QED.FourLoop.LoopB

end
