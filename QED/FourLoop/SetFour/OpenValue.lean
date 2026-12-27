/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenRest
public import QED.FourLoop.SetFour.OpenFubini
public import QED.FourLoop.SetFour.OpenInner
public import QED.FourLoop.SetFour.GraphRecombine
public import QED.FourLoop.SetFour.FlavourSum

/-!
# Group IV(c): from the graphs to the value at fixed regulators

* `integral_mixE_loop`: the integral over the momentum of the loop. The loop at zero transfer and
  its derivative in the outer momenta drop out after the sum over the masses;
* `integral_chordC`, `integral_plain`, `integral_massC`: the graphs integrated over all momenta;
* `setIVcValue_of_linkProj`: the projection of the limit is `setIVcValue`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Filter Topology
open QED.TotalProof.Lbl
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink (linkProj)
open QED.ChainProof.SetECtProj (shiftPt)
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.FourLoop.QuenchedLoop.Rows (massShift shiftZero)
open QED.FourLoop.Ring
open QED.FourLoop.LoopB (SoftTensor massAt photonsE photons)
open QED.FourLoop.LoopC (fourE fourSoft fourSlope integral_fourE_zero integral_sum_fourSoft
  integral_sum_fourSlope)

namespace QED.FourLoop.OpenPhoton

variable {X : Params}

/-! ### Finite sums and integrals -/

private theorem integral_three {α : Type*} [MeasureSpace α] {F : α → SoftTensor}
    (h : ∀ a u ρ, Integrable fun x => F x a u ρ) :
    Integrable (fun x => ∑ a, ∑ u, ∑ ρ, F x a u ρ) ∧
      ∫ x, ∑ a, ∑ u, ∑ ρ, F x a u ρ = ∑ a, ∑ u, ∑ ρ, ∫ x, F x a u ρ := by
  have h1 (a : Fin 3 → Fin 4) (u : Fin 4) : Integrable fun x => ∑ ρ, F x a u ρ :=
    integrable_finsetSum _ fun ρ _ => h a u ρ
  have h2 (a : Fin 3 → Fin 4) : Integrable fun x => ∑ u, ∑ ρ, F x a u ρ :=
    integrable_finsetSum _ fun u _ => h1 a u
  refine ⟨integrable_finsetSum _ fun a _ => h2 a, ?_⟩
  rw [integral_finsetSum _ fun a _ => h2 a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun u _ => h1 a u]
  exact Finset.sum_congr rfl fun u _ => integral_finsetSum _ fun ρ _ => h a u ρ

private theorem integral_pair {α : Type*} [MeasureSpace α] {F : α → (Fin 3 → Fin 4) → Fin 4 → ℂ}
    (h : ∀ a u, Integrable fun x => F x a u) :
    Integrable (fun x => ∑ a, ∑ u, F x a u) ∧
      ∫ x, ∑ a, ∑ u, F x a u = ∑ a, ∑ u, ∫ x, F x a u := by
  have h1 (a : Fin 3 → Fin 4) : Integrable fun x => ∑ u, F x a u :=
    integrable_finsetSum _ fun u _ => h a u
  refine ⟨integrable_finsetSum _ fun a _ => h1 a, ?_⟩
  rw [integral_finsetSum _ fun a _ => h1 a]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun u _ => h a u

/-- `mixE` of integrals. -/
private theorem integral_mixE {α : Type*} [MeasureSpace α] (φ : ℂ) (T : SoftTensor)
    (P : (Fin 3 → Fin 4) → Fin 4 → ℂ) {R' : α → SoftTensor}
    {R₀ : α → (Fin 3 → Fin 4) → Fin 4 → ℂ} (h' : ∀ a u ρ, Integrable fun x => R' x a u ρ)
    (h₀ : ∀ a u, Integrable fun x => R₀ x a u) :
    ∫ x, mixE φ T (R' x) (R₀ x) P =
      mixE φ T (fun a u ρ => ∫ x, R' x a u ρ) (fun a u => ∫ x, R₀ x a u) P := by
  obtain ⟨i1, e1⟩ := integral_three (F := fun x a u ρ => T a u ρ * R' x a u ρ)
    fun a u ρ => (h' a u ρ).const_mul _
  obtain ⟨i2, e2⟩ := integral_pair (F := fun x a u => R₀ x a u * P a u)
    fun a u => (h₀ a u).mul_const _
  simp only [mixE]
  rw [integral_add ((i1.const_mul _).const_mul _) i2, integral_const_mul, integral_const_mul, e1,
    e2]
  simp only [integral_const_mul, integral_mul_const]

/-- `mixE` of sums. -/
private theorem sum_mixE {κ : Type*} [Fintype κ] (φ : ℂ) (T : SoftTensor)
    (P : (Fin 3 → Fin 4) → Fin 4 → ℂ) (R' : κ → SoftTensor)
    (R₀ : κ → (Fin 3 → Fin 4) → Fin 4 → ℂ) :
    ∑ s, mixE φ T (R' s) (R₀ s) P =
      mixE φ T (fun a u ρ => ∑ s, R' s a u ρ) (fun a u => ∑ s, R₀ s a u) P := by
  simp only [mixE, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 3
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum ..).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul ..).symm

/-! ### The integral over the momentum of the loop -/

/-- The loop integrated over its momentum, summed over its masses, in units of the electron mass
and without the factor `π²`. -/
noncomputable def tensorM (X : Params) (k : E4 × E4) : SoftTensor := fun a u ρ =>
  ∑ f, ((flavors X).coeff f : ℂ) * ((((flavors X).mass f / X.m : ℝ) : ℂ)⁻¹ *
    loopTensor (((flavors X).mass f / X.m)⁻¹ • k.1) (((flavors X).mass f / X.m)⁻¹ • k.2) a u ρ)

/-- A line contracted with this loop and with the three photons. -/
noncomputable def pairM (X : Params) (T : E4 × E4 → SoftTensor) (k : E4 × E4) : ℂ :=
  (photons (X.mγ / X.m) (X.Λ / X.m) k : ℂ) * ∑ a, ∑ u, ∑ ρ, T k a u ρ * tensorM X k a u ρ

/-- **The integral over the momentum of the loop.** Only the derivative of the loop in the transfer
is left. The rate `r` with which the outer momenta move drops out. -/
theorem integral_mixE_loop (h : Regulated X) (r : ℝ) (k : E4 × E4) (T : SoftTensor)
    (P : (Fin 3 → Fin 4) → Fin 4 → ℂ) :
    ∫ L : E4, ∑ i, mixE (photonsE (X.mγ / X.m) (X.Λ / X.m) k.1 k.2) T (softM X r i k.1 k.2 L)
        (fun a u => loopM X r i k.1 k.2 L a u 0) P =
      (Real.pi : ℂ) ^ 2 / 48 * pairM X (fun _ => T) k := by
  have hM (f : Fields) : 0 < (flavors X).mass f / X.m := div_pos (mass_pos h f) h.hm
  have hc := coeff_zero h
  have e1 (L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∑ i, softM X r i k.1 k.2 L a u ρ =
      (∑ f, ((flavors X).coeff f : ℂ) *
        ∑ i, fourSoft i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ) +
      r * ∑ f, ((flavors X).coeff f : ℂ) *
        ∑ i, fourSlope i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ := by
    simp only [softM]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => by ring
  have e2 (L : E4) (a : Fin 3 → Fin 4) (u : Fin 4) : ∑ i, loopM X r i k.1 k.2 L a u 0 =
      ∑ f, ((flavors X).coeff f : ℂ) * ∑ i, fourE i ((flavors X).mass f / X.m)
        (massAt ((flavors X).mass f / X.m) 0) 0 (castE k.1) (castE k.2) (castE L) a u := by
    simp only [loopM, smul_zero, add_zero]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have s1 (a : Fin 3 → Fin 4) (u ρ : Fin 4) :=
    integral_sum_fourSoft (fun f => ((flavors X).coeff f : ℂ)) hM k.1 k.2 a u ρ
  have s2 (a : Fin 3 → Fin 4) (u ρ : Fin 4) := integral_sum_fourSlope hc hM k.1 k.2 a u ρ
  have s2' (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Integrable fun L : E4 =>
      ∑ f, ((flavors X).coeff f : ℂ) *
        ∑ i, fourSlope i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ :=
    integrable_finsetSum _ fun f _ =>
      (integrable_finsetSum _ fun i _ => (s2 a u ρ).1 i f).const_mul _
  have s3 (a : Fin 3 → Fin 4) (u : Fin 4) := integral_fourE_zero hc hM k.1 k.2 a u
  have s4 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Integrable fun L : E4 =>
      (∑ f, ((flavors X).coeff f : ℂ) *
        ∑ i, fourSoft i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ) +
      r * ∑ f, ((flavors X).coeff f : ℂ) *
        ∑ i, fourSlope i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ :=
    (s1 a u ρ).1.add ((s2' a u ρ).const_mul _)
  simp only [sum_mixE, e1, e2]
  rw [integral_mixE _ _ _ s4 fun a u => (s3 a u).1]
  have e3 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∫ L : E4, ((∑ f, ((flavors X).coeff f : ℂ) *
      ∑ i, fourSoft i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ) +
        r * ∑ f, ((flavors X).coeff f : ℂ) *
          ∑ i, fourSlope i ((flavors X).mass f / X.m) k.1 k.2 L a u ρ) =
      (Real.pi : ℂ) ^ 2 * tensorM X k a u ρ := by
    rw [integral_add (s1 a u ρ).1 ((s2' a u ρ).const_mul _), integral_const_mul, (s1 a u ρ).2,
      (s2 a u ρ).2, mul_zero, add_zero, tensorM]
  have hφ : photonsE (X.mγ / X.m) (X.Λ / X.m) k.1 k.2 = photons (X.mγ / X.m) (X.Λ / X.m) k := rfl
  simp only [e3, (s3 _ _).2]
  simp only [hφ, mixE, zero_mul, Finset.sum_const_zero, add_zero, pairM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => by ring

/-! ### The graphs, integrated over all momenta -/

private theorem ae_outer : ∀ᵐ k : E4 × E4, k.1 ≠ 0 ∧ k.2 ≠ 0 := by
  have h0 : ∀ᵐ k : E4, k ≠ 0 := by simp [ae_iff]
  exact (Measure.quasiMeasurePreserving_fst.ae h0).and (Measure.quasiMeasurePreserving_snd.ae h0)

private theorem ae_segment (k : E4 × E4) : ∀ᵐ l : E4, ∀ s, segment k.1 k.2 s ≠ l := by
  rw [ae_all_iff]
  intro s
  have : ({l : E4 | ¬ segment k.1 k.2 s ≠ l}) = {segment k.1 k.2 s} := by
    ext l; simp [eq_comm]
  rw [ae_iff, this, measure_singleton]

private theorem of_slice {J G : E4 × E4 → ℂ} {K : ℂ} (hK : K ≠ 0) (hJ : Integrable J)
    (h : ∀ᵐ k, J k = K * G k) : Integrable G ∧ ∫ k, J k = K * ∫ k, G k := by
  refine ⟨((hJ.congr h).const_mul K⁻¹).congr (.of_forall fun k => ?_), ?_⟩
  · exact inv_mul_cancel_left₀ hK _
  · rw [integral_congr_ae h, integral_const_mul]

private theorem norm_ne (n : ℕ) : (Mixed.norm n : ℂ) ≠ 0 :=
  inv_ne_zero (ofReal_ne_zero.2 (pow_ne_zero _ (by positivity)))

private theorem pi_ne : (Real.pi : ℂ) ^ 2 / 48 ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)) (by norm_num)

/-- **The graphs with the additional photon at one place**, integrated over all loop momenta. -/
theorem integral_chordC (h : Physical X) (r : ℝ) (c : Fin 8)
    (hi : ∀ i, Integrable fun ℓ : Fin 4 → E4 =>
      linkProj X.m (movedKer (chordC i c) X ![r, 0, 0, 0] (shiftPt I 0 ℓ))) :
    Integrable (pairM X fun k => chordReg (X.mγ / X.m) (X.Λ / X.m) (placeC c) k.1 k.2) ∧
      ∑ i, ∫ ℓ : Fin 4 → E4,
        linkProj X.m (movedKer (chordC i c) X ![r, 0, 0, 0] (shiftPt I 0 ℓ)) =
        -(Mixed.norm 4 * (I * X.e ^ 9)) * ((Real.pi : ℂ) ^ 2 / 48) * (4 * (Real.pi : ℂ) ^ 2) *
          ∫ k, pairM X (fun k => chordReg (X.mγ / X.m) (X.Λ / X.m) (placeC c) k.1 k.2) k := by
  have hr := h.toRegulated
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hμ : 0 < X.mγ / X.m := div_pos h.hγ h.hm
  have hΛ : X.mγ / X.m ≤ X.Λ / X.m := div_le_div_of_nonneg_right h.hL.le h.hm.le
  have hp : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero))
  have hcm : placeC c ∈ chords := by
    rw [chords_eq_places]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  obtain ⟨h1, h2⟩ := iterated_four h.hm (integrable_finsetSum Finset.univ fun i _ => hi i)
  set K : ℂ := -(Mixed.norm 4 * (I * X.e ^ 9) * ((X.m : ℂ) ^ 16)⁻¹) with hK
  have hK0 : K * ((Real.pi : ℂ) ^ 2 / 48) * (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (norm_ne 4)
      (mul_ne_zero I_ne_zero (pow_ne_zero _ he))) (inv_ne_zero (pow_ne_zero _ hm)))) pi_ne) hp
  have key : ∀ᵐ k : E4 × E4, (∫ l : E4, ∫ L : E4, ∑ i, linkProj X.m (movedKer (chordC i c) X
      ![r, 0, 0, 0] (shiftPt I 0 (X.m • ![k.1, k.2 - k.1, L, l])))) =
        K * ((Real.pi : ℂ) ^ 2 / 48) * (4 * (Real.pi : ℂ) ^ 2) *
          pairM X (fun k => chordReg (X.mγ / X.m) (X.Λ / X.m) (placeC c) k.1 k.2) k := by
    filter_upwards [ae_outer] with k hk
    let W (l : E4) : SoftTensor := fun a u ρ =>
      ∑ ν, lineWord (dressed (segment k.1 k.2) l ν (placeC c).1 (placeC c).2) a u ρ
    have e1 : ∀ᵐ l : E4, (∫ L : E4, ∑ i, linkProj X.m (movedKer (chordC i c) X
        ![r, 0, 0, 0] (shiftPt I 0 (X.m • ![k.1, k.2 - k.1, L, l])))) =
          K * ((Real.pi : ℂ) ^ 2 / 48) * ((photons (X.mγ / X.m) (X.Λ / X.m) k : ℂ) *
            ∑ a, ∑ u, ∑ ρ, (photonE (X.mγ / X.m) (X.Λ / X.m) (sqE (-l)) : ℂ) * W (-l) a u ρ *
              tensorM X k a u ρ) := by
      filter_upwards [ae_segment k] with l hl
      have e (L : E4) := Finset.sum_congr rfl fun (i : Fin 6) (_ : i ∈ Finset.univ) =>
        linkProj_chordC hr r i c hk.1 hk.2 hl L
      simp only [e, ← Finset.mul_sum]
      rw [integral_const_mul, integral_mixE_loop hr r k, pairM]
      have hs : sqE (-l) = sqE l := by simp [sqE]
      simp only [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => ?_
      simp only [W, ← hK]
      ring
    rw [integral_congr_ae e1, integral_const_mul, integral_const_mul]
    have i1 (a : Fin 3 → Fin 4) (u ρ : Fin 4) :=
      (integral_chordLine hμ hΛ hk.1 hk.2 hcm a u ρ).1
    have e2 := (integral_three (F := fun l a u ρ =>
      (photonE (X.mγ / X.m) (X.Λ / X.m) (sqE (-l)) : ℂ) * W (-l) a u ρ * tensorM X k a u ρ)
        fun a u ρ => ((i1 a u ρ).comp_neg).mul_const _).2
    rw [e2]
    have e3 (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
        ∫ l : E4, (photonE (X.mγ / X.m) (X.Λ / X.m) (sqE (-l)) : ℂ) * W (-l) a u ρ *
          tensorM X k a u ρ = 4 * (Real.pi : ℂ) ^ 2 *
            (chordReg (X.mγ / X.m) (X.Λ / X.m) (placeC c) k.1 k.2 a u ρ * tensorM X k a u ρ) := by
      rw [integral_mul_const, integral_neg_eq_self fun l : E4 =>
        (photonE (X.mγ / X.m) (X.Λ / X.m) (sqE l) : ℂ) * W l a u ρ, chordReg, ← mul_assoc,
        mul_inv_cancel_left₀ hp]
    simp only [e3, pairM, ← Finset.mul_sum]
    ring
  obtain ⟨g1, g2⟩ := of_slice hK0 h1 key
  refine ⟨g1, ?_⟩
  rw [← integral_finsetSum _ fun i _ => hi i, h2, g2, hK]
  field_simp

/-- **The graph without additional photon**, integrated over all loop momenta. -/
theorem integral_plain (h : Physical X)
    (hi : ∀ i, Integrable fun ℓ : Fin 3 → E4 =>
      linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ))) :
    Integrable (pairM X fun k => electronLine 1 k.1 k.2) ∧
      ∑ i, ∫ ℓ : Fin 3 → E4, linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ)) =
        -(Mixed.norm 3 * (-(X.e : ℂ) ^ 7)) * ((Real.pi : ℂ) ^ 2 / 48) *
          ∫ k, pairM X (fun k => electronLine 1 k.1 k.2) k := by
  have hr := h.toRegulated
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  obtain ⟨h1, h2⟩ := iterated_three h.hm (integrable_finsetSum Finset.univ fun i _ => hi i)
  set K : ℂ := -(Mixed.norm 3 * (-(X.e : ℂ) ^ 7) * ((X.m : ℂ) ^ 12)⁻¹) with hK
  have hK0 : K * ((Real.pi : ℂ) ^ 2 / 48) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (norm_ne 3)
      (neg_ne_zero.2 (pow_ne_zero _ he))) (inv_ne_zero (pow_ne_zero _ hm)))) pi_ne
  have key : ∀ᵐ k : E4 × E4, (∫ L : E4, ∑ i, linkProj X.m (movedKer (plain i) X 0
      (shiftPt I 0 (X.m • ![k.1, k.2 - k.1, L])))) =
        K * ((Real.pi : ℂ) ^ 2 / 48) * pairM X (fun k => electronLine 1 k.1 k.2) k := by
    filter_upwards [ae_outer] with k hk
    have e (L : E4) := Finset.sum_congr rfl fun (i : Fin 6) (_ : i ∈ Finset.univ) =>
      linkProj_plain hr i hk.1 hk.2 L
    simp only [e, ← Finset.mul_sum]
    rw [integral_const_mul, integral_mixE_loop hr 0 k, ← mul_assoc]
    simp only [pairM, ← hK]
  obtain ⟨g1, g2⟩ := of_slice hK0 h1 key
  refine ⟨g1, ?_⟩
  rw [← integral_finsetSum _ fun i _ => hi i, h2, g2, hK]
  field_simp

/-- **The graphs with a mass insertion on one segment**, integrated over all loop momenta. -/
theorem integral_massC (h : Physical X) (r : ℝ) (v : Fin 2)
    (hi : ∀ i, Integrable fun ℓ : Fin 3 → E4 =>
      linkProj X.m (movedKer (massC i v) X ![r, 0, 0] (shiftPt I 0 ℓ))) :
    Integrable (pairM X fun k =>
        restLine (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k.1 k.2) ∧
      ∑ i, ∫ ℓ : Fin 3 → E4,
        linkProj X.m (movedKer (massC i v) X ![r, 0, 0] (shiftPt I 0 ℓ)) =
        -(Mixed.norm 3 * (I * X.e ^ 7)) * (X.m : ℂ)⁻¹ * ((Real.pi : ℂ) ^ 2 / 48) *
          ∫ k, pairM X (fun k =>
            restLine (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k.1 k.2) k := by
  have hr := h.toRegulated
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  obtain ⟨h1, h2⟩ := iterated_three h.hm (integrable_finsetSum Finset.univ fun i _ => hi i)
  set K : ℂ := -(Mixed.norm 3 * (I * X.e ^ 7) * ((X.m : ℂ) ^ 13)⁻¹) with hK
  have hK0 : K * ((Real.pi : ℂ) ^ 2 / 48) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (norm_ne 3)
      (mul_ne_zero I_ne_zero (pow_ne_zero _ he))) (inv_ne_zero (pow_ne_zero _ hm)))) pi_ne
  have key : ∀ᵐ k : E4 × E4, (∫ L : E4, ∑ i, linkProj X.m (movedKer (massC i v) X
      ![r, 0, 0] (shiftPt I 0 (X.m • ![k.1, k.2 - k.1, L])))) =
        K * ((Real.pi : ℂ) ^ 2 / 48) * pairM X (fun k =>
          restLine (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k.1 k.2) k := by
    filter_upwards [ae_outer] with k hk
    have e (L : E4) := Finset.sum_congr rfl fun (i : Fin 6) (_ : i ∈ Finset.univ) =>
      linkProj_massC hr r i v hk.1 hk.2 L
    simp only [e, ← Finset.mul_sum]
    rw [integral_const_mul, integral_mixE_loop hr r k, ← mul_assoc]
    simp only [pairM, ← hK]
  obtain ⟨g1, g2⟩ := of_slice hK0 h1 key
  refine ⟨g1, ?_⟩
  rw [← integral_finsetSum _ fun i _ => hi i, h2, g2, hK]
  field_simp

/-! ### The value at fixed regulators -/

private theorem pairM_sum {κ : Type*} (S : Finset κ) (T : κ → E4 × E4 → SoftTensor)
    (k : E4 × E4) :
    ∑ s ∈ S, pairM X (T s) k = pairM X (fun k a u ρ => ∑ s ∈ S, T s k a u ρ) k := by
  simp only [pairM, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- The sum over the masses of the loop. -/
private theorem integral_lineReg (h : Physical X) :
    -(1 / (3072 * (Real.pi : ℂ) ^ 4)) *
        ∫ k, pairM X (fun k => lineReg (X.mγ / X.m) (X.Λ / X.m) k.1 k.2) k =
      (setIVcValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ) := by
  have hμ : 0 < X.mγ / X.m := div_pos h.hγ h.hm
  have hΛ : X.mγ / X.m ≤ X.Λ / X.m := div_le_div_of_nonneg_right h.hL.le h.hm.le
  have hM (f : Fields) : 1 ≤ (flavors X).mass f / X.m := by
    refine (one_le_div h.hm).2 ?_
    rcases f with f | ⟨f, -⟩
    · fin_cases f
      exacts [le_rfl, h.h₁.le, h.h₂.le]
    · exact f.elim0
  have hv (f : Fields) := valueReg_eq_lineReg hμ hΛ (hM f)
  have e (k : E4 × E4) : pairM X (fun k => lineReg (X.mγ / X.m) (X.Λ / X.m) k.1 k.2) k =
      ∑ f, ((flavors X).coeff f : ℂ) * (((flavors X).mass f / X.m : ℝ) : ℂ)⁻¹ *
        ((photons (X.mγ / X.m) (X.Λ / X.m) k : ℂ) *
          contractReg (X.mγ / X.m) (X.Λ / X.m) ((flavors X).mass f / X.m) k) := by
    simp only [pairM, contractReg, tensorM, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun f _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun f _ => (hv f).1.const_mul _, setIVcValue,
    ← sum_flavors_ofReal_eq_pvValue h fun μ Λ M => valueReg (μ / X.m) (Λ / X.m) (M / X.m),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_const_mul, (hv f).2]
  have h0 : (((flavors X).mass f / X.m : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (zero_lt_one.trans_le (hM f)).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize (((flavors X).mass f / X.m : ℝ) : ℂ) = y at h0 ⊢
  field_simp

/-- **The value at fixed regulators.** The projection of the limit of the amplitude of IV(c) is
`setIVcValue`. -/
theorem setIVcValue_of_linkProj {D : Ct} (h : Physical X) (hd : OrderNine.lower X D)
    {V : VertexFun} (hV : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVc X D p' p ε) x.1 x.2 (V x.1 x.2)) :
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m V / X.e) =
      (setIVcValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ) := by
  obtain ⟨hc, hp, hv, e⟩ := linkProj_IVc_graphs h.toRegulated hd hV
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have c1 (c : Fin 8) := integral_chordC h (1 / 2) c fun i => hc i c
  have c2 := integral_plain h hp
  have c3 (v : Fin 2) := integral_massC h (1 / 2) v fun i => hv i v
  set A := ∫ k, pairM X (fun k a u ρ => ∑ c ∈ chords,
    chordReg (X.mγ / X.m) (X.Λ / X.m) c k.1 k.2 a u ρ) k with hA
  set B := ∫ k, pairM X (fun k => electronLine 1 k.1 k.2) k with hB
  set C := ∫ k, pairM X (fun k => massLine k.1 k.2) k with hC
  have a1 (k : E4 × E4) : ∑ c, pairM X (fun k =>
      chordReg (X.mγ / X.m) (X.Λ / X.m) (placeC c) k.1 k.2) k = pairM X (fun k a u ρ =>
        ∑ c ∈ chords, chordReg (X.mγ / X.m) (X.Λ / X.m) c k.1 k.2 a u ρ) k := by
    rw [sum_placeC fun c => pairM X (fun k => chordReg (X.mγ / X.m) (X.Λ / X.m) c k.1 k.2) k,
      pairM_sum]
  have a2 (k : E4 × E4) : ∑ v, pairM X (fun k =>
      restLine (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k.1 k.2) k =
        pairM X (fun k => massLine k.1 k.2) k := by
    rw [pairM_sum]
    refine congrArg (pairM X · k)
      (funext fun k => funext fun a => funext fun u => funext fun ρ => ?_)
    exact trace_massE k.1 k.2 a u ρ
  have i1 := integrable_finsetSum Finset.univ fun c _ => (c1 c).1
  have i3 := integrable_finsetSum Finset.univ fun v _ => (c3 v).1
  simp only [a1] at i1
  simp only [a2] at i3
  have s1 : ∑ i, ∑ c, ∫ ℓ : Fin 4 → E4, linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0]
      (shiftPt I 0 ℓ)) = -(Mixed.norm 4 * (I * X.e ^ 9)) * ((Real.pi : ℂ) ^ 2 / 48) *
        (4 * (Real.pi : ℂ) ^ 2) * A := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => (c1 c).2, ← Finset.mul_sum,
      ← integral_finsetSum _ fun c _ => (c1 c).1]
    simp only [a1, hA]
  have s3 : ∑ i, ∑ v, ∫ ℓ : Fin 3 → E4, linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0]
      (shiftPt I 0 ℓ)) = -(Mixed.norm 3 * (I * X.e ^ 7)) * (X.m : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ 2 / 48) * C := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => (c3 v).2, ← Finset.mul_sum,
      ← integral_finsetSum _ fun v _ => (c3 v).1]
    simp only [a2, hC]
  have j : ∫ k, pairM X (fun k => lineReg (X.mγ / X.m) (X.Λ / X.m) k.1 k.2) k =
      A + waveReg (X.mγ / X.m) (X.Λ / X.m) * B - massReg (X.mγ / X.m) (X.Λ / X.m) * C := by
    have e1 (k : E4 × E4) : pairM X (fun k => lineReg (X.mγ / X.m) (X.Λ / X.m) k.1 k.2) k =
        pairM X (fun k a u ρ =>
          ∑ c ∈ chords, chordReg (X.mγ / X.m) (X.Λ / X.m) c k.1 k.2 a u ρ) k +
        waveReg (X.mγ / X.m) (X.Λ / X.m) * pairM X (fun k => electronLine 1 k.1 k.2) k -
        massReg (X.mγ / X.m) (X.Λ / X.m) * pairM X (fun k => massLine k.1 k.2) k := by
      simp only [pairM, lineReg, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => ?_
      ring
    have i12 : Integrable fun k => pairM X (fun k a u ρ =>
        ∑ c ∈ chords, chordReg (X.mγ / X.m) (X.Λ / X.m) c k.1 k.2 a u ρ) k +
          waveReg (X.mγ / X.m) (X.Λ / X.m) * pairM X (fun k => electronLine 1 k.1 k.2) k :=
      i1.add (c2.1.const_mul _)
    simp only [e1]
    rw [integral_sub i12 (i3.const_mul _),
      integral_add i1 (c2.1.const_mul _), integral_const_mul, integral_const_mul]
  have w1 : waveC X D = (X.e : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) *
      waveReg (X.mγ / X.m) (X.Λ / X.m) := by
    rw [waveC, waveReg_level h hd]; push_cast; ring
  have w2 : (X.e : ℂ) ^ 2 * massShift D = (X.e : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) *
      massReg (X.mγ / X.m) (X.Λ / X.m) := by
    have := congrArg ofReal (massReg_level h hd)
    push_cast at this
    exact this
  rw [← integral_lineReg h, j, e]
  simp only [← Finset.mul_sum]
  rw [s1, c2.2, s3, w1]
  have w3 : massShift D * (-I * ((X.e ^ 2 * X.m : ℝ) : ℂ)) =
      -I * X.m * ((X.e : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) *
        massReg (X.mγ / X.m) (X.Λ / X.m)) := by
    rw [← w2]; push_cast; ring
  rw [w3, Mixed.norm, Mixed.norm, I_pow_four, I_pow_three]
  push_cast
  generalize (waveReg (X.mγ / X.m) (X.Λ / X.m) : ℂ) = w
  generalize (massReg (X.mγ / X.m) (X.Λ / X.m) : ℂ) = s
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  ring_nf
  simp only [hI]
  ring

end QED.FourLoop.OpenPhoton

end
