/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkMassWord
public import QED.FourLoop.LoopB.LinkRenTensor
public import QED.FourLoop.LoopB.LinkRouting
public import QED.FourLoop.SetFour.LoopJointShift
public import QED.FourLoop.LoopB.LinkTadpole

/-!
# Group IV(b): the function of the loop mass as one integral

* `renTensor_places`: the renormalized tensor of the closed loop as a sum over the places;
* `contr M k R`: a tensor contracted with the electron line, in units of the mass `M` of the loop;
* `loopValue_eq`: **`loopValue M` is the integral of `integrand 4 M`** over the four loop momenta,
  divided by `π ^ 8`, for `1 / 2 < M`. At `M = 1` this is the coefficient of the group.

The integral over the sixteen variables is done in the momenta `route E` for each of the three
arrangements, first over the momenta of the closed loop and of the inner photon, then over the
momenta of the outer photons. The mass insertion does not depend on the momentum of the inner
photon; the integral over this momentum is `integral_tadpole`.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace Matrix
open QED.TotalProof.Lbl hiding photonE
open QED.FourLoop.LoopB.Labels hiding Place momAt

namespace QED.FourLoop.LoopB.Link

open QED.FourLoop.Ring

/-! ### The tensor of the loop as a sum over the places -/

/-- The places of one arrangement. -/
noncomputable def armTensor (E : Fin 3) (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ∑ p ∈ plain, (placeVal k₁ k₃ a u ρ E p - placeVal k₁ k₃ a ρ u E p)

/-- The places with a mass insertion. -/
noncomputable def insTensor (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ∑ p ∈ massBase, (massVal k₁ k₃ a u ρ p.toPlace - massVal k₁ k₃ a ρ u p.toPlace)

private theorem integrable_classRing (E : Fin 3) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable fun x : E4 × E4 => photonE x.2 * classRing E 2 k₁ k₃ x.1 x.2 a u ρ := by
  simp only [classRing, Finset.mul_sum, mul_ite, mul_zero]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
    integrable_finsetSum _ fun p _ => ?_
  split_ifs
  · simp only [mul_left_comm (photonE _)]
    exact (integrable_place _ _ _).const_mul _
  · exact integrable_zero _ _ _

/-- **The renormalized tensor** as a sum over the places. -/
theorem renTensor_places (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    renTensor k₁ k₃ a u ρ = (4 * (Real.pi : ℂ) ^ 4)⁻¹ * ∑ E, armTensor E k₁ k₃ a u ρ +
      5 / 8 * (((Real.pi : ℂ) ^ 2)⁻¹ * insTensor k₁ k₃ a u ρ) := by
  have h : ∫ x : E4 × E4, (((sqE x.2)⁻¹ : ℝ) : ℂ) * Joint.subRing k₁ k₃ x.1 x.2 a u ρ =
      ∑ E, armTensor E k₁ k₃ a u ρ := by
    simp only [subRing_eq, Finset.mul_sum]
    refine (integral_finsetSum _ fun E _ => integrable_classRing E k₁ k₃ a u ρ).trans ?_
    exact Finset.sum_congr rfl fun E _ => integral_classRing_eq k₁ k₃ a u ρ E
  rw [Joint.renTensor_eq, h, massTensor, integral_massRing, Joint.massShift_eq]
  push_cast
  rfl

theorem renTensor_antisymm (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    renTensor k₁ k₃ a ρ u = -renTensor k₁ k₃ a u ρ := by
  simp only [renTensor_places, armTensor, insTensor, Finset.sum_sub_distrib]
  ring

/-! ### The contraction with the electron line -/

/-- A tensor contracted with the electron line and multiplied by the photons, in units of the mass
`M` of the loop. -/
noncomputable def contr (M : ℝ) (k : E4 × E4) (R : SoftTensor) : ℂ :=
  masslessPhotons k * (electronDen 1 (M • k.1) * electronDen 1 (M • k.2))⁻¹ *
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      wordTensor (castE (M • k.1)) (castE (M • k.2)) (restE 1) a u ρ * R a u ρ

private theorem contr_add (M : ℝ) (k : E4 × E4) (R S : SoftTensor) (c d : ℂ) :
    contr M k (fun a u ρ => c * R a u ρ + d * S a u ρ) = c * contr M k R + d * contr M k S := by
  simp only [contr, mul_add, Finset.sum_add_distrib, mul_left_comm _ c, mul_left_comm _ d,
    ← Finset.mul_sum]

private theorem contr_sum (M : ℝ) (k : E4 × E4) (R : Fin 3 → SoftTensor) :
    contr M k (fun a u ρ => ∑ E, R E a u ρ) = ∑ E, contr M k (R E) := by
  simp only [contr, sum_triple]
  rw [← Finset.mul_sum _ _ (_ * _)]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Finset.mul_sum _ _ (wordTensor _ _ _ _ _ _)]
  exact Finset.sum_comm

private theorem sqE_smul (c : ℝ) (v : E4) : sqE (c • v) = c ^ 2 * sqE v := by
  simp only [sqE, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem isTransverse_smul {k₁ k₃ : E4} {R : SoftTensor} (h : IsTransverse k₁ k₃ R) (M : ℝ) :
    IsTransverse (M • k₁) (M • k₃) R where
  first a u ρ := by
    simpa [mul_assoc, ← Finset.mul_sum] using Or.inr (h.first a u ρ)
  middle a u ρ := by
    have h1 := h.middle a u ρ
    have h2 (μ : Fin 4) : (((M • k₃ - M • k₁) μ : ℝ) : ℂ) = M * ((k₃ - k₁) μ : ℝ) := by
      simp [mul_sub]
    simp only [h2, mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  last a u ρ := by
    simpa [mul_assoc, ← Finset.mul_sum] using Or.inr (h.last a u ρ)

private theorem lineSum_units {M : ℝ} (hM : 0 < M) {k : E4 × E4} (h1 : sqE k.1 ≠ 0)
    (h2 : sqE (k.2 - k.1) ≠ 0) (h3 : sqE k.2 ≠ 0) :
    masslessPhotons k * lineSum M⁻¹ (renTensor k.1 k.2) k =
      (M : ℂ) ^ 2 * contr M k (renTensor k.1 k.2) := by
  have h0 {v : E4} (h : sqE v ≠ 0) : sqE (M • v) ≠ 0 := by
    rw [sqE_smul]
    exact mul_ne_zero (pow_ne_zero 2 hM.ne') h
  have h := sum_lineForm (M • k.1) (M • k.2) (h0 h1) (by rw [← smul_sub]; exact h0 h2) (h0 h3)
    (isTransverse_smul (transverse_renTensor k.1 k.2) M) (renTensor_antisymm k.1 k.2)
  simp only [lineSum, lineForm_units hM, mul_assoc, ← Finset.mul_sum, h, contr]
  ring

/-! ### The words in the momenta of the arrangement -/

private theorem real_line (E : Fin 3) (k x : E4 × E4) (i : Fin 5) :
    real (route E (k, x)) (line E i) = ringMom k.1 k.2 E x i := by
  fin_cases E <;> fin_cases i <;>
    simp [route, real, line, ringMom, outMom, Fin.sum_univ_four] <;> abel

private theorem real_smul (c : ℝ) (k : Fin 4 → E4) (v : Mom) :
    real (c • k) v = c • real k v := by
  simp only [real, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

private theorem units_line {M : ℝ} (hM : 0 < M) (E : Fin 3) (k x : E4 × E4) (v : Mom) :
    M⁻¹ • real (M • route E (k, x)) v = real (route E (k, x)) v := by
  rw [real_smul, inv_smul_smul₀ hM.ne']

private theorem momVal_photon (M : ℝ) (E : Fin 3) (k x : E4 × E4) :
    momVal (M • route E (k, x)) (photonMom E).1 = castE (M • k.1) ∧
      momVal (M • route E (k, x)) (photonMom E).2 = castE (M • k.2) := by
  have h : (photonMom E).1 4 = 0 ∧ (photonMom E).2 4 = 0 := by
    revert E
    decide
  obtain ⟨h1, h2, -, -⟩ := real_route E (k, x)
  rw [momVal_real _ h.1, momVal_real _ h.2, real_smul, real_smul, h1, h2]
  exact ⟨rfl, rfl⟩

private theorem massDen_route (M : ℝ) (E : Fin 3) (k x : E4 × E4) :
    massDen (M • route E (k, x)) = (M : ℂ) ^ 6 * ((masslessPhotons k : ℂ)⁻¹ *
      (electronDen 1 (M • k.1) * electronDen 1 (M • k.2))) := by
  have hs (v : E4) : sqE (-v) = sqE v := by simp [sqE]
  have hd (v w : E4) : sqE (v - w) = sqE (w - v) := by rw [← hs, neg_sub]
  have e0 : massDen (M • route E (k, x)) = sqE (M • k.1) * sqE (M • k.2 - M • k.1) *
      sqE (M • k.2) * (electronDen 1 (M • k.1) * electronDen 1 (M • k.2)) := by
    have h1 : massDen (M • route E (k, x)) = sqE (M • -k.1) * sqE (M • -k.1 - M • -k.2) *
        sqE (M • -k.2) * (electronDen 1 (-(M • -k.1)) * electronDen 1 (-(M • -k.2))) := by
      fin_cases E
      · rfl
      · rfl
      · change ((sqE (M • -k.2) : ℂ) * sqE (M • -k.2 - M • -k.1) * sqE (M • -k.1) *
          (electronDen 1 (-(M • -k.2)) * electronDen 1 (-(M • -k.1)))) = _
        rw [hd (M • -k.2)]
        ring
    have h2 : M • -k.1 - M • -k.2 = M • k.2 - M • k.1 := by
      rw [smul_neg, smul_neg]
      abel
    rw [h1, h2]
    simp only [smul_neg, neg_neg, hs]
  rw [e0, ← smul_sub, sqE_smul, sqE_smul, sqE_smul, masslessPhotons]
  push_cast
  rw [inv_inv]
  ring

private theorem place_units {M : ℝ} (hM : 0 < M) (E : Fin 3) (k x : E4 × E4) (m : Fin 5 → Fin 4)
    (p : Place) : subPlace m (fun j => M⁻¹ • real (M • route E (k, x)) (p.mom (line E) j))
      (M⁻¹ • real (M • route E (k, x)) (p.dir (line E))) p.code =
        subPlace m (p.mom (ringMom k.1 k.2 E x)) (p.dir (ringMom k.1 k.2 E x)) p.code := by
  have h1 : (fun j => M⁻¹ • real (M • route E (k, x)) (p.mom (line E) j)) =
      p.mom (ringMom k.1 k.2 E x) := by
    funext j
    rw [units_line hM, Place.mom, Place.mom]
    split_ifs <;> simp only [map_add, map_sub, real_line]
  have h2 : M⁻¹ • real (M • route E (k, x)) (p.dir (line E)) = p.dir (ringMom k.1 k.2 E x) := by
    rw [units_line hM, Place.dir, Place.dir]
    split_ifs <;> simp only [map_neg, map_sub, real_line]
  rw [h1, h2]

private theorem places_eq : places = plain ∪ plain.image fun p => { p with swap := true } := by
  decide +kernel

private theorem sum_places (F : Place → ℂ) :
    ∑ p ∈ places, F p = ∑ p ∈ plain, (F p + F { p with swap := true }) := by
  rw [places_eq, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
  · rintro ⟨a, b, c, d⟩ hp ⟨a', b', c', d'⟩ hq h
    simp only [plain, Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    simp_all
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
    simp [plain] at hp

/-- The places of the arrangement `E` at fixed momenta. -/
private noncomputable def armPlace (E : Fin 3) (k x : E4 × E4) : SoftTensor := fun a u ρ =>
  ∑ p ∈ plain,
    (photonE x.2 * subPlace (fun j => labIdx a u ρ (turnSite E (p.site j)))
      (p.mom (ringMom k.1 k.2 E x)) (p.dir (ringMom k.1 k.2 E x)) p.code -
    photonE x.2 * subPlace (fun j => labIdx a ρ u (turnSite E (p.site j)))
      (p.mom (ringMom k.1 k.2 E x)) (p.dir (ringMom k.1 k.2 E x)) p.code)

private theorem armSum_route {M : ℝ} (hM : 0 < M) (E : Fin 3) (k x : E4 × E4) :
    armSum E M (gramAt 0 2 (M • route E (k, x), 0)) =
      ((M : ℂ) ^ 15)⁻¹ * contr M k (armPlace E k x) := by
  have hl : (sqE ((M • route E (k, x)) 2) : ℂ) = (M : ℂ) ^ 2 * sqE x.2 := by
    have : (M • route E (k, x)) 2 = (-M) • x.2 := by fin_cases E <;> simp [route]
    rw [this, sqE_smul]
    push_cast
    ring
  have hp (p : Place) (hp : p ∈ plain) : p.swap = false := (Finset.mem_filter.1 hp).2
  have h1 : ∑ p ∈ places, p.sign *
      ∑ a, ∑ u, ∑ ρ, wordTensor (castE (M • k.1)) (castE (M • k.2)) (restE 1) a u ρ *
        subPlace (fun j => labIdx a u ρ (p.label E j)) (p.mom (ringMom k.1 k.2 E x))
          (p.dir (ringMom k.1 k.2 E x)) p.code =
      ∑ a, ∑ u, ∑ ρ, wordTensor (castE (M • k.1)) (castE (M • k.2)) (restE 1) a u ρ *
        ∑ p ∈ plain, (subPlace (fun j => labIdx a u ρ (turnSite E (p.site j)))
          (p.mom (ringMom k.1 k.2 E x)) (p.dir (ringMom k.1 k.2 E x)) p.code -
            subPlace (fun j => labIdx a ρ u (turnSite E (p.site j)))
              (p.mom (ringMom k.1 k.2 E x)) (p.dir (ringMom k.1 k.2 E x)) p.code) := by
    rw [sum_places]
    simp only [sum_triple, Finset.mul_sum _ _ (wordTensor _ _ _ _ _ _)]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun p h => ?_
    have h2 : (p.sign : ℂ) = 1 := by simp [Place.sign, hp p h]
    have h3 : ((Place.sign { p with swap := true } : ℤ) : ℂ) = -1 := by simp [Place.sign]
    rw [h2, h3, one_mul, neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_sub]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· - ·) ?_ ?_)
    · simp only [Place.label, hp p h, Bool.false_eq_true, ite_false]
    · simp only [← labIdx_swapSite t.1 t.2.1 t.2.2]
      rfl
  rw [armSum_eq _ hM]
  simp only [place_units hM, (momVal_photon M E k x).1, (momVal_photon M E k x).2]
  rw [h1, outerDen, massDen_route, hl, contr]
  simp only [armPlace, ← mul_sub, ← Finset.mul_sum, mul_left_comm _ (photonE x.2)]
  rw [photonE]
  push_cast
  have hc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [mul_inv, inv_inv]
  field_simp

/-- The places with a mass insertion at fixed momenta. -/
private noncomputable def insPlace (k : E4 × E4) (L : E4) : SoftTensor := fun a u ρ =>
  ∑ p ∈ massBase, (massAt (fun j => labIdx a u ρ (turnSite 0 (p.toPlace.site j)))
      (fun j => ringMom k.1 k.2 0 (L, 0) (p.toPlace.lineOf j)) -
    massAt (fun j => labIdx a ρ u (turnSite 0 (p.toPlace.site j)))
      fun j => ringMom k.1 k.2 0 (L, 0) (p.toPlace.lineOf j))

private theorem massArm_route {M : ℝ} (hM : 0 < M) (k x : E4 × E4) :
    massArm M (gramAt 0 2 (M • route 0 (k, x), 0)) = ((M : ℂ) ^ 18)⁻¹ *
      contr M k fun a u ρ => insPlace k x.1 a u ρ * (((sqE x.2 + 1 : ℝ) : ℂ) ^ 3)⁻¹ := by
  have hl : lineDen (M • route 0 (k, x)) M inner = (M : ℂ) ^ 2 * (sqE x.2 + 1 : ℝ) := by
    rw [lineDen, real_smul, (real_route 0 (k, x)).2.2.2, sqE_smul]
    push_cast
    ring
  have h1 (p : MassPlace) (j : Fin 5) : ringMom k.1 k.2 0 x (p.toPlace.lineOf j) =
      ringMom k.1 k.2 0 (x.1, 0) (p.toPlace.lineOf j) := by
    have : p.toPlace.lineOf j = 0 ∨ p.toPlace.lineOf j = 3 ∨ p.toPlace.lineOf j = 4 := by
      revert p j
      decide +kernel
    obtain h | h | h := this <;> rw [h] <;> simp [ringMom]
  rw [massArm_eq _ hM]
  simp only [units_line hM, real_line, h1, (momVal_photon M 0 k x).1, (momVal_photon M 0 k x).2]
  rw [massDen_route, hl, contr]
  simp only [insPlace, ← mul_assoc, ← Finset.sum_mul]
  have hc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [mul_inv, inv_inv, mul_pow]
  field_simp

/-! ### The integrals over the inner momenta -/

private theorem integral_contr {α : Type*} [MeasureSpace α] (M : ℝ) (k : E4 × E4)
    {R : α → SoftTensor} (h : ∀ a u ρ, Integrable fun x => R x a u ρ) :
    ∫ x, contr M k (R x) = contr M k fun a u ρ => ∫ x, R x a u ρ := by
  simp only [contr, sum_triple]
  rw [integral_const_mul, integral_finsetSum _ fun t _ => (h _ _ _).const_mul _]
  simp only [integral_const_mul]

private theorem integral_armSum_inner {M : ℝ} (hM : 0 < M) (E : Fin 3) (k : E4 × E4) :
    ∫ x : E4 × E4, armSum E M (gramAt 0 2 (M • route E (k, x), 0)) =
      ((M : ℂ) ^ 15)⁻¹ * contr M k (armTensor E k.1 k.2) := by
  have h (a : Fin 3 → Fin 4) (u ρ : Fin 4) (p : Place) (hp : p ∈ plain) :=
    integrable_placeVal k.1 k.2 a u ρ E p hp
  simp only [armSum_route hM]
  rw [integral_const_mul, integral_contr M k (R := armPlace E k) fun a u ρ =>
    integrable_finsetSum _ fun p hp => (h a u ρ p hp).sub (h a ρ u p hp)]
  congr 2
  funext a u ρ
  simp only [armPlace]
  refine (integral_finsetSum _ fun p hp => (h a u ρ p hp).sub (h a ρ u p hp)).trans ?_
  exact Finset.sum_congr rfl fun p hp => integral_sub (h a u ρ p hp) (h a ρ u p hp)

private theorem integral_massArm_inner {M : ℝ} (hM : 0 < M) (k : E4 × E4) :
    ∫ x : E4 × E4, massArm M (gramAt 0 2 (M • route 0 (k, x), 0)) =
      ((M : ℂ) ^ 18)⁻¹ * ((Real.pi : ℂ) ^ 2 / 2 * contr M k (insTensor k.1 k.2)) := by
  have h (a : Fin 3 → Fin 4) (u ρ : Fin 4) (p : MassPlace) :=
    integrable_massVal k.1 k.2 a u ρ p.toPlace
  have h1 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Integrable fun L => insPlace k L a u ρ :=
    integrable_finsetSum _ fun p _ => (h a u ρ p).sub (h a ρ u p)
  have h2 (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
      ∫ L, insPlace k L a u ρ = insTensor k.1 k.2 a u ρ := by
    simp only [insPlace]
    refine (integral_finsetSum _ fun p _ => (h a u ρ p).sub (h a ρ u p)).trans ?_
    exact Finset.sum_congr rfl fun p _ => integral_sub (h a u ρ p) (h a ρ u p)
  simp only [massArm_route hM]
  rw [integral_const_mul, integral_contr M k (R := fun x : E4 × E4 => fun a u ρ =>
    insPlace k x.1 a u ρ * (((sqE x.2 + 1 : ℝ) : ℂ) ^ 3)⁻¹) fun a u ρ =>
      (h1 a u ρ).mul_prod integrable_tadpole]
  congr 1
  have h3 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∫ x : E4 × E4, insPlace k x.1 a u ρ *
      (((sqE x.2 + 1 : ℝ) : ℂ) ^ 3)⁻¹ = (Real.pi : ℂ) ^ 2 / 2 * insTensor k.1 k.2 a u ρ := by
    have h4 := integral_prod_mul (μ := (volume : Measure E4)) (ν := (volume : Measure E4))
      (fun L => insPlace k L a u ρ) fun l => (((sqE l + 1 : ℝ) : ℂ) ^ 3)⁻¹
    rw [h2, integral_tadpole, mul_comm] at h4
    exact h4
  simp only [h3]
  have h5 := contr_add M k (insTensor k.1 k.2) 0 ((Real.pi : ℂ) ^ 2 / 2) 0
  simpa using h5

/-! ### The coefficient -/

/-- **The function of the loop mass as one integral** over the four loop momenta, divided by
`π ^ 8`. -/
theorem loopValue_eq {M : ℝ} (hM : 1 / 2 < M) : (loopValue M : ℂ) =
    (Real.pi ^ 8)⁻¹ * ∫ k : Fin 4 → Fin 4 → ℝ, integrand 4 M (gramAt 0 2 (k, 0)) := by
  have hM0 : 0 < M := by linarith
  have hc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA (E : Fin 3) := integral_route E hM0 (integrable_armSum hM E)
  have hB := integral_route 0 hM0 (integrable_massArm hM)
  simp only [integral_armSum_inner hM0] at hA
  simp only [integral_massArm_inner hM0] at hB
  have iA (E : Fin 3) : Integrable fun k : E4 × E4 => contr M k (armTensor E k.1 k.2) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (inv_ne_zero (pow_ne_zero 15 hc))) _).1 (hA E).1
  have iB : Integrable fun k : E4 × E4 => contr M k (insTensor k.1 k.2) := by
    have h := (integrable_const_mul_iff
      (isUnit_iff_ne_zero.2 (inv_ne_zero (pow_ne_zero 18 hc))) _).1 hB.1
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2
      (div_ne_zero (pow_ne_zero 2 hpi) two_ne_zero)) _).1 h
  have hR (k : E4 × E4) : contr M k (renTensor k.1 k.2) = (4 * (Real.pi : ℂ) ^ 4)⁻¹ *
      ∑ E, contr M k (armTensor E k.1 k.2) +
        5 / 8 * ((Real.pi : ℂ) ^ 2)⁻¹ * contr M k (insTensor k.1 k.2) := by
    rw [← contr_sum, ← contr_add]
    congr 1
    funext a u ρ
    rw [renTensor_places, mul_assoc]
  have hL : ∫ k : E4 × E4, masslessPhotons k * lineSum M⁻¹ (renTensor k.1 k.2) k =
      (M : ℂ) ^ 2 * ((4 * (Real.pi : ℂ) ^ 4)⁻¹ *
        ∑ E, (∫ k : E4 × E4, contr M k (armTensor E k.1 k.2)) +
          5 / 8 * ((Real.pi : ℂ) ^ 2)⁻¹ * ∫ k : E4 × E4, contr M k (insTensor k.1 k.2)) := by
    have h0 : ∀ᵐ k : E4 × E4, masslessPhotons k * lineSum M⁻¹ (renTensor k.1 k.2) k =
        (M : ℂ) ^ 2 * contr M k (renTensor k.1 k.2) := by
      filter_upwards [ae_axes] with k hk
      refine lineSum_units hM0 (sqE_pos hk.1).ne' ?_ (sqE_pos hk.2.1).ne'
      exact (sqE_pos hk.2.2).ne'
    rw [integral_congr_ae h0, integral_const_mul]
    simp only [hR]
    rw [integral_add ((integrable_finsetSum _ fun E _ => iA E).const_mul _) (iB.const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun E _ => iA E]
  rw [loopValue]
  push_cast
  rw [outerValue_renTensor (inv_pos.2 hM0), hL, integral_integrand hM, massCoef_four]
  simp only [(hA _).2, hB.2, integral_const_mul, ← Finset.mul_sum, factor]
  push_cast
  field_simp
  ring

end QED.FourLoop.LoopB.Link

end
