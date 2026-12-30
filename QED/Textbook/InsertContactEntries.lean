/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactContour
public import QED.Textbook.InsertContactCarried

/-!
# Transporting the factors of the contact graph
-/

@[expose] public section

open Equiv Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.ChainProof.RepsIntBB QED.TwoLoop.Bridge QED.PowerCounting.Frame
open QED.Integration.ThreeLoop QED.ChainProof.SetALinkV
open scoped Classical Matrix

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable (v : Fin N) (hv : κ v = .fermionCt) (C : Contraction nf na κ)

/-- The Lorentz labels after replacement are the original labels and
one additional Lorentz component at the contact vertex. -/
def contactLorentz : ((Wick.PhotonSlot κ → Fin 4) × Fin 4) ≃
    (Wick.PhotonSlot (contactKinds κ v) → Fin 4) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique Unit (Fin 4)).symm).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr (contactPhoton v hv) (Equiv.refl _)))

/-- Every old photon retains its assigned Lorentz component. -/
@[simp] theorem contactLorentz_old (l : Wick.PhotonSlot κ → Fin 4) (ν : Fin 4)
    (s : Wick.PhotonSlot κ) :
    contactLorentz v hv (l, ν) (contactOldPhoton v hv s) = l s := by
  change (Sum.elim l (fun _ : Unit => ν)) ((contactPhoton v hv).symm
    ((contactPhoton v hv) (.inl s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The new Lorentz component belongs to the photon slot at the marked vertex. -/
@[simp] theorem contactLorentz_new (l : Wick.PhotonSlot κ → Fin 4) (ν : Fin 4) :
    contactLorentz v hv (l, ν) (contactNewPhoton κ v) = ν := by
  change (Sum.elim l (fun _ : Unit => ν)) ((contactPhoton v hv).symm
    ((contactPhoton v hv) (.inr ()))) = _
  rw [Equiv.symm_apply_apply]
  rfl

include hv in
/-- An old photon lies at a vertex distinct from the replaced kinetic counterterm. -/
theorem contactOldPhoton_ne (s : Wick.PhotonSlot κ) : s.1 ≠ v := by
  intro h
  have hs := s.2.isLt
  simp [h, hv, Wick.VertexKind.photonSlots] at hs

private theorem photon_injective : Function.Injective (contactOldPhoton v hv) := fun _ _ h =>
  Sum.inl.inj ((contactPhoton v hv).injective h)

variable (p : Fin nf → Vec) (q : Fin na → Vec)

private theorem contactPsi (w : Line C → CVec) (t : Wick.FermionVertex κ) :
    psiComplex (contactGraph v hv C) p (w ∘ (contactLine v hv C).symm) (contactFermion v hv t) =
      psiComplex C p w t := by
  have h := contactGraph_spin v hv C (.inr t)
  rw [contactSpin_internal] at h
  cases he : C.1.1 (.inr t) with
  | inl i =>
    rw [he, contactSpin_external] at h
    unfold psiComplex
    split <;> split
    · rename_i j hj k hk
      rw [Sum.inl.inj (hj.symm.trans h), Sum.inl.inj (hk.symm.trans he)]
    · rename_i j hj k hk
      rw [he] at hk
      contradiction
    · rename_i j hj k hk
      rw [h] at hj
      contradiction
    · rename_i j hj k hk
      rw [he] at hk
      contradiction
  | inr s =>
    rw [he, contactSpin_internal] at h
    unfold psiComplex
    split <;> split
    · rename_i j hj k hk
      rw [he] at hk
      contradiction
    · rename_i j hj k hk
      rw [h] at hj
      contradiction
    · rename_i j hj k hk
      rw [he] at hk
      contradiction
    · let f : FermionLine C := ⟨t, by simp [he]⟩
      change w ((contactLine v hv C).symm ((contactLine v hv C) (.inl f))) = w (.inl f)
      rw [Equiv.symm_apply_apply]

/-- The momentum of an original photon slot is unchanged for every assignment
of the internal line momenta, with zero momentum on the added photon. -/
theorem contactPhotonMomentum (k : Line C → Vec) (s : Wick.PhotonSlot κ) :
    photonMomentum₂ (contactGraph v hv C) (Fin.snoc q 0) (k ∘ (contactLine v hv C).symm)
      (contactOldPhoton v hv s) =
      photonMomentum₂ C q k s := by
  unfold photonMomentum₂
  rw [Fin.sum_univ_castSucc, ← Equiv.sum_comp (contactPhotonLine v hv C)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_self, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h := contactGraph_light v hv C (.inl i)
    rw [contactLight_external] at h
    rw [h, ← contactLight_internal v hv (na := na) s]
    simp only [(contactLight v hv na).injective.eq_iff, Sum.inl.injEq]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [contactPhotonLine_val, contactPhotonLine_head, (photon_injective v hv).eq_iff]
    have he : (k ∘ (contactLine v hv C).symm) (.inr (contactPhotonLine v hv C u)) = k (.inr u) :=
      congrArg k ((contactLine v hv C).symm_apply_apply (.inr u))
    rw [he]

variable (P : Params) {F : Type} (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (g : Grading κ) (α β : Wick.FermionVertex κ → Fin 4)
variable (l : Wick.PhotonSlot κ → Fin 4) (ν : Fin 4)

private theorem contactVertex_other (u : Fin N) (hu : u ≠ v) (f : F) (m : ℝ)
    (p₀ : Wick.FermionVertex κ → Vec) (q₀ : Wick.PhotonSlot κ → Vec)
    (q₁ : Wick.PhotonSlot (contactKinds κ v) → Vec)
    (hq : ∀ s, q₁ (contactOldPhoton v hv s) = q₀ s) :
    vertex P D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) f m u
        (p₀ ∘ (contactFermion v hv).symm) q₁ =
      vertex P D g α β l f m u p₀ q₀ := by
  have he : contactKinds κ v u = κ u := Function.update_of_ne hu _ _
  unfold vertex
  dsimp only
  rw [contactGrade_level v g u hu]
  unfold Wick.vertexFactor
  split <;> split
  all_goals rename_i h₁ h₂
  all_goals try (exfalso; have hh := h₁.symm.trans (he.trans h₂); contradiction)
  · have hf : (⟨u, by simp [h₁]⟩ : Wick.FermionVertex (contactKinds κ v)) =
        (contactFermion v hv) ⟨u, by simp [h₂]⟩ := rfl
    have hp : (⟨u, ⟨0, by simp [h₁, Wick.VertexKind.photonSlots]⟩⟩ :
        Wick.PhotonSlot (contactKinds κ v)) = (contactOldPhoton v hv)
        ⟨u, ⟨0, by simp [h₂, Wick.VertexKind.photonSlots]⟩⟩ := rfl
    simp only [hf, hp, Function.comp_apply, Equiv.symm_apply_apply, contactLorentz_old]
  · have hf : (⟨u, by simp [h₁]⟩ : Wick.FermionVertex (contactKinds κ v)) =
        (contactFermion v hv) ⟨u, by simp [h₂]⟩ := rfl
    have hp : (⟨u, ⟨0, by simp [h₁, Wick.VertexKind.photonSlots]⟩⟩ :
        Wick.PhotonSlot (contactKinds κ v)) = (contactOldPhoton v hv)
        ⟨u, ⟨0, by simp [h₂, Wick.VertexKind.photonSlots]⟩⟩ := rfl
    simp only [hf, hp, Function.comp_apply, Equiv.symm_apply_apply, contactLorentz_old]
  · have hf : (⟨u, by simp [h₁]⟩ : Wick.FermionVertex (contactKinds κ v)) =
        (contactFermion v hv) ⟨u, by simp [h₂]⟩ := rfl
    simp only [hf, Function.comp_apply, Equiv.symm_apply_apply]
  · have hp : (⟨u, ⟨0, by simp [h₁, Wick.VertexKind.photonSlots]⟩⟩ :
        Wick.PhotonSlot (contactKinds κ v)) = (contactOldPhoton v hv)
        ⟨u, ⟨0, by simp [h₂, Wick.VertexKind.photonSlots]⟩⟩ := rfl
    have hp' : (⟨u, ⟨1, by simp [h₁, Wick.VertexKind.photonSlots]⟩⟩ :
        Wick.PhotonSlot (contactKinds κ v)) = (contactOldPhoton v hv)
        ⟨u, ⟨1, by simp [h₂, Wick.VertexKind.photonSlots]⟩⟩ := rfl
    simp only [hp, hp', contactLorentz_old, hq]

/-- A light vertex at an original photon slot retains its factor. -/
theorem contactLightVertex (s : Wick.PhotonSlot κ) (k : Vec) :
    lightVertex P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (contactOldPhoton v hv s) k =
      lightVertex P Φ D g α β l s k := by
  have hn := contactOldPhoton_ne v hv s
  have he : contactKinds κ v s.1 = κ s.1 := Function.update_of_ne hn _ _
  unfold lightVertex
  change (if s.2.val = 0 ∧ contactKinds κ v s.1 = .photonCt then _ else _) = _
  rw [he]
  split
  · exact contactVertex_other v hv P D g α β l ν s.1 hn _ _ 0 _ _ (fun _ => rfl)
  · rfl

/-- The new photon carries no photon-counterterm factor. -/
@[simp] theorem contactLightVertex_new (k : Vec) :
    lightVertex P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (contactNewPhoton κ v) k =
        1 := by
  simp [lightVertex, contactNewPhoton, contactKinds]

/-- The ordinary spin factor at an unmarked fermion vertex is unchanged. -/
theorem contactSpinEntry (φ : Flavoring F κ) (w : CVec)
    (t : Wick.FermionVertex κ) (ht : t.1 ≠ v) :
    spinEntry P Φ D (contactGrade v g) (φ ∘ (contactFermion v hv).symm)
      (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (contactFermion v hv t) w =
      spinEntry P Φ D g φ α β l t w := by
  have hc : contactKinds κ v t.1 = κ t.1 := Function.update_of_ne ht _ _
  unfold spinEntry
  change (if contactKinds κ v t.1 = .fermionCt then _ else _) = _
  rw [hc]
  split
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change kineticVertex P Φ D (φ t) (level (contactGrade v g) t.1) w (α t) (β t) = _
    rw [contactGrade_level v g t.1 ht]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact contactVertex_other v hv P D g α β l ν t.1 ht _ _ 0 0 0 (fun _ => rfl)

/-- At the replaced vertex the spin factor is the ordinary probe vertex. -/
theorem contactSpinEntry_probe (φ : Flavoring F κ) (w : CVec)
    (t : Wick.FermionVertex κ) (ht : t.1 = v) :
    spinEntry P Φ D (contactGrade v g) (φ ∘ (contactFermion v hv).symm)
      (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (contactFermion v hv t) w =
      probeVertex P ν (α t) (β t) := by
  have he : contactKinds κ v t.1 = .gauge := by simp [ht, contactKinds]
  rw [spinEntry]
  change (if contactKinds κ v t.1 = .fermionCt then _ else _) = _
  rw [ite_eq_right (by simp [he])]
  unfold vertex Wick.vertexFactor
  split
  · rename_i h
    have hf : (⟨(contactFermion v hv t).1, by simp [h]⟩ : Wick.FermionVertex (contactKinds κ v)) =
      (contactFermion v hv) t := rfl
    have hp : (⟨(contactFermion v hv t).1, ⟨0, by simp [h, Wick.VertexKind.photonSlots]⟩⟩ :
        Wick.PhotonSlot (contactKinds κ v)) = contactNewPhoton κ v := by
      apply Sigma.ext ht
      apply (Fin.heq_ext_iff (congrArg (fun u => (contactKinds κ v u).photonSlots) ht)).mpr
      rfl
    simp only [hf, hp, contactLorentz_new, Function.comp_apply, Equiv.symm_apply_apply,
      probeVertex, Matrix.smul_apply, smul_eq_mul]
  · rename_i h
    exact absurd (he.symm.trans h) (by decide)
  · rename_i h
    exact absurd (he.symm.trans h) (by decide)
  · rename_i h
    exact absurd (he.symm.trans h) (by decide)

private theorem contactMatch (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (ν₀ : Fin 4) :
    matchLegs (α ∘ (contactFermion v hv).symm) (β ∘ (contactFermion v hv).symm)
      (contactLorentz v hv (l, ν)) a b (Fin.snoc μ ν₀) (contactGraph v hv C) =
      if ν = ν₀ then matchLegs α β l a b μ C else 0 := by
  unfold matchLegs
  by_cases hν : ν = ν₀
  · rw [ite_eq_left hν]
    congr 1
    apply propext
    constructor
    · rintro ⟨hα, hβ, hl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i t ht
        have he := contactGraph_spin v hv C (.inl i)
        rw [contactSpin_external, ht, contactSpin_internal] at he
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hα i
          (contactFermion v hv t) he
      · intro t i ht
        have he := contactGraph_spin v hv C (.inr t)
        rw [contactSpin_internal, ht, contactSpin_external] at he
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hβ (contactFermion v hv t)
          i he
      · intro i s hs
        have he := contactGraph_light v hv C (.inl i)
        rw [contactLight_external, hs, contactLight_internal] at he
        simpa only [contactLorentz_old, Fin.snoc_castSucc] using hl i.castSucc
          (contactOldPhoton v hv s) he
    · rintro ⟨hα, hβ, hl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i t ht
        obtain ⟨s, rfl⟩ := (contactFermion v hv).surjective t
        have he := contactGraph_spin v hv C (.inl i)
        rw [contactSpin_external, ht, ← contactSpin_internal v hv s] at he
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        exact hα i s ((contactSpin v hv nf).injective he).symm
      · intro t i ht
        obtain ⟨s, rfl⟩ := (contactFermion v hv).surjective t
        have he := contactGraph_spin v hv C (.inr s)
        rw [contactSpin_internal, ht, ← contactSpin_external v hv i] at he
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        exact hβ s i ((contactSpin v hv nf).injective he).symm
      · intro i s hs
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · have he := contactGraph_light v hv C (.inl i)
          rw [contactLight_external, hs] at he
          obtain ⟨t, rfl⟩ := (contactPhoton v hv).surjective s
          rcases t with t | _
          · change Sum.inr (contactOldPhoton v hv t) = _ at he
            rw [← contactLight_internal v hv t] at he
            have h := hl i t (Sum.inl.inj ((contactLight v hv na).injective he)).symm
            rw [Fin.snoc_castSucc]
            change contactLorentz v hv (l, ν) (contactOldPhoton v hv t) = μ i
            rw [contactLorentz_old]
            exact h
          · change (contactGraph v hv C).1.2 (.inl i.castSucc) = .inr (contactNewPhoton κ v) at hs
            have hp := contactGraph_probe v hv C
            exact (Fin.castSucc_ne_last i
              (Sum.inl.inj ((contactGraph v hv C).1.2.injective (hs.trans hp.symm)))).elim
        · rw [contactGraph_probe] at hs
          have he : contactNewPhoton κ v = s := Sum.inr.inj hs
          subst s
          simpa only [contactLorentz_new, Fin.snoc_last] using hν
  · rw [ite_eq_right hν, ite_eq_right]
    intro h
    have hprobe := h.2.2 (Fin.last na) (contactNewPhoton κ v) (contactGraph_probe v hv C)
    exact hν (by simpa only [contactLorentz_new, Fin.snoc_last] using hprobe)

private theorem outside_prod {A X : Type} [Fintype A] [Fintype X] [DecidableEq X] (s : A → X)
    (f : X → ℂ) :
    outside s f = ∏ x : X, if ∃ a, s a = x then 1 else f x := by
  unfold outside
  rw [show (∏ x : X, if ∃ a, s a = x then 1 else f x) =
      ∏ x : X, if ¬ ∃ a, s a = x then f x else 1 by
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases h : ∃ a, s a = x <;> simp [h]]
  rw [← Finset.prod_filter]
  congr 1
  ext x
  simp

private theorem contactSide (s : PhotonLine C ⊕ PhotonLine C) :
    side ((Equiv.sumCongr (contactPhotonLine v hv C) (contactPhotonLine v hv C)) s) =
      (contactOldPhoton v hv) (side s) := by
  cases s <;> simp [side]

private theorem contactLightBoundary :
    lightBoundary P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (Fin.snoc q 0)
      (contactGraph v hv C) =
      lightBoundary P Φ D g α β l q C := by
  unfold lightBoundary
  rw [outside_prod, outside_prod, ← Equiv.prod_comp (contactPhoton v hv), Fintype.prod_sum_type]
  change (∏ s : Wick.PhotonSlot κ, _) * (∏ u : Unit, _) = _
  have h (s : Wick.PhotonSlot κ) :
      (∃ a : PhotonLine (contactGraph v hv C) ⊕ PhotonLine (contactGraph v hv C), side a =
        (contactOldPhoton v hv) s) ↔
        ∃ a : PhotonLine C ⊕ PhotonLine C, side a = s := by
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, rfl⟩ := (Equiv.sumCongr (contactPhotonLine v hv C)
        (contactPhotonLine v hv C)).surjective a
      rw [contactSide] at ha
      exact ⟨b, photon_injective v hv ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨(Equiv.sumCongr (contactPhotonLine v hv C) (contactPhotonLine v hv C)) a, ?_⟩
      rw [contactSide, ha]
  rw [show (∏ u : Unit, if ∃ a : PhotonLine (contactGraph v hv C) ⊕ PhotonLine
    (contactGraph v hv C),
        side a = contactPhoton v hv (.inr u) then 1 else
        lightAt P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
          (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν))
          (Fin.snoc q 0) (C := (contactGraph v hv C)) 0 (contactPhoton v hv (.inr u))) = 1 by
    apply Finset.prod_eq_one
    intro u _
    have hu : u = () := Subsingleton.elim _ _
    subst u
    unfold lightAt
    change (if _ then 1 else lightVertex P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (contactNewPhoton κ v) _) = 1
    simp only [contactLightVertex_new, ite_self]]
  rw [mul_one]
  refine Finset.prod_congr rfl fun s _ => ?_
  change (if ∃ a : PhotonLine (contactGraph v hv C) ⊕ PhotonLine (contactGraph v hv C), side a =
    (contactOldPhoton v hv) s then 1 else
      lightAt P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
        (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) (Fin.snoc q 0)
        (C := (contactGraph v hv C)) 0 (contactOldPhoton v hv s)) = _
  simp only [h]
  split
  · rfl
  · unfold lightAt
    rw [show (0 : Line (contactGraph v hv C) → Vec) = (0 : Line C → Vec) ∘
      (contactLine v hv C).symm by rfl,
      contactPhotonMomentum, contactLightVertex]

private theorem contactLifted (u : PhotonLine C) (w : CVec) :
    lifted P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
      (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν))
      (.inr (contactPhotonLine v hv C u) : Line (contactGraph v hv C)) w =
    lifted P Φ D g α β l (.inr u : Line C) w := by
  let w₁ : Line (contactGraph v hv C) → CVec := fun _ => w
  let w₂ : Line C → CVec := fun _ => w
  have h₁ := axis_number P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
    (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν))
    w₁ (.inr (contactPhotonLine v hv C u))
  have h₂ := axis_number P Φ D g α β l w₂ (.inr u)
  refine h₁.unique h₂ fun r => ?_
  change lightNum _ _ _ _ _ _ _ (contactPhotonLine v hv C u) (axis w r) =
    lightNum _ _ _ _ _ _ _ u (axis w r)
  simp only [lightNum, contactPhotonLine_val, contactPhotonLine_head, contactLightVertex,
    contactLorentz_old]

variable (φ : Flavoring F κ) (w : Line C → CVec)

private def ampTerm {κ₀ : Fin N → Wick.VertexKind} {na₀ : ℕ}
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C₀ : Contraction nf na₀ κ₀) (g₀ : Grading κ₀)
    (p : Fin nf → Vec) (q : Fin na₀ → Vec) (a b : Fin nf → Fin 4) (μ : Fin na₀ → Fin 4)
    (w₀ : Line C₀ → CVec) (ν : Fin 4) (m : Option (Mark C₀)) (φ₀ : Flavoring F κ₀)
    (α β : Wick.FermionVertex κ₀ → Fin 4) (l : Wick.PhotonSlot κ₀ → Fin 4) : ℂ :=
  matchLegs α β l a b μ C₀ *
    (lightBoundary P Φ D g₀ α β l q C₀ *
      ∏ u : PhotonLine C₀, lifted P Φ D g₀ α β l (.inr u : Line C₀) (w₀ (.inr u)) *
        dProdC 0 [P.mγ, P.Λ] (w₀ (.inr u))) *
    ((∏ t : Wick.FermionVertex κ₀,
      if m = some (.inr t) then contactEntry P D g₀ φ₀ α β t ν else
        spinEntry P Φ D g₀ φ₀ α β l t (psiComplex C₀ p w₀ t)) *
     ∏ f : FermionLine C₀,
       (if m = some (.inl f) then
         electron Φ (φ₀ f.1) (w₀ (.inl f)) * probeVertex P ν *
           electron Φ (φ₀ f.1) (w₀ (.inl f))
       else electron Φ (φ₀ f.1) (w₀ (.inl f))) (β f.1) (α f.tail))

private theorem contactSpinProd (t : Wick.FermionVertex κ) (ht : t.1 = v)
    (hshare : ∀ f, D.d₂ f (level g v) = D.d₂ Φ.openLine (level g v)) :
    (∏ u : Wick.FermionVertex κ,
      if t = u then contactEntry P D g φ α β u ν else
        spinEntry P Φ D g φ α β l u (psiComplex C p w u)) =
      ((P.e ^ (2 * (level g v + 1)) * D.d₂ Φ.openLine (level g v) : ℝ) : ℂ) *
      ∏ u : Wick.FermionVertex (contactKinds κ v),
        spinEntry P Φ D (contactGrade v g) (φ ∘ (contactFermion v hv).symm)
          (α ∘ (contactFermion v hv).symm) (β ∘ (contactFermion v hv).symm)
          (contactLorentz v hv (l, ν)) u
          (psiComplex (contactGraph v hv C) p (w ∘ (contactLine v hv C).symm) u) := by
  let d : ℂ := ((P.e ^ (2 * (level g v + 1)) * D.d₂ Φ.openLine (level g v) : ℝ) : ℂ)
  rw [← Equiv.prod_comp (contactFermion v hv)]
  have he (u : Wick.FermionVertex κ) :
      (if t = u then contactEntry P D g φ α β u ν else
        spinEntry P Φ D g φ α β l u (psiComplex C p w u)) =
        (if t = u then d else 1) *
          spinEntry P Φ D (contactGrade v g) (φ ∘ (contactFermion v hv).symm)
            (α ∘ (contactFermion v hv).symm) (β ∘ (contactFermion v hv).symm)
            (contactLorentz v hv (l, ν))
            (contactFermion v hv u) (psiComplex (contactGraph v hv C) p
              (w ∘ (contactLine v hv C).symm) (contactFermion v hv u)) := by
    by_cases h : t = u
    · subst u
      rw [ite_eq_left rfl, ite_eq_left rfl, contactSpinEntry_probe v hv P Φ D g α β l ν
        φ _ t ht]
      unfold contactEntry
      simp only [ht, hv, ite_true, hshare, d]
    · rw [ite_eq_right h, ite_eq_right h, one_mul, contactPsi]
      have hu : u.1 ≠ v := fun hu => h (Subtype.ext (ht.trans hu.symm))
      exact (contactSpinEntry v hv P Φ D g α β l ν φ _ u hu).symm
  simp_rw [he, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ t)]

private theorem contactPhotonProd :
    (∏ u : PhotonLine (contactGraph v hv C),
      lifted P Φ D (contactGrade v g) (α ∘ (contactFermion v hv).symm)
        (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν))
        (.inr u : Line (contactGraph v hv C)) ((w ∘ (contactLine v hv C).symm) (.inr u)) *
        dProdC 0 [P.mγ, P.Λ] ((w ∘ (contactLine v hv C).symm) (.inr u))) =
      ∏ u : PhotonLine C, lifted P Φ D g α β l (.inr u : Line C) (w (.inr u)) *
        dProdC 0 [P.mγ, P.Λ] (w (.inr u)) := by
  rw [← Equiv.prod_comp (contactPhotonLine v hv C)]
  refine Finset.prod_congr rfl fun u _ => ?_
  have he : (w ∘ (contactLine v hv C).symm) (.inr (contactPhotonLine v hv C u)) = w (.inr u) :=
    congrArg w ((contactLine v hv C).symm_apply_apply (.inr u))
  rw [he, contactLifted]

private theorem contactElectronProd :
    (∏ f : FermionLine (contactGraph v hv C), electron Φ ((φ ∘ (contactFermion v hv).symm) f.1)
      ((w ∘ (contactLine v hv C).symm) (.inl f)) ((β ∘ (contactFermion v hv).symm) f.1)
        ((α ∘ (contactFermion v hv).symm) f.tail)) =
      ∏ f : FermionLine C, electron Φ (φ f.1) (w (.inl f)) (β f.1) (α f.tail) := by
  rw [← Equiv.prod_comp (contactFermionLine v hv C)]
  refine Finset.prod_congr rfl fun f _ => ?_
  have he : (w ∘ (contactLine v hv C).symm) (.inl (contactFermionLine v hv C f)) = w (.inl f) :=
    congrArg w ((contactLine v hv C).symm_apply_apply (.inl f))
  simp only [he, contactFermionLine_val, contactFermionLine_tail,
    Function.comp_apply, Equiv.symm_apply_apply]

private theorem contactAmpTerm (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (t : Wick.FermionVertex κ) (ht : t.1 = v)
    (hshare : ∀ f, D.d₂ f (level g v) = D.d₂ Φ.openLine (level g v)) :
    ampTerm P Φ D C g p q a b μ w ν (some (.inr t)) φ α β l =
      ((P.e ^ (2 * (level g v + 1)) * D.d₂ Φ.openLine (level g v) : ℝ) : ℂ) *
        ampTerm P Φ D (contactGraph v hv C) (contactGrade v g) p (Fin.snoc q 0) a b (Fin.snoc μ ν)
          (w ∘ (contactLine v hv C).symm)
          ν none (φ ∘ (contactFermion v hv).symm) (α ∘ (contactFermion v hv).symm)
            (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) := by
  simp only [ampTerm, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]
  rw [contactMatch, ite_eq_left rfl, contactLightBoundary, contactPhotonProd,
    contactElectronProd, contactSpinProd v hv C p P Φ D g α β l ν φ w t ht hshare]
  ring

private theorem contactAmpTerm_zero (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (ν₀ : Fin 4) (h : ν ≠ ν₀) :
    ampTerm P Φ D (contactGraph v hv C) (contactGrade v g) p (Fin.snoc q 0) a b (Fin.snoc μ ν₀)
      (w ∘ (contactLine v hv C).symm)
      ν₀ none (φ ∘ (contactFermion v hv).symm) (α ∘ (contactFermion v hv).symm)
        (β ∘ (contactFermion v hv).symm) (contactLorentz v hv (l, ν)) = 0 := by
  simp only [ampTerm, contactMatch, ite_eq_right h, zero_mul]

variable [Fintype F]

/-- At arbitrary complex momenta the marked contact amplitude equals the ordinary amplitude
of the enlarged graph, multiplied by the marked kinetic coefficient. -/
theorem contactMarkedAmplitude (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (t : Wick.FermionVertex κ) (ht : t.1 = v)
    (hshare : ∀ f, D.d₂ f (level g v) = D.d₂ Φ.openLine (level g v)) :
    markedAmplitude P Φ D C g p q a b μ w ν (some (.inr t)) =
      ((P.e ^ (2 * (level g v + 1)) * D.d₂ Φ.openLine (level g v) : ℝ) : ℂ) *
        markedAmplitude P Φ D (contactGraph v hv C) (contactGrade v g) p (Fin.snoc q 0) a b
          (Fin.snoc μ ν)
          (w ∘ (contactLine v hv C).symm) ν none := by
  let d : ℂ := ((P.e ^ (2 * (level g v + 1)) * D.d₂ Φ.openLine (level g v) : ℝ) : ℂ)
  unfold markedAmplitude
  change (∑ φ₀ ∈ Finset.univ.filter (Preserves Φ C),
      (loopWeight Φ C φ₀ : ℂ) * ∑ a₀, ∑ b₀, ∑ l₀,
        ampTerm P Φ D C g p q a b μ w ν (some (.inr t)) φ₀ a₀ b₀ l₀) =
      d * ∑ φ₀ ∈ Finset.univ.filter (Preserves Φ (contactGraph v hv C)),
        (loopWeight Φ (contactGraph v hv C) φ₀ : ℂ) * ∑ a₀, ∑ b₀, ∑ l₀,
        ampTerm P Φ D (contactGraph v hv C) (contactGrade v g) p (Fin.snoc q 0) a b (Fin.snoc μ ν)
          (w ∘ (contactLine v hv C).symm) ν none φ₀ a₀ b₀ l₀
  rw [color_sum, color_sum, ← Equiv.sum_comp (contactColor v hv C (F := F))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hweight : (∏ z : ClosedLoop (contactGraph v hv C), (Φ.coeff (contactColor v hv C x z) : ℂ)) =
      ∏ z : ClosedLoop C, (Φ.coeff (x z) : ℂ) := by
    rw [← Equiv.prod_comp (contactClosedLoops v hv C)]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp [contactColor]
  rw [hweight]
  rw [mul_left_comm d]
  congr 1
  rw [← Equiv.sum_comp (Equiv.arrowCongr (contactFermion v hv) (Equiv.refl (Fin 4)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr (contactFermion v hv) (Equiv.refl (Fin 4)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [← Equiv.sum_comp (contactLorentz v hv), Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀ _ => ?_
  have hcolor : coloring Φ (contactColor v hv C x) = coloring Φ x ∘ (contactFermion v hv).symm := by
    funext t₀
    obtain ⟨u, rfl⟩ := (contactFermion v hv).surjective t₀
    rw [contactColoring, Function.comp_apply, Equiv.symm_apply_apply]
  rw [hcolor, Finset.sum_eq_single ν]
  · exact contactAmpTerm v hv C p q P Φ D g a₀ b₀ l₀ ν (coloring Φ x) w a b μ t ht hshare
  · intro j _ hj
    exact contactAmpTerm_zero v hv C p q P Φ D g a₀ b₀ l₀ j (coloring Φ x) w a b μ ν hj
  · simp

end

end QED.Textbook.Insertion

end
