/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertAppendFactors

/-!
# The photon factors do not change when a fermion line is split
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.PowerCounting.Frame
open QED.Dirac QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.GradedProof.X0 QED.Integration.ThreeLoop
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (f : FermionLine C)

private theorem oldPhoton_inj : Function.Injective (oldPhoton (κ := κ)) := by
  intro a b h
  exact Sum.inl.inj ((photonAppend κ).injective h)

private theorem photon_external_old (j : Fin na) (s : Wick.PhotonSlot κ) :
    (appendInsertion C f).1.2 (.inl j.castSucc) = .inr (oldPhoton s) ↔
      C.1.2 (.inl j) = .inr s := by
  have h := appendInsertion_light_other f (.inl j)
  rw [lightAppend_external] at h
  rw [h, ← lightAppend_internal (na := na), (lightAppend na κ).injective.eq_iff]
  exact ⟨Sum.inl.inj, congrArg Sum.inl⟩

/-- The momentum at every original photon field is unchanged because the new
external photon has zero momentum and no internal photon line changes. -/
theorem photonMomentum_append (q : Fin na → Vec) (k : Line C → Vec)
    (s : Wick.PhotonSlot κ) :
    photonMomentum₂ (appendInsertion C f) (Fin.snoc q 0) (extendMom f k) (oldPhoton s) =
      photonMomentum₂ C q k s := by
  unfold photonMomentum₂
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_self, add_zero,
      photon_external_old]
  · rw [← Equiv.sum_comp (photonLineAppend f)]
    refine Finset.sum_congr rfl fun u _ => ?_
    change ((if (oldPhotonLine f u).head = oldPhoton s then
        extendMom f k (.inr (oldPhotonLine f u)) else 0) -
      (if (oldPhotonLine f u).1 = oldPhoton s then
        extendMom f k (.inr (oldPhotonLine f u)) else 0)) = _
    rw [oldPhotonLine_head, show (oldPhotonLine f u).1 = oldPhoton u.1 by rfl]
    simp only [oldPhoton_inj.eq_iff]
    change ((if u.head = s then extendMom f k (oldLine f (.inr u)) else 0) -
      (if u.1 = s then extendMom f k (oldLine f (.inr u)) else 0)) = _
    simp only [extendMom, sourceLine_old]

private theorem appendIndex_const {A B X : Type} (e : A ⊕ Unit ≃ B) (x : X) :
    appendIndex e (fun _ => x) x = fun _ => x := by
  funext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rcases a with a | u
  · simp
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    simp

private theorem lightVertex_old (i j nu : Fin 4) (s : Wick.PhotonSlot κ) (x : Vec) :
    lightVertex P Φ D (appendGrading g)
      (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
      (appendIndex (photonAppend κ) lor nu) (oldPhoton s) x =
    lightVertex P Φ D g α β lor s x := by
  have hk : appendGauge κ (oldPhoton s).1 = κ s.1 := by simp [oldPhoton, appendGauge]
  have hs : (oldPhoton s).2.val = s.2.val := rfl
  simp only [lightVertex, hk, hs]
  split
  · unfold QED.PowerCounting.vertex
    simp only [oldPhoton, level_append]
    have hp : appendIndex (fermionAppend κ) (0 : Wick.FermionVertex κ → Vec) 0 = 0 :=
      appendIndex_const _ _
    rw [← hp, ← appendIndex_const (photonAppend κ) x,
      vertexFactor_append (i := i) (j := j) (nu := nu)]
  · rfl

private theorem lightVertex_new (i j nu : Fin 4) (x : Vec) :
    lightVertex P Φ D (appendGrading g)
      (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
      (appendIndex (photonAppend κ) lor nu) (newPhoton κ) x = 1 := by
  simp [lightVertex, newPhoton, appendGauge]

private theorem lightAt_old (i j nu : Fin 4) (q : Fin na → Vec) (k : Line C → Vec)
    (s : Wick.PhotonSlot κ) :
    lightAt P Φ D (appendGrading g)
        (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
        (appendIndex (photonAppend κ) lor nu) (Fin.snoc q 0) (extendMom f k) (oldPhoton s) =
      lightAt P Φ D g α β lor q k s := by
  rw [lightAt, photonMomentum_append, lightVertex_old, lightAt]

private theorem photonAt_old (nu : Fin 4) (k : Line C → Vec) (u : PhotonLine C) :
    photonAt P (appendIndex (photonAppend κ) lor nu) (extendMom f k) (oldPhotonLine f u) =
      photonAt P lor k u := by
  unfold photonAt
  rw [oldPhotonLine_head, show (oldPhotonLine f u).1 = oldPhoton u.1 by rfl]
  have h₁ : appendIndex (photonAppend κ) lor nu (oldPhoton u.1) = lor u.1 :=
    appendIndex_old _ _ _ _
  have h₂ : appendIndex (photonAppend κ) lor nu (oldPhoton u.head) = lor u.head :=
    appendIndex_old _ _ _ _
  rw [h₁, h₂]
  change _ * QED.OneLoop.photonPropagator _ _ _ (extendMom f k (oldLine f (.inr u))) _ _ = _
  simp only [extendMom, sourceLine_old]

private theorem photon_product_real (i j nu : Fin 4) (q : Fin na → Vec) (k : Line C → Vec) :
    ((∏ s, lightAt P Φ D (appendGrading g)
        (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
        (appendIndex (photonAppend κ) lor nu) (Fin.snoc q 0) (extendMom f k) s) *
      ∏ u, photonAt P (appendIndex (photonAppend κ) lor nu) (extendMom f k) u) =
    (∏ s, lightAt P Φ D g α β lor q k s) * ∏ u, photonAt P lor k u := by
  congr 1
  · rw [← Equiv.prod_comp (photonAppend κ), Fintype.prod_sum_type]
    simp only [Fintype.prod_unique (ι := Unit)]
    rw [show (default : Unit) = () from rfl]
    have he (s : Wick.PhotonSlot κ) : photonAppend κ (.inl s) = oldPhoton s := rfl
    simp only [he, lightAt_old]
    rw [show photonAppend κ (.inr ()) = newPhoton κ by rfl]
    rw [lightAt, lightVertex_new, mul_one]
  · exact (Fintype.prod_equiv (photonLineAppend f) _ _ fun u =>
      (photonAt_old P lor f nu k u).symm).symm

/-- The photon factors of the continued integrand, including the factors at
external photon counterterms and all internal photon propagators. -/
def photonFactors (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (q : Fin na → Vec) (w : Line C → CVec) : ℂ :=
  lightBoundary P Φ D g α β lor q C *
    ∏ u : PhotonLine C, lifted P Φ D g α β lor (.inr u : Line C) (w (.inr u)) *
      dProdC 0 [P.mγ, P.Λ] (w (.inr u))

private theorem photonFactors_continues (q : Fin na → Vec) (w : Line C → CVec)
    (h : ∀ (u : PhotonLine C) (m : ℝ), m ∈ [P.mγ, P.Λ] → denC m 0 (w (.inr u)) ≠ 0) :
    Continues (fun t =>
      (∏ s, lightAt P Φ D g α β lor q (sliced w t) s) *
        ∏ u, photonAt {P with ε := prescriptionAt t} lor (sliced w t) u)
      (photonFactors P Φ D C g α β lor q w) := by
  have hp := Continues.prod Finset.univ fun (u : PhotonLine C) _ =>
    (axis_number P Φ D g α β lor w (.inr u)).mul
      (axis_list one_ne_zero (w (.inr u)) (h u))
  have hh := (Continues.const (lightBoundary P Φ D g α β lor q C)).mul hp
  convert hh using 1
  funext t
  have hlight := collect_light {P with ε := prescriptionAt t} Φ D g α β lor q
    (sliced w t) (prescription_pos t).ne'
  simp only [numerators, Sum.elim_inr, one_mul]
  exact hlight
  rfl

/-- Splitting a fermion propagator and adding a zero-momentum photon preserves
all photon factors in the continued amplitude. -/
theorem photonFactors_append (q : Fin na → Vec) (w : Line C → CVec)
    (i j nu : Fin 4)
    (h : ∀ (u : PhotonLine C) (m : ℝ), m ∈ [P.mγ, P.Λ] → denC m 0 (w (.inr u)) ≠ 0) :
    photonFactors P Φ D (appendInsertion C f) (appendGrading g)
      (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
      (appendIndex (photonAppend κ) lor nu) (Fin.snoc q 0) (fun x => w (sourceLine f x)) =
    photonFactors P Φ D C g α β lor q w := by
  have h' (u : PhotonLine (appendInsertion C f)) (m : ℝ) (hm : m ∈ [P.mγ, P.Λ]) :
      denC m 0 (w (sourceLine f (.inr u))) ≠ 0 := by
    obtain ⟨v, rfl⟩ := (photonLineAppend f).surjective u
    change denC m 0 (w (sourceLine f (oldLine f (.inr v)))) ≠ 0
    rw [sourceLine_old]
    exact h v m hm
  refine (photonFactors_continues P Φ D (appendGrading g)
    (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
    (appendIndex (photonAppend κ) lor nu) (Fin.snoc q 0) (fun x => w (sourceLine f x))
    h').unique (photonFactors_continues P Φ D g α β lor q w h) ?_
  intro t
  exact photon_product_real {P with ε := prescriptionAt t} Φ D g α β lor f i j nu q
    (sliced w t)

end

end QED.Textbook.Insertion

end
