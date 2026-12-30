/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertAmplitude
public import QED.Textbook.InsertGrading
public import QED.Textbook.InsertSubdivRoute
import Mathlib.Tactic.Ring

/-!
# Transporting the Feynman factors through the ordinary insertion
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.PowerCounting.Frame
open QED.Dirac QED.TwoLoop.Bridge QED.TwoLoop.Relabel QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.GradedProof.X0 QED.Integration.ThreeLoop
open scoped Classical Matrix

namespace QED.Textbook.Insertion

noncomputable section

variable {A B X : Type}

/-- Extend an assignment of spin or Lorentz indices by specifying the new index. -/
def appendIndex (e : A ⊕ Unit ≃ B) (u : A → X) (i : X) : B → X :=
  Sum.elim u (fun _ => i) ∘ e.symm

/-- The enlarged assignment retains each old index. -/
@[simp] theorem appendIndex_old (e : A ⊕ Unit ≃ B) (u : A → X) (i : X) (a : A) :
    appendIndex e u i (e (.inl a)) = u a := by simp [appendIndex]

/-- The enlarged assignment takes the specified new index at the added slot. -/
@[simp] theorem appendIndex_new (e : A ⊕ Unit ≃ B) (u : A → X) (i : X) :
    appendIndex e u i (e (.inr ())) = i := by simp [appendIndex]

/-- An assignment to the enlarged slots is equivalent to an old assignment and
one additional index. -/
def appendIndexEquiv (e : A ⊕ Unit ≃ B) : ((A → X) × X) ≃ (B → X) where
  toFun p := appendIndex e p.1 p.2
  invFun u := (fun a => u (e (.inl a)), u (e (.inr ())))
  left_inv p := by
    rcases p with ⟨u, i⟩
    simp only [appendIndex_old, appendIndex_new]
  right_inv u := by
    funext b
    obtain ⟨a, rfl⟩ := e.surjective b
    rcases a with a | r
    · simp only [appendIndex_old]
    · have hr : r = () := Subsingleton.elim _ _
      subst r
      simp only [appendIndex_new]

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (g : Grading κ) (φ : Flavoring F κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (f : FermionLine C)

private theorem psiComplex_external {p : Fin nf → Vec} {w : Line C → CVec}
    {t : Wick.FermionVertex κ} {i : Fin nf} (h : C.1.1 (.inr t) = .inl i) :
    psiComplex C p w t = cv (p i) := by
  unfold psiComplex
  split <;> simp_all

private theorem psiComplex_internal (p : Fin nf → Vec) (w : Line C → CVec)
    (l : FermionLine C) : psiComplex C p w l.1 = w (.inl l) := by
  unfold psiComplex
  split
  · rename_i j hj
    have hh := (sigma l).symm.trans hj
    cases hh
  · rfl

/-- The momentum entering an original fermion vertex is unchanged after insertion
when the split momentum is duplicated. -/
theorem psiComplex_append (p : Fin nf → Vec) (w : Line C → CVec)
    (t : Wick.FermionVertex κ) :
    psiComplex (appendInsertion C f) p (fun i => w (sourceLine f i)) (oldFermion t) =
      psiComplex C p w t := by
  cases h : C.1.1 (.inr t) with
  | inl i =>
    have hn : (.inr t : SpinEnds C) ≠ .inr f.1 := by
      intro he
      rw [Sum.inr.inj he, sigma] at h
      cases h
    have h' := appendInsertion_spin_other f (.inr t) hn
    rw [spinAppend_internal, h, spinAppend_external] at h'
    rw [psiComplex_external h', psiComplex_external h]
  | inr u =>
    let l : FermionLine C := ⟨t, by simp [h]⟩
    rw [show oldFermion t = (oldFermionLine f l).1 by rfl, psiComplex_internal,
      show (.inl (oldFermionLine f l) : Line (appendInsertion C f)) = oldLine f (.inl l)
        by rfl, sourceLine_old]
    exact (psiComplex_internal p w l).symm

private theorem index_fermion_oldLabel (u : Wick.FermionVertex κ → X) (i : X)
    (t : Fin N) (h : appendGauge κ t.castSucc ≠ .photonCt) :
    appendIndex (fermionAppend κ) u i ⟨t.castSucc, h⟩ =
      u ⟨t, by simpa [appendGauge] using h⟩ :=
  appendIndex_old (fermionAppend κ) u i ⟨t, by simpa [appendGauge] using h⟩

private theorem index_photon_oldLabel (u : Wick.PhotonSlot κ → X) (i : X)
    (t : Fin N) (j : Fin (appendGauge κ t.castSucc).photonSlots) :
    appendIndex (photonAppend κ) u i ⟨t.castSucc, j⟩ =
      u ⟨t, Fin.cast (by simp [appendGauge]) j⟩ :=
  appendIndex_old (photonAppend κ) u i ⟨t, Fin.cast (by simp [appendGauge]) j⟩

/-- Extending the indices, vertex labels and momentum arguments of an original
vertex leaves its frozen vertex factor unchanged. -/
theorem vertexFactor_append (e d₁ d₂ dm d₃ m : ℝ)
    (kψ : Wick.FermionVertex κ → Vec) (kA : Wick.PhotonSlot κ → Vec)
    (i j nu : Fin 4) (p q : Vec) (t : Fin N) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m (appendIndex (fermionAppend κ) α i)
      (appendIndex (fermionAppend κ) β j) (appendIndex (photonAppend κ) lor nu)
      (appendIndex (fermionAppend κ) kψ p) (appendIndex (photonAppend κ) kA q)
        t.castSucc =
      Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor kψ kA t := by
  have hv : appendGauge κ t.castSucc = κ t := by simp [appendGauge]
  cases hk : κ t with
  | gauge =>
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ (hv.trans hk),
      vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk]
    simp only [index_fermion_oldLabel, index_photon_oldLabel]
    rfl
  | gaugeCt =>
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ (hv.trans hk),
      vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk]
    simp only [index_fermion_oldLabel, index_photon_oldLabel]
    rfl
  | fermionCt =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ (hv.trans hk),
      vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hk]
    simp only [index_fermion_oldLabel]
  | photonCt =>
    rw [vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (hv.trans hk),
      vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ hk]
    simp only [index_photon_oldLabel]
    rfl

/-- The original spin-vertex entry is unchanged at equal momentum, with the
original flavour and counterterm grade. -/
theorem spinEntry_append_old (φ' : Flavoring F (appendGauge κ))
    (hφ : ∀ t, φ' (oldFermion t) = φ t)
    (i j nu : Fin 4) (t : Wick.FermionVertex κ) (w : CVec) :
    spinEntry P Φ D (appendGrading g) φ' (appendIndex (fermionAppend κ) α i)
      (appendIndex (fermionAppend κ) β j) (appendIndex (photonAppend κ) lor nu)
      (oldFermion t) w =
      spinEntry P Φ D g φ α β lor t w := by
  have hkind : appendGauge κ (oldFermion t).1 = κ t.1 := by simp [oldFermion, appendGauge]
  simp only [spinEntry, hkind]
  split
  · have hlev : level (appendGrading g) (oldFermion t).1 = level g t.1 :=
      level_append g t.1
    have hα : appendIndex (fermionAppend κ) α i (oldFermion t) = α t :=
      appendIndex_old _ _ _ _
    have hβ : appendIndex (fermionAppend κ) β j (oldFermion t) = β t :=
      appendIndex_old _ _ _ _
    simp only [kineticVertex, hφ t, hlev, hα, hβ]
  · unfold QED.PowerCounting.vertex
    simp only [oldFermion, level_append]
    have ha : φ' ⟨t.1.castSucc, by simpa [appendGauge] using t.2⟩ = φ t := hφ t
    rw [ha]
    have hp : appendIndex (fermionAppend κ) (0 : Wick.FermionVertex κ → Vec) 0 = 0 := by
      funext x
      obtain ⟨a, rfl⟩ := (fermionAppend κ).surjective x
      rcases a with a | u
      · simp
      · have hu : u = () := Subsingleton.elim _ _
        subst u
        simp
    have hq : appendIndex (photonAppend κ) (0 : Wick.PhotonSlot κ → Vec) 0 = 0 := by
      funext x
      obtain ⟨a, rfl⟩ := (photonAppend κ).surjective x
      rcases a with a | u
      · simp
      · have hu : u = () := Subsingleton.elim _ _
        subst u
        simp
    rw [← hp, ← hq, vertexFactor_append (i := i) (j := j) (nu := nu)]

/-- The newly added spin-vertex factor is the ordinary gauge vertex at the new
spin and photon indices. -/
theorem spinEntry_append_new (φ' : Flavoring F (appendGauge κ))
    (i j nu : Fin 4) (w : CVec) :
    spinEntry P Φ D (appendGrading g) φ' (appendIndex (fermionAppend κ) α i)
      (appendIndex (fermionAppend κ) β j) (appendIndex (photonAppend κ) lor nu)
      (newFermion κ) w = probeVertex P nu i j := by
  have hk : appendGauge κ (newFermion κ).1 = .gauge := by simp [newFermion, appendGauge]
  unfold spinEntry
  rw [ite_eq_right (by rw [hk]; decide)]
  unfold QED.PowerCounting.vertex
  rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk]
  simp only [probeVertex, Matrix.smul_apply, smul_eq_mul]
  change I * (P.e : ℂ) * gamma (appendIndex (photonAppend κ) lor nu (newPhoton κ))
    (appendIndex (fermionAppend κ) α i (newFermion κ))
    (appendIndex (fermionAppend κ) β j (newFermion κ)) = _
  rw [← show photonAppend κ (.inr ()) = newPhoton κ by rfl,
    ← show fermionAppend κ (.inr ()) = newFermion κ by rfl]
  simp only [appendIndex_new]

end

end QED.Textbook.Insertion

end
