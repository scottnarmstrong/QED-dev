/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtNumLinkAmp, for vertex-dependent parameters.
-/
module


public import QED.FourLoop.OpenLine.OpenFlavor

/-!
# Collapse the spin sums with independent counterterms on the vertices
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Levels
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
variable (O : OpenData C L) (g : Graded.Grading κ)
theorem spin_sum (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      ∑ lor : Wick.PhotonSlot κ → Fin 4, (if lor O.x0 = μ 0 then (1 : ℂ) else 0) *
          (∏ g : PhotonLine C, (1 / I) *
            QED.OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr g)) (lor g.1) (lor g.head)) *
          lineProd n (fun i => vMat (localParams P Φ D g (O.ord i)) κ lor (psiMomentum₂ C pIn k) (O.ord i))
            (fun i => (1 / I) • QED.OneLoop.electronPropagator (Φ.mass Φ.openLine) P.ε (k (.inl (O.line i))))
            (αOut 0) (βIn 0) := by
  classical
  let e : Wick.FermionVertex κ ≃ Fin (n + 1) := (Equiv.subtypeUnivEquiv O.hκ).trans O.ord.symm
  let E := Equiv.arrowCongr e (Equiv.refl (Fin 4))
  have he : ∀ (α : Wick.FermionVertex κ → Fin 4) (i : Fin (n + 1)),
      E α i = α ⟨O.ord i, O.hκ _⟩ := fun α i => rfl
  have ho : ∀ α : Wick.FermionVertex κ → Fin 4,
      (∀ (i : Fin 1) t, C.1.1 (.inl i) = .inr t → α t = αOut i) ↔ E α (Fin.last n) = αOut 0 := by
    intro α
    constructor
    · intro h
      exact h 0 ⟨O.ord (Fin.last n), O.hκ _⟩ ((O.hout _).2 rfl)
    · intro h i t ht
      obtain rfl := Subsingleton.elim i 0
      obtain rfl : t = ⟨O.ord (Fin.last n), O.hκ _⟩ := Subtype.ext ((O.hout t).1 ht)
      exact h
  have hi : ∀ β : Wick.FermionVertex κ → Fin 4,
      (∀ t (i : Fin 1), C.1.1 (.inr t) = .inl i → β t = βIn i) ↔ E β 0 = βIn 0 := by
    intro β
    constructor
    · intro h
      exact h ⟨O.ord 0, O.hκ _⟩ 0 ((O.hin _).2 rfl)
    · intro h t i ht
      obtain rfl := Subsingleton.elim i 0
      obtain rfl : t = ⟨O.ord 0, O.hκ _⟩ := Subtype.ext ((O.hin t).1 ht)
      exact h
  have hx : ∀ lor : Wick.PhotonSlot κ → Fin 4,
      (∀ (j : Fin 1) a, C.1.2 (.inl j) = .inr a → lor a = μ j) ↔ lor O.x0 = μ 0 := fun lor =>
    ⟨fun h => h 0 _ O.hx0, fun h j a ha => by
      obtain rfl := Subsingleton.elim j 0
      rw [O.hx0] at ha
      rw [← Sum.inr_injective ha]; exact h⟩
  rw [open_flavor P Φ D O g]
  unfold Graded.contractionAmplitude
  simp only [dite_eq_ite,ite_self]
  rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  rw [← sum_lineProd, Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hv : ∏ t, Wick.vertexFactor P.e (localParams P Φ D g t).δ₁
      (localParams P Φ D g t).δ₂ (localParams P Φ D g t).δm (localParams P Φ D g t).δ₃ (Φ.mass Φ.openLine) α β lor (psiMomentum₂ C pIn k)
      (photonMomentum₂ C kIn k) t =
      ∏ i, vMat (localParams P Φ D g (O.ord i)) κ lor (psiMomentum₂ C pIn k) (O.ord i) (E α i) (E β i) := by
    rw [← Equiv.prod_comp O.ord]
    exact Finset.prod_congr rfl fun i _ => vertexFactor_eq_vMat (localParams P Φ D g (O.ord i)) α β lor _ _ _ (O.hκ _)
  have hl : ∏ f : FermionLine C, (1 / I) * QED.OneLoop.electronPropagator
      (Φ.mass Φ.openLine) P.ε (k (.inl f)) (β f.1) (α f.tail) =
      ∏ i, ((1 / I) • QED.OneLoop.electronPropagator (Φ.mass Φ.openLine) P.ε (k (.inl (O.line i))))
        (E β i.succ) (E α i.castSucc) := by
    rw [← (Equiv.ofBijective _ O.hline).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (O.line i).1 = ⟨O.ord i.succ, O.hκ _⟩ := Subtype.ext (O.hhead i)
    have h2 : (O.line i).tail = ⟨O.ord i.castSucc, O.hκ _⟩ := Subtype.ext (O.htail i)
    simp only [Equiv.ofBijective_apply, Matrix.smul_apply, smul_eq_mul, he]
    rw [h2, ← h1]
  erw [hv, hl]
  simp only [ho, hi, hx]
  by_cases h1 : E α (Fin.last n) = αOut 0 <;> by_cases h2 : E β 0 = βIn 0 <;>
    by_cases h3 : lor O.x0 = μ 0 <;> simp [h1, h2, h3]
  ring_nf

end Levels

end
end QED.OpenCatalogue.Routing
end
