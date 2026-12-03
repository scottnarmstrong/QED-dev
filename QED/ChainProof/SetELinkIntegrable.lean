/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.RegulatedAmplitude
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
public import QED.Frozen.TwoLoop.LineMomentum
public import QED.Frozen.TwoLoop.LoopCount
import QED.ChainProof.SetELinkRational
import QED.ChainProof.SetELinkFactors
import QED.ChainProof.SetELinkRouting
import QED.GradedProof.X0Reduce
import QED.GradedProof.X0Sep
import QED.GradedProof.X0Entry

/-!
# Energy-first integrability for the graded open-line amplitude

The finite sums over the spinor and Lorentz indices and flavourings preserve
integrability. Each term has the rational form established by the open-line
factorisation and has the photon and retained-fermion spanning properties.
-/

public section

open Complex
open QED.WickModel QED.Graded

namespace QED.ChainProof.SetELink

open QED.GradedProof.X0 (loopCoeff extPart lineMomentum₂_eq_loopCoeff
  electronNumerator_affine jointEnergyFirstIntegrable_sum')
open QED.TwoLoop.Bridge (propDenom electronNumerator electronPropagator_apply
  photonPropagator_eq_mul)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem setE_term_integrable {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (φ : Flavoring F κ) (g : Grading κ) (hε : 0 < P.ε)
    (hE : QED.ThreeLoop.IsOpenLineOnly C) (hA : ExternalsAttached C) (hV : VerticesConnected C)
    (hL : 0 < loopCount C) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4) (c : ℂ) :
    QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      let k := lineMomentum₂ C pOut pIn kIn ℓ
      c * ((∏ t, setE_vertexFun P Φ D φ g α β lor (psiMomentum₂ C pIn k)
          (photonMomentum₂ C kIn k) t) *
        (∏ f : FermionLine C, (1 / I) *
          QED.OneLoop.electronPropagator (Φ.mass (φ f.1)) P.ε (k (.inl f)) (β f.1) (α f.tail)) *
        ∏ j : PhotonLine C, (1 / I) *
          QED.OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr j)) (lor j.1) (lor j.head)) := by
  classical
  let e := Fintype.equivFinOfCardEq (setE_card_photons hE hA hV)
  let a (f : FermionLine C) (s : Fin (loopCount C)) : ℝ := loopCoeff C (.inl f) s
  let b (i : Fin (loopCount C)) (s : Fin (loopCount C)) : ℝ := loopCoeff C (.inr (e.symm i)) s
  let pF (f : FermionLine C) := extPart C pOut pIn kIn (.inl f)
  let pG (i : Fin (loopCount C)) := extPart C pOut pIn kIn (.inr (e.symm i))
  let MF (f : FermionLine C) := Φ.mass (φ f.1)
  let MG (_ : Fin (loopCount C)) (j : Fin 2) := if j = 0 then P.mγ else P.Λ
  let S := Finset.univ.filter fun f : FermionLine C => κ f.1.1 ≠ .fermionCt
  obtain ⟨cV, v, z, hz, hVtx⟩ :=
    setE_vertex_product_factor P Φ D φ g α β lor (pIn := pIn) (kIn := kIn) hE hA
  choose u w huw using fun f : FermionLine C => electronNumerator_affine (MF f) (β f.1) (α f.tail)
  let cG (j : PhotonLine C) := (1 / I) *
    ((Minkowski.metric (lor j.1) (lor j.head) * (P.Λ ^ 2 - P.mγ ^ 2) : ℝ) : ℂ)
  let c' := c * cV * (∏ _f : FermionLine C, (1 / I)) * ∏ j, cG j
  have ha (y : Fin (loopCount C) → ℝ) (hy : ∀ f ∈ S, ∑ s, a f s * y s = 0) : y = 0 :=
    setE_retained_rows_span hE hV y fun f hf => hy f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  have hb (y : Fin (loopCount C) → ℝ) (hy : ∀ i, ∑ s, b i s * y s = 0) : y = 0 := by
    apply setE_photon_rows_span hE hV y
    intro j
    simpa [b] using hy (e j)
  have H := jointEnergyFirstIntegrable_setE_rational S a b hL ha hb pF pG MF MG hε
    c' u v w z (fun f hf => hz f (Finset.mem_filter.mp hf).2)
  convert H using 1
  funext ℓ
  let k := lineMomentum₂ C pOut pIn kIn ℓ
  have hF (f : FermionLine C) : setE_row (a f) ℓ + pF f = k (.inl f) := by
    rw [show k (.inl f) = _ from lineMomentum₂_eq_loopCoeff pOut pIn kIn ℓ (.inl f)]
    ext j
    simp [a, pF, setE_row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hG (i : Fin (loopCount C)) : setE_row (b i) ℓ + pG i = k (.inr (e.symm i)) := by
    rw [show k (.inr (e.symm i)) = _ from lineMomentum₂_eq_loopCoeff pOut pIn kIn ℓ _]
    ext j
    simp [b, pG, setE_row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change c * ((∏ t, setE_vertexFun P Φ D φ g α β lor (psiMomentum₂ C pIn k)
    (photonMomentum₂ C kIn k) t) * _ * _) = _
  rw [hVtx k]
  simp only [hF, hG]
  simp_rw [electronPropagator_apply, photonPropagator_eq_mul _ _ hε.ne', ← huw, MF]
  rw [← e.prod_comp]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Equiv.symm_apply_apply, MG, Fin.prod_univ_two, Fin.isValue, ite_true,
    h10, ite_false, c', cG, k]
  simp_rw [mul_assoc, Finset.prod_mul_distrib]
  ring

/-- At positive regulator every attached connected open-line contribution is energy-first
integrable, at any grading. -/
theorem jointEnergyFirstIntegrable_openLine_graded {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ) (hε : 0 < P.ε)
    (hE : QED.ThreeLoop.IsOpenLineOnly C) (hA : ExternalsAttached C) (hV : VerticesConnected C)
    (pOut pIn kIn : Fin 1 → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) (c : ℂ) :
    QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      c * regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  classical
  rcases Nat.eq_zero_or_pos (loopCount C) with hL | hL
  · exact QED.GradedProof.X0.jointEnergyFirstIntegrable_of_loopCount_eq_zero _ hL
  simp only [Graded.regulatedAmplitude, Graded.contractionAmplitude, Finset.mul_sum]
  apply jointEnergyFirstIntegrable_sum'
  intro φ _
  apply jointEnergyFirstIntegrable_sum'
  intro α _
  apply jointEnergyFirstIntegrable_sum'
  intro β _
  apply jointEnergyFirstIntegrable_sum'
  intro lor _
  let ind : ℂ := if (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) ∧
      (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) ∧
      (∀ j a, C.1.2 (.inl j) = .inr a → lor a = μ j) then 1 else 0
  simpa only [setE_vertexFun, ind, mul_assoc] using
    setE_term_integrable P Φ D φ g hε hE hA hV hL pOut pIn kIn α β lor
      (c * (loopWeight Φ C φ : ℂ) * ind)

end QED.ChainProof.SetELink

end
