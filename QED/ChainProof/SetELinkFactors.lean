/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.Graded.ContractionAmplitude
public import QED.TwoLoop.ParametricBridge
import QED.GradedProof.X0OneCtVertex
import QED.TwoLoop.LoopBound

/-!
# Line factors of the graded open-line amplitude

Fermion counterterms are grouped with their incoming fermion propagators, whose
momenta they read. A direct attachment to the incoming external field gives a constant
factor. Every remaining photon propagator has its two Pauli–Villars denominators.
-/

public section

open Complex Matrix
open QED.WickModel QED.Graded

namespace QED.ChainProof.SetELink

open QED.TwoLoop.Bridge (propDenom electronNumerator electronPropagator_apply
  photonPropagator_eq_mul)
open QED.TwoLoop.LoopBound (fermionExt apply_inr_fermionExt)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

private noncomputable def setE_inputVertex (hA : ExternalsAttached C) (hno : ∀ t, κ t ≠ .photonCt) :
    FermionLine C ⊕ Fin 1 ≃ Fin N :=
  Equiv.ofBijective
    (Sum.elim (fun f => f.1.1) (fun i => (fermionExt hA i).1))
    (by
      constructor
      · rintro (f | i) (f' | j) h
        · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
        · have hf := f.2
          have he : f.1 = fermionExt hA j := Subtype.ext h
          rw [he, apply_inr_fermionExt] at hf
          cases hf
        · have hf := f'.2
          have he : f'.1 = fermionExt hA i := Subtype.ext h.symm
          rw [he, apply_inr_fermionExt] at hf
          cases hf
        · exact congrArg Sum.inr (Subsingleton.elim _ _)
      · intro t
        let v : Wick.FermionVertex κ := ⟨t, hno t⟩
        rcases h : C.1.1 (.inr v) with j | u
        · refine ⟨.inr j, ?_⟩
          exact congrArg Subtype.val
            (Sum.inr_injective (C.1.1.injective ((apply_inr_fermionExt hA j).trans h.symm)))
        · exact ⟨.inl ⟨v, by simp [h]⟩, rfl⟩)

private theorem setE_psi_inl_of_apply {v : Wick.FermionVertex κ} {j : Fin 1}
    (h : C.1.1 (.inr v) = .inl j) (pIn : Fin 1 → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ) :
    psiMomentum₂ C pIn k v = pIn j := by
  unfold psiMomentum₂
  split
  · rename_i j' hj
    exact congrArg pIn (Sum.inl_injective (hj.symm.trans h))
  · rename_i _ hr
    simp [h] at hr

private theorem setE_psi_at_fermion (f : FermionLine C) (pIn : Fin 1 → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) :
    psiMomentum₂ C pIn k f.1 = k (.inl f) := by
  unfold psiMomentum₂
  split
  · rename_i j hj
    have := f.2
    simp [hj] at this
  · rfl

variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
  (φ : Flavoring F κ) (g : Grading κ)
  (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)

@[expose] noncomputable def setE_vertexFun
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) : ℂ :=
  let lv : ℕ := if h : κ t = .gauge then 0 else g ⟨t, h⟩
  let fl : F := if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩
  let c : ℝ := P.e ^ (2 * (lv + 1))
  Wick.vertexFactor P.e (c * D.d₁ fl lv) (c * D.d₂ fl lv) (c * D.dm fl lv)
    (c * D.d₃ lv) (Φ.mass fl) α β lor kψ kA t

private theorem setE_vertexFactor_subst (e δ₁ δ₂ δm δ₃ m : ℝ)
    (v : Wick.FermionVertex κ)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) :
    Wick.vertexFactor e δ₁ δ₂ δm δ₃ m α β lor kψ kA v.1 =
      Wick.vertexFactor e δ₁ δ₂ δm δ₃ m α β lor (fun _ => kψ v) 0 v.1 := by
  unfold Wick.vertexFactor
  split <;> try rfl
  next h => exact (v.2 h).elim

private theorem setE_vertexFactor_affine (e δ₁ δ₂ δm δ₃ m : ℝ)
    (v : Wick.FermionVertex κ) :
    ∃ c : ℂ, ∃ d : Fin 4 → ℂ, ∀ k : Fin 4 → ℝ,
      Wick.vertexFactor e δ₁ δ₂ δm δ₃ m α β lor (fun _ => k) 0 v.1 =
        c + ∑ j, d j * (k j : ℂ) ∧ (κ v.1 ≠ .fermionCt → d = 0) := by
  unfold Wick.vertexFactor
  split
  · rename_i h
    let a : Wick.PhotonSlot κ := ⟨v.1, ⟨0, by simp [h, Wick.VertexKind.photonSlots]⟩⟩
    exact ⟨I * e * Dirac.gamma (lor a) (α v) (β v), 0, fun k => by simp [a]⟩
  · rename_i h
    let a : Wick.PhotonSlot κ := ⟨v.1, ⟨0, by simp [h, Wick.VertexKind.photonSlots]⟩⟩
    exact ⟨I * ((δ₁ * e : ℝ) : ℂ) * Dirac.gamma (lor a) (α v) (β v), 0, fun k => by simp [a]⟩
  · rename_i h
    obtain ⟨c, d, he⟩ := QED.GradedProof.X0.affine_fermionCt δ₂ (δm * m) (α v) (β v)
    exact ⟨c, d, fun k => ⟨he k, fun hn => False.elim (hn h)⟩⟩
  · rename_i h
    exact (v.2 h).elim

/-- At fixed spinor and Lorentz indices, the vertex product is a constant times one affine
factor for each internal incoming fermion line. Only fermion counterterms read that momentum. -/
theorem setE_vertex_product_factor {pIn kIn : Fin 1 → Fin 4 → ℝ}
    (hE : QED.ThreeLoop.IsOpenLineOnly C) (hA : ExternalsAttached C) :
    ∃ c : ℂ, ∃ u : FermionLine C → ℂ, ∃ w : FermionLine C → Fin 4 → ℂ,
      (∀ f, κ f.1.1 ≠ .fermionCt → w f = 0) ∧
      ∀ k : Line C → Fin 4 → ℝ,
        (∏ t, setE_vertexFun P Φ D φ g α β lor (psiMomentum₂ C pIn k)
          (photonMomentum₂ C kIn k) t) =
          c * ∏ f : FermionLine C, (u f + ∑ j, w f j * (k (.inl f) j : ℂ)) := by
  classical
  have hno (t : Fin N) : κ t ≠ .photonCt := by
    obtain ⟨v, hv, -⟩ := hE t
    exact hv ▸ v.2
  have hV (f : FermionLine C) :
      ∃ c : ℂ, ∃ d : Fin 4 → ℂ, ∀ k : Fin 4 → ℝ,
        setE_vertexFun P Φ D φ g α β lor (fun _ => k) 0 f.1.1 =
          c + ∑ j, d j * (k j : ℂ) ∧ (κ f.1.1 ≠ .fermionCt → d = 0) :=
    setE_vertexFactor_affine α β lor _ _ _ _ _ _ f.1
  choose u w hu using hV
  refine ⟨∏ j : Fin 1, setE_vertexFun P Φ D φ g α β lor (fun _ => pIn j) 0 (fermionExt hA j).1,
    u, w, fun f => (hu f 0).2, ?_⟩
  intro k
  rw [← (setE_inputVertex hA hno).prod_comp, Fintype.prod_sum_type]
  conv_rhs => rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro f _
    change setE_vertexFun P Φ D φ g α β lor (psiMomentum₂ C pIn k)
      (photonMomentum₂ C kIn k) f.1.1 = _
    calc
      _ = setE_vertexFun P Φ D φ g α β lor (fun _ => psiMomentum₂ C pIn k f.1) 0 f.1.1 :=
        setE_vertexFactor_subst α β lor _ _ _ _ _ _ f.1 _ _
      _ = _ := by rw [setE_psi_at_fermion]; exact (hu f _).1
  · apply Finset.prod_congr rfl
    intro j _
    change setE_vertexFun P Φ D φ g α β lor (psiMomentum₂ C pIn k)
      (photonMomentum₂ C kIn k) (fermionExt hA j).1 = _
    calc
      _ = setE_vertexFun P Φ D φ g α β lor
          (fun _ => psiMomentum₂ C pIn k (fermionExt hA j)) 0 (fermionExt hA j).1 :=
        setE_vertexFactor_subst α β lor _ _ _ _ _ _ (fermionExt hA j) _ _
      _ = _ := by rw [setE_psi_inl_of_apply (apply_inr_fermionExt hA j)]

end QED.ChainProof.SetELink

end
