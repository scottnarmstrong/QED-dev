/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestLines

/-!
# The amplitude of the attached graph

The regulated amplitude of `attach B` is the one-loop vertex chain whose photon carries the
regulated amplitude of `B`. The flavour of the open line is fixed, and the closed loops with their
regulator weights are those of `B`.
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.OneLoop
open QED.TwoLoop.Insertion (vertexChain)

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 0 2 κ}
  {a₀ a₁ : Wick.PhotonSlot κ}

/-! ### Functions on the fields of the attached graph -/

/-- A function on the fermion fields, from its values on the open line and on the inner graph. -/
def onFermions {T : Type} (a : Fin 3 → T) (α : Wick.FermionVertex κ → T) :
    Wick.FermionVertex (kinds κ) → T := Sum.elim a α ∘ (fermions κ).symm

/-- A function on the photon fields, from its values on the open line and on the inner graph. -/
def onPhotons {T : Type} (a : Fin 3 → T) (α : Wick.PhotonSlot κ → T) :
    Wick.PhotonSlot (kinds κ) → T := Sum.elim a α ∘ (photons κ).symm

section Values
variable {T : Type} (a : Fin 3 → T)

theorem onFermions_at (α : Wick.FermionVertex κ → T) (i : Fin 3) :
    onFermions a α (fermionAt κ i) = a i :=
  congrArg (Sum.elim a α) ((fermions κ).symm_apply_apply (.inl i))

theorem onFermions_in (α : Wick.FermionVertex κ → T) (t : Wick.FermionVertex κ) :
    onFermions a α (fermionIn t) = α t :=
  congrArg (Sum.elim a α) ((fermions κ).symm_apply_apply (.inr t))

theorem onPhotons_at (α : Wick.PhotonSlot κ → T) (i : Fin 3) :
    onPhotons a α (photonAt κ i) = a i :=
  congrArg (Sum.elim a α) ((photons κ).symm_apply_apply (.inl i))

theorem onPhotons_in (α : Wick.PhotonSlot κ → T) (t : Wick.PhotonSlot κ) :
    onPhotons a α (photonIn t) = α t :=
  congrArg (Sum.elim a α) ((photons κ).symm_apply_apply (.inr t))

end Values

def fermionFunctions (T : Type) (κ : Fin N → Wick.VertexKind) :
    (Fin 3 → T) × (Wick.FermionVertex κ → T) ≃ (Wick.FermionVertex (kinds κ) → T) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (fermions κ) (Equiv.refl _))

def photonFunctions (T : Type) (κ : Fin N → Wick.VertexKind) :
    (Fin 3 → T) × (Wick.PhotonSlot κ → T) ≃ (Wick.PhotonSlot (kinds κ) → T) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (photons κ) (Equiv.refl _))

theorem fermionFunctions_apply {T : Type} (a : Fin 3 → T) (α : Wick.FermionVertex κ → T) :
    fermionFunctions T κ (a, α) = onFermions a α := rfl

theorem photonFunctions_apply {T : Type} (a : Fin 3 → T) (α : Wick.PhotonSlot κ → T) :
    photonFunctions T κ (a, α) = onPhotons a α := rfl

theorem sum_fermions (F : (Wick.FermionVertex (kinds κ) → Fin 4) → ℂ) :
    ∑ α, F α = ∑ a : Fin 3 → Fin 4, ∑ α : Wick.FermionVertex κ → Fin 4, F (onFermions a α) := by
  rw [← Equiv.sum_comp (fermionFunctions (Fin 4) κ) F, Fintype.sum_prod_type]
  rfl

theorem sum_photons (F : (Wick.PhotonSlot (kinds κ) → Fin 4) → ℂ) :
    ∑ α, F α = ∑ a : Fin 3 → Fin 4, ∑ α : Wick.PhotonSlot κ → Fin 4, F (onPhotons a α) := by
  rw [← Equiv.sum_comp (photonFunctions (Fin 4) κ) F, Fintype.sum_prod_type]
  rfl

theorem sum_triple (F : (Fin 3 → Fin 4) → ℂ) : ∑ a, F a = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 3 => Fin 4) F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 => Fin 4), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 4)).symm]
  refine Finset.sum_congr rfl fun z _ => congrArg F ?_
  funext i
  fin_cases i <;> rfl

/-! ### The vertices -/

section Vertices
variable (e : ℝ) (α β : Wick.FermionVertex (kinds κ) → Fin 4)
  (lor : Wick.PhotonSlot (kinds κ) → Fin 4) (kψ : Wick.FermionVertex (kinds κ) → Fin 4 → ℝ)
  (kA : Wick.PhotonSlot (kinds κ) → Fin 4 → ℝ) (d₁ d₂ dm d₃ m : ℝ)

theorem factor_corner (i : Fin 3) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor kψ kA (corner i) =
      I * e * Dirac.gamma (lor (photonAt κ i)) (α (fermionAt κ i)) (β (fermionAt κ i)) := by
  fin_cases i <;> rfl

theorem factor_place (t : Fin N) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor kψ kA (place t) =
      Wick.vertexFactor (κ := κ) e d₁ d₂ dm d₃ m (α ∘ fermionIn) (β ∘ fermionIn) (lor ∘ photonIn)
        (kψ ∘ fermionIn) (kA ∘ photonIn) t := rfl

end Vertices

theorem prod_vertices (f : Fin (N + 3) → ℂ) :
    ∏ t, f t = f (corner 0) * f (corner 1) * f (corner 2) * ∏ t : Fin N, f (place t) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [corner, mul_assoc]

/-! ### The outer factor -/

variable (P : Params) {F : Type} (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)

/-- The factor of the open line and of its two photon lines, with electron mass `m`, electron
momenta `x`, `y` and photon momentum `k`. The photon that leaves the outgoing vertex ends at the
index `a`, the other at `b`. -/
def outer (m : ℝ) (μ i j : Fin 4) (x y k : Vec) (a b : Fin 4) : ℂ :=
  vertexChain P.e μ (electronPropagator m P.ε x) (electronPropagator m P.ε y)
    (fun ν ρ => photonPropagator P.mγ P.Λ P.ε k ρ a * photonPropagator P.mγ P.Λ P.ε (-k) ν b) i j

/-- One summand of the outer factor, at spinor indices `a`, `b` and photon indices `c`. -/
def outerTerm (m : ℝ) (x y k : Vec) (a b c : Fin 3 → Fin 4) (u v : Fin 4) : ℂ :=
  (I * P.e * Dirac.gamma (c 0) (a 0) (b 0)) * (I * P.e * Dirac.gamma (c 1) (a 1) (b 1)) *
    (I * P.e * Dirac.gamma (c 2) (a 2) (b 2)) *
    ((1 / I * electronPropagator m P.ε x (b 0) (a 1)) *
      (1 / I * electronPropagator m P.ε y (b 1) (a 2))) *
    ((1 / I * photonPropagator P.mγ P.Λ P.ε k (c 0) u) *
      (1 / I * photonPropagator P.mγ P.Λ P.ε (-k) (c 2) v))

theorem sum_six (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ r, ∑ n, f a b c d r n = ∑ n, ∑ r, ∑ b, ∑ d, ∑ a, ∑ c, f a b c d r n := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun t => (t.2.2.2.2.2, t.2.2.2.2.1, t.2.1, t.2.2.2.1, t.1, t.2.2.1),
      fun t => (t.2.2.2.2.1, t.2.2.1, t.2.2.2.2.2, t.2.2.2.1, t.2.1, t.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

theorem sum_outerTerm (m : ℝ) (μ i j : Fin 4) (x y k : Vec) (u v : Fin 4) :
    ∑ a : Fin 3 → Fin 4, ∑ b : Fin 3 → Fin 4, ∑ c : Fin 3 → Fin 4,
      (if a 0 = i ∧ b 2 = j ∧ c 1 = μ then 1 else 0) * outerTerm P m x y k a b c u v =
    ((2 * Real.pi) ^ 4 : ℝ) * (1 / I) * outer P m μ i j x y k u v := by
  have hpi : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact ofReal_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have h1 : ∑ a : Fin 3 → Fin 4, ∑ b : Fin 3 → Fin 4, ∑ c : Fin 3 → Fin 4,
      (if a 0 = i ∧ b 2 = j ∧ c 1 = μ then (1 : ℂ) else 0) * outerTerm P m x y k a b c u v =
      ∑ a₁, ∑ a₂, ∑ b₀, ∑ b₁, ∑ ρ, ∑ ν,
        outerTerm P m x y k ![i, a₁, a₂] ![b₀, b₁, j] ![ρ, μ, ν] u v := by
    simp only [sum_triple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_eq_single j (fun a _ h => by simp [h]) (by simp)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_eq_single μ (fun a _ h => by simp [h]) (by simp)]
    simp
  rw [h1]
  simp only [outer, vertexChain, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_six]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₀ _ => ?_
  simp only [outerTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp

/-! ### One flavouring -/

section Body
variable {nf nA M : ℕ} {κ' : Fin M → Wick.VertexKind} (C : Contraction nf nA κ')
  (φ : Flavoring F κ') (g : Grading κ') (pIn : Fin nf → Vec) (kIn : Fin nA → Vec)
  (k : Line C → Vec) (α β : Wick.FermionVertex κ' → Fin 4) (lor : Wick.PhotonSlot κ' → Fin 4)

/-- The factor of one vertex in the frozen amplitude. -/
def vertexAt (t : Fin M) : ℂ :=
  let lv : ℕ := if h : κ' t = .gauge then 0 else g ⟨t, h⟩
  let fl : F := if h : κ' t = .photonCt then Φ.openLine else φ ⟨t, h⟩
  let c : ℝ := P.e ^ (2 * (lv + 1))
  Wick.vertexFactor P.e (c * D.d₁ fl lv) (c * D.d₂ fl lv) (c * D.dm fl lv) (c * D.d₃ lv)
    (Φ.mass fl) α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t

open scoped Classical in
/-- The summand of the frozen amplitude without the conditions on the external indices. -/
def body : ℂ :=
  (∏ t, vertexAt P Φ D C φ g pIn kIn k α β lor t) *
    (∏ f : FermionLine C, (1 / I) *
      electronPropagator (Φ.mass (φ f.1)) P.ε (k (.inl f)) (β f.1) (α f.tail)) *
    ∏ g' : PhotonLine C, (1 / I) *
      photonPropagator P.mγ P.Λ P.ε (k (.inr g')) (lor g'.1) (lor g'.head)

end Body

variable (h : Legs B a₀ a₁) (φ : Flavoring F κ) (x y k : Vec) (q : Line B → Vec)
  (pIn kIn : Fin 1 → Vec)

theorem body_attach (a b c : Fin 3 → Fin 4) (α β : Wick.FermionVertex κ → Fin 4)
    (l : Wick.PhotonSlot κ → Fin 4) :
    body P Φ D (attach B) (onFermions (fun _ => Φ.openLine) φ) (attachGrade g) pIn kIn
        (spread h x y k q) (onFermions a α) (onFermions b β) (onPhotons c l) =
      outerTerm P (Φ.mass Φ.openLine) x y k a b c (l a₀) (l a₁) *
        body P Φ D B φ g ![] ![k, -k] q α β l := by
  classical
  unfold body
  rw [prod_vertices, ← Equiv.prod_comp (electrons B), ← Equiv.prod_comp (lights h),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  have hv (t : Fin N) : vertexAt P Φ D (attach B) (onFermions (fun _ => Φ.openLine) φ)
      (attachGrade g) pIn kIn (spread h x y k q) (onFermions a α) (onFermions b β)
      (onPhotons c l) (place t) = vertexAt P Φ D B φ g ![] ![k, -k] q α β l t := by
    unfold vertexAt
    dsimp only
    rw [factor_place]
    have e1 : onFermions a α ∘ fermionIn (κ := κ) = α := funext (onFermions_in a α)
    have e2 : onFermions b β ∘ fermionIn (κ := κ) = β := funext (onFermions_in b β)
    have e3 : onPhotons c l ∘ photonIn (κ := κ) = l := funext (onPhotons_in c l)
    have e4 : psiMomentum₂ (attach B) pIn (spread h x y k q) ∘ fermionIn (κ := κ) =
        psiMomentum₂ B ![] q := funext (psi_spread h x y k q pIn)
    have e5 : photonMomentum₂ (attach B) kIn (spread h x y k q) ∘ photonIn (κ := κ) =
        photonMomentum₂ B ![k, -k] q := funext (photon_spread h x y k q kIn)
    rw [e1, e2, e3, e4, e5]
    have hf : (if h : kinds κ (place t) = .photonCt then Φ.openLine else
        onFermions (fun _ => Φ.openLine) φ ⟨place t, h⟩) =
        if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩ := by
      by_cases ht : κ t = .photonCt
      · rw [dite_eq_left ht, dite_eq_left (show kinds κ (place t) = _ from ht)]
      · rw [dite_eq_right ht, dite_eq_right (show ¬ kinds κ (place t) = _ from ht)]
        exact onFermions_in _ φ ⟨t, ht⟩
    rw [hf]
    rfl
  rw [Finset.prod_congr rfl fun t _ => hv t]
  have hf (f : FermionLine B) : (electrons B (.inr f)).1 = fermionIn f.1 := rfl
  have hu (u : PhotonLine B) : (lights h (.inr u)).1 = photonIn u.1 := rfl
  have h0 : (electrons B (.inl 0)).1 = fermionAt κ 0 := rfl
  have h1 : (electrons B (.inl 1)).1 = fermionAt κ 1 := rfl
  have h2 : (lights h (.inl 0)).1 = photonAt κ 0 := rfl
  have h3 : (lights h (.inl 1)).1 = photonAt κ 2 := rfl
  have hc (i : Fin 3) : vertexAt P Φ D (attach B) (onFermions (fun _ => Φ.openLine) φ)
      (attachGrade g) pIn kIn (spread h x y k q) (onFermions a α) (onFermions b β)
      (onPhotons c l) (corner i) = I * P.e * Dirac.gamma (c i) (a i) (b i) := by
    unfold vertexAt
    dsimp only
    rw [factor_corner, onFermions_at, onFermions_at, onPhotons_at]
  simp only [hc, spread_electron, spread_light, tail_zero, tail_one, tail_in, head_zero,
    head_one, head_in, hf, hu, h0, h1, h2, h3, onFermions_at, onFermions_in, onPhotons_at,
    onPhotons_in, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, outerTerm]
  ring

end

end QED.FourLoop.DressedLoop.Nest

end
