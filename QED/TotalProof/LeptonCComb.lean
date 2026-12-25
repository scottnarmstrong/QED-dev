/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.VertexTwo
public import QED.GradedProof.SE2Decomp
public import QED.LeptonProof.HMFlavourLoop
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.SelfEnergySelPart

import QED.TwoLoop.ClassLimitVP
import QED.TwoLoop.LimitMirror

/-!
# Diagrams linear in one vacuum-polarization element: combinations of flavour data

A contraction in the class `CombClass` contains exactly one of the following: a closed fermion
loop, a level-`0` `photonCt` vertex, or a level-`1` counterterm vertex on the open line; every
other counterterm vertex is of level `0` and on the open line. Its amplitude is linear in the loop
measure `∑_f c_f δ_{M_f}`, in `d₃ 0` and in the level-`1` coefficients of the open line together.
So if flavour data and counterterms `(Φ, D)` are a combination `∑_j w_j (Ψ_j, E_j)` in this sense
(`CombData`), the amplitudes, the values, the selected parts and the family vertices of such
contractions are the same combination (`regulatedAmplitude_comb`, `contractionValue_comb`,
`selectedPart_comb`, `familyVertex_comb`, `selfEnergySelPart_comb`).
-/

@[expose] public section

open Complex Filter Topology
open QED.WickModel (Params Contraction loopCount lineMomentum₂ fermionSign Line)
open QED.Graded
open QED.Lepton.Proof.HM (IsSimple HasLoop loopAmp biFlavors loopFlavoring
  regulatedAmplitude₂_of_hasLoop regulatedAmplitude₂_of_not_hasLoop)
open QED.GradedProof (CtReaches)

namespace QED.TotalProof.LeptonC

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {F G J : Type}

/-! ### Linearity in one counterterm vertex -/

/-- The vertex factor is linear in the coefficients that it reads. -/
theorem vertexFactor_sum (S : Finset J) (w : J → ℝ) (e m : ℝ) (a b c d : J → ℝ) {A B C D : ℝ}
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) (t : Fin N)
    (h0 : κ t ≠ .gauge) (hG : κ t = .gaugeCt → A = ∑ j ∈ S, w j * a j)
    (hF : κ t = .fermionCt → B = ∑ j ∈ S, w j * b j ∧ C = ∑ j ∈ S, w j * c j)
    (hP : κ t = .photonCt → D = ∑ j ∈ S, w j * d j) :
    Wick.vertexFactor e A B C D m α β lor kψ kA t =
      ∑ j ∈ S, (w j : ℂ) * Wick.vertexFactor e (a j) (b j) (c j) (d j) m α β lor kψ kA t := by
  unfold Wick.vertexFactor
  split <;> rename_i h
  · exact absurd h h0
  · rw [hG h]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [(hF h).1, (hF h).2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [hP h]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The amplitude is linear in one counterterm vertex** `t₀`, the coefficients read by the
others being the same. -/
theorem contractionAmplitude₂_sum (S : Finset J) (w : J → ℝ) (Q : Params) (R : J → Params)
    (Φ : Lepton.Flavors F) (C : Contraction nf nA κ) (φ : Lepton.Flavoring Φ κ) (t₀ : Fin N)
    (h0 : κ t₀ ≠ .gauge)
    (hR : ∀ j ∈ S, (R j).e = Q.e ∧ (R j).m = Q.m ∧ (R j).mγ = Q.mγ ∧ (R j).Λ = Q.Λ ∧
      (R j).ε = Q.ε)
    (hG : κ t₀ = .gaugeCt → Q.δ₁ = ∑ j ∈ S, w j * (R j).δ₁)
    (hF : κ t₀ = .fermionCt → Q.δ₂ = ∑ j ∈ S, w j * (R j).δ₂ ∧ Q.δm = ∑ j ∈ S, w j * (R j).δm)
    (hP : κ t₀ = .photonCt → Q.δ₃ = ∑ j ∈ S, w j * (R j).δ₃)
    (hG' : ∀ t, t ≠ t₀ → κ t = .gaugeCt → ∀ j ∈ S, (R j).δ₁ = Q.δ₁)
    (hF' : ∀ t, t ≠ t₀ → κ t = .fermionCt → ∀ j ∈ S, (R j).δ₂ = Q.δ₂ ∧ (R j).δm = Q.δm)
    (hP' : ∀ t, t ≠ t₀ → κ t = .photonCt → ∀ j ∈ S, (R j).δ₃ = Q.δ₃)
    (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    Lepton.contractionAmplitude₂ Q Φ C φ pIn kIn k αOut βIn μ =
      ∑ j ∈ S, (w j : ℂ) * Lepton.contractionAmplitude₂ (R j) Φ C φ pIn kIn k αOut βIn μ := by
  classical
  unfold Lepton.contractionAmplitude₂
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
    vertexFactor_sum S w Q.e Q.m (fun j => (R j).δ₁) (fun j => (R j).δ₂) (fun j => (R j).δm)
      (fun j => (R j).δ₃) _ _ _ _ _ t₀ h0 hG hF hP]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨he, hm, hγ, hΛ, hε⟩ := hR j hj
  have hv : ∏ t ∈ Finset.univ.erase t₀, Wick.vertexFactor Q.e (R j).δ₁ (R j).δ₂ (R j).δm (R j).δ₃
        Q.m α β lor (QED.WickModel.psiMomentum₂ C pIn k) (QED.WickModel.photonMomentum₂ C kIn k) t =
      ∏ t ∈ Finset.univ.erase t₀, Wick.vertexFactor Q.e Q.δ₁ Q.δ₂ Q.δm Q.δ₃
        Q.m α β lor (QED.WickModel.psiMomentum₂ C pIn k) (QED.WickModel.photonMomentum₂ C kIn k) t :=
    Finset.prod_congr rfl fun t ht => GradedProof.vertexFactor_congr Q.e (R j).δ₁ (R j).δ₂
      (R j).δm (R j).δ₃ Q.m Q.δ₁ Q.δ₂ Q.δm Q.δ₃ Q.m α β lor _ _ t
      (fun h => hG' t (Finset.ne_of_mem_erase ht) h j hj)
      (fun h => ⟨(hF' t (Finset.ne_of_mem_erase ht) h j hj).1,
        (hF' t (Finset.ne_of_mem_erase ht) h j hj).2, rfl⟩)
      (fun h => hP' t (Finset.ne_of_mem_erase ht) h j hj)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), he, hm, hγ, hΛ, hε, hv]
  ring

/-- Without a `photonCt` vertex the amplitude does not read `δ₃`. -/
theorem contractionAmplitude₂_congr_δ₃ (Q R : Params) (Φ : Lepton.Flavors F)
    (C : Contraction nf nA κ) (φ : Lepton.Flavoring Φ κ) (hκ : ∀ t, κ t ≠ .photonCt)
    (h : R = { Q with δ₃ := R.δ₃ })
    (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    Lepton.contractionAmplitude₂ R Φ C φ pIn kIn k αOut βIn μ =
      Lepton.contractionAmplitude₂ Q Φ C φ pIn kIn k αOut βIn μ := by
  rw [h]
  unfold Lepton.contractionAmplitude₂
  simp only [GradedProof.vertexFactor_congr Q.e Q.δ₁ Q.δ₂ Q.δm R.δ₃ Q.m Q.δ₁ Q.δ₂ Q.δm Q.δ₃ Q.m
    _ _ _ _ _ _ (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) fun h => absurd h (hκ _)]

/-! ### Combinations of flavour data -/

/-- **`(Φ, D)` is the combination `∑_j w_j (Ψ_j, E_j)`**: the same open-line mass and level-`0`
open-line counterterms, and the loop measure, `d₃ 0` and the level-`1` open-line counterterms
combined with the weights `w`. -/
structure CombData [Fintype F] [Fintype G] (S : Finset J) (w : J → ℝ) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (Ψ : J → Lepton.Flavors G) (E : J → Counterterms G) : Prop where
  mass : ∀ j ∈ S, (Ψ j).mass (Ψ j).openLine = Φ.mass Φ.openLine
  loop : ∀ H : ℝ → ℂ, ∑ f, (Φ.coeff f : ℂ) * H (Φ.mass f) =
    ∑ j ∈ S, (w j : ℂ) * ∑ f, ((Ψ j).coeff f : ℂ) * H ((Ψ j).mass f)
  d₁ : ∀ j ∈ S, (E j).d₁ (Ψ j).openLine 0 = D.d₁ Φ.openLine 0
  d₂ : ∀ j ∈ S, (E j).d₂ (Ψ j).openLine 0 = D.d₂ Φ.openLine 0
  dm : ∀ j ∈ S, (E j).dm (Ψ j).openLine 0 = D.dm Φ.openLine 0
  d₃ : D.d₃ 0 = ∑ j ∈ S, w j * (E j).d₃ 0
  d₁' : D.d₁ Φ.openLine 1 = ∑ j ∈ S, w j * (E j).d₁ (Ψ j).openLine 1
  d₂' : D.d₂ Φ.openLine 1 = ∑ j ∈ S, w j * (E j).d₂ (Ψ j).openLine 1
  dm' : D.dm Φ.openLine 1 = ∑ j ∈ S, w j * (E j).dm (Ψ j).openLine 1

/-- **The contractions with exactly one vacuum-polarization element**: a closed loop, a level-`0`
`photonCt` vertex, or a level-`1` counterterm vertex on the open line. -/
def CombClass (C : Contraction nf nA κ) (g : Grading κ) : Prop :=
  IsSimple C ∧
    ((HasLoop C ∧ (∀ t, g t = 0) ∧ ∀ t, κ t ≠ .photonCt) ∨
      (¬ HasLoop C ∧ (∀ t, g t = 0) ∧ ∃ t₀, κ t₀ = .photonCt ∧ ∀ t, κ t = .photonCt → t = t₀) ∨
      (¬ HasLoop C ∧ (∀ t, g t = 1) ∧ ∃ t₀, κ t₀ ≠ .gauge ∧ κ t₀ ≠ .photonCt ∧
        ∀ t, κ t ≠ .gauge → t = t₀))

theorem ctReaches_of_isSimple {C : Contraction nf nA κ} (hS : IsSimple C) : CtReaches C := by
  intro t ht
  by_contra h
  push Not at h
  exact ht (hS.1 t fun ⟨i, hi⟩ => h i hi.symm)

/-- The parameters that carry the level-`k` open-line counterterms of `D`. -/
def ctP (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (k : ℕ) : Params :=
  { P with
    m := Φ.mass Φ.openLine
    δ₁ := P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k
    δ₂ := P.e ^ (2 * (k + 1)) * D.d₂ Φ.openLine k
    δm := P.e ^ (2 * (k + 1)) * D.dm Φ.openLine k
    δ₃ := P.e ^ (2 * (k + 1)) * D.d₃ k }

theorem regulatedAmplitude_eq_ctP [Fintype F] [DecidableEq F] (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) {C : Contraction nf nA κ} (hS : IsSimple C) {g : Grading κ} {k₀ : ℕ}
    (hg : ∀ t, g t = k₀) (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      Lepton.regulatedAmplitude₂ (ctP P Φ D k₀) Φ C pIn kIn k αOut βIn μ :=
  GradedProof.regulatedAmplitude_eq_of_grading P (ctP P Φ D k₀) Φ D C (ctReaches_of_isSimple hS) g
    rfl rfl rfl rfl (fun t _ => by rw [hg]; rfl) (fun t _ => by rw [hg]; exact ⟨rfl, rfl, rfl⟩)
    (fun t _ => by rw [hg]; rfl) pIn kIn k αOut βIn μ

section Comb

variable [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] {S : Finset J} {w : J → ℝ}
  {Φ : Lepton.Flavors F} {D : Counterterms F} {Ψ : J → Lepton.Flavors G} {E : J → Counterterms G}

theorem mul_sum_comb (c : ℝ) (x : J → ℝ) :
    c * ∑ j ∈ S, w j * x j = ∑ j ∈ S, w j * (c * x j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The regulated amplitude of a combination.** -/
theorem regulatedAmplitude_comb (P : Params) (h : CombData S w Φ D Ψ E)
    {C : Contraction nf nA κ} {g : Grading κ} (hC : CombClass C g)
    (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      ∑ j ∈ S, (w j : ℂ) * regulatedAmplitude P (Ψ j) (E j) C g pIn kIn k αOut βIn μ := by
  obtain ⟨hS, ⟨hL, hg, hκ⟩ | ⟨hL, hg, t₀, ht₀, hu⟩ | ⟨hL, hg, t₀, ht₀, ht₁, hu⟩⟩ := hC
  · simp only [regulatedAmplitude_eq_ctP P _ _ hS hg, regulatedAmplitude₂_of_hasLoop _ _ hS hL]
    rw [h.loop fun M => loopAmp (ctP P Φ D 0) hS (Φ.mass Φ.openLine) M pIn kIn k αOut βIn μ]
    refine Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
    rw [h.mass j hj]
    refine congrArg _ (contractionAmplitude₂_congr_δ₃ (ctP P Φ D 0) (ctP P (Ψ j) (E j) 0)
      (biFlavors (Φ.mass Φ.openLine) ((Ψ j).mass f)) C (loopFlavoring _ hS true) hκ ?_
      pIn kIn k αOut βIn μ).symm
    simp only [ctP, h.mass j hj, h.d₁ j hj, h.d₂ j hj, h.dm j hj]
  · simp only [regulatedAmplitude_eq_ctP P _ _ hS hg, regulatedAmplitude₂_of_not_hasLoop _ _ hS hL]
    rw [Finset.sum_congr rfl fun j hj => by rw [h.mass j hj]]
    refine contractionAmplitude₂_sum S w (ctP P Φ D 0) (fun j => ctP P (Ψ j) (E j) 0)
      (biFlavors (Φ.mass Φ.openLine) (Φ.mass Φ.openLine)) C (loopFlavoring _ hS true) t₀
      (by rw [ht₀]; exact fun h => Wick.VertexKind.noConfusion h)
      (fun j hj => ⟨rfl, h.mass j hj, rfl, rfl, rfl⟩)
      (fun h' => absurd (ht₀.symm.trans h') fun h => Wick.VertexKind.noConfusion h)
      (fun h' => absurd (ht₀.symm.trans h') fun h => Wick.VertexKind.noConfusion h)
      (fun _ => ?_) (fun t _ _ j hj => ?_) (fun t _ _ j hj => ⟨?_, ?_⟩)
      (fun t ht h' => absurd (hu t h') ht) pIn kIn k αOut βIn μ
    · simp only [ctP, h.d₃, mul_sum_comb]
    · simp only [ctP, h.d₁ j hj]
    · simp only [ctP, h.d₂ j hj]
    · simp only [ctP, h.dm j hj]
  · simp only [regulatedAmplitude_eq_ctP P _ _ hS hg, regulatedAmplitude₂_of_not_hasLoop _ _ hS hL]
    rw [Finset.sum_congr rfl fun j hj => by rw [h.mass j hj]]
    have hne : ∀ t, t ≠ t₀ → κ t = .gauge := fun t ht => by
      by_contra h'
      exact ht (hu t h')
    refine contractionAmplitude₂_sum S w (ctP P Φ D 1) (fun j => ctP P (Ψ j) (E j) 1)
      (biFlavors (Φ.mass Φ.openLine) (Φ.mass Φ.openLine)) C (loopFlavoring _ hS true) t₀ ht₀
      (fun j hj => ⟨rfl, h.mass j hj, rfl, rfl, rfl⟩) (fun _ => ?_) (fun _ => ⟨?_, ?_⟩)
      (fun h' => absurd h' ht₁)
      (fun t ht h' => absurd ((hne t ht).symm.trans h') fun h => Wick.VertexKind.noConfusion h)
      (fun t ht h' => absurd ((hne t ht).symm.trans h') fun h => Wick.VertexKind.noConfusion h)
      (fun t ht h' => absurd ((hne t ht).symm.trans h') fun h => Wick.VertexKind.noConfusion h)
      pIn kIn k αOut βIn μ
    · simp only [ctP, h.d₁', mul_sum_comb]
    · simp only [ctP, h.d₂', mul_sum_comb]
    · simp only [ctP, h.dm', mul_sum_comb]

/-- **The value of a combination**, when every term is integrable. -/
theorem contractionValue_comb (P : Params) (h : CombData S w Φ D Ψ E)
    {C : Contraction nf nA κ} {g : Grading κ} (hC : CombClass C g)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4)
    (μ : Fin nA → Fin 4)
    (hI : ∀ j ∈ S, QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude P (Ψ j) (E j) C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ) :
    contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      ∑ j ∈ S, (w j : ℂ) * contractionValue P (Ψ j) (E j) C g pOut pIn kIn αOut βIn μ := by
  unfold contractionValue
  rw [← GradedProof.SE2.jointEnergyFirstIntegral_sum S (fun j => (w j : ℂ)) _ hI]
  refine congrArg _ (funext fun ℓ => ?_)
  rw [regulatedAmplitude_comb P h hC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The selected part of a combination.** -/
theorem selectedPart_comb (P : Params) (h : CombData S w Φ D Ψ E)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf nA κ → Grading κ → Prop)
    (K : ℕ) (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4)
    (hSel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (g : Grading κ), gradedOrder κ g = K →
      ∀ C : Contraction nf nA κ, Sel C g → CombClass C g ∧
        ∀ j ∈ S, QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
          (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
            regulatedAmplitude P (Ψ j) (E j) C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ)
              αOut βIn μ) :
    selectedPart P Φ D nf nA Sel K pOut pIn kIn αOut βIn μ =
      ∑ j ∈ S, (w j : ℂ) * selectedPart P (Ψ j) (E j) nf nA Sel K pOut pIn kIn αOut βIn μ := by
  classical
  unfold selectedPart
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨hcl, hI⟩ := hSel g (Finset.mem_filter.1 hg).2 C (Finset.mem_filter.1 hC).2
  rw [contractionValue_comb P h hcl _ _ _ _ _ _ hI]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Comb

end QED.TotalProof.LeptonC

end
