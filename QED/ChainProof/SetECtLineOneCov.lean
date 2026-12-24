/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtLineOne
public import QED.ChainProof.SetECtLinePiece
public import QED.ChainProof.SetCLimCtCDPiece
public import QED.ChainProof.SetCLimCtCD01
public import QED.ChainProof.SetEFixedCt

/-!
# The one-loop graphs with two `fermionCt` are covariant families

`covFamily_seOneFF`: for the three graphs `seOneFF m`, at fixed `m_γ, Λ > 0`. With `A = m - k̸` and
`A X A = (D + iε) Y + c A`,
`S̃ X S̃ = D⁻² A X A = D⁻¹ Y + D⁻² c A + iε D⁻² Y` and
`S̃ X S̃ X S̃ = D⁻² Y X A + D⁻³ c A X A + iε D⁻³ Y X A`.
Hence the integrand is a sum of three products `denOne a b • vertexChain M M'`, the third with the
factor `iε`, where the numerator has degree at most `4` and `a + b ≥ 3` electron denominators
occur (`oneSplit`). Each product is a covariant family (`covFamily_pieceOne`).
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtLine

open QED.ChainProof.SetEFixed QED.ChainProof.SetEEnum
open QED.ChainProof.SetCPauli (mergeY mergeC electronInsertion_merge AffMat pieceLim pieceLim_entry
  pieceLim_map jointEnergyFirstIntegrable_affPoly_prod energyFirstIntegral_three)
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.TwoLoop.Bridge
open QED.TwoLoop.CountertermLimit QED.Dirac
open QED.TwoLoop.Insertion
open QED.Integration.TwoLoop (IntNoSubdivergenceRefined)
open QED.GradedProof.X0 (AffPoly)

/-! ### Covariant matrix polynomials -/

/-- `M` is a polynomial of degree `d` in shifted momenta and is covariant. -/
structure CovMat (d : ℕ) (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  aff : ∀ q, AffMat d fun k => M (q + k)
  map : ∀ {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}, IsSpinLift L S T →
    ∀ u, S * M (L *ᵥ u) * T = M u

namespace CovMat

variable {d d' : ℕ} {M M' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}

theorem mul (h : CovMat d M) (h' : CovMat d' M') : CovMat (d + d') fun k => M k * M' k :=
  ⟨fun q => (h.aff q).mul (h'.aff q), fun hL u => by rw [hL.mul_mul_mul, h.map hL, h'.map hL]⟩

theorem smul (c : ℂ) (h : CovMat d M) : CovMat d fun k => c • M k :=
  ⟨fun q => (h.aff q).smul c, fun hL u => by rw [Matrix.mul_smul, Matrix.smul_mul, h.map hL]⟩

theorem electronNumerator (m : ℝ) : CovMat 1 (QED.TwoLoop.Bridge.electronNumerator m) :=
  ⟨AffMat.electronNumerator m, fun hL u => hL.mul_electronNumerator_mul m u⟩

theorem mergeY (m δ₂ δm : ℝ) : CovMat 1 (SetCPauli.mergeY m δ₂ δm) :=
  ⟨AffMat.mergeY m δ₂ δm, fun hL u => by
    have h := SetCPauli.mul_mergeY_mul hL m δ₂ δm u
    simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h⟩

theorem fermionCtMatrix (m δ₂ δm : ℝ) :
    CovMat 1 (QED.TwoLoop.Insertion.fermionCtMatrix δ₂ δm m) := by
  refine ⟨fun q => ?_, fun hL u => mul_fermionCtMatrix_mul hL δ₂ δm m u⟩
  have h := ((AffMat.electronNumerator m q).smul (-(δ₂ : ℂ))).add
    (AffMat.const 1 (((δ₂ : ℂ) * m + (δm * m : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)))
  refine (congrArg (AffMat 1) (funext fun k => ?_)).mp h
  simp only [QED.TwoLoop.Insertion.fermionCtMatrix, QED.TwoLoop.Bridge.electronNumerator]
  push_cast
  module

end CovMat

/-! ### The products -/

section Piece

variable (Q : Params)

/-- The inverse denominators: `a` outgoing and `b` incoming electron lines, and the photon. -/
noncomputable def denOne (a b : ℕ) (p p' : Fin 4 → ℝ) (ε : ℝ) (k : Fin 4 → ℝ) : ℂ :=
  ((propDenom Q.m ε (p' + k))⁻¹) ^ a * ((propDenom Q.m ε (p + k))⁻¹) ^ b *
    ((propDenom Q.mγ ε k)⁻¹ * (propDenom Q.Λ ε k)⁻¹)

variable (M M' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)

/-- The numerator. -/
noncomputable def numOne (p p' : Fin 4 → ℝ) (μ : Fin 4) (k : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  vertexChain Q.e μ (M (p' + k)) (M' (p + k)) (pvPhotonNum Q.mγ Q.Λ)

/-- The integral as a vertex. -/
noncomputable def pieceOne (a b : ℕ) (ε : ℝ) : VertexFun := fun p' p μ =>
  Matrix.of fun i j => QED.OneLoop.energyFirstIntegral fun k =>
    denOne Q a b p p' ε k * numOne Q M M' p p' μ k i j

variable {M M'} {d d' : ℕ} (hM : CovMat d M) (hM' : CovMat d' M') (hd : d + d' ≤ 4)
include hM hM' hd

theorem affMat_numOne (p p' : Fin 4 → ℝ) (μ : Fin 4) : AffMat 4 (numOne Q M M' p p' μ) := by
  intro i j
  unfold numOne vertexChain
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine AffPoly.const_mul _ (AffPoly.sum _ fun ν _ => AffPoly.sum _ fun ρ _ =>
    AffPoly.const_mul _ ?_)
  have h := ((((AffMat.const 0 (Dirac.gamma ρ)).mul (hM.aff p')).mul
    (AffMat.const 0 (Dirac.gamma μ))).mul (hM'.aff p)).mul (AffMat.const 0 (Dirac.gamma ν))
  exact (h i j).mono (by omega)

omit hd in
theorem numOne_map {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsSpinLift L S T) (p p' : Fin 4 → ℝ) (μ : Fin 4) (k : Fin 4 → ℝ) :
    S * numOne Q M M' (L *ᵥ p) (L *ᵥ p') μ (L *ᵥ k) * T =
      vecAct L (fun ν => numOne Q M M' p p' ν k) μ := by
  simp only [numOne, vertexChain_eq_chain, Matrix.mul_smul, Matrix.smul_mul, h.mul_chain_mul,
    tensorAct_pvPhotonNum h, ← Matrix.mulVec_add, hM.map h, hM'.map h]
  rw [QED.Dirac.vecAct_smul]

theorem integrable_pieceOne {a b : ℕ} (hab : 3 ≤ a + b) {ε : ℝ} (hε : 0 < ε) (p p' : Fin 4 → ℝ)
    (μ i j : Fin 4) : QED.TwoLoop.jointEnergyFirstIntegrable 1 fun ℓ =>
      denOne Q a b p p' ε (ℓ 0) * numOne Q M M' p p' μ (ℓ 0) i j := by
  have h := jointEnergyFirstIntegrable_affPoly_prod (ι := (Fin a ⊕ Fin b) ⊕ Fin 2)
    (Sum.elim (Sum.elim (fun _ => p') fun _ => p) fun _ => 0)
    (Sum.elim (fun _ => Q.m) ![Q.mγ, Q.Λ]) hε
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (affMat_numOne Q hM hM' hd p p' μ i j)
  refine (congrArg _ (funext fun ℓ => ?_)).mp h
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, denOne]
  simp only [add_comm (ℓ 0)]
  ring

end Piece

/-- The line kinds and masses of `denOne a b` with three auxiliary lines. -/
theorem exists_kinds (Q : Params) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) {a b : ℕ}
    (hab : (a, b) ∈ ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ))) :
    ∃ (n : ℕ) (_ : 7 ≤ n) (κ : Fin (n + 1) → LineKind) (Ms : Fin (n + 1) → ℝ),
      (∀ i, κ i ≠ .pho → Ms i ^ 2 = Q.m ^ 2) ∧
      (∀ i, κ i = .pho → min Q.mγ Q.Λ ^ 2 ≤ Ms i ^ 2) ∧
      IntNoSubdivergenceRefined 2 {0, 1, 2, 3} (fun i => (κ i).dir) ∧
      ({0, 1, 2, 3} : Finset (Fin (n + 1))).card = 4 ∧
      (∀ e ∈ ({0, 1, 2, 3} : Finset (Fin (n + 1))), κ e ≠ .aux) ∧
      ∀ (p p' : Fin 4 → ℝ) (ε : ℝ) (ℓ : Fin 2 → Fin 4 → ℝ),
        ∏ i, (propDenom (Ms i) ε ((κ i).lineMom p p' ℓ))⁻¹ =
          denOne Q a b p p' ε (ℓ 0) * ((propDenom Q.m ε (ℓ 1))⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := QED.TwoLoop.CountertermLimit.sq_min_le Q hmγ hΛ
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨7, le_rfl, ![.out, .out, .inn, .pho, .pho, .aux, .aux, .aux],
      ![Q.m, Q.m, Q.m, Q.mγ, Q.Λ, Q.m, Q.m, Q.m], fun i hi => ?_, fun i hi => ?_, by decide,
      by decide, by decide, fun p p' ε ℓ => ?_⟩
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
    · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, denOne, LineKind.lineMom,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
  · refine ⟨8, by norm_num, ![.out, .out, .inn, .inn, .pho, .pho, .aux, .aux, .aux],
      ![Q.m, Q.m, Q.m, Q.m, Q.mγ, Q.Λ, Q.m, Q.m, Q.m], fun i hi => ?_, fun i hi => ?_, by decide,
      by decide, by decide, fun p p' ε ℓ => ?_⟩
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
    · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, denOne, LineKind.lineMom,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
  · refine ⟨7, le_rfl, ![.out, .inn, .inn, .pho, .pho, .aux, .aux, .aux],
      ![Q.m, Q.m, Q.m, Q.mγ, Q.Λ, Q.m, Q.m, Q.m], fun i hi => ?_, fun i hi => ?_, by decide,
      by decide, by decide, fun p p' ε ℓ => ?_⟩
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
    · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, denOne, LineKind.lineMom,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
  · refine ⟨8, by norm_num, ![.out, .inn, .inn, .inn, .pho, .pho, .aux, .aux, .aux],
      ![Q.m, Q.m, Q.m, Q.m, Q.mγ, Q.Λ, Q.m, Q.m, Q.m], fun i hi => ?_, fun i hi => ?_, by decide,
      by decide, by decide, fun p p' ε ℓ => ?_⟩
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
    · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, denOne, LineKind.lineMom,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
  · refine ⟨8, by norm_num, ![.out, .out, .out, .inn, .pho, .pho, .aux, .aux, .aux],
      ![Q.m, Q.m, Q.m, Q.m, Q.mγ, Q.Λ, Q.m, Q.m, Q.m], fun i hi => ?_, fun i hi => ?_, by decide,
      by decide, by decide, fun p p' ε ℓ => ?_⟩
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
    · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, denOne, LineKind.lineMom,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring

/-- **The products are covariant families.** -/
theorem covFamily_pieceOne (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) {a b : ℕ}
    (hab : (a, b) ∈ ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ)))
    {M M' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {d d' : ℕ} (hM : CovMat d M)
    (hM' : CovMat d' M') (hd : d + d' ≤ 4) :
    CovFamily Q.m (EntryLim (pieceOne Q M M' a b)) := by
  obtain ⟨n, hn, κ, Ms, hMe, hMp, hcrit, hcard, hE, hfac⟩ := exists_kinds Q hmγ hΛ hab
  have hN := fun p p' μ i j => (affMat_numOne Q hM hM' hd p p' μ i j).isLoopPoly
  have hlim : ∀ p' p, IsPairQ Q.m p' p → EntryLim (pieceOne Q M M' a b) p' p
      (pieceLim (denOne Q a b p p') (numOne Q M M' p p')) := by
    intro p' p hpq μ i j
    obtain ⟨v, -, hT, hv⟩ := pieceLim_entry hn κ Ms hm (lt_min hmγ hΛ) hMe hMp hcrit hcard hE
      hpq.2.1 hpq.1 hpq.2.2.2.2.le (denOne Q a b p p') (numOne Q M M' p p') (hN p p')
      (fun ε _ ℓ => hfac p p' ε ℓ) μ i j
    rw [hv]
    exact hT
  refine covFamily_entryLim hm (fun p' p hpq => ⟨_, hlim p' p hpq⟩)
    fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  rw [hV.unique (hlim p' p hpq), hW.unique (hlim _ _ (isPairQ_map h hpq h0 h1))]
  exact pieceLim_map hn κ Ms hm (lt_min hmγ hΛ) hMe hMp hcrit hcard hE h (denOne Q a b)
    (numOne Q M M') hN (fun p p' ε _ ℓ => hfac p p' ε ℓ) (numOne_map Q hM hM' h) hpq.2.1 hpq.1
    hpq.2.2.2.2.le μ

/-! ### The split of the integrand -/

section Split

variable (Q : Params)

/-- `A X A`. -/
noncomputable def mAXA (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  electronNumerator Q.m k * fermionCtMatrix Q.δ₂ Q.δm Q.m k * electronNumerator Q.m k

/-- `Y X A`. -/
noncomputable def mYXA (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  mergeY Q.m Q.δ₂ Q.δm k * fermionCtMatrix Q.δ₂ Q.δm Q.m k * electronNumerator Q.m k

theorem covMat_mAXA : CovMat 3 (mAXA Q) :=
  ((CovMat.electronNumerator _).mul (CovMat.fermionCtMatrix _ _ _)).mul (CovMat.electronNumerator _)

theorem covMat_mYXA : CovMat 3 (mYXA Q) :=
  ((CovMat.mergeY _ _ _).mul (CovMat.fermionCtMatrix _ _ _)).mul (CovMat.electronNumerator _)

variable {ε : ℝ}

theorem seg_zero (k : Fin 4 → ℝ) : seg { Q with ε := ε } k 0 =
    (propDenom Q.m ε k)⁻¹ • electronNumerator Q.m k :=
  QED.TwoLoop.CountertermLimit.electronPropagator_eq_smul _ _ _

theorem seg_one (k : Fin 4 → ℝ) : seg { Q with ε := ε } k 1 =
    ((propDenom Q.m ε k)⁻¹) ^ 2 • mAXA Q k := by
  change seg { Q with ε := ε } k 0 * fermionCtMatrix Q.δ₂ Q.δm Q.m k *
    QED.OneLoop.electronPropagator Q.m ε k = _
  rw [seg_zero, QED.TwoLoop.CountertermLimit.electronPropagator_eq_smul, mAXA]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

theorem seg_one_merge (hε : ε ≠ 0) (k : Fin 4 → ℝ) : seg { Q with ε := ε } k 1 =
    (propDenom Q.m ε k)⁻¹ • mergeY Q.m Q.δ₂ Q.δm k +
      ((propDenom Q.m ε k)⁻¹) ^ 2 • (mergeC Q.m Q.δ₂ Q.δm • electronNumerator Q.m k) +
      ((ε : ℂ) * I * ((propDenom Q.m ε k)⁻¹) ^ 2) • mergeY Q.m Q.δ₂ Q.δm k := by
  have h := electronInsertion_merge Q.m ε Q.δ₂ Q.δm hε k
  have h' : seg { Q with ε := ε } k 1 = -electronInsertion Q.m ε Q.δ₂ Q.δm k := by
    unfold electronInsertion
    rw [neg_neg]
    rfl
  rw [h', h]
  simp only [smul_neg, neg_add, neg_neg, sq]

theorem seg_two (hε : ε ≠ 0) (k : Fin 4 → ℝ) : seg { Q with ε := ε } k 2 =
    ((propDenom Q.m ε k)⁻¹) ^ 2 • mYXA Q k +
      ((propDenom Q.m ε k)⁻¹) ^ 3 • (mergeC Q.m Q.δ₂ Q.δm • mAXA Q k) +
      ((ε : ℂ) * I * ((propDenom Q.m ε k)⁻¹) ^ 3) • mYXA Q k := by
  change seg { Q with ε := ε } k 1 * fermionCtMatrix Q.δ₂ Q.δm Q.m k *
    QED.OneLoop.electronPropagator Q.m ε k = _
  rw [seg_one_merge Q hε, QED.TwoLoop.CountertermLimit.electronPropagator_eq_smul, mAXA, mYXA]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

/-- The first and the second product, and the factor of `iε`. -/
noncomputable def oneSplit : Fin 3 → (ℕ × ℕ) × (ℕ × ℕ) ×
    ((Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) × ((Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) ×
    ((Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) × ((Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) :=
  ![((1, 2), (1, 3), electronNumerator Q.m, mYXA Q, electronNumerator Q.m,
      fun k => mergeC Q.m Q.δ₂ Q.δm • mAXA Q k),
    ((2, 1), (2, 2), mAXA Q, mergeY Q.m Q.δ₂ Q.δm, mAXA Q,
      fun k => mergeC Q.m Q.δ₂ Q.δm • electronNumerator Q.m k),
    ((2, 1), (3, 1), mYXA Q, electronNumerator Q.m, fun k => mergeC Q.m Q.δ₂ Q.δm • mAXA Q k,
      electronNumerator Q.m)]

/-- The three products of `seOneFF m`: two terms, and the one with the factor `iε`. -/
theorem integrand_seOneFF (hε : ε ≠ 0) (m : Fin 3) (p' p : Fin 4 → ℝ) (μ : Fin 4)
    (k : Fin 4 → ℝ) :
    vertexChain Q.e μ (seg { Q with ε := ε } (p' + k) (nOut m))
        (seg { Q with ε := ε } (p + k) (nIn m)) (QED.OneLoop.photonPropagator Q.mγ Q.Λ ε k) =
      denOne Q (oneSplit Q m).1.1 (oneSplit Q m).1.2 p p' ε k •
          numOne Q (oneSplit Q m).2.2.1 (oneSplit Q m).2.2.2.1 p p' μ k +
        denOne Q (oneSplit Q m).2.1.1 (oneSplit Q m).2.1.2 p p' ε k •
          numOne Q (oneSplit Q m).2.2.2.2.1 (oneSplit Q m).2.2.2.2.2 p p' μ k +
        ((ε : ℂ) * I) • denOne Q (oneSplit Q m).2.1.1 (oneSplit Q m).2.1.2 p p' ε k •
          numOne Q (oneSplit Q m).2.2.1 (oneSplit Q m).2.2.2.1 p p' μ k := by
  rw [photonPropagator_eq_scalar _ _ hε, vertexChain_smul_photon]
  fin_cases m
  · change _ • vertexChain Q.e μ (seg { Q with ε := ε } (p' + k) 0)
      (seg { Q with ε := ε } (p + k) 2) _ = denOne Q 1 2 p p' ε k • numOne Q (electronNumerator Q.m)
        (mYXA Q) p p' μ k + denOne Q 1 3 p p' ε k • numOne Q (electronNumerator Q.m)
        (fun k => mergeC Q.m Q.δ₂ Q.δm • mAXA Q k) p p' μ k + ((ε : ℂ) * I) •
        denOne Q 1 3 p p' ε k • numOne Q (electronNumerator Q.m) (mYXA Q) p p' μ k
    rw [seg_zero, seg_two Q hε]
    simp only [numOne, denOne, vertexChain_add_in, vertexChain_smul_out, vertexChain_smul_in,
      smul_add, smul_smul]
    module
  · change _ • vertexChain Q.e μ (seg { Q with ε := ε } (p' + k) 1)
      (seg { Q with ε := ε } (p + k) 1) _ = denOne Q 2 1 p p' ε k • numOne Q (mAXA Q)
        (mergeY Q.m Q.δ₂ Q.δm) p p' μ k + denOne Q 2 2 p p' ε k • numOne Q (mAXA Q)
        (fun k => mergeC Q.m Q.δ₂ Q.δm • electronNumerator Q.m k) p p' μ k + ((ε : ℂ) * I) •
        denOne Q 2 2 p p' ε k • numOne Q (mAXA Q) (mergeY Q.m Q.δ₂ Q.δm) p p' μ k
    rw [seg_one, seg_one_merge Q hε]
    simp only [numOne, denOne, vertexChain_add_in, vertexChain_smul_out, vertexChain_smul_in,
      smul_add, smul_smul]
    module
  · change _ • vertexChain Q.e μ (seg { Q with ε := ε } (p' + k) 2)
      (seg { Q with ε := ε } (p + k) 0) _ = denOne Q 2 1 p p' ε k • numOne Q (mYXA Q)
        (electronNumerator Q.m) p p' μ k + denOne Q 3 1 p p' ε k • numOne Q
        (fun k => mergeC Q.m Q.δ₂ Q.δm • mAXA Q k) (electronNumerator Q.m) p p' μ k +
        ((ε : ℂ) * I) • denOne Q 3 1 p p' ε k • numOne Q (mYXA Q) (electronNumerator Q.m) p p' μ k
    rw [seg_zero, seg_two Q hε]
    simp only [numOne, denOne, vertexChain_add_out, vertexChain_smul_out, vertexChain_smul_in,
      smul_add, smul_smul]
    module

/-- The degrees and the line counts of `oneSplit`. -/
theorem oneSplit_spec (m : Fin 3) :
    ((oneSplit Q m).1.1, (oneSplit Q m).1.2) ∈
        ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ)) ∧
      ((oneSplit Q m).2.1.1, (oneSplit Q m).2.1.2) ∈
        ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ)) ∧
      ∃ d d', d + d' ≤ 4 ∧ CovMat d (oneSplit Q m).2.2.1 ∧ CovMat d' (oneSplit Q m).2.2.2.1 ∧
        CovMat d (oneSplit Q m).2.2.2.2.1 ∧ CovMat d' (oneSplit Q m).2.2.2.2.2 := by
  have hA := CovMat.electronNumerator Q.m
  have hY := CovMat.mergeY Q.m Q.δ₂ Q.δm
  fin_cases m
  · exact ⟨by simp [oneSplit], by simp [oneSplit], 1, 3, le_rfl, hA, covMat_mYXA Q, hA,
      (covMat_mAXA Q).smul _⟩
  · exact ⟨by simp [oneSplit], by simp [oneSplit], 3, 1, le_rfl, covMat_mAXA Q, hY, covMat_mAXA Q,
      hA.smul _⟩
  · exact ⟨by simp [oneSplit], by simp [oneSplit], 3, 1, le_rfl, covMat_mYXA Q, hA,
      (covMat_mAXA Q).smul _, hA⟩

theorem three_le_of_mem {a b : ℕ}
    (hab : (a, b) ∈ ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ))) : 3 ≤ a + b := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab
  omega

/-- **`seOneFF` is a covariant family** at fixed `m_γ, Λ > 0`. -/
theorem covFamily_cv₂_seOneFF (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (m : Fin 3) :
    CovFamily Q.m (EntryLim fun ε => cv₂ { Q with ε := ε } (seOneFF m)) := by
  obtain ⟨h1, h2, d, d', hd, c1, c2, c3, c4⟩ := oneSplit_spec Q m
  have key : ∀ p' p μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), cv₂ { Q with ε := ε } (seOneFF m) p' p μ =
      (pieceOne Q (oneSplit Q m).2.2.1 (oneSplit Q m).2.2.2.1 (oneSplit Q m).1.1
          (oneSplit Q m).1.2 ε p' p μ +
        pieceOne Q (oneSplit Q m).2.2.2.2.1 (oneSplit Q m).2.2.2.2.2 (oneSplit Q m).2.1.1
          (oneSplit Q m).2.1.2 ε p' p μ) +
        ((ε : ℂ) * I) • pieceOne Q (oneSplit Q m).2.2.1 (oneSplit Q m).2.2.2.1
          (oneSplit Q m).2.1.1 (oneSplit Q m).2.1.2 ε p' p μ := by
    intro p' p μ
    refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_
    ext i j
    have hv := value_seOneFF { Q with ε := ε } m p' p (fun _ => i) (fun _ => j) (fun _ => μ)
    have hi := fun k : Fin 4 → ℝ =>
      congrFun (congrFun (integrand_seOneFF Q hε.ne' m p' p μ k) i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hi
    refine hv.trans ((QED.TwoLoop.jointEnergyFirstIntegral_one_eq fun k =>
      vertexChain Q.e μ (seg { Q with ε := ε } (p' + k) (nOut m))
        (seg { Q with ε := ε } (p + k) (nIn m)) (QED.OneLoop.photonPropagator Q.mγ Q.Λ ε k)
          i j).trans ((congrArg _ (funext hi)).trans ?_))
    exact energyFirstIntegral_three _
      (integrable_pieceOne Q c1 c2 hd (three_le_of_mem h1) hε p p' μ i j)
      (integrable_pieceOne Q c3 c4 hd (three_le_of_mem h2) hε p p' μ i j)
      (integrable_pieceOne Q c1 c2 hd (three_le_of_mem h2) hε p p' μ i j)
  rw [entryLim_congr key]
  exact covFamily_add (covFamily_add (covFamily_pieceOne Q hm hmγ hΛ h1 c1 c2 hd)
    (covFamily_pieceOne Q hm hmγ hΛ h2 c3 c4 hd))
    (covFamily_smul_tendsto hm (covFamily_pieceOne Q hm hmγ hΛ h2 c1 c2 hd) tendsto_eps_mul_I)

end Split

/-- **The graphs `seOneFF` of a family**, at the level-`0` counterterms. -/
theorem covFamily_seOneFF (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine)
    (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (m : Fin 3) :
    CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => SetCPauli.clsVal { P with ε := ε } Φ D (seOneFF m) 0) :=
  covFamily_clsVal_of_eq P Φ D (seOneFF m) (seOneFF m) (cycle_seOneFF m) 0 (fun _ => 1)
    (fun _ => (one_smul ℂ _).symm)
    (covFamily_cv₂_seOneFF (SetCLink.ctParamsLevel P Φ D 0) hM hmγ hΛ m)

end QED.ChainProof.SetECtLine

end
