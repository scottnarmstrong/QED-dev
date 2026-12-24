/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtLineTwo
public import QED.ChainProof.SetECtLinePiece
public import QED.ChainProof.SetCLimCtCDNum
public import QED.ChainProof.SetEFixedCt

/-!
# The two-loop graphs with a `fermionCt` are covariant families

`covFamily_seTwoF`: for the 24 graphs `seTwoF s j l`, at fixed `m_γ, Λ > 0`. By the merge
`electronInsertion_merge` the integrand is a constant times
`N(Y₁)/∏ D + N(c A)/(D_l ∏ D) + iε N(Y₁)/(D_l ∏ D)`, with numerators affine in each of the four
electron momenta, so each term is a `pieceTwo` with 8 or 9 lines, and the last one tends to `0`.
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtLine

open QED.ChainProof.SetEFixed QED.ChainProof.SetEEnum QED.ChainProof.SetESplit
open QED.ChainProof.SetCPauli (mergeC electronInsertion_merge)
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion (electronInsertion)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegral_add jointEnergyFirstIntegral_const_mul
  jointEnergyFirstIntegrable_const_mul)
open QED.Integration.TwoLoop (class5LoopMatrix class5LoopMatrixPV castLoopMatrix lineDenom
  IntNoSubdivergenceRefined)

/-! ### Multilinearity of the chain -/

theorem openChain_ite_add (g : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (l : Fin 4)
    (X Y : Matrix (Fin 4) (Fin 4) ℂ) (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    openChain g (fun i => if i = l then X + Y else F i) =
      openChain g (fun i => if i = l then X else F i) +
        openChain g (fun i => if i = l then Y else F i) := by
  fin_cases l <;> simp [openChain, Matrix.mul_add, Matrix.add_mul]

theorem chainNum_ite_add (Q : Params) (π : Equiv.Perm (Fin 5)) (l : Fin 4)
    (X Y : Matrix (Fin 4) (Fin 4) ℂ) (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) :
    chainNum Q π (fun i => if i = l then X + Y else F i) μ =
      chainNum Q π (fun i => if i = l then X else F i) μ +
        chainNum Q π (fun i => if i = l then Y else F i) μ := by
  simp only [chainNum, openChain_ite_add, smul_add, Finset.sum_add_distrib]

theorem chainNum_smul (Q : Params) (π : Equiv.Perm (Fin 5)) (c : Fin 4 → ℂ)
    (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) :
    chainNum Q π (fun i => c i • F i) μ = (∏ i, c i) • chainNum Q π F μ := by
  simp only [chainNum, openChain_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-! ### The weights of the numerators -/

/-- `Y` on the line `l`, `m - k̸` on the other lines. -/
def wAt (l : Fin 4) (y : ℂ × ℂ) (i : Fin 4) : ℂ × ℂ := if i = l then y else (1, 0)

/-- `-Y₁`. -/
noncomputable def wY (Q : Params) : ℂ × ℂ := (-(Q.δ₂ : ℂ), -((Q.δ₂ : ℂ) * Q.m - (Q.δm * Q.m : ℝ)))

/-- `-c A`. -/
noncomputable def wC (Q : Params) : ℂ × ℂ := (-mergeC Q.m Q.δ₂ Q.δm, 0)

theorem insertion_eq (Q : Params) {ε : ℝ} (hε : ε ≠ 0) (k : Fin 4 → ℝ) :
    electronInsertion Q.m ε Q.δ₂ Q.δm k = (propDenom Q.m ε k)⁻¹ • affNum Q.m (wY Q) k +
      ((propDenom Q.m ε k)⁻¹ * (propDenom Q.m ε k)⁻¹) • affNum Q.m (wC Q) k +
      ((ε : ℂ) * I * ((propDenom Q.m ε k)⁻¹ * (propDenom Q.m ε k)⁻¹)) • affNum Q.m (wY Q) k := by
  have h1 : affNum Q.m (wY Q) k = -SetCPauli.mergeY Q.m Q.δ₂ Q.δm k := by
    simp only [affNum, wY, SetCPauli.mergeY, neg_smul, neg_add]
  have h2 : affNum Q.m (wC Q) k = -(mergeC Q.m Q.δ₂ Q.δm • electronNumerator Q.m k) := by
    simp only [affNum, wC, neg_smul, zero_smul, add_zero]
  rw [h1, h2, electronInsertion_merge _ _ _ _ hε]

/-- **The chain with an insertion on the line `l`.** -/
theorem chainNum_insertion (Q : Params) {ε : ℝ} (hε : ε ≠ 0) (π : Equiv.Perm (Fin 5)) (l : Fin 4)
    (q : Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    chainNum Q π (fun i => if i = l then electronInsertion Q.m ε Q.δ₂ Q.δm (q l)
        else QED.OneLoop.electronPropagator Q.m ε (q i)) μ =
      (∏ i, (propDenom Q.m ε (q i))⁻¹) •
        (chainNum Q π (fun i => affNum Q.m (wAt l (wY Q) i) (q i)) μ +
        (propDenom Q.m ε (q l))⁻¹ • chainNum Q π (fun i => affNum Q.m (wAt l (wC Q) i) (q i)) μ +
        ((ε : ℂ) * I) • (propDenom Q.m ε (q l))⁻¹ •
          chainNum Q π (fun i => affNum Q.m (wAt l (wY Q) i) (q i)) μ) := by
  have key : ∀ (z : ℂ) (y : ℂ × ℂ),
      chainNum Q π (fun i => if i = l then (z * (propDenom Q.m ε (q l))⁻¹) • affNum Q.m y (q l)
        else QED.OneLoop.electronPropagator Q.m ε (q i)) μ =
      (z * ∏ i, (propDenom Q.m ε (q i))⁻¹) •
        chainNum Q π (fun i => affNum Q.m (wAt l y i) (q i)) μ := by
    intro z y
    have h : (fun i => if i = l then (z * (propDenom Q.m ε (q l))⁻¹) • affNum Q.m y (q l)
        else QED.OneLoop.electronPropagator Q.m ε (q i)) =
        fun i => ((if i = l then z else 1) * (propDenom Q.m ε (q i))⁻¹) •
          affNum Q.m (wAt l y i) (q i) := by
      funext i
      by_cases hi : i = l
      · subst hi
        simp [wAt]
      · simp [wAt, hi, affNum, electronPropagator_eq_smul]
    rw [h, chainNum_smul, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ l,
      ite_eq_left (Finset.mem_univ l)]
  rw [insertion_eq Q hε, chainNum_ite_add, chainNum_ite_add]
  have k1 := key 1 (wY Q)
  have k2 := key (propDenom Q.m ε (q l))⁻¹ (wC Q)
  have k3 := key ((ε : ℂ) * I * (propDenom Q.m ε (q l))⁻¹) (wY Q)
  rw [one_mul, one_mul] at k1
  rw [mul_assoc ((ε : ℂ) * I)] at k3
  rw [k1, k2, k3]
  simp only [smul_add, smul_smul]
  rw [mul_comm (propDenom Q.m ε (q l))⁻¹, mul_comm ((ε : ℂ) * I * _)]

/-! ### The lines -/

/-- The eight lines, and the eight lines with the electron line `l` repeated. -/
def tau9 (l : Fin 4) : Fin 9 → Fin 8 :=
  Fin.snoc (α := fun _ => Fin 8) id (Fin.castLE (by norm_num) l)

theorem crit8 : ∀ s j, IntNoSubdivergenceRefined 2
    (Finset.univ.image (Fin.castLE (by norm_num) : Fin 4 → Fin 8))
    fun i => class5LoopMatrixPV (innerRep s j) (id i : Fin 8) := by decide +kernel

theorem crit9 : ∀ l s j, IntNoSubdivergenceRefined 2
    (Finset.univ.image (Fin.castLE (by norm_num) : Fin 4 → Fin 9))
    fun i => class5LoopMatrixPV (innerRep s j) (tau9 l i) := by decide +kernel

theorem idx_line : ∀ s j l i, idxTwo (.inl (lineTwo s j l i)) =
    Fin.castLE (by norm_num) (l.predAbove i) := by decide +kernel

theorem idx_phot : ∀ s j l c, idxTwo (.inr (photTwo s j l c)) = Fin.natAdd 4 c := by
  decide +kernel

/-! ### The value and the covariant family -/

section Value

variable (Q : Params) (s : Fin 2) (j : Fin 3) (l : Fin 4)

/-- The constant factor of `seTwoF`. -/
noncomputable def kTwo : ℂ :=
  (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ * ((I * Q.e) ^ 5 * (1 / I) ^ 4)

/-- The piece with eight lines. -/
noncomputable def pTwo₁ : ℝ → VertexFun :=
  pieceTwo (innerRep s j) (id : Fin 8 → Fin 8) Q (piTwo s j) (Fin.castLE (by norm_num))
    (wAt l (wY Q))

/-- The pieces with the line `l` repeated. -/
noncomputable def pTwo₂ (y : ℂ × ℂ) : ℝ → VertexFun :=
  pieceTwo (innerRep s j) (tau9 l) Q (piTwo s j) (Fin.castLE (by norm_num)) (wAt l y)

theorem lineDenom_rowT (c : Class5) {n : ℕ} (τ : Fin (n + 1) → Fin 8) (p p' : Fin 4 → ℝ) (ε : ℝ)
    (r : Fin (n + 1)) (ℓ : Fin 2 → Fin 4 → ℝ) :
    lineDenom (rowT c τ) (momT c τ p p') (massT τ Q) ε r ℓ =
      propDenom (pvMasses Q (τ r)) ε (QED.Integration.TwoLoop.lineMomentum
        (castLoopMatrix (class5LoopMatrixPV c)) (pvMomentaE c p p') (τ r) ℓ) := rfl

/-- The integrand of `seTwoF`. -/
theorem integrand_seTwoF {ε : ℝ} (hε : ε ≠ 0) (p' p : Fin 4 → ℝ) (μ a b : Fin 4)
    (ℓ : Fin 2 → Fin 4 → ℝ) :
    (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude₂ { Q with ε := ε } (seTwoF s j l) (fun _ => p) (fun _ => p' - p)
          (fun f => QED.Integration.TwoLoop.lineMomentum
            (castLoopMatrix (class5LoopMatrix (innerRep s j)))
            (extMomenta (innerRep s j) p p') (idxTwo f) ℓ) (fun _ => a) (fun _ => b) (fun _ => μ) =
      kTwo Q * ((pieceInt (innerRep s j) (id : Fin 8 → Fin 8) Q (piTwo s j)
          (Fin.castLE (by norm_num)) (wAt l (wY Q)) ε p' p μ a b ℓ +
        pieceInt (innerRep s j) (tau9 l) Q (piTwo s j)
          (Fin.castLE (by norm_num)) (wAt l (wC Q)) ε p' p μ a b ℓ) +
        ((ε : ℂ) * I) * pieceInt (innerRep s j) (tau9 l) Q (piTwo s j)
          (Fin.castLE (by norm_num)) (wAt l (wY Q)) ε p' p μ a b ℓ) := by
  let k : Fin 6 → Fin 4 → ℝ := fun i => QED.Integration.TwoLoop.lineMomentum
    (castLoopMatrix (class5LoopMatrix (innerRep s j))) (extMomenta (innerRep s j) p p') i ℓ
  let q : Fin 4 → Fin 4 → ℝ := fun i => k (Fin.castLE (by norm_num) i)
  have h := regulatedAmplitude₂_seTwoF { Q with ε := ε } hε s j l (fun _ => p) (fun _ => p' - p)
    (fun f => k (idxTwo f)) q (fun i => congrArg k (idx_line s j l i)) (fun _ => a) (fun _ => b)
    (fun _ => μ)
  rw [idx_phot, idx_phot] at h
  refine (congrArg _ h).trans ?_
  have hc := congrFun (congrFun (chainNum_insertion Q hε (piTwo s j) l q μ) a) b
  have hc' : chainNum { Q with ε := ε } (piTwo s j) (fun i => if i = l then
      electronInsertion Q.m ε Q.δ₂ Q.δm (q l) else QED.OneLoop.electronPropagator Q.m ε (q i)) μ a b
      = _ := hc
  change _ * (_ * _ * chainNum { Q with ε := ε } (piTwo s j) (fun i => if i = l then
      electronInsertion Q.m ε Q.δ₂ Q.δm (q l) else QED.OneLoop.electronPropagator Q.m ε (q i))
      μ a b) = _
  rw [hc']
  have d8 : ∏ r : Fin 8, (lineDenom (rowT (innerRep s j) (id : Fin 8 → Fin 8))
      (momT (innerRep s j) (id : Fin 8 → Fin 8) p p') (massT (id : Fin 8 → Fin 8) Q) ε r ℓ)⁻¹ =
      (∏ i, (propDenom Q.m ε (q i))⁻¹) *
        (photDen { Q with ε := ε } (k 4) * photDen { Q with ε := ε } (k 5)) := by
    rw [Fin.prod_univ_eight, Fin.prod_univ_four]
    change (propDenom Q.m ε (q 0))⁻¹ * (propDenom Q.m ε (q 1))⁻¹ * (propDenom Q.m ε (q 2))⁻¹ *
      (propDenom Q.m ε (q 3))⁻¹ * (propDenom Q.mγ ε (k 4))⁻¹ * (propDenom Q.mγ ε (k 5))⁻¹ *
      (propDenom Q.Λ ε (k 4))⁻¹ * (propDenom Q.Λ ε (k 5))⁻¹ = _
    unfold photDen
    ring
  have d9 : ∏ r : Fin 9, (lineDenom (rowT (innerRep s j) (tau9 l))
      (momT (innerRep s j) (tau9 l) p p') (massT (tau9 l) Q) ε r ℓ)⁻¹ =
      (∏ r : Fin 8, (lineDenom (rowT (innerRep s j) (id : Fin 8 → Fin 8))
      (momT (innerRep s j) (id : Fin 8 → Fin 8) p p') (massT (id : Fin 8 → Fin 8) Q) ε r ℓ)⁻¹) *
        (propDenom Q.m ε (q l))⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun r _ => ?_
      have hr : tau9 l r.castSucc = r := by
        unfold tau9; exact Fin.snoc_castSucc _ _ _
      rw [lineDenom_rowT, lineDenom_rowT, hr, id]
    · have hl : tau9 l (Fin.last 8) = Fin.castLE (by norm_num) l := by
        unfold tau9; exact Fin.snoc_last _ _
      have h1 : ∀ i : Fin 4, propDenom (pvMasses Q (Fin.castLE (by norm_num) i)) ε
          (QED.Integration.TwoLoop.lineMomentum (castLoopMatrix (class5LoopMatrixPV (innerRep s j)))
            (pvMomentaE (innerRep s j) p p') (Fin.castLE (by norm_num) i) ℓ) =
          propDenom Q.m ε (q i) := by
        intro i; fin_cases i <;> rfl
      rw [lineDenom_rowT, hl, h1 l]
  have n8 : ∀ y, numT (innerRep s j) (id : Fin 8 → Fin 8) Q (piTwo s j) (Fin.castLE (by norm_num))
      (wAt l y) p p' μ ℓ = chainNum Q (piTwo s j) (fun i => affNum Q.m (wAt l y i) (q i)) μ := by
    intro y
    unfold numT
    congr 1
    funext i
    fin_cases i <;> rfl
  have n9 : ∀ y, numT (innerRep s j) (tau9 l) Q (piTwo s j) (Fin.castLE (by norm_num))
      (wAt l y) p p' μ ℓ = chainNum Q (piTwo s j) (fun i => affNum Q.m (wAt l y i) (q i)) μ := by
    intro y
    unfold numT
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold pieceInt kTwo
  rw [d9, d8, n8, n9, n9]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  change _ * (_ * (photDen { Q with ε := ε } (k 4) * photDen { Q with ε := ε } (k 5)) * _) = _
  ring

/-- **The value of `seTwoF`** at `ε > 0`. -/
theorem cv₂_seTwoF {ε : ℝ} (hε : 0 < ε) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    cv₂ { Q with ε := ε } (seTwoF s j l) p' p μ =
      kTwo Q • ((pTwo₁ Q s j l ε p' p μ + pTwo₂ Q s j l (wC Q) ε p' p μ) +
        ((ε : ℂ) * I) • pTwo₂ Q s j l (wY Q) ε p' p μ) := by
  ext a b
  have i8 := integrable_pieceInt (id : Fin 8 → Fin 8) Q (piTwo s j) (wAt l (wY Q)) le_rfl
    (Fin.castLE_injective (by norm_num : 4 ≤ 8)) (crit8 s j) hε p' p μ a b
  have i9 := fun y => integrable_pieceInt (tau9 l) Q (piTwo s j) (wAt l y) (by norm_num)
    (Fin.castLE_injective (by norm_num : 4 ≤ 9)) (crit9 l s j) hε p' p μ a b
  have hv := value_seTwoF { Q with ε := ε } s j l p' p (fun _ => a) (fun _ => b) (fun _ => μ)
  simp only [integrand_seTwoF Q s j l hε.ne' p' p μ a b] at hv
  refine hv.trans ?_
  rw [jointEnergyFirstIntegral_const_mul,
    jointEnergyFirstIntegral_add (jointEnergyFirstIntegrable_add i8 (i9 _))
      (jointEnergyFirstIntegrable_const_mul _ (i9 _)),
    jointEnergyFirstIntegral_add i8 (i9 _), jointEnergyFirstIntegral_const_mul]
  rfl

/-- **`seTwoF` is a covariant family** at fixed `m_γ, Λ > 0`. -/
theorem covFamily_cv₂_seTwoF (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) :
    CovFamily Q.m (EntryLim fun ε => cv₂ { Q with ε := ε } (seTwoF s j l)) := by
  have h9 := fun y => covFamily_pieceTwo (tau9 l) Q (piTwo s j) (wAt l y) (innerRep_mem s j)
    (by norm_num) (Fin.castLE_injective (by norm_num : 4 ≤ 9)) (crit9 l s j) hm hmγ hΛ
  have h8 := covFamily_pieceTwo (id : Fin 8 → Fin 8) Q (piTwo s j) (wAt l (wY Q))
    (innerRep_mem s j) le_rfl (Fin.castLE_injective (by norm_num : 4 ≤ 8)) (crit8 s j) hm hmγ hΛ
  rw [entryLim_congr fun p' p μ => (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono
    fun ε hε => cv₂_seTwoF Q s j l hε p' p μ]
  exact covFamily_smul (covFamily_add (covFamily_add h8 (h9 _))
    (covFamily_smul_tendsto hm (h9 _) tendsto_eps_mul_I)) _

end Value

/-- **The graphs `seTwoF` of a family**, at the level-`0` counterterms. -/
theorem covFamily_seTwoF (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine)
    (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (s : Fin 2) (j : Fin 3) (l : Fin 4) :
    CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => SetCPauli.clsVal { P with ε := ε } Φ D (seTwoF s j l) 0) :=
  covFamily_clsVal_of_eq P Φ D (seTwoF s j l) (seTwoF s j l) (cycle_seTwoF s j l) 0 (fun _ => 1)
    (fun _ => (one_smul ℂ _).symm)
    (covFamily_cv₂_seTwoF (SetCLink.ctParamsLevel P Φ D 0) s j l hM hmγ hΛ)

end QED.ChainProof.SetECtLine

end
