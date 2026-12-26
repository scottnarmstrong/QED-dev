/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCMainBKKCov.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCMainBKKCov
public import QED.FourLoop.SetOne.CubicLowLink

/-!
# Parametric covariance and reductions for arbitrary positive mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open Complex Matrix MeasureTheory Set Filter Topology
open QED.WickModel (Params)

open QED.ChainProof QED.ChainProof.SetCMainB
open QED.Dirac QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM QED.TwoLoop.Enumeration
open QED.TwoLoop.LimitCovariance QED.ChainProof.SetCPauli
open QED.TwoLoop.Bridge (IsLoopPoly)
open QED.Integration.TwoLoop (RefinedBound lineMomentum)
open QED.GradedProof.SE2Real (sharp sharp_add sharp_smul)
open QED.ChainProof.SetAPauli (regParams regFlavors)
section Term

variable {i : Fin 12} {R : Params} {t : ℝ} {k : ℕ} {ι : Fin (k + 1) → Fin 10}
  {Sl : Finset (Fin 10)}

/-- **The pointwise limit of a term with a covariant, `♯`-fixed numerator** is a covariant,
`♯`-fixed piece. -/
theorem pieceGood_kkTPos (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hk : 7 ≤ k) (hok : KKOk i ι Sl)
    (N : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → (Fin 2 → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hP : ∀ p p' μ a b, IsLoopPoly 2 4 fun ℓ => N p p' μ ℓ a b)
    (hB : ∀ p p' μ a b, RefinedBound (unitMMatrix (repBClass i) (repBSlot i)
      (![1, 1] : Fin 2 → ℝ)) Sl 4 fun ℓ => N p p' μ ℓ a b)
    (hN : ∀ (L : Matrix (Fin 4) (Fin 4) ℝ) (S T : Matrix (Fin 4) (Fin 4) ℂ), IsSpinLift L S T →
      ∀ p p' μ ℓ, S * N (L *ᵥ p) (L *ᵥ p') μ (loopAct L ℓ) * T = vecAct L (fun ν => N p p' ν ℓ) μ)
    (hNs : ∀ p p' μ ℓ, sharp (N p p' μ ℓ) = N p p' μ ℓ) :
    PieceGood R.m fun p' p μ => Matrix.of fun a b =>
      kkLimX (kkT i R p p' t ι fun ℓ => N p p' μ ℓ a b) x := by
  refine ⟨fun L S T h p' p hpq h0 h1 μ => ?_, fun p' p hpq μ => ?_⟩
  · obtain ⟨hpL', hpL, -, -, hqL⟩ := isPairQ_map h hpq h0 h1
    obtain ⟨hp', hp, -, -, hq⟩ := hpq
    refine QED.TwoLoop.ReflCovariance.conj_eq_vecAct_of_paramValue
      (kkDataTPos hk hok hm hγ hγΛ p p' hp hp' hq.le ht hx) h
      (kkDataTPos hk hok hm hγ hγΛ (L *ᵥ p) (L *ᵥ p') hpL hpL' hqL.le ht hx).p ?_
      (N p p') (N (L *ᵥ p) (L *ᵥ p')) (hN L S T h p p') _ _
      (fun μ a b => isParamValue_kkLimX_kkTPos hk hok hm hγ hγΛ hp hp' hq.le ht hx (hP p p' μ a b)
        (hB p p' μ a b))
      (fun μ a b => QED.TwoLoop.ReflCovariance.IsParamValue.exists_integrableOn
        (isParamValue_kkLimX_kkTPos hk hok hm hγ hγΛ hpL hpL' hqL.le ht hx
          (hP (L *ᵥ p) (L *ᵥ p') μ a b) (hB (L *ᵥ p) (L *ᵥ p') μ a b))) μ
    funext q
    simp only [kkDataTPos, kkData, unitMMomenta_map, Matrix.mulVec_smul]
  · obtain ⟨hp', hp, -, -, hq⟩ := hpq
    have h := QED.GradedProof.V5Zero.Sharp.sharp_eq_smul_of_isParamValue_vertex
      (D := kkDataTPos hk hok hm hγ hγΛ p p' hp hp' hq.le ht hx) (N p p')
      (fun μ => Matrix.of fun a b => kkLimX (kkT i R p p' t ι fun ℓ => N p p' μ ℓ a b) x) 1
      (fun μ ℓ => by rw [one_smul]; exact hNs p p' μ ℓ)
      (fun μ a b => isParamValue_kkLimX_kkTPos hk hok hm hγ hγΛ hp hp' hq.le ht hx (hP p p' μ a b)
        (hB p p' μ a b)) μ
    rwa [one_smul] at h

end Term
section Values

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} {w : ℝ → ℂ} {x : ℝ}
  (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1)) (hx : x ∈ Ioo (0 : ℝ) 1)

section Gen

variable {F : (Fin 2 → Fin 4 → ℝ) → ℂ} {S : Finset (Fin 10)} (hP : IsLoopPoly 2 4 F)
  (hB : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ)) S 4 F)
include hm hγ hγΛ hp hp' hq ht hw hx hP hB

/-- The pointwise limit of a term with `k²` and no scalar. -/
theorem kkLimX_kNum_sqPos (h₀ : KKOk i (fun a : Fin 10 => a) S)
    (h₉ : KKOk i (fun a : Fin 9 => (9 : Fin 10).succAbove a) S) :
    kkLimX (kkT i R p p' t (fun a : Fin 10 => a)
      fun ℓ => F ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ) x =
      kkLimX (kkT i R p p' t (fun a : Fin 9 => (9 : Fin 10).succAbove a) F) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (fun a : Fin 10 => a) F) x :=
  kkLimX_sq (fun a : Fin 10 => a) 9 rfl
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) h₉ hP hB)
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) h₀ hP hB) hx

/-- The pointwise limit of a term with `k²` and the scalar of the electron line `d`. -/
theorem kkLimX_kNum_sq_scalarPos (d : Fin 4) (h₀ : KKOk i (fun a : Fin 10 => a) S)
    (h₉ : KKOk i (fun a : Fin 9 => (9 : Fin 10).succAbove a) S)
    (hd : KKOk i (fun a : Fin 9 => (eIdx d).succAbove a) S)
    (hd₉ : KKOk i (fun a : Fin 8 => (eIdx d).succAbove ((8 : Fin 9).succAbove a)) S) :
    kkLimX (kkT i R p p' t (fun a : Fin 10 => a)
      fun ℓ => F ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx d) ℓ) x =
      kkLimX (kkT i R p p' t (fun a : Fin 8 => (eIdx d).succAbove ((8 : Fin 9).succAbove a)) F)
          x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (fun a : Fin 9 => (eIdx d).succAbove a) F)
          x :=
  (kkLimX_scalar (fun a : Fin 10 => a) (eIdx d)
    (kkVal_sq (fun a : Fin 9 => (eIdx d).succAbove a) 8 (eIdx_succAbove_eight d)
      (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd₉ hP hB)
      (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd hP hB))
    (kkVal_kNum_sqPos hm hγ hγΛ hp hp' hq ht hw hP hB h₀ h₉) hx).trans
  (kkLimX_sq (fun a : Fin 9 => (eIdx d).succAbove a) 8 (eIdx_succAbove_eight d)
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd₉ hP hB)
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd hP hB) hx)

end Gen

include hm hγ hγΛ hp hp' hq ht hw hx

/-- The pointwise limit of the term with `k²` and the two scalars of the lines `3`, `0`. -/
theorem kkLimX_ext_threePos (hW : kWardD i = 4) (μ a b : Fin 4) :
    kkLimX (kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
      kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
        elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx 3) ℓ *
        kkA i R p p' (eIdx 0) ℓ) x =
      kkLimX (kkT i R p p' t (fun a : Fin 8 => (eIdx 0).succAbove ((2 : Fin 9).succAbove a))
        fun ℓ => kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ) x := by
  obtain ⟨hall, -, -, -, -, hd0, hd09, hd3, hd39, h03⟩ := kkOk_ext i hW
  have hP : IsLoopPoly 2 4 fun ℓ =>
      kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b :=
    (isLoopPolyMat_kNum _ _ _ _ _ _ _ _ _ μ (by decide) a b)
  have hB : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ))
      (kSetE 3) 4 fun ℓ => kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b :=
    refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ (by simp [kSlotS]) (by decide) a b
  have hP2 : IsLoopPoly 2 4 fun ℓ =>
      kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
        elemSq (repBClass i) (repBSlot i) p p' ℓ :=
    (isLoopPolyMat_kNum_two _ _ _ _ _ _ μ a b).mul (isLoopPoly_elemSq _ _ p p')
  have hB2 : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ))
      (kSetE 3 ∪ {8, 9}) 4 fun ℓ =>
        kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ :=
    (refinedBoundMat_kNum_two _ _ _ _ _ _ μ a b).mul (refinedBound_elemSq _ _ p p')
      (by decide)
  have h₁ := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl h03 hP2 hB2
  have h₂ := kkVal_sq (fun a : Fin 9 => (eIdx 0).succAbove a) 8 (eIdx_succAbove_eight 0)
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd09 hP hB)
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd0 hP hB)
  have hdel := kkVal_scalar (fun a : Fin 9 => (eIdx 0).succAbove a) 2 h₁ h₂
  have e2 := kkLimX_scalar (fun a : Fin 9 => (eIdx 0).succAbove a) 2 h₁ h₂ hx
  beta_reduce at hdel e2
  rw [eIdx_zero_succAbove_two] at hdel e2
  exact (kkLimX_scalar (fun a : Fin 10 => a) (eIdx 0) hdel
    (kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hP hB 3 (hall 3).1 (hall 3).2 hd3 hd39)
    hx).trans e2

/-- **The pointwise limit at an internal Ward vertex**, through the reductions. -/
theorem kkLimX_kkH_intPos (j : Fin 3) (hj : kWardD i = j.succ.castSucc) (μ a b : Fin 4) :
    kkLimX (kkH i R p p' t μ a b) x = kCst R * (((kSgnW i : ℤ) : ℝ) : ℂ) *
      ((kkLimX (kkT i R p p' t
          (fun a : Fin 8 => (eIdx j.succ).succAbove ((8 : Fin 9).succAbove a))
          fun ℓ => kNi i R p p' .one .q (Finset.univ.erase j.succ) μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t
          (fun a : Fin 9 => (eIdx j.succ).succAbove a)
          fun ℓ => kNi i R p p' .one .q (Finset.univ.erase j.succ) μ ℓ a b) x) +
      -1 * (kkLimX (kkT i R p p' t
          (fun a : Fin 8 => (eIdx j.castSucc).succAbove ((8 : Fin 9).succAbove a))
          fun ℓ => kNi i R p p' .one .q (Finset.univ.erase j.castSucc) μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t
          (fun a : Fin 9 => (eIdx j.castSucc).succAbove a)
          fun ℓ => kNi i R p p' .one .q (Finset.univ.erase j.castSucc) μ ℓ a b) x)) := by
  have hT : ∀ d ∈ ({j.succ, j.castSucc} : Finset (Fin 4)), KKVal w
      (kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
        kNi i R p p' .one .q (Finset.univ.erase d) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx d) ℓ) := fun d hd => by
    obtain ⟨h0, hdl, h9, hd9⟩ := kkOk_int i j hj d hd
    exact kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw
      (isLoopPolyMat_kNum _ _ _ _ _ _ _ _ _ μ (kDeg_int d) a b)
      (refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ kSlot_one_q (kDeg_int d) a b) d h0 h9 hdl hd9
  have hV : ∀ d ∈ ({j.succ, j.castSucc} : Finset (Fin 4)),
      kkLimX (kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
        kNi i R p p' .one .q (Finset.univ.erase d) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx d) ℓ) x =
      kkLimX (kkT i R p p' t (fun a : Fin 8 => (eIdx d).succAbove ((8 : Fin 9).succAbove a))
          fun ℓ => kNi i R p p' .one .q (Finset.univ.erase d) μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (fun a : Fin 9 => (eIdx d).succAbove a)
          fun ℓ => kNi i R p p' .one .q (Finset.univ.erase d) μ ℓ a b) x := fun d hd => by
    obtain ⟨h0, hdl, h9, hd9⟩ := kkOk_int i j hj d hd
    exact kkLimX_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hx
      (isLoopPolyMat_kNum _ _ _ _ _ _ _ _ _ μ (kDeg_int d) a b)
      (refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ kSlot_one_q (kDeg_int d) a b) d h0 h9 hdl hd9
  have h₁ := hT _ (mem_pair_left j)
  have h₂ := (hT _ (mem_pair_right j)).const_mul (-1)
  rw [KKVal.limX_congr (H₁ := fun ε x ℓ => kCst R * (((kSgnW i : ℤ) : ℝ) : ℂ) *
      ((kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
        kNi i R p p' .one .q (Finset.univ.erase j.succ) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx j.succ) ℓ) ε x ℓ +
      -1 * (kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
        kNi i R p p' .one .q (Finset.univ.erase j.castSucc) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx j.castSucc) ℓ) ε x ℓ))
      (fun ε _ x _ ℓ => ?_) hx,
    KKVal.limX_const_mul _ (h₁.add h₂) hx, KKVal.limX_add h₁ h₂ hx,
    KKVal.limX_const_mul _ (hT _ (mem_pair_right j)) hx, hV _ (mem_pair_left j),
    hV _ (mem_pair_right j)]
  simp only [kkH]
  rw [dKUnit_int i 0 R p p' μ a b j hj ε ℓ]
  simp only [kkT, kkA_eIdx, kkDen_id]
  ring

/-- **The pointwise limit with the Ward identities at both ends**, through the reductions. -/
theorem kkLimX_kkH_extPos (hW : kWardD i = 4) (μ a b : Fin 4) :
    kkLimX (kkH i R p p' t μ a b) x =
      kCst R * ((((kSgnW i : ℤ) : ℝ) : ℂ) * (((kSgnO i : ℤ) : ℝ) : ℂ)) *
      ((((kkLimX (kkT i R p p' t (fun a : Fin 9 => (9 : Fin 10).succAbove a)
          fun ℓ => kNi i R p p' .out .inn Finset.univ μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (fun a : Fin 10 => a)
          fun ℓ => kNi i R p p' .out .inn Finset.univ μ ℓ a b) x) +
      (kkLimX (kkT i R p p' t (fun a : Fin 8 => (eIdx 0).succAbove ((8 : Fin 9).succAbove a))
          fun ℓ => kNi i R p p' .out .one (Finset.univ.erase 0) μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (fun a : Fin 9 => (eIdx 0).succAbove a)
          fun ℓ => kNi i R p p' .out .one (Finset.univ.erase 0) μ ℓ a b) x)) +
      -1 * (kkLimX (kkT i R p p' t
          (fun a : Fin 8 => (eIdx 3).succAbove ((8 : Fin 9).succAbove a))
          fun ℓ => kNi i R p p' .one .inn (Finset.univ.erase 3) μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (fun a : Fin 9 => (eIdx 3).succAbove a)
          fun ℓ => kNi i R p p' .one .inn (Finset.univ.erase 3) μ ℓ a b) x)) +
      -1 * kkLimX (kkT i R p p' t
          (fun a : Fin 8 => (eIdx 0).succAbove ((2 : Fin 9).succAbove a))
          fun ℓ => kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
            elemSq (repBClass i) (repBSlot i) p p' ℓ) x) := by
  obtain ⟨hall, h1d, h1d9, h2d, h2d9, -⟩ := kkOk_ext i hW
  have hP₀ := isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .out .inn
    Finset.univ μ (by decide) a b
  have hB₀ := refinedBoundMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .out .inn
    Finset.univ μ (by simp [kSlotS]) (by decide) a b
  have hP₁ := isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .out .one
    (Finset.univ.erase 0) μ (by decide) a b
  have hB₁ := refinedBoundMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .out .one
    (Finset.univ.erase 0) μ (by simp [kSlotS]) (by decide) a b
  have hP₂ := isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .one .inn
    (Finset.univ.erase 3) μ (by decide) a b
  have hB₂ := refinedBoundMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .one .inn
    (Finset.univ.erase 3) μ (by simp [kSlotS]) (by decide) a b
  have h₀ := kkVal_kNum_sqPos hm hγ hγΛ hp hp' hq ht hw hP₀ hB₀ (hall 0).1 (hall 0).2
  have h₁ := kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hP₁ hB₁ 0 (hall 1).1 (hall 1).2
    h1d h1d9
  have h₂ := kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hP₂ hB₂ 3 (hall 2).1 (hall 2).2
    h2d h2d9
  have h₃ := kkVal_ext_threePos hm hγ hγΛ hp hp' hq ht hw hW μ a b
  have hK := (((h₀.add h₁).add (h₂.const_mul (-1))).add (h₃.const_mul (-1))).const_mul
    (kCst R * ((((kSgnW i : ℤ) : ℝ) : ℂ) * (((kSgnO i : ℤ) : ℝ) : ℂ)))
  rw [kkLimX_eq_of_kkVal hx hK (fun ε _ x _ ℓ => ?_),
    KKVal.limX_const_mul _ (((h₀.add h₁).add (h₂.const_mul (-1))).add (h₃.const_mul (-1))) hx,
    KKVal.limX_add ((h₀.add h₁).add (h₂.const_mul (-1))) (h₃.const_mul (-1)) hx,
    KKVal.limX_add (h₀.add h₁) (h₂.const_mul (-1)) hx, KKVal.limX_add h₀ h₁ hx,
    KKVal.limX_const_mul _ h₂ hx, KKVal.limX_const_mul _ h₃ hx,
    kkLimX_kNum_sqPos hm hγ hγΛ hp hp' hq ht hw hx hP₀ hB₀ (hall 0).1 (hall 0).2,
    kkLimX_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hx hP₁ hB₁ 0 (hall 1).1 (hall 1).2 h1d h1d9,
    kkLimX_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hx hP₂ hB₂ 3 (hall 2).1 (hall 2).2 h2d h2d9,
    kkLimX_ext_threePos hm hγ hγΛ hp hp' hq ht hw hx hW μ a b]
  simp only [kkH]
  rw [dKUnit_ext i 0 R p p' μ a b hW ε ℓ]
  simp only [kkT, kkA_eIdx, kkDen_id]
  ring

end Values

end QED.ChainPilot.Cubic.Long
end
