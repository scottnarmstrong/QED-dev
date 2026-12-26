/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCMainBKKLink.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCMainBKKLink
public import QED.FourLoop.SetOne.CubicLowTerm

/-!
# Longitudinal terms with cancelled scalar factors
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open Complex MeasureTheory Set Filter Topology
open QED.WickModel (Params)

open QED.ChainProof.SetCMainB
open QED.ChainProof.SetCLink QED.ChainProof.SetALink QED.ChainProof.SetCMain
open QED.ChainProof.SetCUnitM QED.GradedProof.X0 QED.TwoLoop.Enumeration
open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.TwoLoop.ClassIntegrable (RefinedBoundMat)
open QED.Integration.TwoLoop (RefinedBound)
open QED.ChainProof.SetAPauli (regParams regFlavors)
section Terms

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} (hm : 0 < R.m)
  (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) {w : ℝ → ℂ} (hw : IntegrableOn w (Ioo 0 1))
  {F : (Fin 2 → Fin 4 → ℝ) → ℂ} {S : Finset (Fin 10)} (hP : IsLoopPoly 2 4 F)
  (hB : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ)) S 4 F)
include hm hγ hγΛ hp hp' hq ht hw hP hB

/-- **A term with `k²` and no scalar**: `k²` cancels against the line `9`. -/
theorem kkVal_kNum_sqPos (h₀ : KKOk i (fun a : Fin 10 => a) S)
    (h₉ : KKOk i (fun a : Fin 9 => (9 : Fin 10).succAbove a) S) :
    KKVal w (kkT i R p p' t (fun a : Fin 10 => a)
      fun ℓ => F ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ) :=
  kkVal_sq (fun a : Fin 10 => a) 9 rfl
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) h₉ hP hB)
    (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) h₀ hP hB)

/-- **A term with `k²` and the scalar of the electron line `d`**: the line `d` is deleted, and
`k²` cancels against the line `9`. -/
theorem kkVal_kNum_sq_scalarPos (d : Fin 4) (h₀ : KKOk i (fun a : Fin 10 => a) S)
    (h₉ : KKOk i (fun a : Fin 9 => (9 : Fin 10).succAbove a) S)
    (hd : KKOk i (fun a : Fin 9 => (eIdx d).succAbove a) S)
    (hd₉ : KKOk i (fun a : Fin 8 => (eIdx d).succAbove ((8 : Fin 9).succAbove a)) S) :
    KKVal w (kkT i R p p' t (fun a : Fin 10 => a)
      fun ℓ => F ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx d) ℓ) :=
  kkVal_scalar (fun a : Fin 10 => a) (eIdx d)
    (kkVal_sq (fun a : Fin 9 => (eIdx d).succAbove a) 8 (eIdx_succAbove_eight d)
      (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd₉ hP hB)
      (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd hP hB))
    (kkVal_kNum_sqPos hm hγ hγΛ hp hp' hq ht hw hP hB h₀ h₉)

end Terms

/-- **The term with `k²` and the two scalars of the lines `3`, `0`**: with both lines deleted
the factor `k²` stays in the numerator (lines `8`, `9`, degree `2 + 2`); otherwise it cancels
against the line `9`. -/
theorem kkVal_ext_threePos {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} (hm : 0 < R.m)
    (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) {w : ℝ → ℂ} (hw : IntegrableOn w (Ioo 0 1)) (hW : kWardD i = 4)
    (μ a b : Fin 4) :
    KKVal w (kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
      kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
        elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx 3) ℓ *
        kkA i R p p' (eIdx 0) ℓ) := by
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
  -- the line `0` deleted: the scalar of the line `3` is that of the line `2` of the rest
  have hdel : KKVal w (kkT i R p p' t (fun a : Fin 9 => (eIdx 0).succAbove a) fun ℓ =>
      kNi i R p p' .one .one ((Finset.univ.erase 3).erase 0) μ ℓ a b *
        elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx 3) ℓ) := by
    have h := kkVal_scalar (fun a : Fin 9 => (eIdx 0).succAbove a) 2
      (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl h03 hP2 hB2)
      (kkVal_sq (fun a : Fin 9 => (eIdx 0).succAbove a) 8 (eIdx_succAbove_eight 0)
        (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd09 hP hB)
        (kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) hd0 hP hB))
    rwa [eIdx_zero_succAbove_two] at h
  exact kkVal_scalar (fun a : Fin 10 => a) (eIdx 0) hdel
    (kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw hP hB 3 (hall 3).1 (hall 3).2 hd3 hd39)

/-! ### The integrand -/
section Integrand

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} {w : ℝ → ℂ}
/-- **The integrand at an internal Ward vertex** `kWardD i = j + 1` has a dispersive limit. -/
theorem kkVal_dKUnit_intPos (j : Fin 3) (hj : kWardD i = j.succ.castSucc) (μ a b : Fin 4)
    (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1)) :
    KKVal w (fun ε x ℓ => dKUnitIntegrandD i 0 R (dkMasses R) ε p p' μ a b ℓ *
      elemSq (repBClass i) (repBSlot i) p p' ℓ * kkSpec i p p' t ε x ℓ) := by
  have hT : ∀ d ∈ ({j.succ, j.castSucc} : Finset (Fin 4)), KKVal w
      (kkT i R p p' t (fun a : Fin 10 => a) fun ℓ =>
        kNi i R p p' .one .q (Finset.univ.erase d) μ ℓ a b *
          elemSq (repBClass i) (repBSlot i) p p' ℓ * kkA i R p p' (eIdx d) ℓ) := fun d hd => by
    obtain ⟨h0, hdl, h9, hd9⟩ := kkOk_int i j hj d hd
    exact kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw
      (isLoopPolyMat_kNum _ _ _ _ _ _ _ _ _ μ (kDeg_int d) a b)
      (refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ kSlot_one_q (kDeg_int d) a b) d h0 h9 hdl hd9
  refine (((hT _ (mem_pair_left j)).add ((hT _ (mem_pair_right j)).const_mul (-1))).const_mul
    (kCst R * (((kSgnW i : ℤ) : ℝ) : ℂ))).congr fun ε _ x _ ℓ => ?_
  rw [dKUnit_int i 0 R p p' μ a b j hj ε ℓ]
  simp only [kkT, kkA_eIdx, kkDen_id]
  ring

/-- **The integrand with the Ward identities at both ends** has a dispersive limit. -/
theorem kkVal_dKUnit_extPos (hW : kWardD i = 4) (μ a b : Fin 4)
    (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1)) :
    KKVal w (fun ε x ℓ => dKUnitIntegrandD i 0 R (dkMasses R) ε p p' μ a b ℓ *
      elemSq (repBClass i) (repBSlot i) p p' ℓ * kkSpec i p p' t ε x ℓ) := by
  obtain ⟨hall, h1d, h1d9, h2d, h2d9, -⟩ := kkOk_ext i hW
  have h₀ := kkVal_kNum_sqPos hm hγ hγΛ hp hp' hq ht hw
    (isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .out .inn Finset.univ μ
      (by decide) a b)
    (refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ (by simp [kSlotS]) (by decide) a b)
    (hall 0).1 (hall 0).2
  have h₁ := kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw
    (isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .out .one
      (Finset.univ.erase 0) μ (by decide) a b)
    (refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ (by simp [kSlotS]) (by decide) a b)
    0 (hall 1).1 (hall 1).2 h1d h1d9
  have h₂ := kkVal_kNum_sq_scalarPos hm hγ hγΛ hp hp' hq ht hw
    (isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .one .inn
      (Finset.univ.erase 3) μ (by decide) a b)
    (refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ (by simp [kSlotS]) (by decide) a b)
    3 (hall 2).1 (hall 2).2 h2d h2d9
  have h₃ := kkVal_ext_threePos hm hγ hγΛ hp hp' hq ht hw hW μ a b
  refine ((((h₀.add h₁).add (h₂.const_mul (-1))).add (h₃.const_mul (-1))).const_mul
    (kCst R * ((((kSgnW i : ℤ) : ℝ) : ℂ) * (((kSgnO i : ℤ) : ℝ) : ℂ)))).congr
    fun ε _ x _ ℓ => ?_
  rw [dKUnit_ext i 0 R p p' μ a b hW ε ℓ]
  simp only [kkT, kkA_eIdx, kkDen_id]
  ring

/-- **The longitudinal integrand times `k²` and the spectral factor has a dispersive limit**,
for every weight integrable on `(0, 1)` and every spectral mass `t > 0`. -/
theorem kkVal_dKUnitPos (μ a b : Fin 4)
    (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1)) :
    KKVal w (fun ε x ℓ => dKUnitIntegrandD i 0 R (dkMasses R) ε p p' μ a b ℓ *
      elemSq (repBClass i) (repBSlot i) p p' ℓ * kkSpec i p p' t ε x ℓ) := by
  rcases kWardD_cases i with hW | ⟨j, hj⟩
  · exact kkVal_dKUnit_extPos hW μ a b hm hγ hγΛ hp hp' hq ht hw
  · exact kkVal_dKUnit_intPos j hj μ a b hm hγ hγΛ hp hp' hq ht hw

end Integrand

end QED.ChainPilot.Cubic.Long
end
