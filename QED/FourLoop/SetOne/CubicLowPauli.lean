/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCMainBKKPauli.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCMainBKKPauli
public import QED.FourLoop.SetOne.CubicLowCov

/-!
# Transfer limits with a mass-dependent positive lower bound
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open Complex Matrix MeasureTheory Set Filter Topology
open QED.WickModel (Params IsOnePI)

open QED.ChainProof QED.ChainProof.SetCMainB
open QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM QED.TwoLoop.Enumeration
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.LimitCovariance
open QED.TwoLoop.Bridge (IsLoopPoly IsLoopAffine extMomenta pvMomentaE)
open QED.Integration.TwoLoop (RefinedBound lineMomentum pvLines LoopQuartic symanzikU symanzikV)
open QED.Dirac (reflectMatrix)
open QED.ChainProof.SetCUnit (unitConst unitConst_pos)
section Term

variable {i : Fin 12} {R : Params} {t : ℝ} {k : ℕ} {ι : Fin (k + 1) → Fin 10}
  {Sl : Finset (Fin 10)}

/-- **The unit along the line map `ι`, along the curve** `p'(u)`, `p = (m, 0, 0, 0)`. -/
noncomputable def kkCurveBPos (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (ht : 0 < t) (hk : 7 ≤ k)
    (hok : KKOk i ι Sl) : CurveData where
  m := k
  α := fun a => unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ) (ι a)
  mom u := fun a => unitMMomenta (repBClass i) (repBSlot i) ![1, 1] (restMomentum R.m)
    (curveMomentum R.m u) (ι a)
  M := fun a => dkMasses R (ι a)
  E := Finset.univ.filter fun a => ι a ∈ Sl
  hm := hk
  hcrit := kkT_crit hok
  c := unitConst R.m (min (min R.mγ R.m) t)
  hc := unitConst_pos hm (lt_min (lt_min hγ hm) ht)
  hV := fun u hu z hz hz1 hU => by
    have h := kkT_VPos hm hγ hγΛ ht (dot_restMomentum (m := R.m)) (dot_curveMomentum R.m hu)
      ((dot_curveMomentum_sub R.m hu).symm ▸ curveQ_nonneg R.m hu) (kkJ_spec hok)
      (dkMasses R (ι (kkJ hok))) ((min_le_left _ t).trans (kkT_ge hγΛ _)) z hz hz1 hU
    rwa [Function.update_eq_self] at h
  hmom := fun a μ => by
    have h := isUPoly_ext_curve (ι := Fin k → ℝ) R.m
      (fun p' => extMomenta (repBClass i) (restMomentum R.m) p'
        (pvLines (mLine (repBSlot i) (ι a)))) (by
        rcases extMomenta_cases (repBClass i) (restMomentum R.m)
          (pvLines (mLine (repBSlot i) (ι a))) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)) μ
    refine (h.const_mul fun _ => ((mScale (![1, 1] : Fin 2 → ℝ) (ι a) : ℝ) : ℂ)).congr
      fun _ u _ => ?_
    simp only [unitMMomenta, pvMomentaE, Pi.smul_apply, smul_eq_mul, ofReal_mul]
    ring
  hVeven := fun u z => by
    have h := QED.TwoLoop.ReflCovariance.isSpinLift_reflect (K := axisOne)
      (by rw [dot_axisOne]; exact one_ne_zero)
    have e := QED.TwoLoop.ReflCovariance.symanzikV_map h
      (fun a => unitMMatrix (repBClass i) (repBSlot i) ![1, 1] (ι a))
      (fun a => unitMMomenta (repBClass i) (repBSlot i) ![1, 1] (restMomentum R.m)
        (curveMomentum R.m u) (ι a))
      (fun a => dkMasses R (ι a)) z
    have e2 : (fun a => reflectMatrix axisOne *ᵥ unitMMomenta (repBClass i) (repBSlot i) ![1, 1]
        (restMomentum R.m) (curveMomentum R.m u) (ι a)) =
        fun a => unitMMomenta (repBClass i) (repBSlot i) ![1, 1] (restMomentum R.m)
          (curveMomentum R.m (-u)) (ι a) := by
      rw [← reflectMatrix_curveMomentum, ← reflectMatrix_restMomentum (m := R.m),
        unitMMomenta_map]
      simp only [reflectMatrix_restMomentum]
    rw [e2] at e
    exact e

/-- **A term along the curve has a uniform Pauli limit**: for a numerator of loop degree four
obeying the refined bound on the numerator lines, polynomial in `u` after multiplying by a power
of the weight, the Pauli quotients of the pointwise limits converge at every `x ∈ (0, 1)` and are
bounded uniformly in `x`. -/
theorem kkPauliW_kkTPos (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (ht : 0 < t)
    (hk : 7 ≤ k) (hok : KKOk i ι Sl) {D n : ℕ}
    (N : (Fin 4 → ℝ) → Idx → (Fin 2 → Fin 4 → ℝ) → ℂ) (hP : ∀ p' j, IsLoopPoly 2 4 (N p' j))
    (hB : ∀ p' j, RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ))
      Sl 4 (N p' j))
    (hU : ∀ j, IsUPoly D fun ℓ u => wt u ^ n * N (curveMomentum R.m u) j ℓ) :
    KKPauliW R.m fun j x u =>
      kkLimX (kkT i R (restMomentum R.m) (curveMomentum R.m u) t ι
        (N (curveMomentum R.m u) j)) x := by
  let C := kkCurveBPos hm hγ hγΛ ht hk hok
  let Qf : ℝ → Idx → LoopQuartic := fun u j =>
    (hP (curveMomentum R.m u) j).exists_loopQuartic.choose
  have hQf : ∀ u j, (Qf u j).eval = N (curveMomentum R.m u) j := fun u j =>
    (hP (curveMomentum R.m u) j).exists_loopQuartic.choose_spec
  have hFB : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ j, RefinedBound C.α C.E 4 (N (curveMomentum R.m u) j) :=
    fun u _ j => RefinedBound.comp_filter (m := 9)
      (α := unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ)) ι hok.2.1 hok.2.2.1
      (hB _ j)
  have hμ₀ : 0 < min (min R.mγ R.m) t := lt_min (lt_min hγ hm) ht
  have hV : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ a : ℝ, min (min R.mγ R.m) t ≤ a → ∀ z : Fin (C.m + 1) → ℝ,
      (∀ i, 0 ≤ z i) → ∑ i, z i = 1 → symanzikU C.α z ≠ 0 →
        C.c ≤ symanzikV C.α (C.mom u) (Function.update C.M (kkJ hok) a) z :=
    fun u hu => kkT_VPos hm hγ hγΛ ht (dot_restMomentum (m := R.m)) (dot_curveMomentum R.m hu)
      ((dot_curveMomentum_sub R.m hu).symm ▸ curveQ_nonneg R.m hu) (kkJ_spec hok)
  have ht' : min (min R.mγ R.m) t ≤ t := min_le_right _ _
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, (fun u => ∑ j : Idx,
      pauliWt R.m (curveMomentum R.m u) (restMomentum R.m) j.1 j.2.1 j.2.2 *
        kkLimX (kkT i R (restMomentum R.m) (curveMomentum R.m u) t ι
          (N (curveMomentum R.m u) j)) x) =
      kkCurveS C (kkJ hok) t Qf
        (fun u j => pauliWt R.m (curveMomentum R.m u) (restMomentum R.m) j.1 j.2.1 j.2.2)
        √(x * (1 - x)) := fun x hx => by
    funext u
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold kkLimX kkV
    congr 1
    funext ε
    rw [funext (kkT_eq_kkInt (kkJ_spec hok) (hQf u j) hx ε)]
    rfl
  obtain ⟨B, hB⟩ := norm_evenQuot_kkCurve_le C (kkJ hok) hμ₀ ((min_le_left _ t).trans (kkT_ge hγΛ _)) unitConst_le_sq hV
    ht' (fun u j => N (curveMomentum R.m u) j) hU Qf (fun u _ j => hQf u j) hFB
    (fun u j => pauliWt R.m (curveMomentum R.m u) (restMomentum R.m) j.1 j.2.1 j.2.2)
    (fun _ j => isUPoly_pauliWt R.m j) (sum_pauliWt_zero R.m)
  refine ⟨fun x hx => ?_, B, fun u hu0 hu x hx => ?_⟩
  · have h := tendsto_evenQuot_kkCurve C (kkJ hok) hμ₀ ((min_le_left _ t).trans (kkT_ge hγΛ _)) unitConst_le_sq hV
      ht' (fun u j => N (curveMomentum R.m u) j) hU Qf (fun u _ j => hQf u j) hFB
      (fun u j => pauliWt R.m (curveMomentum R.m u) (restMomentum R.m) j.1 j.2.1 j.2.2)
      (fun _ j => isUPoly_pauliWt R.m j) (sum_pauliWt_zero R.m) (kkScale_mem hx).1
      (kkScale_mem hx).2
    rw [← e x hx] at h
    exact h
  · have h := hB u hu0 hu _ (kkScale_mem hx).1 (kkScale_mem hx).2
    rw [← e x hx] at h
    exact h

end Term

/-! ### The pointwise limit of the longitudinal integrand -/

section KKH

variable {i : Fin 12} {R : Params} {t : ℝ} (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ)
  (ht : 0 < t)
include hm hγ hγΛ ht

/-- A term `kNum` along the curve has a uniform Pauli limit. -/
theorem kkPauliW_kNiPos {k : ℕ} {ι : Fin (k + 1) → Fin 10} (X Y : KSlot) (K : Finset (Fin 4))
    (hXY : Disjoint (kSlotS X) (kSlotS Y)) (hd : kSlotD X + kSlotD Y + K.card ≤ 4)
    (hk : 7 ≤ k) (hok : KKOk i ι (kSet X Y K)) :
    KKPauliW R.m fun j x u => kkLimX (kkT i R (restMomentum R.m) (curveMomentum R.m u) t ι
      fun ℓ => kNi i R (restMomentum R.m) (curveMomentum R.m u) X Y K j.1 ℓ j.2.1 j.2.2) x :=
  kkPauliW_kkTPos hm hγ hγΛ ht hk hok
    (fun p' j ℓ => kNi i R (restMomentum R.m) p' X Y K j.1 ℓ j.2.1 j.2.2)
    (fun _ j => isLoopPolyMat_kNum _ _ _ _ _ _ _ _ _ j.1 hd j.2.1 j.2.2)
    (fun _ j => refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ j.1 hXY hd j.2.1 j.2.2)
    (fun j => isUPoly_eval_of_isLoopPoly' (ι := Fin 2 → Fin 4 → ℝ) (n := 6)
      (G := fun ℓ y => kNum (kPermD i) (repBClass i) (repBSlot i) R.m (restMomentum R.m) (y 0)
        X Y K j.1 ℓ j.2.1 j.2.2)
      (fun ℓ => isLoopPoly_kNum_out (repBClass i) (repBSlot i) R.m _ ℓ (kPermD i) X Y K j.1
        j.2.1 j.2.2)
      (ℓ := fun _ u => fun _ => curveMomentum R.m u) fun _ ν => isUPoly_curveMomentum R.m ν)

/-- The term with `k²` in its numerator along the curve has a uniform Pauli limit. -/
theorem kkPauliW_kNi_sqPos (hW : kWardD i = 4) :
    KKPauliW R.m fun j x u => kkLimX (kkT i R (restMomentum R.m) (curveMomentum R.m u) t
      (fun a : Fin 8 => (eIdx 0).succAbove ((2 : Fin 9).succAbove a))
      fun ℓ => kNi i R (restMomentum R.m) (curveMomentum R.m u) .one .one
        ((Finset.univ.erase 3).erase 0) j.1 ℓ j.2.1 j.2.2 *
        elemSq (repBClass i) (repBSlot i) (restMomentum R.m) (curveMomentum R.m u) ℓ) x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h03⟩ := kkOk_ext i hW
  exact kkPauliW_kkTPos hm hγ hγΛ ht le_rfl h03
    (fun p' j ℓ => kNi i R (restMomentum R.m) p' .one .one ((Finset.univ.erase 3).erase 0) j.1 ℓ
      j.2.1 j.2.2 * elemSq (repBClass i) (repBSlot i) (restMomentum R.m) p' ℓ)
    (fun p' j => (isLoopPolyMat_kNum_two _ _ _ _ _ _ j.1 j.2.1 j.2.2).mul
      (isLoopPoly_elemSq _ _ _ p'))
    (fun p' j => (refinedBoundMat_kNum_two _ _ _ _ _ _ j.1 j.2.1 j.2.2).mul
      (refinedBound_elemSq _ _ _ p') (by decide))
    (fun j => isUPoly_eval_of_isLoopPoly' (ι := Fin 2 → Fin 4 → ℝ) (n := 8)
      (G := fun ℓ y => kNum (kPermD i) (repBClass i) (repBSlot i) R.m (restMomentum R.m) (y 0)
        .one .one ((Finset.univ.erase 3).erase 0) j.1 ℓ j.2.1 j.2.2 *
        elemSq (repBClass i) (repBSlot i) (restMomentum R.m) (y 0) ℓ)
      (fun ℓ => (isLoopPoly_kNum_out (repBClass i) (repBSlot i) R.m _ ℓ (kPermD i) .one .one
        ((Finset.univ.erase 3).erase 0) j.1 j.2.1 j.2.2).mul
        (isLoopPoly_elemSq_out (repBClass i) (repBSlot i) _ ℓ))
      (ℓ := fun _ u => fun _ => curveMomentum R.m u) fun _ ν => isUPoly_curveMomentum R.m ν)

/-- **The pointwise limit of the longitudinal integrand along the curve has a uniform Pauli
limit**, for every class `repB i` and spectral mass `t > 0`. -/
theorem kkPauliW_kkHPos :
    KKPauliW R.m fun j x u =>
      kkLimX (kkH i R (restMomentum R.m) (curveMomentum R.m u) t j.1 j.2.1 j.2.2) x := by
  have hq : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ Minkowski.dot (curveMomentum R.m u - restMomentum R.m)
      (curveMomentum R.m u - restMomentum R.m) := fun u hu =>
    (dot_curveMomentum_sub R.m hu).symm ▸ curveQ_nonneg R.m hu
  rcases kWardD_cases i with hW | ⟨j, hj⟩
  · obtain ⟨hall, h1d, h1d9, h2d, h2d9, -⟩ := kkOk_ext i hW
    have g₀ := (kkPauliW_kNiPos hm hγ hγΛ ht .out .inn Finset.univ (by simp [kSlotS])
      (by decide) (by norm_num) (hall 0).2).add
      ((kkPauliW_kNiPos hm hγ hγΛ ht .out .inn Finset.univ (by simp [kSlotS])
        (by decide) (by norm_num) (hall 0).1).const_mul (-((R.Λ ^ 2 : ℝ) : ℂ)))
    have g₁ := (kkPauliW_kNiPos hm hγ hγΛ ht .out .one (Finset.univ.erase 0) (by simp [kSlotS])
      (by decide) (by norm_num) h1d9).add
      ((kkPauliW_kNiPos hm hγ hγΛ ht .out .one (Finset.univ.erase 0) (by simp [kSlotS])
        (by decide) (by norm_num) h1d).const_mul (-((R.Λ ^ 2 : ℝ) : ℂ)))
    have g₂ := (kkPauliW_kNiPos hm hγ hγΛ ht .one .inn (Finset.univ.erase 3) (by simp [kSlotS])
      (by decide) (by norm_num) h2d9).add
      ((kkPauliW_kNiPos hm hγ hγΛ ht .one .inn (Finset.univ.erase 3) (by simp [kSlotS])
        (by decide) (by norm_num) h2d).const_mul (-((R.Λ ^ 2 : ℝ) : ℂ)))
    have g₃ := kkPauliW_kNi_sqPos hm hγ hγΛ ht hW
    refine (KKPauliW.const_mul (kCst R * ((((kSgnW i : ℤ) : ℝ) : ℂ) *
      (((kSgnO i : ℤ) : ℝ) : ℂ))) (((g₀.add g₁).add (g₂.const_mul (-1))).add
        (g₃.const_mul (-1)))).congr fun jj x hx u hu => ?_
    rw [kkLimX_kkH_extPos hm hγ hγΛ (dot_restMomentum (m := R.m)) (dot_curveMomentum R.m hu)
      (hq u hu) ht (integrableOn_dispWt R 0) hx hW jj.1 jj.2.1 jj.2.2]
    ring
  · have g : ∀ d ∈ ({j.succ, j.castSucc} : Finset (Fin 4)), KKPauliW R.m fun jj x u =>
        kkLimX (kkT i R (restMomentum R.m) (curveMomentum R.m u) t
          (fun a : Fin 8 => (eIdx d).succAbove ((8 : Fin 9).succAbove a))
          fun ℓ => kNi i R (restMomentum R.m) (curveMomentum R.m u) .one .q
            (Finset.univ.erase d) jj.1 ℓ jj.2.1 jj.2.2) x +
        -((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R (restMomentum R.m) (curveMomentum R.m u) t
          (fun a : Fin 9 => (eIdx d).succAbove a)
          fun ℓ => kNi i R (restMomentum R.m) (curveMomentum R.m u) .one .q
            (Finset.univ.erase d) jj.1 ℓ jj.2.1 jj.2.2) x := fun d hd => by
      obtain ⟨-, hdl, -, hd9⟩ := kkOk_int i j hj d hd
      exact (kkPauliW_kNiPos hm hγ hγΛ ht .one .q (Finset.univ.erase d) kSlot_one_q
        (kDeg_int d) (by norm_num) hd9).add ((kkPauliW_kNiPos hm hγ hγΛ ht .one .q
          (Finset.univ.erase d) kSlot_one_q (kDeg_int d) (by norm_num) hdl).const_mul _)
    refine (KKPauliW.const_mul (kCst R * (((kSgnW i : ℤ) : ℝ) : ℂ))
      ((g _ (mem_pair_left j)).add ((g _ (mem_pair_right j)).const_mul (-1)))).congr
      fun jj x hx u hu => ?_
    rw [kkLimX_kkH_intPos hm hγ hγΛ (dot_restMomentum (m := R.m)) (dot_curveMomentum R.m hu)
      (hq u hu) ht (integrableOn_dispWt R 0) hx j hj jj.1 jj.2.1 jj.2.2]
    ring
end KKH

end QED.ChainPilot.Cubic.Long
end
