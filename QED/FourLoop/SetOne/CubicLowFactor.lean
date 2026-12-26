/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCRegKKFactor.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCRegKKFactor
public import QED.FourLoop.SetOne.CubicLowSum

/-!
# Factor the spin matrix at an end
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open QED.ChainProof
open Complex MeasureTheory Set Filter Topology
open QED.WickModel (Params)
open QED.Dirac (gamma)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM
open QED.ChainProof.SetCLink (mvReal)
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.Integration.TwoLoop (RefinedBound lineDenom lineMomentum)
section Val

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} {w : ℝ → ℂ}
  (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1))
include hm hγ hγΛ hp hp' hq ht hw

/-- **A doubly pinched family has a dispersive limit.** -/
theorem kkVal_kkQPos {d d' : Fin 4} (hd : d ≠ d') (hok : QOk i d d') (μ a b : Fin 4) :
    KKVal w (kkT i R p p' t (qι d d') fun ℓ =>
      kNi i R p p' .one .one ((Finset.univ.erase d).erase d') μ ℓ a b *
        elemSq (repBClass i) (repBSlot i) p p' ℓ) := by
  have hK := card_erase_erase_le d d' hd
  refine kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl hok.1
    ((isLoopPolyMat_kNum_one_one _ _ _ _ _ _ μ hK a b).mul (isLoopPoly_elemSq _ _ p p'))
    ((refinedBoundMat_kNum_one_one _ _ _ _ _ _ μ hK a b).mul (refinedBound_elemSq _ _ p p') ?_)
  refine Finset.disjoint_left.2 fun q hq hq' => ?_
  simp only [kSet, kSlotS, Finset.union_empty, Finset.mem_image] at hq
  obtain ⟨j, -, rfl⟩ := hq
  revert hq'
  revert j
  decide

end Val
section Factor

variable {R : Params} {p p' : Fin 4 → ℝ} {t x : ℝ}
  (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1)
include hm hγ hγΛ hp hp' hq ht hx

/-- **`Q(4, 1, 3)^μ = γ^μ X`.** -/
theorem kkQ_four_eqPos (μ a b : Fin 4) :
    kkQ 4 R p p' t 1 3 μ a b x = (gamma μ * kkQX R p p' t x) a b := by
  have hw : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo 0 1) := integrableOn_const (by simp)
  have hok : QOk 4 1 3 := by decide +kernel
  have v := fun ν a b => kkVal_kkQPos hm hγ hγΛ hp hp' hq ht hw (by decide) hok ν a b
  have e : (gamma μ * kkQX R p p' t x) a b = ∑ j : Fin 4 × Fin 4,
      (gamma μ a j.1 * gamma 0 j.1 j.2) * kkQ 4 R p p' t 1 3 0 j.2 b x := by
    simp only [Matrix.mul_apply, kkQX, Matrix.of_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [e, kkQ]
  refine kkLimX_eq_wsum Finset.univ _ (v μ a b) (fun j _ => v 0 j.2 b) hx fun ε _ ℓ => ?_
  rw [sum_mul_kkT]
  congr 1
  funext ℓ
  rw [kNi_four_eq R p p' ℓ μ]
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- **`Q(9, 2, 0)^μ = Y γ^μ`.** -/
theorem kkQ_nine_eqPos (μ a b : Fin 4) :
    kkQ 9 R p p' t 2 0 μ a b x = (kkQY R p p' t x * gamma μ) a b := by
  have hw : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo 0 1) := integrableOn_const (by simp)
  have hok : QOk 9 2 0 := by decide +kernel
  have v := fun ν a b => kkVal_kkQPos hm hγ hγΛ hp hp' hq ht hw (by decide) hok ν a b
  have e : (kkQY R p p' t x * gamma μ) a b = ∑ j : Fin 4 × Fin 4,
      (gamma 0 j.1 j.2 * gamma μ j.2 b) * kkQ 9 R p p' t 2 0 0 a j.1 x := by
    simp only [Matrix.mul_apply, kkQY, Matrix.of_apply, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [e, kkQ]
  refine kkLimX_eq_wsum Finset.univ _ (v μ a b) (fun j _ => v 0 a j.1) hx fun ε _ ℓ => ?_
  rw [sum_mul_kkT]
  congr 1
  funext ℓ
  rw [kNi_nine_eq R p p' ℓ μ]
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

end Factor

end QED.ChainPilot.Cubic.Long
end
