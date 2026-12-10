/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperFirstSpecial
import Mathlib.Topology.Algebra.Monoid

/-!
# Cancellation at the first-large-pair endpoint

The leading outside moment is independent of the pole. Its signed
sum on row zero vanishes. The two physical groups then cancel
separately at the endpoint.
-/

public section

open Set Filter Topology Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

private noncomputable def outsideModel (p q v t : ℝ) (i : Fin 14) : ℝ :=
  if i = 5 then -2*log (1+v)^2 else
    -i1BoundaryLogModel (-(↑(i1UpperFirstAffineOrder i).1))
      (i1FirstLargeSlopeLead p q v i) t*log (1+v)-log (1+v)^2/2

private theorem tendsto_i1FirstLargeOutsideError {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) {r i : Fin 14} (hr₅ : r ≠ 5) (hr₈ : r ≠ 8) (hi₈ : i ≠ 8) :
    Tendsto (fun t => i1FourPhotonAtPole (i1FractionPairs p q (1/t) (v t)) r i 1 0 -
      outsideModel p q (v 0) t i) (𝓝[>] 0) (𝓝 0) := by
  by_cases hi₅ : i = 5
  · subst i
    have H := (tendsto_i1FirstLargeConstantMoment hp hq hv hv₀ hr₅ hr₈).sub_const
      (-2*log (1+v 0)^2)
    simpa only [outsideModel,ite_true,sub_self] using H
  · have H := tendsto_i1FirstLargeOutsideMoment hp hq hv hv₀ hr₅ hr₈ hi₅ hi₈
    dsimp only at H
    refine H.congr ?_
    intro t
    unfold outsideModel
    rw [ite_eq_right hi₅]
    ring

private noncomputable def outsideRowModel (p q v : ℝ) (k : Fin 4) (t : ℝ) : ℝ :=
  ∑ i, i1FourPhotonLogSign i * outsideModel p q v t (i1FourPhotonLogIndex k i)

private theorem outsideRowModel_zero (p q v t : ℝ) : outsideRowModel p q v 0 t = 0 := by
  norm_num [outsideRowModel,outsideModel,i1FourPhotonLogSign,i1FourPhotonLogIndex,
    i1BoundaryLogModel,i1UpperFirstAffineOrder,i1FirstLargeSlopeLead,Fin.sum_univ_four]
  ring

private theorem tendsto_i1FirstLargeOutsideRowError {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) {r : Fin 14} (hr₅ : r ≠ 5) (hr₈ : r ≠ 8) (k : Fin 4) :
    Tendsto (fun t => i1FourPhotonRowMoment (i1FractionPairs p q (1/t) (v t)) r k 1 0 -
      outsideRowModel p q (v 0) k t) (𝓝[>] 0) (𝓝 0) := by
  have H (i : Fin 4) : i1FourPhotonLogIndex k i ≠ 8 := by fin_cases k <;> fin_cases i <;> decide
  have ht := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    (tendsto_i1FirstLargeOutsideError hp hq hv hv₀ hr₅ hr₈ (H i)).const_mul (i1FourPhotonLogSign i)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  refine ht.congr ?_
  intro t
  unfold i1FourPhotonRowMoment outsideRowModel
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _

private theorem tendsto_i1FirstLargeCenteredRow {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) :
    Tendsto (fun t => i1FourPhotonRowMoment (i1FractionPairs p q (1/t) (v t)) 8 0 1 0)
      (𝓝[>] 0) (𝓝 0) := by
  have h₅ (i : Fin 4) : i1FourPhotonLogIndex 0 i ≠ 5 := by fin_cases i <;> decide
  have h₈ (i : Fin 4) : i1FourPhotonLogIndex 0 i ≠ 8 := by fin_cases i <;> decide
  have ht := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    (tendsto_i1FirstLargeCenteredMoment hp hq hv hv₀ (h₅ i) (h₈ i)).const_mul
      (i1FourPhotonLogSign i)
  let R₀ := (p+q-1)/(1-q)
  let K₀ := (1+v 0+R₀)⁻¹
  let w := π^2/6+log K₀^2/2+dilogI (R₀*K₀)
  have E : (∑ i : Fin 4, i1FourPhotonLogSign i*w) = 0 := by
    norm_num [Fin.sum_univ_four,i1FourPhotonLogSign]
  change Tendsto _ _ (𝓝 (∑ i : Fin 4, i1FourPhotonLogSign i*w)) at ht
  rw [E] at ht
  exact ht

/-- Both simple groups vanish when the first adjacent pair diverges along this path. -/
theorem tendsto_i1FirstLargePhotonG {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) (j : Fin 2) :
    Tendsto (fun t => i1FourPhotonG (i1FractionPairs p q (1/t) (v t)) j)
      (𝓝[>] 0) (𝓝 0) := by
  let y (t : ℝ) := i1FractionPairs p q (1/t) (v t)
  let M (r : Fin 14) (k : Fin 4) (t : ℝ) := i1FourPhotonRowMoment (y t) r k 1 0
  let E (r : Fin 14) (k : Fin 4) (t : ℝ) := M r k t - outsideRowModel p q (v 0) k t
  have hE (r : Fin 14) (k : Fin 4) (hr₅ : r ≠ 5) (hr₈ : r ≠ 8) :
      Tendsto (E r k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_i1FirstLargeOutsideRowError hp hq hv hv₀ hr₅ hr₈ k
  have hC : Tendsto (M 8 0) (𝓝[>] 0) (𝓝 0) := tendsto_i1FirstLargeCenteredRow hp hq hv hv₀
  have h (r k : Fin 14) (row : Fin 4) (hr₅ : r ≠ 5) (hr₈ : r ≠ 8)
      (hk₅ : k ≠ 5) (hk₈ : k ≠ 8) :
      Tendsto (fun t => M 8 0 t-E 9 1 t+(E r row t+E k 1 t-E k 0 t-E k row t))
        (𝓝[>] 0) (𝓝 0) := by
    have H := (hC.sub (hE 9 1 (by decide) (by decide))).add
      ((((hE r row hr₅ hr₈).add (hE k 1 hk₅ hk₈)).sub (hE k 0 hk₅ hk₈)).sub (hE k row hk₅ hk₈))
    simpa only [sub_zero,add_zero] using H
  fin_cases j
  · refine (h 12 11 2 (by decide) (by decide) (by decide) (by decide)).congr ?_
    intro t
    change _ = i1FourPhotonG (y t) 0
    simp only [E,outsideRowModel_zero,i1FourPhotonG,i1FourPhotonG0,Matrix.cons_val_zero]
    change _ = M 8 0 t-M 9 1 t+(M 12 2 t+M 11 1 t-M 11 0 t-M 11 2 t)
    ring
  · refine (h 13 10 3 (by decide) (by decide) (by decide) (by decide)).congr ?_
    intro t
    change _ = i1FourPhotonG (y t) 1
    simp only [E,outsideRowModel_zero,i1FourPhotonG,i1FourPhotonG0,Matrix.cons_val_one]
    change _ = M 8 0 t-M 9 1 t+(M 13 3 t+M 10 1 t-M 10 0 t-M 10 3 t)
    ring

end QED.ThreeLoopE
