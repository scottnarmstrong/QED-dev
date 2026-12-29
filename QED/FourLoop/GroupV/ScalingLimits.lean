/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Scaling
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Products and inverses of series at a common scale

The series with the photons of a set at the scale `τ` (`rescaledSeries`) respect products and
inverses, for hard and for soft photons, because the power of the scale is a product over the
photons. Products and inverses of series converge if the series converge, coefficient by
coefficient.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- The power of the scale for the photons `T` is the product of the powers for `U` and for the
other photons of `T`. -/
theorem scaleWeight_mul_scaleWeight (hard : Bool) (d : ℝ) {τ : ℝ} (hτ : 0 < τ) (S : Finset Photon)
    {T U : Finset Photon} (hUT : U ⊆ T) :
    scaleWeight hard d τ S U * scaleWeight hard d τ S (T \ U) = scaleWeight hard d τ S T := by
  have hdiff : S ∩ (T \ U) = (S ∩ T) \ (S ∩ U) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcard := Finset.card_sdiff_add_card_eq_card
    (show S ∩ U ⊆ S ∩ T from Finset.inter_subset_inter_left hUT)
  have hc : ((S ∩ T).card : ℝ) = (S ∩ U).card + ((S ∩ T) \ (S ∩ U)).card := by
    exact_mod_cast (hcard.symm.trans (Nat.add_comm _ _))
  rw [scaleWeight, scaleWeight, scaleWeight, hdiff, ← Real.rpow_add hτ, ← add_mul, hc]

/-- **The product of two series at the scale `τ`.** -/
theorem rescaledSeries_mul (hard : Bool) (d : ℝ) (t : Times) (S : Finset Photon) {τ : ℝ}
    (hτ : 0 < τ) (f g : Times → Series) :
    rescaledSeries hard d t S (fun u => Series.mul (f u) (g u)) τ =
      Series.mul (rescaledSeries hard d t S f τ) (rescaledSeries hard d t S g τ) := by
  funext T
  simp only [rescaledSeries, Series.mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [← scaleWeight_mul_scaleWeight hard d hτ S (Finset.mem_powerset.mp hU), Complex.ofReal_mul]
  ring

/-- The unit series does not depend on the scale. -/
theorem rescaledSeries_one (hard : Bool) (d : ℝ) (t : Times) (S : Finset Photon) (τ : ℝ) :
    rescaledSeries hard d t S (fun _ => Series.one) τ = Series.one := by
  funext T
  by_cases h : T = ∅
  · subst T
    simp [rescaledSeries, scaleWeight, Series.one]
  · simp [rescaledSeries, Series.one, h]

/-- An inverse at the scale `τ`. -/
theorem rescaledSeries_inv (hard : Bool) (d : ℝ) (t : Times) (S : Finset Photon) {τ : ℝ}
    (hτ : 0 < τ) (f : Times → Series) :
    rescaledSeries hard d t S (fun u => Series.inv (f u)) τ =
      Series.inv (rescaledSeries hard d t S f τ) := by
  have hbase : rescaledSeries hard d t S (fun u => Series.one - f u) τ =
      Series.one - rescaledSeries hard d t S f τ := by
    have h := rescaledSeries_one hard d t S τ
    funext T
    simpa only [rescaledSeries, Pi.sub_apply, mul_sub] using
      congrArg (fun z : ℂ => z - rescaledSeries hard d t S f τ T) (congrFun h T)
  have hpow (n : ℕ) : rescaledSeries hard d t S (fun u => Series.pow (Series.one - f u) n) τ =
      Series.pow (Series.one - rescaledSeries hard d t S f τ) n := by
    induction n with
    | zero => exact rescaledSeries_one hard d t S τ
    | succ n ih => simp only [Series.pow, rescaledSeries_mul hard d t S hτ, hbase, ih]
  funext T
  simp only [rescaledSeries, Series.inv, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => congrFun (hpow n) T

/-- **The limit of a product of series**, coefficient by coefficient. -/
theorem Series.tendsto_mul {α : Type*} {l : Filter α} {f g : α → Series} {a b : Series}
    (hf : ∀ T, Tendsto (fun x => f x T) l (𝓝 (a T)))
    (hg : ∀ T, Tendsto (fun x => g x T) l (𝓝 (b T))) (T : Finset Photon) :
    Tendsto (fun x => Series.mul (f x) (g x) T) l (𝓝 (Series.mul a b T)) :=
  tendsto_finsetSum T.powerset fun U _ => (hf U).mul (hg (T \ U))

/-- **The limit of the inverses of series**, coefficient by coefficient. -/
theorem Series.tendsto_inv {α : Type*} {l : Filter α} {f : α → Series} {a : Series}
    (hf : ∀ T, Tendsto (fun x => f x T) l (𝓝 (a T))) (T : Finset Photon) :
    Tendsto (fun x => Series.inv (f x) T) l (𝓝 (Series.inv a T)) := by
  have hp (n : ℕ) (U : Finset Photon) :
      Tendsto (fun x => Series.pow (Series.one - f x) n U) l
        (𝓝 (Series.pow (Series.one - a) n U)) := by
    induction n generalizing U with
    | zero => exact tendsto_const_nhds
    | succ n ih => exact Series.tendsto_mul (fun V => tendsto_const_nhds.sub (hf V)) ih U
  simpa only [Series.inv, Finset.sum_apply] using
    tendsto_finsetSum (Finset.range 5) (fun n _ => hp n T)

end

end QED.FourLoop.GroupV

end
