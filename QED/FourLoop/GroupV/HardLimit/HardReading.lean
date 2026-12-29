/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.ScalingLimits
import QED.FourLoop.GroupV.ReferenceAgreement
import QED.FourLoop.GroupV.OneCrossing

/-!
# The hard limit of a reading

`tendsto_rescaledSeries_vertexSeries`: if the words of a reading have hard limits, the series of the
reading tends to the series of the limits.

The series is a polynomial in the values of the words. In the orders in the mass shift that occur,
the number of the photons and the order together are at most three for a self-energy and at most
four for a vertex; only for these words the limits are known. The other terms are zero, because each
factor of the mass shift takes at least one photon.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical
open Filter Set Topology

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A set of photons has at most four elements. -/
private theorem card_le_four (T : Finset Photon) : T.card ≤ 4 := by
  simpa using Finset.card_le_univ T

variable {W L : WordValues} {d : ℝ} {t : Times} {S T U : Finset Photon} {c : Sides} {a : Side}
    {mag : Bool}

/-- The function `f` of the photon parameters, with the photons of `S` at the scale `τ` and with the
power of the scale for the photons `T`, tends to `z`. -/
private def HasCoeffLimit (d : ℝ) (t : Times) (S T : Finset Photon) (f : Times → ℂ) (z : ℂ) :
    Prop :=
  Tendsto (fun τ => (scaleWeight true d τ S T : ℂ) * f (rescaledTimes true S τ t)) (𝓝[>] 0) (𝓝 z)

/-- The limit of zero. -/
private theorem hasCoeffLimit_zero : HasCoeffLimit d t S T (fun _ => 0) 0 := by
  simp only [HasCoeffLimit, mul_zero]
  exact tendsto_const_nhds

/-- The limit of a coefficient of the unit series. -/
private theorem hasCoeffLimit_one :
    HasCoeffLimit d t S T (fun _ => Series.one T) (Series.one T) := by
  change Tendsto (fun τ => rescaledSeries true d t S (fun _ => Series.one) τ T) (𝓝[>] 0)
      (𝓝 (Series.one T))
  simp only [rescaledSeries_one]
  exact tendsto_const_nhds

/-- The limit of a sum of two functions. -/
private theorem hasCoeffLimit_add {f g : Times → ℂ} {x y : ℂ}
    (hf : HasCoeffLimit d t S T f x) (hg : HasCoeffLimit d t S T g y) :
    HasCoeffLimit d t S T (fun u => f u + g u) (x + y) := by
  unfold HasCoeffLimit at hf hg ⊢
  simpa only [mul_add] using hf.add hg

/-- The limit of a negative function. -/
private theorem hasCoeffLimit_neg {f : Times → ℂ} {x : ℂ} (hf : HasCoeffLimit d t S T f x) :
    HasCoeffLimit d t S T (fun u => -f u) (-x) := by
  unfold HasCoeffLimit at hf ⊢
  simpa only [mul_neg] using hf.neg

/-- The limit of a finite sum. -/
private theorem hasCoeffLimit_sum {ι : Type*} (s : Finset ι) {f : ι → Times → ℂ} {z : ι → ℂ}
    (h : ∀ i ∈ s, HasCoeffLimit d t S T (f i) (z i)) :
    HasCoeffLimit d t S T (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, z i) := by
  unfold HasCoeffLimit at h ⊢
  simpa only [Finset.mul_sum] using tendsto_finsetSum s h

/-- The limit of a product; the power of the scale is a product over the two parts of `T`. -/
private theorem hasCoeffLimit_product {f g : Times → ℂ} {x y : ℂ} (hU : U ⊆ T)
    (hf : HasCoeffLimit d t S U f x) (hg : HasCoeffLimit d t S (T \ U) g y) :
    HasCoeffLimit d t S T (fun u => f u * g u) (x * y) := by
  unfold HasCoeffLimit at hf hg ⊢
  refine (hf.mul hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hτ
  rw [← scaleWeight_mul_scaleWeight true d hτ S hU, Complex.ofReal_mul]
  ac_rfl

/-- The limit of a product of series. -/
private theorem hasCoeffLimit_mul {f g : Times → Series} {x y : Series}
    (hf : ∀ V, HasCoeffLimit d t S V (fun u => f u V) (x V))
    (hg : ∀ V, HasCoeffLimit d t S V (fun u => g u V) (y V)) (T : Finset Photon) :
    HasCoeffLimit d t S T (fun u => Series.mul (f u) (g u) T) (Series.mul x y T) := by
  change Tendsto (fun τ => rescaledSeries true d t S (fun u => Series.mul (f u) (g u)) τ T)
    (𝓝[>] 0) (𝓝 (Series.mul x y T))
  refine (Series.tendsto_mul
    (f := rescaledSeries true d t S f) (g := rescaledSeries true d t S g) hf hg T).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hτ
  exact (congrFun (rescaledSeries_mul true d t S hτ f g) T).symm

/-- The limit of a power of a series. -/
private theorem hasCoeffLimit_pow {f : Times → Series} {x : Series}
    (h : ∀ V, HasCoeffLimit d t S V (fun u => f u V) (x V)) (j : ℕ) (T : Finset Photon) :
    HasCoeffLimit d t S T (fun u => Series.pow (f u) j T) (Series.pow x j T) := by
  induction j generalizing T with
  | zero => exact hasCoeffLimit_one
  | succ j ih => exact hasCoeffLimit_mul h ih T

/-- If one of the photons is a crossing photon, there are at most three on one side. -/
private theorem card_le_three_of_allOnSide (hc : 0 < sideCount c Side.crossing Finset.univ)
    (ha : a = Side.before ∨ a = Side.after) (hMono : AllOnSide c a T) : T.card ≤ 3 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
  have hiColor : c i = Side.crossing := (Finset.mem_filter.mp hi).2
  have haColor : a ≠ Side.crossing := by
    rcases ha with rfl | rfl <;> decide
  have hiT : i ∉ T := fun hiT => haColor ((hMono i hiT).symm.trans hiColor)
  have hCard := card_le_four (insert i T)
  rw [Finset.card_insert_of_notMem hiT] at hCard
  omega

/-- The limit of a self-energy, if the number of the photons and the order in the mass shift are
together at most three. -/
private theorem hasCoeffLimit_bareSelfEnergy (hWords : HasWordLimits c mag W L d t S)
    (ha : a = Side.before ∨ a = Side.after) {j : ℕ} (hOrder : T.card + j ≤ 3) :
    HasCoeffLimit d t S T (fun u => bareSelfEnergy W d u c a j T)
        (bareSelfEnergy L d t c a j T) := by
  by_cases hMono : ∀ i ∈ T, c i = a
  · simp only [bareSelfEnergy, ite_eq_left hMono]
    refine hasCoeffLimit_sum _ fun w hw => ?_
    exact (hWords T _ (Finset.mem_filter.mp hw).2).1 ⟨a, ha, hMono⟩ j hOrder
  · simp only [bareSelfEnergy, ite_eq_right hMono]
    exact hasCoeffLimit_zero

/-- The other terms of a self-energy with its mass shift are zero. -/
private theorem subst_term_eq_zero (hc : 0 < sideCount c Side.crossing Finset.univ)
    (ha : a = Side.before ∨ a = Side.after) {m : Series} (hm : IsSupportedOn c a m) (hU : U ⊆ T)
    {j : ℕ} (hOrder : ¬ U.card + j ≤ 3) (restSum : WordValues) (u : Times) :
    bareSelfEnergy restSum d u c a j U * Series.pow m j (T \ U) = 0 := by
  by_contra hn
  obtain ⟨hBare, hPower⟩ := mul_ne_zero_iff.mp hn
  have hLeft := (bareSelfEnergy_support restSum d u c a j U hBare).2
  obtain ⟨hRight, hj, _⟩ := pow_support hm hPower
  have hCard := card_le_three_of_allOnSide hc ha (join hLeft hRight)
  have hSplit := Finset.card_sdiff_add_card_eq_card hU
  omega

/-- The limit of a self-energy with its mass shift. -/
private theorem hasCoeffLimit_subst (hWords : HasWordLimits c mag W L d t S)
    (hc : 0 < sideCount c Side.crossing Finset.univ) (ha : a = Side.before ∨ a = Side.after)
    {m : Times → Series} {x : Series} (hm : ∀ u, IsSupportedOn c a (m u)) (hx : IsSupportedOn c a x)
    (hLimit : ∀ V, HasCoeffLimit d t S V (fun u => m u V) (x V)) (T : Finset Photon) :
    HasCoeffLimit d t S T (fun u => Series.subst (bareSelfEnergy W d u c a) (m u) T)
      (Series.subst (bareSelfEnergy L d t c a) x T) := by
  simp only [Series.subst, Finset.sum_apply, Series.mul]
  refine hasCoeffLimit_sum _ fun j _ => hasCoeffLimit_sum _ fun U hU => ?_
  have hSub := Finset.mem_powerset.mp hU
  by_cases hOrder : U.card + j ≤ 3
  · exact hasCoeffLimit_product hSub (hasCoeffLimit_bareSelfEnergy hWords ha hOrder)
      (hasCoeffLimit_pow hLimit j (T \ U))
  · have hW (u : Times) := subst_term_eq_zero (d := d) hc ha (hm u) hSub hOrder W u
    have hL := subst_term_eq_zero (d := d) hc ha hx hSub hOrder L t
    simp only [hW, hL]
    exact hasCoeffLimit_zero

/-- The limit of the mass shift. -/
private theorem hasCoeffLimit_massShift (hWords : HasWordLimits c mag W L d t S)
    (hc : 0 < sideCount c Side.crossing Finset.univ) (ha : a = Side.before ∨ a = Side.after)
    (T : Finset Photon) :
    HasCoeffLimit d t S T (fun u => massShift W d u c a T) (massShift L d t c a T) := by
  suffices hIter : ∀ (n : ℕ) (V : Finset Photon), HasCoeffLimit d t S V
      (fun u => ((fun m => -Series.subst (bareSelfEnergy W d u c a) m)^[n] 0) V)
      (((fun m => -Series.subst (bareSelfEnergy L d t c a) m)^[n] 0) V) from hIter 4 T
  intro n
  induction n with
  | zero =>
    intro V
    exact hasCoeffLimit_zero
  | succ n ih =>
    intro V
    simp only [Function.iterate_succ_apply', Pi.neg_apply]
    exact hasCoeffLimit_neg (hasCoeffLimit_subst hWords hc ha
      (fun u => iter_support (bareSelfEnergy_support W d u c a) n)
      (iter_support (bareSelfEnergy_support L d t c a) n) ih V)

/-- The limit of a vertex, if the number of the photons and the orders in the mass shifts are
together at most four. -/
private theorem hasCoeffLimit_bareVertex (hWords : HasWordLimits c mag W L d t S) {j k : ℕ}
    (hOrder : T.card + j + k ≤ 4) :
    HasCoeffLimit d t S T (fun u => bareVertex W mag d u c j k T)
        (bareVertex L mag d t c j k T) := by
  simp only [bareVertex]
  refine hasCoeffLimit_sum _ fun w hw => hasCoeffLimit_sum _ fun p hp => ?_
  by_cases hSides : ∀ i ∈ T, c i = sidesAt (List.ofFn w) p i
  · simp only [ite_eq_left hSides]
    exact (hWords T _ (Finset.mem_filter.mp hw).2).2 p
      (isPosition_ofFn hp) hSides j k hOrder
  · simp only [ite_eq_right hSides]
    exact hasCoeffLimit_zero

/-- The product of the powers of the two mass shifts. -/
private def massPowers (restSum : WordValues) (d : ℝ) (u : Times) (c : Sides) (j k : ℕ) : Series :=
  Series.mul (Series.pow (massShift restSum d u c Side.before) j)
      (Series.pow (massShift restSum d u c Side.after) k)

/-- Each factor of a mass shift takes at least one photon. -/
private theorem le_card_of_massPowers_ne_zero {restSum : WordValues} {u : Times} {j k : ℕ}
    (hn : massPowers restSum d u c j k T ≠ 0) : j + k ≤ T.card := by
  obtain ⟨U, hU, hLeft, hRight⟩ := mul_support hn
  have hj := (pow_support (massShift_support restSum d u c Side.before) hLeft).2.1
  have hk := (pow_support (massShift_support restSum d u c Side.after) hRight).2.1
  have hSplit := Finset.card_sdiff_add_card_eq_card hU
  omega

/-- The limit of one term of the vertex series. -/
private theorem hasCoeffLimit_vertexSeries_term (hWords : HasWordLimits c mag W L d t S)
    (hc : 0 < sideCount c Side.crossing Finset.univ) (j k : ℕ) (T : Finset Photon) :
    HasCoeffLimit d t S T
      (fun u => Series.mul (bareVertex W mag d u c j k) (massPowers W d u c j k) T)
      (Series.mul (bareVertex L mag d t c j k) (massPowers L d t c j k) T) := by
  simp only [Series.mul]
  refine hasCoeffLimit_sum _ fun U hU => ?_
  have hSub := Finset.mem_powerset.mp hU
  by_cases hOrder : U.card + j + k ≤ 4
  · exact hasCoeffLimit_product hSub (hasCoeffLimit_bareVertex hWords hOrder)
      (hasCoeffLimit_mul
        (hasCoeffLimit_pow (hasCoeffLimit_massShift hWords hc (Or.inl rfl)) j)
        (hasCoeffLimit_pow (hasCoeffLimit_massShift hWords hc (Or.inr rfl)) k) (T \ U))
  · have hZero (restSum : WordValues) (u : Times) : massPowers restSum d u c j k (T \ U) = 0 := by
      by_contra hn
      have hPowers := le_card_of_massPowers_ne_zero hn
      have hSplit := Finset.card_sdiff_add_card_eq_card hSub
      have hCard := card_le_four T
      omega
    simp only [hZero, mul_zero]
    exact hasCoeffLimit_zero

/-- **The hard limit of a reading.** If the words of the reading have hard limits, the series of the
reading at the scale `τ` tends to the series of the limits. -/
theorem tendsto_rescaledSeries_vertexSeries (W L : WordValues) (d : ℝ) (t : Times)
    (S : Finset Photon) (c : Sides) (mag : Bool) (hc : 0 < sideCount c Side.crossing Finset.univ)
    (hWords : HasWordLimits c mag W L d t S) :
    Tendsto (rescaledSeries true d t S (fun u => vertexSeries W mag d u c)) (𝓝[>] 0)
        (𝓝 (vertexSeries L mag d t c)) := by
  apply tendsto_pi_nhds.mpr
  intro T
  change HasCoeffLimit d t S T (fun u => vertexSeries W mag d u c T) (vertexSeries L mag d t c T)
  have hConstant : HasCoeffLimit d t S T (fun _ => (if mag then 0 else Series.one) T)
      ((if mag then 0 else Series.one) T) := by
    cases mag
    · exact hasCoeffLimit_one
    · exact hasCoeffLimit_zero
  simpa only [vertexSeries, Pi.add_apply, Finset.sum_apply, massPowers] using
    (hasCoeffLimit_add hConstant
      (hasCoeffLimit_sum (Finset.range 5) fun j _ =>
        hasCoeffLimit_sum (Finset.range 5) fun k _ =>
            hasCoeffLimit_vertexSeries_term hWords hc j k T))

end

end QED.FourLoop.GroupV.Word

end
