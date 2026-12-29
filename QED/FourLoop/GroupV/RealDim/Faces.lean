/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Scaling
public import QED.FourLoop.ProperTime.ChartCover
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Order.Field

/-!
# The faces of the integral over the photon parameters

At a face the photons of a nonempty set `S` become hard or soft at the same rate `τ`.
`VanishesAtFaces` is the statement that the renormalized moment tends to zero there.

`exists_chart_rescaledTimes`: each such scale is one ratio of a chart. The chart comes from the
order of the parameters, with the photons of `S` moved to the shortest ones. For soft photons the
same argument is used for the inverse parameters, with hard and soft exchanged in the chart.
`tendsto_cleared_div_pow_iff`: the limit at the scale `τ` and the limit at the face of the chart are
the same statement.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop.ProperTime QED.DimReg.DilVal Filter Set Topology
open scoped BigOperators Classical

namespace QED.FourLoop.GroupV.RealDim

noncomputable section

/-- **The renormalized moment vanishes at the hard or soft faces**: it tends to zero when the
photons of a nonempty set become hard, or soft, at the same rate. The integral over the scale of
these photons then converges. -/
def VanishesAtFaces (W : WordValues) (c : Sides) (hard : Bool) (d : ℝ) : Prop :=
  ∀ t ∈ orth Photon, ∀ S : Finset Photon, S.Nonempty →
    Tendsto (fun τ => rescaledSeries hard d t S (fun u => renormalizedMoment W d u c) τ Finset.univ)
      (𝓝[>] 0) (𝓝 0)

/-- Half the logarithm of the parameter of the photon `j`: the sum of the logarithms of the ratios
of its groups, with a minus sign for the soft groups. -/
private def chartLog (C : Chart) (x : Times) (j : Photon) : ℝ :=
  ∑ k : Photon, if j ∈ C.group k then if k ∈ C.hard then x k else -x k else 0

/-- Exponentiating the signed sum recovers the chart time. -/
private theorem chart_time_exp (C : Chart) (x : Times) (j : Photon) :
    C.times (fun k => Real.exp (x k)) j = Real.exp (2 * chartLog C x j) := by
  have h (k : Photon) : (if j ∈ C.group k then
      if k ∈ C.hard then Real.exp (x k) else (Real.exp (x k))⁻¹ else 1) =
      Real.exp (if j ∈ C.group k then if k ∈ C.hard then x k else -x k else 0) := by
    by_cases hj : j ∈ C.group k <;> by_cases hk : k ∈ C.hard <;>
      simp [hj, hk, Real.exp_neg]
  simp only [Chart.times, h, chartLog]
  rw [← Real.exp_sum, pow_two, ← Real.exp_add, two_mul]

/-- A hard log ratio increment adds the same amount to the half log times in its group. -/
private theorem chartLog_update_hard (C : Chart) (i j : Photon) (hi : i ∈ C.hard)
    (x : Times) (δ : ℝ) :
    chartLog C (Function.update x i (x i + δ)) j =
      chartLog C x j + (if j ∈ C.group i then δ else 0) := by
  let f (k : Photon) (v : ℝ) := if j ∈ C.group k then if k ∈ C.hard then v else -v else 0
  have h (k : Photon) : f k (Function.update x i (x i + δ) k) =
      f k (x k) + (if k = i then (if j ∈ C.group i then δ else 0) else 0) := by
    by_cases hk : k = i
    · subst k
      by_cases hj : j ∈ C.group i <;> simp [f, hi, hj]
    · simp [hk]
  change (∑ k : Photon, f k (Function.update x i (x i + δ) k)) = (∑ k : Photon, f k (x k)) + _
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The logarithms of the ratios of the sorted chart are the negative gaps. -/
private theorem chartLog_ratioChart (a : Times) (ha : Monotone a) (σ : Equiv.Perm Photon)
    (j : Photon) : chartLog (ratioChart a ha σ)
      (fun k => -(if a k ≤ 0 then leftGap a k else rightGap a k)) j = a (σ.symm j) := by
  have h := ratio_reconstruction a ha σ j
  rw [chart_time_exp] at h
  linarith [Real.exp_injective h]

/-- A nonempty set of negative logarithms strictly below its complement is a hard prefix. -/
private theorem ratioChart_has_prefix (a : Times) (ha : Monotone a) (σ : Equiv.Perm Photon)
    (S : Finset Photon) (hS : S.Nonempty) (hneg : ∀ j ∈ S, a (σ.symm j) < 0)
    (hsep : ∀ j ∈ S, ∀ k ∉ S, a (σ.symm j) < a (σ.symm k)) :
    ∃ i ∈ (ratioChart a ha σ).hard, (ratioChart a ha σ).group i = S := by
  let J := S.image σ.symm
  have hJ : J.Nonempty := hS.image _
  let i := J.max' hJ
  have hi_mem : i ∈ S.image σ.symm := Finset.max'_mem J hJ
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi_mem
  have hi : a i ≤ 0 := by
    rw [← hji]
    exact (hneg j hj).le
  refine ⟨i, by simp [ratioChart, hi], ?_⟩
  ext k
  simp only [ratioChart, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left hi]
  constructor
  · intro hk
    by_contra hn
    exact (hsep j hj k hn).not_ge (by rw [hji]; exact ha hk)
  · intro hk
    exact Finset.le_max' J _ (Finset.mem_image_of_mem _ hk)

/-- Nonpositive log ratios exponentiate to positive chart coordinates at most one. -/
private theorem exp_mem_positiveCube {x : Times} (hx : ∀ i, x i ≤ 0) :
    (fun i => Real.exp (x i)) ∈ positiveCube :=
  ⟨⟨fun _ => (Real.exp_pos _).le, fun i => Real.exp_le_one_iff.mpr (hx i)⟩,
    mem_orth.mpr fun _ => Real.exp_pos _⟩

/-- A common downward shift puts the selected logarithms below zero and their complement. -/
private theorem shift_logarithms (b : Times) (S : Finset Photon) :
    ∃ M : ℝ, (∀ j ∈ S, b j - M < 0) ∧ (∀ j ∈ S, ∀ k ∉ S, b j - M < b k) := by
  let B : ℝ := ∑ j : Photon, |b j|
  have hB (j : Photon) : |b j| ≤ B :=
    Finset.single_le_sum (f := fun k : Photon => |b k|) (fun k _ =>
        abs_nonneg _) (Finset.mem_univ j)
  refine ⟨2 * B + 1, ?_, ?_⟩
  · intro j _
    have hpos := (abs_nonneg (b j)).trans (hB j)
    have hup := (le_abs_self (b j)).trans (hB j)
    linarith
  · intro j _ k _
    have hup := (le_abs_self (b j)).trans (hB j)
    have hlo := (neg_le_abs (b k)).trans (hB k)
    linarith

/-- Hard stretching varies the gap at the end of the selected prefix. -/
private theorem exists_hard_scale (t : Times) (ht : t ∈ orth Photon) (S : Finset Photon) (hS :
    S.Nonempty) :
    ∃ (C : Chart) (i : Photon) (r : Times) (ρ ε : ℝ),
      0 < ρ ∧ 0 < ε ∧ r ∈ positiveCube ∧ C.group i = S ∧ i ∈ C.hard ∧
      ∀ τ ∈ Ioo (0 : ℝ) ε, Function.update r i (ρ * τ) ∈ positiveCube ∧
        C.times (Function.update r i (ρ * τ)) = rescaledTimes true S τ t := by
  let b : Times := fun j => Real.log (t j) / 2
  obtain ⟨M, hneg, hsep⟩ := shift_logarithms b S
  let u : Times := fun j => if j ∈ S then b j - M else b j
  let σ := Tuple.sort u
  let a := u ∘ σ
  have ha : Monotone a := Tuple.monotone_sort u
  let C := ratioChart a ha σ
  have hsort (j : Photon) : a (σ.symm j) = u j := by simp [a]
  obtain ⟨i, hi, hgrp⟩ : ∃ i ∈ C.hard, C.group i = S :=
    ratioChart_has_prefix a ha σ S hS
      (fun j hj => by simpa only [hsort, u, ite_eq_left hj] using hneg j hj)
      (fun j hj k hk => by
        simpa only [hsort, u, ite_eq_left hj, ite_eq_right hk] using hsep j hj k hk)
  let x : Times := fun k => -(if a k ≤ 0 then leftGap a k else rightGap a k)
  have hx (k : Photon) : x k ≤ 0 := by
    apply neg_nonpos.mpr
    split_ifs
    · exact (ratio_gap_properties a ha k).1
    · exact (ratio_gap_properties a ha k).2.1
  have hlog (j : Photon) : chartLog C x j = u j := (chartLog_ratioChart a ha σ j).trans (hsort j)
  let r : Times := fun k => Real.exp (x k)
  let ρ := Real.exp (x i + M)
  let ε := Real.exp (-M)
  refine ⟨C, i, r, ρ, ε, Real.exp_pos _, Real.exp_pos _, exp_mem_positiveCube hx, hgrp, hi, ?_⟩
  intro τ hτ
  let δ := M + Real.log τ
  let y := Function.update x i (x i + δ)
  have hδ : δ ≤ 0 := by
    have h := Real.log_le_log hτ.1 hτ.2.le
    have hε : Real.log ε = -M := Real.log_exp _
    have hτ' := h.trans_eq hε
    dsimp [δ]
    linarith
  have hy (k : Photon) : y k ≤ 0 := by
    by_cases hk : k = i
    · subst k
      simpa [y] using add_nonpos (hx i) hδ
    · simpa [y, Function.update_of_ne hk] using hx k
  have hrτ : Function.update r i (ρ * τ) = fun k => Real.exp (y k) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self, ρ, y, δ]
      rw [← add_assoc (x i) M (Real.log τ), Real.exp_add (x i + M) (Real.log τ), Real.exp_log hτ.1]
    · simp [r, y, Function.update_of_ne hk]
  rw [hrτ]
  refine ⟨exp_mem_positiveCube hy, ?_⟩
  funext j
  rw [chart_time_exp]
  dsimp only [y]
  rw [chartLog_update_hard C i j hi, hlog, hgrp]
  have hb : Real.exp (2 * b j) = t j := by
    rw [show 2 * b j = Real.log (t j) by dsimp [b]; ring, Real.exp_log (mem_orth.mp ht j)]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, show u j = b j - M by simp [u, hj]]
    have hE : 2 * (b j - M + δ) = 2 * b j + (Real.log τ + Real.log τ) := by
      dsimp [δ]
      ring
    rw [hE, Real.exp_add, Real.exp_add (Real.log τ) (Real.log τ), hb, Real.exp_log hτ.1]
    simp [rescaledTimes, hj, pow_two]
  · simpa [u, rescaledTimes, hj] using hb

/-- Exchanging the hard and soft sides preserves the chart groups. -/
private def reverseChart (C : Chart) : Chart where
  hard := C.hardᶜ
  group := C.group
  nonempty := C.nonempty
  nested i j h := C.nested i j (by simpa only [Finset.mem_compl, not_iff_not] using h)
  disjoint i hi j hj := by
    have hi' : i ∉ C.hard := Finset.mem_compl.mp hi
    have hj' : j ∈ C.hard := by simpa only [Finset.mem_compl, not_not] using hj
    exact (C.disjoint j hj' i hi').symm

/-- Exchanging sides inverts each time at the same ratios. -/
private theorem reverseChart_time (C : Chart) (r : Times) (j : Photon) :
    (reverseChart C).times r j = (C.times r j)⁻¹ := by
  have h (k : Photon) : (if j ∈ (reverseChart C).group k then
      if k ∈ (reverseChart C).hard then r k else (r k)⁻¹ else 1) =
      (if j ∈ C.group k then if k ∈ C.hard then r k else (r k)⁻¹ else 1)⁻¹ := by
    by_cases hj : j ∈ C.group k <;> by_cases hk : k ∈ C.hard <;> simp [reverseChart, hj, hk]
  simp only [Chart.times, h, Finset.prod_inv_distrib, inv_pow]

/-- **Each scale is one ratio of a chart**: when the photons of `S` become hard or soft at the same
rate, all parameters stay in one chart, and only the ratio with the group `S` varies. -/
theorem exists_chart_rescaledTimes (hard : Bool) {t : Times} (ht : t ∈ orth Photon)
    {S : Finset Photon} (hS : S.Nonempty) :
    ∃ (C : Chart) (i : Photon) (r : Times) (ρ ε : ℝ), 0 < ρ ∧ 0 < ε ∧ r ∈ positiveCube ∧
      C.group i = S ∧ (i ∈ C.hard ↔ hard = true) ∧
      ∀ τ ∈ Ioo (0 : ℝ) ε, Function.update r i (ρ * τ) ∈ positiveCube ∧
        C.times (Function.update r i (ρ * τ)) = rescaledTimes hard S τ t := by
  cases hard
  · let u : Times := fun j => (t j)⁻¹
    have hu : u ∈ orth Photon := mem_orth.mpr fun j => inv_pos.mpr (mem_orth.mp ht j)
    obtain ⟨C, i, r, ρ, ε, hρ, hε, hr, hgrp, hi, h⟩ := exists_hard_scale u hu S hS
    refine ⟨reverseChart C, i, r, ρ, ε, hρ, hε, hr, hgrp, by simp [reverseChart, hi], ?_⟩
    intro τ hτ
    obtain ⟨hrτ, htime⟩ := h τ hτ
    refine ⟨hrτ, ?_⟩
    funext j
    rw [reverseChart_time, congrFun htime j]
    by_cases hj : j ∈ S <;> simp [rescaledTimes, hj, u, mul_inv_rev, div_eq_mul_inv, mul_comm]
  · obtain ⟨C, i, r, ρ, ε, hρ, hε, hr, hgrp, hi, h⟩ := exists_hard_scale t ht S hS
    exact ⟨C, i, r, ρ, ε, hρ, hε, hr, hgrp, by simpa using hi, h⟩

/-- Extract the factor of a finite product at the coordinate being updated. -/
private theorem prod_update (f : Photon → ℝ → ℝ) (r : Times) (i : Photon) (y : ℝ) :
    (∏ j, f j (Function.update r i y j)) = f i y * ∏ j ∈ Finset.univ.erase i, f j (r j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The weight of the chart contains the weight of the scale and the power of the varying ratio. -/
private theorem chartWeight_rescale (C : Chart) (i : Photon) (r : Times) (d : ℝ)
    (hard : Bool) (S : Finset Photon) (hS : C.group i = S) (hh : i ∈ C.hard ↔ hard = true)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    C.weight d (Function.update r i (ρ * τ)) =
      (ρ * τ) ^ (C.maxOrder i - 1) * C.weight d (Function.update r i 1) *
        scaleWeight hard d ρ S Finset.univ * scaleWeight hard d τ S Finset.univ := by
  let e (j : Photon) : ℝ := if j ∈ C.hard then (C.group j).card * (d - 4)
    else 4 - (C.group j).card * (d - 4)
  let s : ℝ := (S.card : ℝ) * (if hard then d - 4 else 4 - d)
  have hProd (y : ℝ) :
      C.weight d (Function.update r i y) = y ^ e i * ∏ j ∈ Finset.univ.erase i, r j ^ e j :=
    prod_update (fun j u => u ^ e j) r i y
  have hStrip : e i = ((C.maxOrder i - 1 : ℕ) : ℝ) + s := by
    cases hard with
    | false =>
      have h : i ∉ C.hard := fun hi => Bool.noConfusion (hh.mp hi)
      simp [e, s, Chart.maxOrder, h, hS]
      ring
    | true => simp [e, s, Chart.maxOrder, hh.mpr rfl, hS]
  rw [hProd (ρ * τ), hProd 1, Real.one_rpow, one_mul, hStrip, Real.rpow_add (mul_pos hρ hτ),
    Real.rpow_natCast, Real.mul_rpow hρ.le hτ.le]
  simp only [scaleWeight, Finset.inter_univ, s]
  ac_rfl

/-- Positive rescaling preserves approach to zero from the right. -/
private theorem tendsto_const_mul_nhdsGT {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ => ρ * τ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have h := (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).const_mul ρ
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [mul_zero, id_eq] using h
  · exact eventually_mem_nhdsWithin.mono fun τ hτ => mul_pos hρ hτ

/-- **The quotient at a face of the chart and the limit at the scale `τ`** vanish together, for a
function `F` of the photon parameters, if the ratio `i` of the chart gives the parameters at the
scale. -/
theorem tendsto_cleared_div_pow_iff {C : Chart} {i : Photon} {r t : Times} {ρ ε : ℝ} {hard : Bool}
    {S : Finset Photon} (hρ : 0 < ρ) (hε : 0 < ε) (hr : r ∈ positiveCube) (hS : C.group i = S)
    (hh : i ∈ C.hard ↔ hard = true)
    (hchart : ∀ τ ∈ Ioo (0 : ℝ) ε,
      C.times (Function.update r i (ρ * τ)) = rescaledTimes hard S τ t)
    (d : ℝ) (F : Times → ℂ) :
    Tendsto (fun x : ℝ => C.cleared d F (Function.update r i x) / (x : ℂ) ^ (C.maxOrder i - 1))
        (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun τ => (scaleWeight hard d τ S Finset.univ : ℂ) * F (rescaledTimes hard S τ t))
        (𝓝[>] 0) (𝓝 0) := by
  let f (x : ℝ) := C.cleared d F (Function.update r i x) / (x : ℂ) ^ (C.maxOrder i - 1)
  let g (τ : ℝ) := (scaleWeight hard d τ S Finset.univ : ℂ) * F (rescaledTimes hard S τ t)
  let B : ℂ := ((C.weight d (Function.update r i 1) * scaleWeight hard d ρ S Finset.univ : ℝ) : ℂ)
  have hB : B ≠ 0 := by
    have h := update_mem_positiveCube hr i ⟨zero_lt_one, le_rfl⟩
    exact Complex.ofReal_ne_zero.mpr (mul_pos
      (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (mem_orth.mp h.2 j) _)
      (Real.rpow_pos_of_pos hρ _)).ne'
  have hfg : (fun τ => f (ρ * τ)) =ᶠ[𝓝[>] 0] (fun τ => B * g τ) := by
    filter_upwards [(nhdsGT_basis 0).mem_of_mem hε] with τ hτ
    dsimp only [f, g, B]
    rw [Chart.cleared, hchart τ hτ, chartWeight_rescale C i r d hard S hS hh hρ hτ.1]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hρ.ne', Complex.ofReal_ne_zero.mpr hτ.1.ne']
  change Tendsto f (𝓝[>] 0) (𝓝 0) ↔ Tendsto g (𝓝[>] 0) (𝓝 0)
  constructor
  · intro h
    have hScaled := (h.comp (tendsto_const_mul_nhdsGT hρ)).congr' hfg
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hB, one_mul] using hScaled.const_mul B⁻¹
  · intro h
    have hScaled := (h.const_mul B).congr' hfg.symm
    simpa only [Function.comp_def, mul_zero, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
      using hScaled.comp (tendsto_const_mul_nhdsGT (inv_pos.mpr hρ))

end

end QED.FourLoop.GroupV.RealDim

end
