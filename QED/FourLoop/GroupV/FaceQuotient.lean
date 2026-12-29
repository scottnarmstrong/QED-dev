/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SeriesAlgebra
public import QED.FourLoop.GroupV.HardLimit.SeriesLaws
public import QED.FourLoop.GroupV.RealDim.Faces
public import QED.FourLoop.GroupV.ScalingLimits

/-!
# The renormalized moment at a face, from the vertex series

The photons of a set `S` are hard or soft, at the scale `τ`. In the limit each of the two vertex
series is a product: a factor `a`, which is the same for the magnetic moment and for the charge,
times the vertex series without the photons of `S`. In the quotient the factor drops out, and the
rest has no term with a photon of `S`.

* `vanishesAtFaces_of_common_factor`: so the renormalized moment vanishes at the faces.
* `Series.awayFrom_pow`, `Series.awayFrom_inv`, `Series.awayFrom_massSolution`: the part of a series
  without the photons of `S`. The laws for sums and products are in `HardLimit/SeriesLaws.lean`,
  products and inverses at a scale `τ` in `ScalingLimits.lean`.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop.ProperTime QED.DimReg.DilVal Filter Set Topology
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-! ### The part of a series without some photons -/

/-- Two series that agree on all sets without photons of `S`. -/
theorem Series.awayFrom_congr {S : Finset Photon} {f g : Series}
    (h : ∀ T, Disjoint T S → f T = g T) : Series.awayFrom S f = Series.awayFrom S g := by
  funext T
  by_cases hd : Disjoint T S
  · simp only [Series.awayFrom, ite_eq_left hd, h T hd]
  · simp only [Series.awayFrom, ite_eq_right hd]

/-- The part of a power without the photons of `S`. -/
theorem Series.awayFrom_pow (S : Finset Photon) (f : Series) (k : ℕ) :
    Series.awayFrom S (Series.pow f k) = Series.pow (Series.awayFrom S f) k := by
  induction k with
  | zero => exact Series.awayFrom_one S
  | succ k ih => rw [Series.pow, Series.pow, Series.awayFrom_mul, ih]

/-- The part of the inverse without the photons of `S`. -/
theorem Series.awayFrom_inv (S : Finset Photon) (f : Series) :
    Series.awayFrom S (Series.inv f) = Series.inv (Series.awayFrom S f) := by
  simp only [Series.inv, Series.awayFrom_sum, Series.awayFrom_pow, sub_eq_add_neg,
    Series.awayFrom_add, Series.awayFrom_neg, Series.awayFrom_one]

/-- The part of the mass without the photons of `S` depends only on the same part of the
self-energies. -/
theorem Series.awayFrom_massSolution (S : Finset Photon) (p : ℕ → Series) :
    Series.awayFrom S (Series.massSolution p) =
      Series.massSolution fun j => Series.awayFrom S (p j) := by
  have hstep (f : Series) : Series.awayFrom S (-Series.subst p f) =
      -Series.subst (fun j => Series.awayFrom S (p j)) (Series.awayFrom S f) := by
    simp only [Series.awayFrom_neg, Series.subst, Series.awayFrom_sum, Series.awayFrom_mul,
      Series.awayFrom_pow]
  have hiter (k : ℕ) : Series.awayFrom S ((fun f => -Series.subst p f)^[k] 0) =
      (fun f => -Series.subst (fun j => Series.awayFrom S (p j)) f)^[k] 0 := by
    induction k with
    | zero => ext T; simp [Series.awayFrom]
    | succ k ih => simp only [Function.iterate_succ_apply', hstep, ih]
  exact hiter 4

/-! ### A common factor in a quotient -/

/-- A common factor cancels in a quotient. -/
private theorem mul_inv_of_common_factor (a p q : Series) (ha : a ∅ = 1) (hq : q ∅ = 1) :
    Series.mul (Series.mul a p) (Series.inv (Series.mul a q)) =
      Series.mul p (Series.inv q) := by
  have haq : Series.mul a q ∅ = 1 := by simp [Series.mul, ha, hq]
  have hq' : Series.mul q (Series.inv q) = Series.one := Series.mul_inv hq
  have haq' : Series.mul (Series.mul a q) (Series.inv (Series.mul a q)) = Series.one :=
    Series.mul_inv haq
  have h : Series.mul (Series.mul p (Series.inv q)) (Series.mul a q) = Series.mul a p := by
    rw [Series.mul_comm (Series.mul p (Series.inv q)), Series.mul_assoc a,
      ← Series.mul_assoc q, Series.mul_comm q p, Series.mul_assoc p, hq',
      Series.mul_comm p Series.one, Series.one_mul]
  rw [← h, Series.mul_assoc, haq', Series.mul_comm _ Series.one, Series.one_mul]

/-! ### The renormalized moment -/

/-- **The renormalized moment vanishes at the faces**, if in the limit both vertex series have the
same factor `a` for the photons of `S`. -/
theorem vanishesAtFaces_of_common_factor {W : WordValues} {c : Sides} {hard : Bool} {d : ℝ}
    (h : ∀ t ∈ orth Photon, ∀ S : Finset Photon, S.Nonempty → ∃ a : Series, a ∅ = 1 ∧
      ∀ (mag : Bool) (T : Finset Photon),
        Tendsto (fun τ => rescaledSeries hard d t S (fun u => vertexSeries W mag d u c) τ T)
          (𝓝[>] 0) (𝓝 (Series.mul a (Series.awayFrom S (vertexSeries W mag d t c)) T))) :
    RealDim.VanishesAtFaces W c hard d := by
  intro t ht S hS
  obtain ⟨a, ha, h⟩ := h t ht S hS
  let p := Series.awayFrom S (vertexSeries W true d t c)
  let q := Series.awayFrom S (vertexSeries W false d t c)
  have hw : irreducibleWords ∅ = ∅ := by
    simp [irreducibleWords, IsIrreducibleWord]
    rfl
  have hq : q ∅ = 1 := by
    simp [q, Series.awayFrom, vertexSeries, bareVertex, Series.mul, Series.one, hw]
  have hz : Series.mul (Series.mul a p) (Series.inv (Series.mul a q)) Finset.univ = 0 := by
    obtain ⟨i, hi⟩ := hS
    rw [mul_inv_of_common_factor a p q ha hq, ← Series.awayFrom_inv, ← Series.awayFrom_mul]
    exact ite_eq_right fun hh => Finset.disjoint_left.mp hh (Finset.mem_univ i) hi
  have hlim := Series.tendsto_mul (h true) (Series.tendsto_inv (h false)) Finset.univ
  rw [hz] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simp only [renormalizedMoment, rescaledSeries_mul hard d t S hτ,
    rescaledSeries_inv hard d t S hτ]

end

end QED.FourLoop.GroupV
