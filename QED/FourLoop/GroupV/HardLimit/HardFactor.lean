/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.HardLimit.RestSumsCompare
import QED.FourLoop.GroupV.HardLimit.RestSumsReading
import QED.FourLoop.GroupV.HardLimit.RestSumsSelfEnergy
import QED.FourLoop.GroupV.HardLimit.SeriesLaws
import QED.FourLoop.GroupV.SeriesAlgebra

/-!
# The hard photons give a factor

* `hardSideSeries_add_massShift`: the mass shift of the words with their limits, in terms of the
  mass shift without hard photons.
* `vertexSeries_reducedValues`: **the reading of the limits is a product**, the hard vertex times
  the reading without hard photons.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The product with `1 + g`. -/
private theorem mul_one_add (g m : Series) :
    Series.mul (Series.one + g) m = m + Series.mul g m := by
  obtain ⟨hComm, _, hOne, hAdd, _⟩ := Series.ring_laws
  rw [hComm (Series.one + g) m, hAdd, hComm m Series.one, hOne, hComm m g]

/-- The equation `(1 + g) m = r` has a solution without constant term if `g` and `r` have none. -/
private theorem solve_mul_one_add (g r : Series) (hg : g ∅ = 0) (hr : r ∅ = 0) :
    ∃ m : Series, m ∅ = 0 ∧ Series.mul (Series.one + g) m = r := by
  have hadd := mul_one_add g
  obtain ⟨hComm, hAssoc, hOne, _, hNil, _⟩ := Series.ring_laws
  have solve (n : ℕ) (y : Series) (hy : y ∅ = 0) (hn : Series.mul (Series.pow g n) y = 0) :
      ∃ m : Series, m ∅ = 0 ∧ Series.mul (Series.one + g) m = y := by
    induction n generalizing y with
    | zero =>
      rw [Series.pow, hOne] at hn
      subst y
      refine ⟨0, rfl, ?_⟩
      funext T
      simp [Series.mul]
    | succ n ih =>
      have htail : Series.mul (Series.pow g n) (Series.mul g y) = 0 := by
        rw [← hAssoc, hComm (Series.pow g n) g]
        exact hn
      obtain ⟨m, hm₀, hm⟩ := ih (Series.mul g y) (by simp [Series.mul_apply_empty, hg]) htail
      refine ⟨y - m, by simp [hy, hm₀], ?_⟩
      rw [Series.mul_sub, hm, hadd, add_sub_cancel_right]
  apply solve 5 r hr
  rw [hNil g hg]
  funext T
  simp [Series.mul]

/-- The self-energy has no term without photons. -/
private theorem bareSelfEnergy_empty (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side)
    (j : ℕ) :
    bareSelfEnergy W d t c a j ∅ = 0 := by
  simp only [bareSelfEnergy, irreducibleWords_empty, Finset.sum_empty, ite_self]

/-- In a word without external vertex all units have the mass shift of one side. -/
private theorem restSum_selfEnergy_mass (D : BlockNumbers) (S : Finset Photon) (c : Sides)
    (a : Side) (m : Side → Series) (V : PhotonWord → ℂ) :
    restSum D S c a m true ∅ false false V = restSum D S c a (fun _ => m a) true ∅ false false V :=
        rfl

/-- **The mass shift of the limits.** The equation for the mass shift has only one solution, and the
comparison of the self-energies gives a solution. -/
theorem hardSideSeries_add_massShift (D : BlockNumbers) (hD : HasWardIdentity D) (S : Finset Photon)
    (V : SlowValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) :
    let A := hardSideSeries D.a S c a
    let B := hardSideSeries D.b S c a
    let G := hardSideSeries D.g S c a
    let m := massShift (reducedValues D S V) d t c a
    A + B + Series.mul (Series.one + G) m =
      Series.mul (Series.one - A) (Series.awayFrom S
          (massShift (reducedValues D ∅ V) d t c a)) := by
  let A (k : Side) := hardSideSeries D.a S c k
  let B (k : Side) := hardSideSeries D.b S c k
  let G (k : Side) := hardSideSeries D.g S c k
  let μ (k : Side) := massShift (reducedValues D ∅ V) d t c k
  let R (k : Side) := Series.mul (Series.one - A k) (Series.awayFrom S (μ k))
  have hμ (k : Side) : Series.subst (bareSelfEnergy (reducedValues D ∅ V) d t c k) (μ k) =
      -μ k := by
    have h := (Series.eq_massSolution_iff (bareSelfEnergy_empty (reducedValues D ∅ V) d t c k)
        (μ k)).mpr rfl
    exact neg_eq_iff_eq_neg.mp h.symm
  have hμ₀ (k : Side) : μ k ∅ = 0 := by
    have h := congrFun (hμ k).symm (∅ : Finset Photon)
    simpa [Series.subst, Finset.sum_apply, Series.mul_apply_empty, bareSelfEnergy_empty] using h
  have hcand (k : Side) : ∃ m : Series, m ∅ = 0 ∧
      Series.mul (Series.one + G k) m = R k - (A k + B k) := by
    apply solve_mul_one_add (G k) _ (hardSideSeries_empty D.g S c k)
    simp [R, A, B, Series.mul_apply_empty, Series.awayFrom, hardSideSeries_empty, hμ₀]
  choose m hm₀ hm using hcand
  have hrel (k : Side) : A k + B k + Series.mul (Series.one + G k) (m k) = R k := by
    rw [hm]
    abel
  have hcomparison :=
    (restSum_eq_awayFrom_beginning D hD S c a m μ (fun k => ⟨hm₀ k, hμ₀ k⟩)
      (fun k _ => (hrel k).symm)).1 V.selfEnergy
  have hXμ : restSum D ∅ c a μ true ∅ false false (selfEnergyEnd V.selfEnergy) = -μ a := by
    rw [restSum_selfEnergy_mass, ← subst_bareSelfEnergy_eq_restSum D ∅ V d t c a (μ a) (hμ₀ a)]
    exact hμ a
  have hfix : Series.subst (bareSelfEnergy (reducedValues D S V) d t c a) (m a) = -m a := calc
    _ = restSum D S c a m true ∅ false false (selfEnergyEnd V.selfEnergy) := by
      rw [subst_bareSelfEnergy_eq_restSum D S V d t c a (m a) (hm₀ a),
          restSum_selfEnergy_mass D S c a m]
    _ = A a + B a + Series.mul (G a) (m a) - R a := by
      rw [hcomparison, hXμ, Series.awayFrom_neg, Series.mul_neg]
      exact (sub_eq_add_neg _ _).symm
    _ = -m a := by
      rw [← hrel a, mul_one_add]
      abel
  have hmMass : m a = massShift (reducedValues D S V) d t c a :=
    (Series.eq_massSolution_iff (bareSelfEnergy_empty (reducedValues D S V) d t c a) (m a)).mp
      (neg_eq_iff_eq_neg.mpr hfix).symm
  change A a + B a + Series.mul (Series.one + G a) (massShift (reducedValues D S V) d t c a) = R a
  rw [← hmMass]
  exact hrel a

/-- The mass shift has no term without photons. -/
private theorem massShift_empty (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) :
    massShift W d t c a ∅ = 0 := by
  have hWords : irreducibleWords ∅ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hp : IsIrreducibleWord ∅ (List.ofFn w) := (Finset.mem_filter.mp hw).2
    exact hp.1.ne_empty rfl
  have hBare (j : ℕ) : bareSelfEnergy W d t c a j ∅ = 0 := by
    rw [bareSelfEnergy, hWords, Finset.sum_empty, ite_self]
  change ((fun m => -Series.subst (bareSelfEnergy W d t c a) m)^[3 + 1] 0) ∅ = 0
  rw [Function.iterate_succ_apply']
  simp [Series.subst, Finset.sum_apply, Series.mul, hBare]

/-- If the value of the external vertex alone is zero, its term is zero. -/
private theorem scale_zero_scalar (f : Series) : Series.scale 0 f = 0 := by
  funext T
  simp [Series.scale]

/-- If the value of the external vertex alone is one, its term stays. -/
private theorem scale_one_scalar (f : Series) : Series.scale 1 f = f := by
  funext T
  simp [Series.scale]

/-- **The reading of the limits is a product**: the hard vertex times the part away from the hard
photons of the reading without hard photons. -/
theorem vertexSeries_reducedValues (D : BlockNumbers) (hWard : HasWardIdentity D)
    (S : Finset Photon) (V : SlowValues) (hRest : V.rest [.external] = 0)
    (hCharge : V.charge [.external] = 1) (d : ℝ) (t : Times) (c : Sides) (mag : Bool) :
    vertexSeries (reducedValues D S V) mag d t c =
      Series.mul (hardVertexSeries D S c)
          (Series.awayFrom S (vertexSeries (reducedValues D ∅ V) mag d t c)) := by
  obtain ⟨hComm, _, hOne, hAdd, _, _, hNamesOne, _⟩ := Series.ring_laws
  let m := massShift (reducedValues D S V) d t c
  let μ := massShift (reducedValues D ∅ V) d t c
  have hm (k : Side) : m k ∅ = 0 := massShift_empty _ _ _ _ _
  have hμ (k : Side) : μ k ∅ = 0 := massShift_empty _ _ _ _ _
  have hRetune (k : Side) (_ : k = Side.after ∨ k = Side.before) :
      Series.mul (Series.one - hardSideSeries D.a S c k) (Series.awayFrom S (μ k)) =
        hardSideSeries D.a S c k + hardSideSeries D.b S c k +
            Series.mul (Series.one + hardSideSeries D.g S c k) (m k) :=
    (hardSideSeries_add_massShift D hWard S V d t c k).symm
  have hExternal := (restSum_eq_awayFrom_beginning D hWard S c Side.after m μ
      (fun k => ⟨hm k, hμ k⟩)
      hRetune).2 rfl
  unfold vertexSeries
  rw [sum_bareVertex_eq_restSum D S V d t c m hm mag,
      sum_bareVertex_eq_restSum D ∅ V d t c μ hμ mag]
  cases mag
  · simp only [Bool.false_eq_true, ↓reduceIte, hExternal, hCharge, scale_one_scalar,
      Series.awayFrom_add, hNamesOne, hAdd]
    rw [hComm (hardVertexSeries D S c) Series.one, hOne]
    abel
  · simp only [↓reduceIte, zero_add, hExternal, Bool.false_eq_true, hRest, scale_zero_scalar,
      Series.awayFrom_add, hAdd]

end

end QED.FourLoop.GroupV.Word

end
