/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.PathBound
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Group IV(b): the real parts of the lines on the path are positive

* `ae_comb_ne_zero`: a combination of the loop momenta vanishes only on a set of measure zero;
* `ae_halfSpace`: the same for the points of `halfSpace`, with `t > 0`;
* `path_pos`: **the real parts of all lines are positive on the path**, almost everywhere.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.LoopB.Link

/-- A combination of the loop momenta vanishes only on a set of measure zero. -/
theorem ae_comb_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    ∀ᵐ k : Fin 4 → Fin 4 → ℝ, ∑ i, v i • k i ≠ 0 := by
  let f : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun k => ∑ i, v i * k i 0
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hf : LinearMap.ker f ≠ ⊤ := fun h => by
    have h1 : f (Pi.single j (Pi.single 0 1)) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
    have h2 : f (Pi.single j (Pi.single 0 1)) = v j := by
      change ∑ i, v i * (Pi.single j (Pi.single 0 1) : Fin 4 → Fin 4 → ℝ) i 0 = v j
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    exact hj (h2.symm.trans h1)
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker f) hf
  refine measure_mono_null (fun k hk => ?_) h0
  have hk' : ∑ i, v i • k i = 0 := not_not.1 hk
  have h1 := congrFun hk' 0
  simpa [f, Finset.sum_apply] using h1

/-- Almost everywhere on `halfSpace`, `t > 0` and a property of the momenta. -/
theorem ae_halfSpace {P : (Fin 4 → Fin 4 → ℝ) → Prop} (h : ∀ᵐ k, P k) :
    ∀ᵐ x ∂halfSpace, P x.1 ∧ 0 < x.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))

theorem lineCoef_ne_zero : ∀ (E : Fin 3) (h : Fin 12),
    ∃ i : Fin 4, lineCoef E h i.castSucc ≠ 0 := by
  decide

/-- The momenta of the lines vanish only on a set of measure zero. -/
theorem ae_lineMom_ne_zero (E : Fin 3) (h : Fin 12) : ∀ᵐ k, lineMom E h k ≠ 0 := by
  refine ae_comb_ne_zero (v := fun i => (lineCoef E h i.castSucc : ℝ)) fun h0 => ?_
  obtain ⟨i, hi⟩ := lineCoef_ne_zero E h
  exact hi (Int.cast_eq_zero.1 (congrFun h0 i))

theorem sum_sq_pos {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < ∑ μ, v μ ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hj' : v j ≠ 0 := hj
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩

/-- **The real part of a line on the path is positive** if its momentum is not zero. -/
theorem re_pos {E : Fin 3} {M : ℝ} (hM : 1 / 2 < M) (h : Fin 12) (x : Point)
    (hx : lineMom E h x.1 ≠ 0) :
    0 < ((formX E M).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
  have h1 := sum_sq_pos hx
  rcases lt_or_ge h.val 4 with h4 | h4
  · exact (by positivity : _ < _).trans_le (le_re_photon h h4 x)
  rcases lt_or_ge h.val 6 with h6 | h6
  · have hl : h = 4 ∨ h = 5 := by omega
    rcases hl with rfl | rfl
    · have e : lineMom E 4 x.1 = x.1 0 := by
        fin_cases E <;> simp [lineMom, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four]
      rw [e] at h1
      exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) h1) (len_div_nonneg _)).trans_le
        (le_re_electron 0 x)
    · have e : lineMom E 5 x.1 = x.1 1 := by
        fin_cases E <;> simp [lineMom, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four]
      rw [e] at h1
      exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) h1) (len_div_nonneg _)).trans_le
        (le_re_electron 1 x)
  · refine lt_of_lt_of_le ?_ (le_re_loop h h6 x)
    nlinarith [sq_nonneg (lineCoef E h 2 * x.2)]

/-- **On the path the real parts of the lines are positive**, almost everywhere. -/
theorem path_pos {M : ℝ} (hM : 1 / 2 < M) (E : Fin 3) {d : ℝ} :
    ∀ᵐ x ∂dimMeasure d 2, ∀ h : Fin 12,
      0 < ((formX E M).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
  refine (withDensity_absolutelyContinuous halfSpace _).ae_le ?_
  filter_upwards [ae_halfSpace (ae_all_iff.2 (ae_lineMom_ne_zero E))] with x hx h
  exact re_pos hM h x (hx.1 h)

end QED.FourLoop.LoopB.Link

end
