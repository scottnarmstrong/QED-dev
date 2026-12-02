/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.ParamHPL
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCanonical

/-!
# Set (d), master I₁₂: harmonic-polylogarithm coefficients of the scale system

Each regulator coefficient is obtained by prepending the kernels of
the two rows of the first-order system. The boundary at scale zero
fixes the integration constants.
-/

public section

open Set Filter Real
open scoped Topology

namespace QED.ThreeLoopD

open Polylog.HPL Polylog.ParamHPL

@[expose] noncomputable def i12HSBadKScaleWords (r : ℝ) (L : List (ℝ × List Letter))
    : List (ℝ × List Letter) :=
  L.map fun p => (r * p.1, p.2)

private theorem i12HSBadK_hplSum_scale (r : ℝ) (L : List (ℝ × List Letter)) (x : ℝ) :
    hplSum (i12HSBadKScaleWords r L) x = r * hplSum L x := by
  induction L with
  | nil => simp [i12HSBadKScaleWords]
  | cons p L ih =>
    simp only [i12HSBadKScaleWords, List.map_cons, hplSum_cons] at ih ⊢
    rw [ih]
    ring

/-- Word lists for the two components at each regulator order. -/
@[expose] noncomputable def i12HSBadKWords : ℕ → List (ℝ × List Letter) × List (ℝ × List Letter)
  | 0 => ([(1, [])], [])
  | n + 1 =>
    let F := (i12HSBadKWords n).1
    let S := (i12HSBadKWords n).2
    let sm := i12HSBadKScaleWords
    (prepend .one (sm 3 F ++ sm (1 / 2) S) ++ prepend .negOne (sm (-3) F ++ sm (1 / 2) S),
      prepend .one (sm (-12) F ++ sm (-2) S) ++ prepend .negOne (sm (-12) F ++ sm 2 S) ++
        prepend .zero (sm (-4) S))

/-- The order-(n) HPL coefficient of the central normalized moment. -/
@[expose] noncomputable def i12HSBadKFCoeff (n : ℕ) (x : ℝ) : ℝ :=
  hplSum (i12HSBadKWords n).1 x

/-- The order-(n) HPL coefficient of the second component. -/
@[expose] noncomputable def i12HSBadKSCoeff (n : ℕ) (x : ℝ) : ℝ :=
  hplSum (i12HSBadKWords n).2 x

theorem i12HSBadKFCoeff_zero (x : ℝ) : i12HSBadKFCoeff 0 x = 1 :=
  hplSum_const 1 x

theorem i12HSBadKSCoeff_zero (x : ℝ) : i12HSBadKSCoeff 0 x = 0 := rfl

theorem hasDerivAt_i12HSBadKFCoeff_succ (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKFCoeff (n + 1))
      ((i12HSBadKSCoeff n x + 6 * x * i12HSBadKFCoeff n x) / i12HSBadKUnit x) x := by
  let F := (i12HSBadKWords n).1
  let S := (i12HSBadKWords n).2
  let A := i12HSBadKScaleWords 3 F ++ i12HSBadKScaleWords (1 / 2) S
  let B := i12HSBadKScaleWords (-3) F ++ i12HSBadKScaleWords (1 / 2) S
  have he : i12HSBadKFCoeff (n + 1) = fun v => hplSum (prepend .one A) v +
      hplSum (prepend .negOne B) v := by
    funext v
    exact hplSum_append _ _ _
  rw [he]
  refine ((hasDerivAt_hplSum_prepend .one A hx).add
    (hasDerivAt_hplSum_prepend .negOne B hx)).congr_deriv ?_
  unfold A B i12HSBadKFCoeff i12HSBadKSCoeff F S i12HSBadKUnit
  simp only [hplSum_append, i12HSBadK_hplSum_scale, Letter.kernel_one, Letter.kernel_negOne]
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have h3 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  field_simp
  ring

theorem hasDerivAt_i12HSBadKSCoeff_succ (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKSCoeff (n + 1))
      (-4 * (i12HSBadKSCoeff n x + 6 * x * i12HSBadKFCoeff n x) / (x * i12HSBadKUnit x)) x := by
  let F := (i12HSBadKWords n).1
  let S := (i12HSBadKWords n).2
  let A := i12HSBadKScaleWords (-12) F ++ i12HSBadKScaleWords (-2) S
  let B := i12HSBadKScaleWords (-12) F ++ i12HSBadKScaleWords 2 S
  let C := i12HSBadKScaleWords (-4) S
  have he : i12HSBadKSCoeff (n + 1) = fun v => hplSum (prepend .one A) v +
      hplSum (prepend .negOne B) v + hplSum (prepend .zero C) v := by
    funext v
    change hplSum (prepend .one A ++ prepend .negOne B ++ prepend .zero C) v = _
    rw [hplSum_append, hplSum_append]
  rw [he]
  refine (((hasDerivAt_hplSum_prepend .one A hx).add
    (hasDerivAt_hplSum_prepend .negOne B hx)).add
    (hasDerivAt_hplSum_prepend .zero C hx)).congr_deriv ?_
  unfold A B C i12HSBadKFCoeff i12HSBadKSCoeff F S i12HSBadKUnit
  simp only [hplSum_append, i12HSBadK_hplSum_scale, Letter.kernel_one, Letter.kernel_negOne,
    Letter.kernel_zero]
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have h3 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  field_simp [hx.1.ne']
  ring

theorem tendsto_i12HSBadKFCoeff_succ_zero (n : ℕ) :
    Tendsto (i12HSBadKFCoeff (n + 1)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_hplSum_zero
  intro p hp
  simp only [i12HSBadKWords, List.mem_append] at hp
  exact hp.elim (not_allZero_of_mem_prepend (by decide) p)
    (not_allZero_of_mem_prepend (by decide) p)

private theorem i12HSBadKSCoeff_words_nonzero :
    ∀ n : ℕ, ∀ p ∈ (i12HSBadKWords n).2, ¬AllZero p.2 := by
  intro n
  induction n with
  | zero => simp [i12HSBadKWords]
  | succ n ih =>
    intro p hp
    simp only [i12HSBadKWords, List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact not_allZero_of_mem_prepend (by decide) p h
    · exact not_allZero_of_mem_prepend (by decide) p h
    · simp only [prepend, i12HSBadKScaleWords, List.mem_map, List.map_map,
        Function.comp_def] at h
      obtain ⟨q, hq, rfl⟩ := h
      rw [allZero_cons]
      exact fun he => ih q hq he.2

theorem tendsto_i12HSBadKSCoeff_zero (n : ℕ) :
    Tendsto (i12HSBadKSCoeff n) (𝓝[>] 0) (𝓝 0) :=
  tendsto_hplSum_zero (i12HSBadKSCoeff_words_nonzero n)

end QED.ThreeLoopD
