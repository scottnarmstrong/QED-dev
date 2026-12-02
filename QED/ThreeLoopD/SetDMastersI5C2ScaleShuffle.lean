/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleCalc
import QED.Polylog.HPLShuffle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shuffle product of the radial iterated integrals

The proof follows the variable-endpoint differentiation argument of
`QED/Polylog/HPLShuffle.lean`. The real HPL bounds control products at the base.
-/

public section

open Set Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopD

open I5C2ScaleLetter

private theorem allZero_shadow_of_mem_shuffle_iff {u v w : List I5C2ScaleLetter}
    (hw : w ∈ shuffle u v) :
    AllZero (w.map shadow) ↔ AllZero (u.map shadow) ∧ AllZero (v.map shadow) := by
  have hp := (perm_of_mem_shuffle hw).map shadow
  rw [List.map_append] at hp
  exact ⟨fun h => allZero_append.1 (h.of_perm hp),
    fun h => (allZero_append.2 h).of_perm hp.symm⟩

theorem hasDerivAt_sum_scaleCons {x : ℝ} (hx : x ∈ Ioo 0 1)
    (a : I5C2ScaleLetter) (L : List (List I5C2ScaleLetter)) :
    HasDerivAt (fun y => ((L.map (a :: ·)).map fun w => scaleIterated w y).sum)
      (a.kernel x * (L.map fun w => scaleIterated w x).sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℂ)
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((hasDerivAt_scaleIterated_cons a w hx).add ih).congr_deriv (by ring)

private theorem tendsto_scaleIterated_mul_zero
    {u v : List I5C2ScaleLetter} (hz : ¬(AllZero (u.map shadow) ∧ AllZero (v.map shadow))) :
    Tendsto (fun x => scaleIterated u x * scaleIterated v x) (𝓝[>] 0) (𝓝 0) := by
  let c := (12 : ℝ) ^ u.length * (12 : ℝ) ^ v.length
  have hlim : Tendsto (fun x => c * |hpl (u.map shadow) x * hpl (v.map shadow) x|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_hpl_mul_hpl_zero hz).abs.const_mul c
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [norm_mul, abs_mul]
  have hF : (0 : ℝ) ≤ 12 := by norm_num
  calc
    _ ≤ ((12 : ℝ) ^ u.length * |hpl (u.map shadow) x|) *
        ((12 : ℝ) ^ v.length * |hpl (v.map shadow) x|) :=
      mul_le_mul (norm_scaleIterated_le hx u) (norm_scaleIterated_le hx v)
        (norm_nonneg _) (mul_nonneg (pow_nonneg hF _) (abs_nonneg _))
    _ = _ := by unfold c; ring

private theorem tendsto_scaleIterated_allZero_one {w : List I5C2ScaleLetter}
    (hw : AllZero (w.map shadow)) (hn : w ≠ []) :
    Tendsto (scaleIterated w) (𝓝[<] 1) (𝓝 0) := by
  rw [show scaleIterated w = _ from funext (scaleIterated_of_allZero hw)]
  have hn' : w.map shadow ≠ [] := by simpa using hn
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_hpl_allZero_one hw hn')

private theorem eq_of_hasDerivAt_zero_of_tendsto {F : ℝ → ℂ} {l : Filter ℝ}
    (hl : Ioo (0 : ℝ) 1 ∈ l) [l.NeBot]
    (hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 y)
    (hlim : Tendsto F l (𝓝 0)) {x : ℝ} (hx : x ∈ Ioo 0 1) : F x = 0 := by
  have hconst : ∀ y ∈ Ioo (0 : ℝ) 1, F y = F x := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [hl] with y hy using (hconst y hy).symm

private theorem scaleIterated_mul_scaleIterated_aux :
    ∀ (u v : List I5C2ScaleLetter) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      scaleIterated u x * scaleIterated v x = ((shuffle u v).map fun w => scaleIterated w x).sum
  | [], v, x, _ => by simp
  | a :: u, [], x, _ => by simp
  | a :: u, b :: v, x, hx => by
    let S : ℝ → ℂ := fun y => ((shuffle (a :: u) (b :: v)).map fun w => scaleIterated w y).sum
    have hSsplit : S = fun y =>
        (((shuffle u (b :: v)).map (a :: ·)).map fun w => scaleIterated w y).sum +
        (((shuffle (a :: u) v).map (b :: ·)).map fun w => scaleIterated w y).sum := by
      funext y
      simp only [S, shuffle_cons_cons, List.map_append, List.sum_append]
    have hd : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun y => scaleIterated (a :: u) y * scaleIterated (b :: v) y - S y) 0 y := by
      intro y hy
      have h1 := (hasDerivAt_scaleIterated_cons a u hy).mul (hasDerivAt_scaleIterated_cons b v hy)
      have h2 := (hasDerivAt_sum_scaleCons hy a (shuffle u (b :: v))).add
        (hasDerivAt_sum_scaleCons hy b (shuffle (a :: u) v))
      rw [hSsplit]
      refine (h1.sub h2).congr_deriv ?_
      rw [← scaleIterated_mul_scaleIterated_aux u (b :: v) y hy,
        ← scaleIterated_mul_scaleIterated_aux (a :: u) v y hy]
      ring
    let U := (a :: u).map shadow
    let V := (b :: v).map shadow
    apply sub_eq_zero.mp
    change scaleIterated (a :: u) x * scaleIterated (b :: v) x - S x = 0
    by_cases hz : AllZero U ∧ AllZero V
    · have h1 := (tendsto_scaleIterated_allZero_one hz.1 (List.cons_ne_nil _ _)).mul
          (tendsto_scaleIterated_allZero_one hz.2 (List.cons_ne_nil _ _))
      have h2 : Tendsto S (𝓝[<] 1) (𝓝 0) := by
        have h := tendsto_list_sum (l := shuffle (a :: u) (b :: v))
          (f := fun w y => scaleIterated w y) (a := fun _ => (0 : ℂ)) (x := 𝓝[<] 1) fun w hw => by
            refine tendsto_scaleIterated_allZero_one
              ((allZero_shadow_of_mem_shuffle_iff hw).2 hz) ?_
            intro he
            have := length_of_mem_shuffle hw
            simp [he] at this
        simpa [S] using h
      exact eq_of_hasDerivAt_zero_of_tendsto (Ioo_mem_nhdsLT zero_lt_one) hd
        (by simpa using h1.sub h2) hx
    · have h1 := tendsto_scaleIterated_mul_zero hz
      have h2 : Tendsto S (𝓝[>] 0) (𝓝 0) := by
        have h := tendsto_list_sum (l := shuffle (a :: u) (b :: v))
          (f := fun w y => scaleIterated w y) (a := fun _ => (0 : ℂ)) (x := 𝓝[>] 0) fun w hw =>
            tendsto_scaleIterated_zero fun he => hz ((allZero_shadow_of_mem_shuffle_iff hw).1 he)
        simpa [S] using h
      exact eq_of_hasDerivAt_zero_of_tendsto (Ioo_mem_nhdsGT zero_lt_one) hd
        (by simpa using h1.sub h2) hx
termination_by u v => u.length + v.length

/-- Product of two iterated integrals as the sum over their shuffles. -/
theorem scaleIterated_mul_scaleIterated {x : ℝ} (hx : x ∈ Ioo 0 1)
    (u v : List I5C2ScaleLetter) :
    scaleIterated u x * scaleIterated v x = ((shuffle u v).map fun w => scaleIterated w x).sum :=
  scaleIterated_mul_scaleIterated_aux u v x hx

end QED.ThreeLoopD
