/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetLine
public import QED.DimReg.WeightFamily
import QED.DimReg.TwoLoopSEVal

/-!
# Continued integrals of a facet family with real coefficients

The continuation of `QED.DimReg.FacetLine`, with the facet relations of `WeightFamily`. The words,
the resonances and the slopes are those of the family `W.F` of the exponents.

* `WeightFamily.Jline`: the continued integral along the certified line; `eventually_Jline_eq`: it
  is the integral for `re λ` large; `continuousAt_Jline_pos`: continuity at `λ = 0` for positive
  labels and irrational dimensions;
* `WeightFamily.slack_mul_Jline_zero`: the facet relation for the values at `λ = 0`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt halfPlane zero_mem_halfPlane Irr
  exists_open_of_atRe eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.LineCont.WeightFamily

open LineFamily (natZ natShift_lineNu lineD_add_two)
open FacetFamily (NonRes slack_add_count_pos eventually_slack_pos lineNu_at_zero lineD_at_zero
  re_slack_line)

variable {N : ℕ} (W : WeightFamily N)

/-! ### The continuation along a word of rows -/

/-- The integral, continued by one facet relation for each letter of the word. -/
noncomputable def cont : List (List ℤ) → (Fin N → ℂ) → ℂ → ℂ
  | [], ν, d => lpIntegral W.g ν d
  | u :: L, ν, d => d / 2 / slack u ν d * W.shiftSum u (cont L) ν d


/-- **The word continuation equals the integral** where it converges off the resonances. -/
theorem cont_eq {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ W.F.U) {ν : Fin N → ℂ} {d : ℂ}
    (h0 : LPConvergent W.g ν d) (hn : W.F.NonRes ν d) : W.cont L ν d = lpIntegral W.g ν d := by
  induction L generalizing ν d with
  | nil => rfl
  | cons u L ih =>
    have hs : slack u ν d ≠ 0 := by simpa using hn u (hL u List.mem_cons_self) 0
    have he : W.shiftSum u (W.cont L) ν d = W.shiftSum u (lpIntegral W.g) ν d :=
      congrArg List.sum (List.map_congr_left fun t ht => by
        rw [ih (fun v hv => hL v (List.mem_cons_of_mem u hv)) (W.convergent_shift h0 ht)
          (hn.shift ht)])
    rw [cont, he, div_mul_eq_mul_div, ← W.facet_relation u ν d h0, mul_div_cancel_left₀ _ hs]

/-- **The word continuation along a line** is meromorphic at a point where each slack has real
part greater than minus the number of its letters; off the resonances it is analytic. -/
theorem meromorphicAt_cont {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ W.F.U) (v : Fin N → ℕ) (k : ℕ)
    (n : Fin N → ℤ) (d : ℂ) {l₀ : ℂ}
    (h : ∀ u ∈ W.F.U, 0 < (slack u (lineNu v n l₀) (lineD k d l₀)).re + L.count u) :
    MeromorphicAt (fun l => W.cont L (lineNu v n l) (lineD k d l)) l₀ ∧
      (W.F.NonRes (lineNu v n l₀) (lineD k d l₀) →
        AnalyticAt ℂ (fun l => W.cont L (lineNu v n l) (lineD k d l)) l₀) := by
  induction L generalizing n d with
  | nil =>
    have := W.analyticAt_line v k n d (l₀ := l₀) (by simpa using h)
    exact ⟨this.meromorphicAt, fun _ => this⟩
  | cons u L ih =>
    have hterm : ∀ t ∈ W.F.G, rowNat N u t.1 ≠ 0 → _ := fun t ht h0 =>
      ih (fun v hv => hL v (List.mem_cons_of_mem u hv)) (n + natZ (expFn N t.1)) (d + 2)
        fun u' hu' => by
          rw [← natShift_lineNu, ← lineD_add_two, slack_shift, add_re, intCast_re]
          have h1 := h u' hu'
          have h2 := W.F.valid u' hu' t ht
          rw [List.count_cons] at h1
          push_cast at h1
          split_ifs at h1 with he
          · obtain rfl : u = u' := by simpa using he
            have h3 : (1 : ℝ) ≤ rowNat N u t.1 := by
              exact_mod_cast (show 1 ≤ rowNat N u t.1 by omega)
            linarith
          · have h3 : (0 : ℝ) ≤ rowNat N u' t.1 := by exact_mod_cast h2
            linarith
    have hd : AnalyticAt ℂ (fun l => lineD k d l / 2) l₀ := by unfold lineD; fun_prop
    have hs : AnalyticAt ℂ (fun l => slack u (lineNu v n l) (lineD k d l)) l₀ := by
      simp only [slack_line]; fun_prop
    simp only [cont, shiftSum, natShift_lineNu, lineD_add_two]
    constructor
    · refine (hd.meromorphicAt.div hs.meromorphicAt).mul
        (LPSectorData.meromorphicAt_list_sum _ fun t ht => ?_)
      by_cases h0 : rowNat N u t.1 = 0
      · simp only [h0, zero_mul, Int.cast_zero]; exact MeromorphicAt.const _ _
      · exact (MeromorphicAt.const _ _).mul (hterm t ht h0).1
    · intro hn
      have hs0 : slack u (lineNu v n l₀) (lineD k d l₀) ≠ 0 := by
        simpa using hn u (hL u List.mem_cons_self) 0
      refine (hd.div hs hs0).mul (LPSectorData.analyticAt_list_sum _ fun t ht => ?_)
      by_cases h0 : rowNat N u t.1 = 0
      · simp only [h0, zero_mul, Int.cast_zero]; exact analyticAt_const
      · refine analyticAt_const.mul ((hterm t ht h0).2 ?_)
        rw [← natShift_lineNu, ← lineD_add_two]
        exact hn.shift ht


/-! ### The word for a half-plane -/

variable {W} {v : Fin N → ℕ} {k : ℕ} {n : Fin N → ℤ} {d : ℂ} {K : ℕ}

theorem meromorphicOn_word (hv : ∀ u ∈ W.F.U, 0 ≤ rowSlope u v k) (hK : W.F.lineK v k n d ≤ K) :
    MeromorphicOn (fun l => W.cont (W.F.word K) (lineNu v n l) (lineD k d l)) halfPlane :=
  fun _ hl => (W.meromorphicAt_cont (fun _ => W.F.mem_of_mem_word) v k n d
    fun _ hu => slack_add_count_pos hv hK hl hu).1


theorem continuousAt_word (hv : ∀ u ∈ W.F.U, 0 ≤ rowSlope u v k) (hK : W.F.lineK v k n d ≤ K)
    (hn : ∀ i, 1 ≤ n i) (hd : Irr d) :
    ContinuousAt (fun l => W.cont (W.F.word K) (lineNu v n l) (lineD k d l)) 0 :=
  ((W.meromorphicAt_cont (fun _ => W.F.mem_of_mem_word) v k n d
    fun _ hu => slack_add_count_pos hv hK zero_mem_halfPlane hu).2 (by
      rw [lineNu_at_zero, lineD_at_zero]; exact W.F.nonRes_of_pos hn hd)).continuousAt


/-! ### The continuation along the certified direction -/

variable (W)

/-- **The continued Lee–Pomeransky integral along the line** `λ ↦ (n + λw, d₀ + 2hλ)`. -/
noncomputable def Jline (n : Fin N → ℤ) (d₀ : ℂ) : ℂ → ℂ := fun l =>
  W.cont (W.F.word (W.F.lineK W.F.w W.F.h n d₀)) (lineNu W.F.w n l) (lineD W.F.h d₀ l)

theorem meromorphicOn_Jline (n : Fin N → ℤ) (d₀ : ℂ) : MeromorphicOn (W.Jline n d₀) halfPlane :=
  meromorphicOn_word (fun _ => W.F.rowSlope_nonneg) le_rfl

theorem eventually_word_eq (n : Fin N → ℤ) (d₀ : ℂ) (K : ℕ) :
    ∀ᶠ l in atRe, LPConvergent W.g (lineNu W.F.w n l) (lineD W.F.h d₀ l) ∧
      lpIntegral W.g (lineNu W.F.w n l) (lineD W.F.h d₀ l) =
        W.cont (W.F.word K) (lineNu W.F.w n l) (lineD W.F.h d₀ l) := by
  have h : ∀ᶠ l in atRe, ∀ u ∈ W.F.U, 0 < (slack u (lineNu W.F.w n l) (lineD W.F.h d₀ l)).re :=
    (eventually_all_finite W.F.U.finite_toSet).2 fun u hu =>
      eventually_slack_pos (W.F.one_le_rowSlope hu)
  filter_upwards [h] with l hl
  have hc := W.lpConvergent (W.F.lpConvergent_of_slack hl)
  exact ⟨hc, (W.cont_eq (fun _ => W.F.mem_of_mem_word) hc (W.F.nonRes_of_re_pos hl)).symm⟩

/-- **For `re λ` large the integral converges and equals the continuation.** -/
theorem eventually_Jline_eq (n : Fin N → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, LPConvergent W.g (lineNu W.F.w n l) (lineD W.F.h d₀ l) ∧
      lpIntegral W.g (lineNu W.F.w n l) (lineD W.F.h d₀ l) = W.Jline n d₀ l :=
  W.eventually_word_eq n d₀ _

theorem continuousAt_Jline_pos {m : Fin N → ℤ} (hm : ∀ j, 1 ≤ m j) {d₀ : ℂ} (hd : Irr d₀) :
    ContinuousAt (W.Jline m d₀) 0 :=
  continuousAt_word (fun _ => W.F.rowSlope_nonneg) le_rfl hm hd

/-- At a positive label the endpoint value does not depend on the number of repetitions. -/
theorem Jline_pos_eq_cont {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) {K : ℕ}
    (hK : W.F.lineK W.F.w W.F.h n d ≤ K) :
    W.Jline n d 0 = W.cont (W.F.word K) (fun i => (n i : ℂ)) d := by
  have hs := fun u => W.F.rowSlope_nonneg (u := u)
  have h := tendsto_nhds_unique (((W.continuousAt_Jline_pos hn hd).tendsto.mono_left
    nhdsWithin_le_nhds).congr' (eventuallyEq_nhdsNE_of_atRe (W.meromorphicOn_Jline n d)
      (meromorphicOn_word hs hK) (((W.eventually_Jline_eq n d).and
        (W.eventually_word_eq n d K)).mono fun l h => h.1.2.symm.trans h.2.2)
      zero_mem_halfPlane))
    ((continuousAt_word hs hK hn hd).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [lineNu_at_zero, lineD_at_zero] using h


/-- **Where the integral converges it is the value at `λ = 0`.** -/
theorem Jline_zero_eq_lpIntegral {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d)
    (hc : LPConvergent W.g (fun i => (n i : ℂ)) d) :
    W.Jline n d 0 = lpIntegral W.g (fun i => (n i : ℂ)) d := by
  rw [Jline, lineNu_at_zero, lineD_at_zero]
  exact W.cont_eq (fun _ => W.F.mem_of_mem_word) hc (W.F.nonRes_of_pos hn hd)

/-- **The facet relation for the values at `λ = 0`.** -/
theorem slack_mul_Jline_zero (u : List ℤ) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ}
    (hd : Irr d) :
    slack u (fun i => (n i : ℂ)) d * W.Jline n d 0 = d / 2 *
      (W.F.G.map fun t => (rowNat N u t.1 : ℂ) * W.c t.1 *
        W.Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum := by
  let n' (t : List ℕ × ℕ) (i : Fin N) : ℤ := n i + (t.1.getD i 0 : ℤ)
  let f (l : ℂ) : ℂ := slack u (lineNu W.F.w n l) (lineD W.F.h d l) * W.Jline n d l
  let g (l : ℂ) : ℂ := lineD W.F.h d l / 2 * (W.F.G.map fun t =>
    (rowNat N u t.1 : ℂ) * W.c t.1 * W.Jline (n' t) (d + 2) l).sum
  have hs : Differentiable ℂ fun l => slack u (lineNu W.F.w n l) (lineD W.F.h d l) := by
    simp only [slack_line]; fun_prop
  have hD : Differentiable ℂ fun l => lineD W.F.h d l / 2 := by unfold lineD; fun_prop
  have hfm : MeromorphicOn f halfPlane := fun l hl =>
    (hs.analyticAt l).meromorphicAt.fun_mul (W.meromorphicOn_Jline n d l hl)
  have hgm : MeromorphicOn g halfPlane := fun l hl =>
    (hD.analyticAt l).meromorphicAt.fun_mul (TwoLoopSESector.meromorphicOn_list_sum W.F.G
      (fun t _ l hl => (MeromorphicAt.const _ _).fun_mul
        (W.meromorphicOn_Jline (n' t) (d + 2) l hl)) l hl)
  have hfar : ∀ᶠ l in atRe, f l = g l := by
    have h2 : ∀ᶠ l in atRe, ∀ t ∈ W.F.G, lpIntegral W.g (lineNu W.F.w (n' t) l)
        (lineD W.F.h (d + 2) l) = W.Jline (n' t) (d + 2) l :=
      (eventually_all_finite W.F.G.finite_toSet).2 fun t _ =>
        (W.eventually_Jline_eq (n' t) (d + 2)).mono fun _ h => h.2
    filter_upwards [W.eventually_Jline_eq n d, h2] with l h h2
    simp only [f, g]
    rw [← h.2, W.facet_relation u _ _ h.1, shiftSum]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun t ht => ?_))
    rw [← h2 t ht]
    congr 2
    · funext i
      simp only [natShift, lineNu, expFn, n']
      push_cast
      ring
    · simp only [lineD]
      ring
  have hF : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
    ((hs.continuous.continuousAt).mul (W.continuousAt_Jline_pos hn hd)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hG : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hD.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (TwoLoopSESector.tendsto_list_sum W.F.G fun t _ => tendsto_const_nhds.mul
        ((W.continuousAt_Jline_pos (fun i => by have := hn i; simp only [n']; omega)
          hd.add_two).tendsto.mono_left nhdsWithin_le_nhds))
  have h := tendsto_nhds_unique
    (hF.congr' (eventuallyEq_nhdsNE_of_atRe hfm hgm hfar zero_mem_halfPlane)) hG
  simpa only [f, g, lineNu_at_zero, lineD_at_zero] using h


end QED.DimReg.LineCont.WeightFamily
