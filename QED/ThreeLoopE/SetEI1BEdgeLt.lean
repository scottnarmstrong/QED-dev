/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordEdge
public import QED.ThreeLoopE.SetEI1BFacesLt
public import QED.ThreeLoopE.SetEI1TabCorr
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Side B, chart `lt`: the coefficients at `s → 0` and at `w → ∞`

`i1BLtH k w` is the coefficient of `log s ^ k` for `s → 0` at fixed `w`, `i1BLtKap k s` the one of
`log w ^ k` for `w → ∞` at fixed `s`. Only row 2 contributes. `i1BLt_lim_h` and `i1BLt_lim_kap` are
the limits. `i1BLtH` is the table `i1CorrELt`, up to the factor of the change from `w` to `g`; this
is a finite check on the tables.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The length of a word in the letter `0` only. -/
def i1BPow (v : List ℕ) : Option ℕ := if ∀ a ∈ v, a = 0 then some v.length else none

/-- The terms whose word in `s` is `0 ^ k`, this word removed. -/
def i1BTail (k : ℕ) (T : List I1TabTerm) : List I1TabTerm := T.filterMap fun c =>
  if i1BPow c.2.2.2.1 = some k then some (c.1, c.2.1, c.2.2.1, [], c.2.2.2.2) else none

/-- The power of the logarithm of `g`, if both words have the letter `0` only. -/
def i1BPowG (c : I1TabTerm) : Option ℕ :=
  if ∀ a ∈ c.2.2.2.1, a = 0 then i1BPow c.2.2.2.2 else none

/-- The terms with word in `g` equal to `0 ^ k` and word in `s` in `0` only, the first removed. -/
def i1BTailG (k : ℕ) (T : List I1TabTerm) : List I1TabTerm := T.filterMap fun c =>
  if i1BPowG c = some k then some (c.1, c.2.1, c.2.2.1, c.2.2.2.1, []) else none

theorem i1BPow_some {v : List ℕ} {k : ℕ} (h : i1BPow v = some k) :
    (∀ a ∈ v, a = 0) ∧ v.length = k := by
  unfold i1BPow at h
  split_ifs at h with h1
  exact ⟨h1, Option.some.inj h⟩

theorem i1BPow_none {v : List ℕ} (h : i1BPow v = none) : ¬∀ a ∈ v, a = 0 := by
  unfold i1BPow at h
  split_ifs at h with h1
  exact h1

theorem I4OuterLogExpansion.congr_poly {l : Filter ℝ} {F : ℝ → ℝ}
    {P Q : ℝ[X]} (h : I4OuterLogExpansion l F Q) (e : P = Q) : I4OuterLogExpansion l F P := e ▸ h

/-- **A table for `s → 0`.** -/
theorem i1TabSum_expansion_zero {S G : ℕ → ℝ} (h0 : S 0 = 0) (hS : ∀ a, a ≠ 0 → 0 < S a)
    (T : List I1TabTerm) (g : ℝ) {K : ℕ} (hK : ∀ c ∈ T, ∀ k, i1BPow c.2.2.2.1 = some k → k < K) :
    I4OuterLogExpansion (𝓝[>] 0) (fun s => i1TabSum S G T s g)
      (cutPoly K fun k => (k.factorial : ℝ)⁻¹ * i1TabSum (fun _ => 0) G (i1BTail k T) 0 g) := by
  have hnn (v : List ℕ) : ∀ r ∈ v.map S, 0 ≤ r := fun r hr => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr
    rcases eq_or_ne a 0 with rfl | ha
    exacts [h0.ge, (hS a ha).le]
  have h := expansion_list (l := 𝓝[>] 0) (K := K) (n := fun c : I1TabTerm => i1BPow c.2.2.2.1)
    (F := fun c s => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mword (c.2.2.2.1.map S) s *
      mword (c.2.2.2.2.map G) g)
    (b := fun c => (c.2.2.2.1.length.factorial : ℝ)⁻¹ * ((c.1 : ℝ) / c.2.1 *
      i1WB2Const c.2.2.1 * mword (c.2.2.2.2.map G) g)) T (fun c _ hn => ?_) fun c hc k hn => ?_
  · refine h.congr_poly ?_
    congr 1
    funext k
    rw [i1TabSum, i1BTail, sum_filterMap_ite, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    split_ifs with hk
    · simp [(i1BPow_some hk).2]
    · simp
  · have h1 := mword_expansion_zero (hnn c.2.2.2.1) fun hz => i1BPow_none hn fun a ha => by
      by_contra h
      exact (hS a h).ne' (hz _ (List.mem_map_of_mem ha))
    have := i4_outer_log_expansion_mul_const h1 ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      mword (c.2.2.2.2.map G) g)
    rw [mul_zero] at this
    exact i4_outer_log_expansion_congr this (.of_forall fun s => by ring)
  · obtain ⟨h1, h2⟩ := i1BPow_some hn
    have h3 := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow
      (i4_outer_log_expansion_log (𝓝[>] 0)) k) ((c.2.2.2.1.length.factorial : ℝ)⁻¹ *
        ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mword (c.2.2.2.2.map G) g))
    refine ⟨hK c hc k hn, i4_outer_log_expansion_congr h3 (.of_forall fun s => ?_)⟩
    beta_reduce
    rw [mword_zeros (w := c.2.2.2.1.map S) fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      rw [h1 a ha, h0], List.length_map, h2]
    ring

/-- A function near a polynomial has this expansion in the exponential variable. -/
theorem expansion_top_of_near {h : ℝ → ℝ} {p : ℝ[X]} (hh : ReparNear h p) :
    I4OuterLogExpansion atTop (fun w => h (log w)) p := by
  obtain ⟨ε, C, hε, _, h1⟩ := hh
  have h2 : I4OuterLogExpansion atTop (fun w => h (log w) - p.eval (log w)) 0 := by
    refine expansion_top_of_bound (A := C) hε ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    rw [rpow_def_of_pos (by linarith)]
    exact (h1 _ (log_nonneg hw)).trans_eq (by ring_nf)
  intro n
  simpa using h2 n

theorem i1BG_expansion_top :
    I4OuterLogExpansion atTop (fun w => log (i1BG w)) (C (-(1 / 2)) * X) := by
  have := expansion_top_of_near i1BG_log_top
  rw [C_0, add_zero] at this
  refine i4_outer_log_expansion_congr this ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  rw [exp_log hw]

/-- A word in `g` for `w → ∞`, that is `g → 0`. -/
theorem i1B_word_top {G : ℕ → ℝ} (h0 : G 0 = 0) (hG : ∀ a, a ≠ 0 → 0 < G a) (v : List ℕ) :
    I4OuterLogExpansion atTop (fun w => mword (v.map G) (i1BG w))
      (match i1BPow v with
        | none => 0
        | some k => C ((-(1 / 2)) ^ k * (k.factorial : ℝ)⁻¹) * X ^ k) := by
  cases hn : i1BPow v with
  | some k =>
    obtain ⟨h1, h2⟩ := i1BPow_some hn
    have h3 := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow
      i1BG_expansion_top k) (k.factorial : ℝ)⁻¹
    have e : C (k.factorial : ℝ)⁻¹ * (C (-(1 / 2)) * X) ^ k =
        C ((-(1 / 2)) ^ k * (k.factorial : ℝ)⁻¹) * X ^ k := by
      rw [mul_pow, C_mul, C_pow]; ring
    rw [e] at h3
    refine i4_outer_log_expansion_congr h3 (.of_forall fun s => ?_)
    beta_reduce
    rw [mword_zeros (w := v.map G) fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      rw [h1 a ha, h0], List.length_map, h2]
    ring
  | none =>
    obtain ⟨A, hA, h⟩ := mwordK_local_bound (w := v.map G) (B := 4) (b := 3) (ε := 1 / 4)
      (fun r hr => mwordGood_real (Or.inl (by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr
        rcases eq_or_ne a 0 with rfl | ha
        exacts [h0.ge, (hG a ha).le]))) (by norm_num) (by norm_num) le_rfl
    have hz : ¬MwordZeros 0 (v.map G) := fun hz => i1BPow_none hn fun a ha => by
      by_contra h
      exact (hG a h).ne' (hz _ (List.mem_map_of_mem ha))
    refine expansion_top_of_bound (A := A * 3 ^ (1 / 4 : ℝ)) (δ := 1 / 8) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hw0 : 0 < w := by linarith
    have hb := i1BG_top_bounds (log_nonneg hw)
    rw [exp_log hw0] at hb
    have hg := i1BG_pos hw0
    refine ((h _ ⟨hg, hb.2.1⟩).2 hz).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc i1BG w ^ (1 / 4 : ℝ) ≤ (3 * exp (-(1 / 2 * log w))) ^ (1 / 4 : ℝ) :=
          rpow_le_rpow hg.le hb.2.2 (by norm_num)
      _ = _ := by
        rw [mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul, rpow_def_of_pos hw0]
        ring_nf

theorem i1WB2SLt_ge {g : ℝ} (hg : 0 < g) (i : ℕ) (hi : i ≠ 0) :
    (2 * g + 1) / g ^ 2 / 2 ≤ i1WB2SLt g i := by
  have h2 := pow_pos hg 2
  have h3 := pow_pos hg 3
  have h4 := pow_pos hg 4
  have h5 := pow_pos hg 5
  match i with
  | 0 => exact absurd rfl hi
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
    simp only [i1WB2SLt]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hg hg]

/-- **A table of the chart `lt` for `w → ∞`**, `s` fixed. -/
theorem i1BLtT_expansion_top (T : List I1TabTerm) {s : ℝ} (hs : 0 < s) {K : ℕ}
    (hK : ∀ c ∈ T, ∀ k, i1BPowG c = some k → k < K) :
    I4OuterLogExpansion atTop (fun w => i1BLtT T s w)
      (cutPoly K fun k => (-(1 / 2)) ^ k * (k.factorial : ℝ)⁻¹ *
        i1TabSum (fun _ => 0) i1WB2GLt (i1BTailG k T) s 1) := by
  have hG : ∀ a, a ≠ 0 → 0 < i1WB2GLt a := fun a ha => by
    match a with
    | 0 => exact absurd rfl ha
    | 1 => simp [i1WB2GLt]
    | _ + 2 => simp [i1WB2GLt]
  -- the words in `s`
  have hs1 (v : List ℕ) : I4OuterLogExpansion atTop
      (fun w => mword (v.map (i1WB2SLt (i1BG w))) s)
      (if ∀ a ∈ v, a = 0 then C (mword (v.map fun _ => 0) s) else 0) := by
    split_ifs with hv
    · refine i4_outer_log_expansion_congr (i4_outer_log_expansion_const _ _)
        (.of_forall fun w => ?_)
      beta_reduce
      congr 1
      exact List.map_congr_left fun a ha => by rw [hv a ha]; rfl
    · have h1 := mword_letters_top (c := fun i w => if 0 < w then i1WB2SLt (i1BG w) i else 0)
        (fun w => by split_ifs <;> rfl) (fun i hi w hw => by
          simp only [hw, ite_true]
          have := i1WB2SLt_ge (i1BG_pos hw) i hi
          rwa [i1BG_eq hw] at this) hv hs
      refine i4_outer_log_expansion_congr h1 ?_
      filter_upwards [eventually_gt_atTop 0] with w hw
      simp only [hw, ite_true]
  have hterm (c : I1TabTerm) := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_mul
    (hs1 c.2.2.2.1) (i1B_word_top (G := i1WB2GLt) rfl hG c.2.2.2.2))
      ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1)
  have h := expansion_list (l := atTop) (K := K) (n := i1BPowG)
    (F := fun c w => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      (mword (c.2.2.2.1.map (i1WB2SLt (i1BG w))) s * mword (c.2.2.2.2.map i1WB2GLt) (i1BG w)))
    (b := fun c => (-(1 / 2)) ^ c.2.2.2.2.length * (c.2.2.2.2.length.factorial : ℝ)⁻¹ *
      ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mword (c.2.2.2.1.map fun _ => 0) s)) T
    (fun c _ hn => ?_) fun c hc k hn => ⟨hK c hc k hn, ?_⟩
  · convert h using 1
    · funext w
      rw [i1BLtT, i1TabSum]
      exact congrArg List.sum (List.map_congr_left fun c _ => by ring)
    · congr 1
      funext k
      rw [i1TabSum, i1BTailG, sum_filterMap_ite, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
      split_ifs with hk
      · have : i1BPow c.2.2.2.2 = some k := by
          unfold i1BPowG at hk
          split_ifs at hk
          exact hk
        simp [(i1BPow_some this).2]
      · simp
  · convert hterm c using 1
    unfold i1BPowG at hn
    split_ifs at hn with h1
    · simp [hn]
    · simp [h1]
  · convert hterm c using 1
    unfold i1BPowG at hn
    split_ifs at hn with h1
    rw [ite_eq_left h1, hn, (i1BPow_some hn).2]
    simp only [C_mul]
    ring

end QED.ThreeLoopE

end
