/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionVanish
public import QED.ThreeLoopE.SetEI1BRhoLt

/-!
# Side B, chart `lt`: the density tends to zero for `w → 0`

`i1BLt_tendsto_zero`: for every `s > 0`, from `I1BFpable`, **under the hypothesis** that the
density is in the class (`i1BLt_mem` gives this from the row pair).
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- `WB2` in the chart `lt` in terms of the density for `dlog s dlog w`. -/
theorem i1TabWB2_eq_lt {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    i1TabWB2 (s / (1 + w)) (s + w) =
      i1BLt s w * (s + w) * (1 + w) / (w * (1 + s + w)) := by
  have hg := i1BG_pos hw
  have h := i1BLt_eq hs hg
  have e := i1BG_eq hw
  rw [e] at h
  generalize i1BG w = g at *
  subst e
  have e1 : g ^ 2 * s / (1 + g) ^ 2 = s / (1 + (2 * g + 1) / g ^ 2) := by field_simp; ring
  have e2 : i1fLtQ s g = s + (2 * g + 1) / g ^ 2 := by rw [i1fLtQ]; field_simp; ring
  rw [i1fKLt, e1, e2] at h
  have h3 : 0 < 2 * g + 1 := by positivity
  have h4 : i1BLt s ((2 * g + 1) / g ^ 2) = i1TabWB2 (s / (1 + (2 * g + 1) / g ^ 2))
      (s + (2 * g + 1) / g ^ 2) * (2 * g * ((1 + g) ^ 2 / g ^ 2 + s) / (1 + g) ^ 3) * s * g /
      (s / (1 + (2 * g + 1) / g ^ 2) * (s + (2 * g + 1) / g ^ 2)) *
        ((2 * g + 1) / (2 * (g + 1))) := by
    rw [h]; field_simp
  rw [h4]
  generalize i1TabWB2 _ _ = z
  have e3 : 1 + (2 * g + 1) / g ^ 2 = (1 + g) ^ 2 / g ^ 2 := by field_simp; ring
  have e4 : 1 + s + (2 * g + 1) / g ^ 2 = (1 + g) ^ 2 / g ^ 2 + s := by field_simp; ring
  rw [e3, e4]
  have h5 : 0 < s + (2 * g + 1) / g ^ 2 := by positivity
  have h6 : 0 < (1 + g) ^ 2 / g ^ 2 + s := by positivity
  generalize (1 + g) ^ 2 / g ^ 2 + s = u at *
  generalize s + (2 * g + 1) / g ^ 2 = v at *
  rw [add_comm g 1]
  field_simp

/-- **The density tends to `0` for `w → 0`**, `s > 0` fixed. -/
theorem i1BLt_tendsto_zero (hD : WexpMem {0, 1} fun X Y => i1BLt (exp X) (exp (-Y)))
    (hF : I1BFpable) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun w => i1BLt s w) (𝓝[>] 0) (𝓝 0) := by
  have hE : Tendsto (fun Y : ℝ => exp (-Y)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have key := hD.tendsto_zero_of_ae (ξ := fun T Y => log (exp T - exp (-Y))) (fun T => by
    have : Tendsto (fun Y => exp T - exp (-Y)) atTop (𝓝 (exp T)) := by
      simpa using hE.const_sub (exp T)
    simpa [Function.comp_def] using (continuousAt_log (exp_pos T).ne').tendsto.comp this) ?_
    (log s)
  · have h1 : Tendsto (fun w => -log w) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    refine (key.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [exp_log hs, exp_log hw]
  · filter_upwards [ae_dlog_iff.1 hF] with T hT c hc hbad
    have hq := exp_pos T
    set q := exp T with hqdef
    refine hT.not_pole hq (l := 𝓝[<] q) (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
      (c := c * q) (by positivity) ?_
    -- the point `p < q` belongs to `w = (q - p) / (1 + p)`
    have hw : Tendsto (fun p => -log ((q - p) / (1 + p))) (𝓝[<] q) atTop := by
      refine tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun p : ℝ => (q - p) / (1 + p)) q :=
          (by fun_prop : ContinuousAt (fun p : ℝ => q - p) q).div (by fun_prop) (by positivity)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hq] with p hp
        exact div_pos (by linarith [hp.2]) (by linarith [hp.1])
    filter_upwards [hw.eventually hbad, Ioo_mem_nhdsLT hq] with p h1 hp
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hp2 : 0 < q - p := by linarith [hp.2]
    have hw0 : 0 < (q - p) / (1 + p) := div_pos hp2 hp1
    have e1 : exp (-(-log ((q - p) / (1 + p)))) = (q - p) / (1 + p) := by
      rw [neg_neg, exp_log hw0]
    rw [e1] at h1
    set w := (q - p) / (1 + p) with hwdef
    have hs0 : q - w = p * (1 + w) := by rw [hwdef]; field_simp; ring
    have hs1 : 0 < q - w := by rw [hs0]; exact mul_pos hp.1 (by linarith)
    rw [exp_log hs1] at h1
    have h2 := i1TabWB2_eq_lt hs1 hw0
    have e2 : (q - w) / (1 + w) = p := by rw [hs0]; field_simp
    rw [e2, sub_add_cancel, show 1 + (q - w) + w = 1 + q by ring] at h2
    have e3 : q - p = w * (1 + q) / (1 + w) := by rw [hwdef]; field_simp; ring
    rw [abs_sub_comm, abs_of_pos hp2, h2, e3, abs_div, abs_mul, abs_mul,
      abs_of_pos hq, abs_of_pos (by linarith : 0 < 1 + w),
      abs_of_pos (by positivity : 0 < w * (1 + q))]
    calc c * q ≤ |i1BLt (q - w) w| * q := by gcongr
      _ = _ := by field_simp

end QED.ThreeLoopE

end
