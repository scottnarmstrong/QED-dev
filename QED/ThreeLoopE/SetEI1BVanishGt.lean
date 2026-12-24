/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionVanish
public import QED.ThreeLoopE.SetEI1BFacesGt
public import QED.ThreeLoopE.SetEI1BH10Join

/-!
# Side B, chart `gt`: the density tends to zero for `w → 0`

`i1BGt_vanish`: for every `s > 0`, from `I1BFpable`, **under the hypothesis** that the density is
in the class. This is the field `vanish` of `CutGt`. A coefficient that does not vanish at `w = 0`
is a pole of `i1TabWB2 p q` at `p = q`, against the finite part in `p`. `i1BGt_vanish'` is the same
with the class membership from `i1BGt_w_zero`, so that only `I1BFpable` is left.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- **The density tends to `0` for `w → 0`**, `s > 0` fixed. -/
theorem i1BGt_vanish (hf : I1BFpable) (h : WexpMem {0, 1} fun X Y => i1BGt (exp X) (exp (-Y))) :
    ∀ s, 0 < s → Tendsto (fun w => i1BGt s w) (𝓝[>] 0) (𝓝 0) := by
  intro s hs
  have key := h.tendsto_zero_of_ae (ξ := fun T _ => T) (fun T => tendsto_const_nhds) ?_ (log s)
  · have h1 : Tendsto (fun w => -log w) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    refine (key.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [exp_log hs, exp_log hw]
  · filter_upwards [ae_dlog_iff.1 hf] with T hT c hc hbad
    have hq := exp_pos T
    set q := exp T with hqdef
    refine hT.not_pole hq (l := 𝓝[>] q) (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
      (c := c * q) (by positivity) ?_
    -- the point `p > q` belongs to `w = (p - q) / (1 + q)`
    have hw : Tendsto (fun p => -log ((p - q) / (1 + q))) (𝓝[>] q) atTop := by
      refine tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun p : ℝ => (p - q) / (1 + q)) q := by fun_prop
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact div_pos (sub_pos.2 hp) (by linarith)
    filter_upwards [hw.eventually hbad, self_mem_nhdsWithin] with p h1 hp
    have hp2 : 0 < p - q := sub_pos.2 hp
    have hw0 : 0 < (p - q) / (1 + q) := div_pos hp2 (by linarith)
    rw [neg_neg, exp_log hw0, ← i1BGt_eq hq hw0,
      show q + (1 + q) * ((p - q) / (1 + q)) = p by field_simp; ring,
      show (1 + q) * ((p - q) / (1 + q)) = p - q by field_simp, abs_mul,
      abs_of_pos (div_pos hp2 (hq.trans hp))] at h1
    have hp0 : 0 < p := hq.trans hp
    rw [abs_of_pos hp2]
    calc c * q ≤ c * p := by gcongr; exact (mem_Ioi.1 hp).le
      _ ≤ |i1TabWB2 p q| * ((p - q) / p) * p := by gcongr
      _ = _ := by field_simp

/-- `i1BGt_vanish` with the class membership `i1BGt_w_zero`. -/
theorem i1BGt_vanish' (hf : I1BFpable) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun w => i1BGt s w) (𝓝[>] 0) (𝓝 0) :=
  i1BGt_vanish hf i1BGt_w_zero s hs

end QED.ThreeLoopE

end
