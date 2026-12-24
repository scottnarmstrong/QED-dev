/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCutLt
public import QED.Polylog.WordExpansionCoef
public import QED.ThreeLoopE.SetEI1BInfLt
public import QED.ThreeLoopE.SetEI1BRegLt
import QED.Polylog.FinitePartReparMaps
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# The change of the cut on `p < q`

`i1BH10Lt_of_limits` is `I1BH10Lt`, **under hypotheses that are not proved in this file**: the class
membership of the row pair, and the three limits `I1BLtLimH`, `I1BLtLimPhi`, `I1BLtLimC`. They say
that the tables of `SetEI1TabCorr` are the coefficients of the density at the corners, and that the
coefficients at `s = ∞` are `3/2 ζ₃ w / (1 + w)` and `ζ₂ w / (1 + w)`.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The coefficient of `log s ^ k` for `s → ∞`, `w` fixed. -/
noncomputable def i1BLtC : ℕ → ℝ → ℝ
  | 0, w => 3 / 2 * zeta3 * (w / (1 + w))
  | 1, w => π ^ 2 / 6 * (w / (1 + w))
  | _, _ => 0

/-- `CutLtBase.lim_H` for the chart `lt`. -/
def I1BLtLimH : Prop := ∀ V, 0 < V → Tendsto (fun w => i1BLt (V * w) w -
  (cutPoly 4 fun k => i1CorrHLt k V).eval (log w)) (𝓝[>] 0) (𝓝 0)

/-- `CutLtBase.lim_Φ` for the chart `lt`. -/
def I1BLtLimPhi : Prop := ∀ V, 0 < V → Tendsto (fun w => i1BLt (V * w) w -
  (cutPoly 4 fun k => i1CorrPhiLt k V).eval (log w)) atTop (𝓝 0)

/-- `CutLtBase.lim_c` for the chart `lt`. -/
def I1BLtLimC : Prop := ∀ w, 0 < w → Tendsto (fun s => i1BLt s w -
  (cutPoly 4 fun k => i1BLtC k w).eval (log s)) atTop (𝓝 0)

theorem i1BLtC_reg (k : ℕ) : WexpReg fun T => i1BLtC k (exp T) := by
  have h1 : WexpReg fun T => exp T / (1 + exp T) := by
    have e : (fun T => exp T / (1 + exp T)) = fun T => exp T * (exp T + 1)⁻¹ := by
      funext T; rw [add_comm, div_eq_mul_inv]
    refine ⟨e ▸ wexpE_kernel one_pos, _, (wexpE_kernel one_pos).mul
      ((WexpE.const 1).add ((WexpE.const (-1)).mul (wexpE_kernel one_pos))), fun T => ?_⟩
    have h0 : 0 < 1 + exp T := by positivity
    refine ((hasDerivAt_exp T).fun_div ((hasDerivAt_exp T).const_add 1) h0.ne').congr_deriv ?_
    have h0' : 0 < exp T + 1 := by positivity
    field_simp
    ring
  match k with
  | 0 => exact h1.const_mul _
  | 1 => exact h1.const_mul _
  | _ + 2 => exact .const 0

theorem i1BLtC_zero (k : ℕ) : Tendsto (i1BLtC k) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ => w / (1 + w)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun w : ℝ => w / (1 + w)) 0 :=
      continuousAt_id.div (by fun_prop) (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  match k with
  | 0 =>
    have h2 := h1.const_mul (3 / 2 * zeta3)
    rw [mul_zero] at h2
    exact h2
  | 1 =>
    have h2 := h1.const_mul (π ^ 2 / 6)
    rw [mul_zero] at h2
    exact h2
  | _ + 2 => exact tendsto_const_nhds

/-- **The data of the density for the change of the cut.** -/
theorem i1BLt_cutLtBase (hD : WexpMem {0, 1} fun X Y => i1BLt (exp X) (exp (-Y)))
    (hF : I1BFpable) (hH : I1BLtLimH) (hP : I1BLtLimPhi) (hC : I1BLtLimC) :
    CutLtBase i1BLt 4 i1BLtH i1BLtC i1BLtKap i1CorrHLt i1CorrPhiLt where
  cont := i1BLt_cont
  w_zero := i1BLt_w_zero hD hF
  w_top := i1BLt_w_top
  lim_H := hH
  lim_Φ := hP
  lim_h := i1BLt_lim_h
  lim_c := hC
  lim_κ := i1BLt_lim_kap
  reg_h := i1BLtH_reg
  reg_c := i1BLtC_reg
  reg_κ := i1BLtKap_reg
  c_zero := i1BLtC_zero

/-! ### The tails of `i1CorrHLt` at `v = 0` -/

/-- Exchange the two words of a term. -/
def i1BFlip (c : I1TabTerm) : I1TabTerm := (c.1, c.2.1, c.2.2.1, c.2.2.2.2, c.2.2.2.1)

theorem i1BFlip_sum (S G : ℕ → ℝ) (T : List I1TabTerm) (s g : ℝ) :
    i1TabSum G S (T.map i1BFlip) g s = i1TabSum S G T s g := by
  simp only [i1TabSum, List.map_map, Function.comp_def, i1BFlip]
  exact congrArg List.sum (List.map_congr_left fun c _ => by ring)

theorem i1CorrSum_expansion {K : ℕ} (T : List I1TabTerm)
    (hK : ∀ c ∈ T.map i1BFlip, c.2.2.2.1.length < K) :
    I4OuterLogExpansion (𝓝[>] 0) (i1CorrSum T) (cutPoly K fun k => (k.factorial : ℝ)⁻¹ *
      i1TabSum (fun _ => 0) (fun _ => 0) (i1BTail k (T.map i1BFlip)) 0 0) := by
  refine i4_outer_log_expansion_congr (i1TabSum_expansion_zero (S := i1WB2GGt) (G := fun _ => 0)
    rfl (fun a ha => ?_) (T.map i1BFlip) 0 fun c hc k hk => (i1BPow_some hk).2 ▸ hK c hc)
    (.of_forall fun v => i1BFlip_sum _ _ T 0 v)
  match a with
  | 0 => exact absurd rfl ha
  | 1 => simp [i1WB2GGt]
  | _ + 2 => simp [i1WB2GGt]

/-- The tail at `v = 0` of the coefficient `i1CorrHLt k`. -/
noncomputable def i1BLtTail : ℕ → ℝ[X]
  | 0 => C (2 * (π ^ 2 / 6)) * X + C (1 / 4) * X ^ 3
  | 1 => C (1 / 4) * X ^ 2
  | _ => 0

theorem i1BLtTail_lim (k : ℕ) : Tendsto (fun v => i1CorrHLt k v - (i1BLtTail k).eval (log v))
    (𝓝[>] 0) (𝓝 0) := by
  have d (F : ℝ → ℝ) (hF : DifferentiableAt ℝ F 0) := i4_outer_log_expansion_of_differentiable hF
  have p1 := d (fun x => x / (2 * x + 2)) (.div (by fun_prop) (by fun_prop) (by norm_num))
  have p2 := d (fun x => (2 * x + 1) / (2 * x + 2)) (.div (by fun_prop) (by fun_prop) (by norm_num))
  have p3 := d (fun x => x ^ 2 / (2 * x + 2)) (.div (by fun_prop) (by fun_prop) (by norm_num))
  have key {T1 T2 T3 : List I1TabTerm} (h : ∀ T ∈ [T1, T2, T3], ∀ c ∈ T.map i1BFlip,
      c.2.2.2.1.length < 6) := i4_outer_log_expansion_add (i4_outer_log_expansion_add
    (i4_outer_log_expansion_mul p1 (i1CorrSum_expansion (K := 6) T1 (h _ (by simp))))
    (i4_outer_log_expansion_mul p2 (i1CorrSum_expansion (K := 6) T2 (h _ (by simp)))))
    (i4_outer_log_expansion_mul p3 (i1CorrSum_expansion (K := 6) T3 (h _ (by simp))))
  match k with
  | 0 =>
    have h := expansion_lim (key (T1 := i1CorrHLtT0_1) (T2 := i1CorrHLtT0_2) (T3 := i1CorrHLtT0_3)
      (by decide +kernel))
    have t0 : i1BTail 0 (i1CorrHLtT0_2.map i1BFlip) = [] := by decide +kernel
    have t1 : i1BTail 1 (i1CorrHLtT0_2.map i1BFlip) = [(4, 1, 1, [], [])] := by decide +kernel
    have t2 : i1BTail 2 (i1CorrHLtT0_2.map i1BFlip) = [] := by decide +kernel
    have t3 : i1BTail 3 (i1CorrHLtT0_2.map i1BFlip) = [(3, 1, 0, [], [])] := by decide +kernel
    have t4 : i1BTail 4 (i1CorrHLtT0_2.map i1BFlip) = [] := by decide +kernel
    have t5 : i1BTail 5 (i1CorrHLtT0_2.map i1BFlip) = [] := by decide +kernel
    refine h.congr fun v => ?_
    simp only [i1CorrHLt, i1BLtTail, cutPoly, Finset.sum_range_succ, Finset.sum_range_zero, t0, t1,
      t2, t3, t4, t5]
    simp [i1TabSum, i1WB2Const, Nat.factorial]
    ring
  | 1 =>
    have h := expansion_lim (key (T1 := i1CorrHLtT1_1) (T2 := i1CorrHLtT1_2) (T3 := i1CorrHLtT1_3)
      (by decide +kernel))
    have t0 : i1BTail 0 (i1CorrHLtT1_2.map i1BFlip) = [] := by decide +kernel
    have t1 : i1BTail 1 (i1CorrHLtT1_2.map i1BFlip) = [] := by decide +kernel
    have t2 : i1BTail 2 (i1CorrHLtT1_2.map i1BFlip) = [(1, 1, 0, [], [])] := by decide +kernel
    have t3 : i1BTail 3 (i1CorrHLtT1_2.map i1BFlip) = [] := by decide +kernel
    have t4 : i1BTail 4 (i1CorrHLtT1_2.map i1BFlip) = [] := by decide +kernel
    have t5 : i1BTail 5 (i1CorrHLtT1_2.map i1BFlip) = [] := by decide +kernel
    refine h.congr fun v => ?_
    simp only [i1CorrHLt, i1BLtTail, cutPoly, Finset.sum_range_succ, Finset.sum_range_zero, t0, t1,
      t2, t3, t4, t5]
    simp [i1TabSum, i1WB2Const, Nat.factorial]
    ring
  | k + 2 => simp [i1CorrHLt, i1BLtTail]

end QED.ThreeLoopE

end
