/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue
public import QED.ThreeLoopE.SetEI1TabWB3

/-!
# The kernels in `g` of the `s` step of side B

Both charts have the same kernels in `g`, and all letters have the limit letters `0` and `1`.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The kernels in `g`: those of the table `WB3`, and two that cancel in the result. -/
noncomputable def i1BKerX : ℕ → ℝ → ℝ
  | 4, t => (2 * t + 1) / (t ^ 2 + t + 1)
  | 5, t => (6 * t + 3) / (3 * t ^ 2 + 3 * t + 1)
  | k, t => i1BKer k t

theorem i1BKerX_good (B : ℝ) (k : ℕ) : MwordGood i1BKerX 0 B k := by
  have real (r : ℝ) (hr : 0 < r) (hk : ∀ y, i1BKerX k y = (y + r)⁻¹) (h0 : k ≠ 0) :
      MwordGood i1BKerX 0 B k := by
    have hg := mwordGood_real (B := B) (Or.inl hr.le)
    have e : i1BKerX k = mwordKernel r := funext hk
    exact ⟨fun h => absurd h h0, by rw [e]; exact hg.cont, fun _ b hb => by
      rw [e]; exact hg.bdd hr.ne' b hb⟩
  have quad (a b c d e : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
      (hk : ∀ y, i1BKerX k y = (a * y + b) / (c * y ^ 2 + d * y + e)) (h0 : k ≠ 0) :
      MwordGood i1BKerX 0 B k := by
    have h1 : i1BKerX k = fun y => (a * y + b) / (c * y ^ 2 + d * y + e) := funext hk
    refine ⟨fun h => absurd h h0, ?_, fun _ B' _ => ⟨(a * |B'| + b) / e, fun y hy => ?_⟩⟩
    · rw [h1]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
      have := hy.1
      positivity
    · have h2 := hy.1
      have h3 : y ≤ |B'| := hy.2.trans (le_abs_self _)
      rw [hk, abs_of_pos (by positivity)]
      refine div_le_div₀ (by positivity) (by gcongr) he ?_
      have : 0 ≤ c * y ^ 2 + d * y := by positivity
      linarith
  match k with
  | 0 =>
    exact ⟨fun _ y => rfl, (mwordGood_real (B := B) (Or.inl le_rfl)).cont.congr
      fun y _ => by simp [i1BKerX, i1BKer, mwordKernel], fun h => absurd rfl h⟩
  | 1 => exact real 1 one_pos (fun _ => rfl) (by simp)
  | 2 => exact real (1 / 2) (by norm_num) (fun _ => rfl) (by simp)
  | 3 =>
    exact quad 4 2 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
        (fun _ => rfl) (by simp)
  | 4 =>
    exact quad 2 1 1 1 1 (by norm_num) one_pos one_pos one_pos one_pos
        (fun _ => by simp [i1BKerX]) (by simp)
  | 5 =>
    exact quad 6 3 3 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
        (fun _ => rfl) (by simp)
  | n + 6 =>
    exact quad 4 2 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
        (fun _ => rfl) (by simp)

/-- The limit letters. -/
noncomputable def i1BLim (k : ℕ) : ℝ := if k = 0 then 0 else 1

end QED.ThreeLoopE

end
