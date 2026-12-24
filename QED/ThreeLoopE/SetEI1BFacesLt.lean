/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCutOuter
public import QED.Polylog.MovingWordJoint
public import QED.ThreeLoopE.SetEI1BZeroLt

/-!
# Side B, chart `lt`: continuity and the class in the variables `s / w`, `w`

* `i1TabSum_cont`: a table is continuous in the two logarithms, for general letters.
* `i1BLt_cont`, `i1BLt_w_zero`, `i1BLt_w_top`: the first three fields of `CutLtBase` for the density
  of the chart `lt`. `i1BLt_w_zero` is **conditional** on the class membership of the density and on
  `I1BFpable`.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology

namespace QED.Polylog

variable {f : ℝ → ℝ → ℝ}

/-- A member of the class that tends to zero for `X` fixed has only constant rays in `X + Y`. -/
theorem WexpMem.ray_of_flat (hf : WexpMem {0, 1} f)
    (h : ∀ X, Tendsto (fun Y => f X Y) atTop (𝓝 0)) :
    WexpMem {0} fun X Y => f (X - Y) Y := by
  have h1 : WexpMem {0, 1} fun X Y => f (-(X + 1 * Y)) Y :=
    (hf.neg (M' := {0, -1}) (by simp)).shift_line 1 (by simp)
  have h2 := h1.flat_of_ray fun T => by simpa using h (-T)
  refine (h2.neg (M' := {0}) (by simp)).congr fun X Y _ => ?_
  congr 1
  ring

end QED.Polylog

namespace QED.ThreeLoopE

/-- **A table is continuous in the two logarithms.** -/
theorem i1TabSum_cont {S : ℕ → ℝ → ℝ} {G : ℕ → ℝ} {γ : ℝ → ℝ} (hγ : ∀ W, 0 < γ W)
    (hc : Continuous γ) (hS : ∀ a, (∀ W, S a W = 0) ∨ Continuous (S a) ∧ ∀ W, 0 < S a W)
    (hG : ∀ b, G b = 0 ∨ 0 < G b) (T : List I1TabTerm) :
    Continuous fun p : ℝ × ℝ => i1TabSum (S · p.2) G T (exp p.1) (γ p.2) := by
  induction T with
  | nil => simpa [i1TabSum] using continuous_const
  | cons q T ih =>
    simp only [i1TabSum_cons]
    refine (Continuous.mul (continuous_const.mul ?_) ?_).add ih
    · refine continuous_iff_continuousAt.2 fun p => ?_
      have h1 := mword_joint (c := S) (w := q.2.2.2.1) (fun i _ => hS i) p.2 (exp_pos p.1)
      exact ContinuousAt.comp (x := p) (f := fun p : ℝ × ℝ => (p.2, exp p.1)) h1 (by fun_prop)
    · have h1 : ContinuousOn (mword (q.2.2.2.2.map G)) (Ioi 0) := mword_continuousOn fun r hr => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hr
        exact (hG b).elim (fun h => h.ge) le_of_lt
      exact h1.comp_continuous (hc.comp continuous_snd) fun p => hγ p.2

theorem continuous_i1BG_exp : Continuous fun W => i1BG (exp W) := by
  unfold i1BG
  exact Continuous.div (by fun_prop) (by fun_prop) fun W => (exp_pos W).ne'

theorem i1WB2SLt_cont (a : ℕ) : (∀ W, i1WB2SLt (i1BG (exp W)) a = 0) ∨
    Continuous (fun W => i1WB2SLt (i1BG (exp W)) a) ∧ ∀ W, 0 < i1WB2SLt (i1BG (exp W)) a := by
  have h (W : ℝ) : 0 < i1BG (exp W) := i1BG_pos (exp_pos _)
  have hc := continuous_i1BG_exp
  match a with
  | 0 => exact .inl fun _ => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
    simp only [i1WB2SLt]
    refine .inr ⟨Continuous.div (by fun_prop) (by fun_prop) fun W => ?_, fun W => ?_⟩
    · have := h W
      positivity
    · have := h W
      positivity

theorem i1BLtT_cont (T : List I1TabTerm) :
    Continuous fun p : ℝ × ℝ => i1BLtT T (exp p.1) (exp p.2) :=
  i1TabSum_cont (S := fun a W => i1WB2SLt (i1BG (exp W)) a) (fun _ => i1BG_pos (exp_pos _))
    continuous_i1BG_exp i1WB2SLt_cont i1WB2GLt_nonneg T

/-- `CutLtBase.cont` for the chart `lt`. -/
theorem i1BLt_cont : Continuous fun p : ℝ × ℝ => i1BLt (exp p.1) (exp p.2) := by
  have c1 := i1BLtT_cont i1WB2Lt1
  have c2 := i1BLtT_cont i1WB2Lt2
  have c3 := i1BLtT_cont i1WB2Lt3
  have c4 := i1BLtT_cont i1BLtA
  have c5 := i1BLtT_cont i1WB2Lt5
  unfold i1BLt
  refine Continuous.div_const (((((Continuous.mul ?_ c1).add (Continuous.mul ?_ c2)).add
    (Continuous.mul ?_ c3)).add (Continuous.mul ?_ c4)).sub (Continuous.mul ?_ c5)) _
  all_goals exact Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity

/-- `CutLtBase.w_zero` for the chart `lt`. -/
theorem i1BLt_w_zero (hD : WexpMem {0, 1} fun X Y => i1BLt (exp X) (exp (-Y)))
    (hF : I1BFpable) : WexpMem {0} fun X Y => i1BLt (exp (X - Y)) (exp (-Y)) :=
  hD.ray_of_flat fun X => (i1BLt_tendsto_zero hD hF (exp_pos X)).comp <|
    tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero, .of_forall fun Y => exp_pos (-Y)⟩

theorem i1BLtT_ray_top {N : ℕ} {T : List I1TabTerm} (hT : i1BLetters N T) :
    WexpMem {0, 1} fun X Y => i1BLtT T (exp (X + Y)) (exp Y) := by
  simpa using (i1BLtT_top hT).shift_line (M' := {0, 1}) 1 (by simp)

/-- `CutLtBase.w_top` for the chart `lt`. -/
theorem i1BLt_w_top : WexpMem {0, 1} fun X Y => i1BLt (exp (X + Y)) (exp Y) := by
  have z : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have k1 := wexpLetter_one.kernel z
  have k2 := i1BLt_kernel_two
  have one := WexpMem.const z 1
  have kw : WexpMem {0, 1} fun _ Y => exp Y * (exp Y + 1)⁻¹ := by
    simpa using WexpMem.right_var z (wexpE_kernel one_pos) (.inl rfl)
  have ku := one.sub kw
  have ke : WexpMem {0, 1} fun _ Y => exp (-Y) := by
    refine .small (a := -1) (by norm_num) (.of_poly ?_)
    simpa using WexpPoly.mono (a := -1) 0 (fun Y => exp (-Y)) (by fun_prop) 1 fun Y _ => by simp
  have l1 : i1BLetters 9 i1WB2Lt1 := by decide +kernel
  have l2 : i1BLetters 9 i1WB2Lt2 := by decide +kernel
  have l3 : i1BLetters 9 i1WB2Lt3 := by decide +kernel
  have l5 : i1BLetters 9 i1WB2Lt5 := by decide +kernel
  refine (((((k1.mul (i1BLtT_ray_top l1)).add
    ((one.sub (k1.mul_const 2)).mul (i1BLtT_ray_top l2))).add
    ((k1.mul (ku.mul (one.sub k2))).mul (i1BLtT_ray_top l3))).add
    ((k1.mul (k2.mul ke)).mul (i1BLtT_ray_top i1BLtA_letters))).sub
    ((k1.mul (k2.mul ku)).mul (i1BLtT_ray_top l5))).mul_const (1 / 12) |>.congr fun X Y _ => ?_
  rw [i1BLt]
  generalize i1BLtT i1WB2Lt1 _ _ = c1
  generalize i1BLtT i1WB2Lt2 _ _ = c2
  generalize i1BLtT i1WB2Lt3 _ _ = c3
  generalize i1BLtT i1BLtA _ _ = c4
  generalize i1BLtT i1WB2Lt5 _ _ = c5
  rw [exp_neg, exp_add]
  have hX := exp_pos X
  have hY := exp_pos Y
  generalize exp X = x at *
  generalize exp Y = y at *
  field_simp
  ring

end QED.ThreeLoopE

end
