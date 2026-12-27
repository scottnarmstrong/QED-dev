/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumEndFar
public import QED.FourLoop.SetOneC.NumEndZero
public import QED.FourLoop.SetOneC.NumBoundOuter
public import QED.FourLoop.SetOneC.NumRelOne
public import QED.FourLoop.SetOneC.NumRelTwo
public import QED.FourLoop.SetOneC.NumRelThree
public import QED.FourLoop.SetOneC.NumRelFour
import Mathlib.Tactic.FieldSimp

/-!
# Group I(c), decimals: the primitives vanish at both ends

For fixed `K > 0` every primitive `certZero`, ..., `certQ0` of the relations between the integrands
is continuous in `L > 0` and tends to zero for `L → 0` and for `L → ∞` (`small_certZero`, ...,
`small_certQ0`). Each is a combination of sixteen functions of `L` with this property.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Outer

open QED.FourLoop.DressedLoop.Num.Bound QED.FourLoop.DressedLoop.Num.Ends

noncomputable section

variable {K : ℝ} {m m' : ℝ → ℝ}

/-- Continuous on `(0, ∞)` with limit zero at both ends. -/
structure Small (m : ℝ → ℝ) : Prop where
  cont : ContinuousOn m (Ioi 0)
  zero : Tendsto m (𝓝[>] 0) (𝓝 0)
  far : Tendsto m atTop (𝓝 0)

theorem Small.add (h : Small m) (h' : Small m') : Small fun L => m L + m' L :=
  ⟨h.cont.add h'.cont, by simpa using h.zero.add h'.zero, by simpa using h.far.add h'.far⟩

theorem Small.mul_left (h : Small m) (c : ℝ) : Small fun L => c * m L :=
  ⟨continuousOn_const.mul h.cont, by simpa using h.zero.const_mul c,
    by simpa using h.far.const_mul c⟩

theorem Small.of_eq (h : Small m) (e : ∀ L, 0 < L → m' L = m L) : Small m' :=
  ⟨h.cont.congr e, h.zero.congr' (by
    filter_upwards [self_mem_nhdsWithin] with L hL using (e L hL).symm),
    h.far.congr' (by filter_upwards [eventually_gt_atTop 0] with L hL using (e L hL).symm)⟩

/-! ### Limits of the weights -/

theorem near_id : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem near_inv : Tendsto (fun L : ℝ => 1 / (L + 4)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have h : ContinuousAt (fun L : ℝ => 1 / (L + 4)) 0 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem far_inv : Tendsto (fun L : ℝ => 1 / (L + 4)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 4 tendsto_id)

theorem cont_inv : ContinuousOn (fun L : ℝ => 1 / (L + 4)) (Ioi 0) :=
  continuousOn_const.div cont_four add_four_ne

/-! ### The sixteen functions -/

section

variable (hK : 0 < K)

include hK

theorem small_EJ : Small fun L => funE K L * loopJ L * L :=
  ⟨((slice continuousOn_funE hK.le).mul continuousOn_loopJ).mul continuousOn_id,
    by simpa using ((near_E hK).mul near_J).mul near_id, far_E_J_one hK.le⟩

omit hK in
theorem small_JJ : Small fun L => loopJ L ^ 2 * L :=
  ⟨(continuousOn_loopJ.pow 2).mul continuousOn_id, by simpa using (near_J.pow 2).mul near_id,
    loopJ_square.congr fun L => mul_comm _ _⟩

theorem small_EJJ : Small fun L => (funE K L - loopJ L / 2) * loopJ L * L ^ 2 :=
  ⟨(((slice continuousOn_funE hK.le).sub (continuousOn_loopJ.div_const _)).mul
      continuousOn_loopJ).mul (continuousOn_id.pow 2),
    by simpa using (((near_E hK).sub (near_J.div_const 2)).mul near_J).mul (near_id.pow 2),
    far_E_J hK.le⟩

theorem small_NJ_one : Small fun L => funN K L * loopJ L * L :=
  ⟨((slice continuousOn_funN hK.le).mul continuousOn_loopJ).mul continuousOn_id,
    by simpa using ((near_N hK.le).mul near_J).mul near_id, far_N_J hK.le⟩

theorem small_N : Small fun L => funN K L :=
  ⟨slice continuousOn_funN hK.le, near_N hK.le, far_N hK.le⟩

theorem small_N_div : Small fun L => funN K L * (1 / (L + 4)) :=
  ⟨(slice continuousOn_funN hK.le).mul cont_inv, by simpa using (near_N hK.le).mul near_inv,
    by simpa using (far_N hK.le).mul far_inv⟩

theorem small_F_div : Small fun L => funF K L * (1 / (L + 4)) :=
  ⟨(slice continuousOn_funF hK.le).mul cont_inv, by simpa using (near_F hK).mul near_inv,
    (far_F hK.le).congr fun L => (mul_one_div _ _).symm⟩

theorem small_FJ : Small fun L => funF K L * loopJ L :=
  ⟨(slice continuousOn_funF hK.le).mul continuousOn_loopJ, by simpa using (near_F hK).mul near_J,
    far_F_J hK.le⟩

theorem small_EL : Small fun L => (2 * funE K L - loopJ L) * L :=
  ⟨((continuousOn_const.mul (slice continuousOn_funE hK.le)).sub continuousOn_loopJ).mul
      continuousOn_id,
    by simpa using (((near_E hK).const_mul 2).sub near_J).mul near_id, far_E hK.le⟩

theorem small_A : Small fun L => funA K L :=
  ⟨slice continuousOn_funA hK.le, near_A hK.le, far_A hK.le⟩

theorem small_QJ_two : Small fun L => funQ K L * loopJ L * L ^ 2 :=
  ⟨((slice continuousOn_funQ hK.le).mul continuousOn_loopJ).mul (continuousOn_id.pow 2),
    by simpa using ((near_Q hK.le).mul near_J).mul (near_id.pow 2), far_Q_J_two hK⟩

theorem small_QJ_one : Small fun L => funQ K L * loopJ L * L :=
  ⟨((slice continuousOn_funQ hK.le).mul continuousOn_loopJ).mul continuousOn_id,
    by simpa using ((near_Q hK.le).mul near_J).mul near_id, far_Q_J_one hK⟩

theorem small_NJ : Small fun L => funN K L * loopJ L :=
  ⟨(slice continuousOn_funN hK.le).mul continuousOn_loopJ,
    by simpa using (near_N hK.le).mul near_J, by simpa using (far_N hK.le).mul loopJ_zero⟩

theorem small_QJJ : Small fun L => loopJ L * L * (funQ K L * L ^ 2 - loopJ K / 2) :=
  ⟨(continuousOn_loopJ.mul continuousOn_id).mul
      (((slice continuousOn_funQ hK.le).mul (continuousOn_id.pow 2)).sub continuousOn_const),
    by
      simpa using (near_J.mul near_id).mul
        (((near_Q hK.le).mul (near_id.pow 2)).sub_const (loopJ K / 2)),
    far_Q_J hK⟩

theorem small_E_sub : Small fun L => funE K L - 2 * loopJ K * (1 / (L + 4)) :=
  ⟨(slice continuousOn_funE hK.le).sub (continuousOn_const.mul cont_inv), by
    have h := (near_E hK).sub (near_inv.const_mul (2 * loopJ K))
    rwa [show loopJ K / 2 - 2 * loopJ K * (1 / 4) = 0 by ring] at h,
    by simpa using (far_E_zero hK.le).sub (far_inv.const_mul (2 * loopJ K))⟩

theorem small_E_ratio : Small fun L => funE K L - 4 * (funE K L * (1 / (L + 4))) :=
  ⟨(slice continuousOn_funE hK.le).sub (continuousOn_const.mul
      ((slice continuousOn_funE hK.le).mul cont_inv)), by
    have h := (near_E hK).sub (((near_E hK).mul near_inv).const_mul 4)
    rwa [show loopJ K / 2 - 4 * (loopJ K / 2 * (1 / 4)) = 0 by ring] at h,
    by simpa using (far_E_zero hK.le).sub (((far_E_zero hK.le).mul far_inv).const_mul 4)⟩

/-! ### The primitives -/

theorem small_certZero : Small (certZero K) := (small_N hK).mul_left _

theorem small_certE : Small (certE K) := (small_N_div hK).mul_left _

theorem small_certN2 : Small (certN2 K) := by
  refine ((((((small_F_div hK).mul_left (-(K - 8) / (K * (K + 4) * (K + 16)))).add
    ((small_N hK).mul_left (-(K - 2) / (K * (K + 4) * (K + 16))))).add
    ((small_N_div hK).mul_left (-(3 * K ^ 2 + 10 * K + 16) / (K * (K + 4) * (K + 16))))).add
    ((small_EL hK).mul_left (2 / (K * (K + 4) * (K + 16))))).add
    ((small_E_ratio hK).mul_left (6 * (K - 2) / ((K + 4) * (K + 16))))).of_eq fun L _ => ?_
  unfold certN2
  field_simp
  ring

theorem small_certN1 : Small (certN1 K) := by
  refine ((((small_EL hK).mul_left (1 / (3 * K))).add
    ((small_N_div hK).mul_left (-(K - 8) / (3 * K)))).add
    ((small_N hK).mul_left (-1 / K))).of_eq fun L _ => ?_
  unfold certN1
  field_simp
  ring

theorem small_certNL : Small (certNL K) := by
  refine ((small_E_sub hK).mul_left (-2)).of_eq fun L _ => ?_
  unfold certNL
  field_simp
  ring

theorem small_certU0 : Small (certU0 K) := by
  refine ((((small_EJ hK).mul_left (-(3 * K + 4) / (K * (K + 4)))).add
    (small_JJ.mul_left (2 / (K * (K + 4))))).add
    ((small_EJJ hK).mul_left (-1 / (K * (K + 4))))).add
    ((small_NJ_one hK).mul_left (3 / (2 * K * (K + 4)))) |>.of_eq fun L _ => ?_
  unfold certU0
  field_simp
  ring

theorem small_certU1 : Small (certU1 K) := by
  refine ((((small_EJ hK).mul_left (-2 * (5 * K + 8) / (K * (K + 4) * (K + 16)))).add
    (small_JJ.mul_left (12 / (K * (K + 4) * (K + 16))))).add
    ((small_EJJ hK).mul_left (-6 / (K * (K + 4) * (K + 16))))).add
    ((small_NJ_one hK).mul_left (15 / (2 * K * (K + 4) * (K + 16)))) |>.of_eq fun L _ => ?_
  unfold certU1
  field_simp
  ring

theorem small_certV0 : Small (certV0 K) := (small_EJ hK).mul_left _

theorem small_certV1 : Small (certV1 K) := by
  refine ((((small_EJ hK).mul_left (-12 / (K + 16))).add
    (small_JJ.mul_left (12 / ((K + 4) * (K + 16))))).add
    ((small_EJJ hK).mul_left (-6 / ((K + 4) * (K + 16))))).add
    ((small_NJ_one hK).mul_left (8 * (K + 1) / (K * (K + 4) * (K + 16)))) |>.of_eq fun L _ => ?_
  unfold certV1
  field_simp
  ring

omit hK in
theorem small_zero : Small fun _ => 0 :=
  ⟨continuousOn_const, tendsto_const_nhds, tendsto_const_nhds⟩

omit hK in
theorem small_certF : Small (certF K) := small_zero

omit hK in
theorem small_certB0 : Small (certB0 K) := small_zero

theorem small_certQL : Small (certQL K) := by
  refine (((((((small_EJ hK).mul_left (-2 / (K + 4) ^ 2)).add
    (small_JJ.mul_left (2 / (K * (K + 4) ^ 2)))).add
    ((small_EJJ hK).mul_left (-1 / (K * (K + 4) ^ 2)))).add
    ((small_A hK).mul_left (2 / (K ^ 2 * (K + 4))))).add
    ((small_NJ_one hK).mul_left (3 / (2 * K * (K + 4) ^ 2)))).add
    ((small_QJ_two hK).mul_left (-1 / K))).add
    (((small_QJ_one hK).mul_left (-4 / K)).add
    ((small_NJ hK).mul_left (2 / (K ^ 2 * (K + 4))))) |>.of_eq fun L _ => ?_
  unfold certQL
  field_simp
  ring

theorem small_certX : Small (certX K) := by
  refine (((((((small_EJ hK).mul_left ((K - 4) / (K * (K + 4)))).add
    (small_JJ.mul_left (-4 / (K * (K + 4))))).add
    ((small_EJJ hK).mul_left (2 / (K * (K + 4))))).add
    ((small_A hK).mul_left (-2 / K ^ 2))).add
    ((small_NJ_one hK).mul_left (-5 / (2 * K * (K + 4))))).add
    ((small_QJ_two hK).mul_left ((K + 4) / K))).add
    (((small_QJ_one hK).mul_left (4 * (K + 4) / K)).add
    ((small_NJ hK).mul_left (-2 / K ^ 2))) |>.of_eq fun L _ => ?_
  unfold certX
  field_simp
  ring

theorem small_certS : Small (certS K) := by
  refine (((((((small_EJ hK).mul_left ((K - 4) / (2 * (K + 4)))).add
    (small_JJ.mul_left (-1 / (K + 4)))).add
    ((small_EJJ hK).mul_left (1 / (2 * (K + 4))))).add
    ((small_A hK).mul_left (-1 / K))).add
    ((small_NJ_one hK).mul_left (-(K + 1) / (K * (K + 4))))).add
    ((small_QJ_two hK).mul_left ((K + 8) / 2))).add
    ((((small_QJ_one hK).mul_left (2 * (K + 4))).add
    ((small_NJ hK).mul_left (-1 / K))).add
    ((small_QJJ hK).mul_left (1 / 2))) |>.of_eq fun L _ => ?_
  unfold certS
  field_simp
  ring

theorem small_certQ0 : Small (certQ0 K) := by
  refine (((((((small_EJ hK).mul_left
    (-(3 * K ^ 2 + 8 * K + 16) / (K ^ 2 * (K + 4) ^ 3))).add
    (small_JJ.mul_left (4 * (K + 2) / (K ^ 2 * (K + 4) ^ 3)))).add
    ((small_EJJ hK).mul_left (-2 * (K + 2) / (K ^ 2 * (K + 4) ^ 3)))).add
    ((small_N hK).mul_left ((K - 4) / (2 * K ^ 2 * (K + 4) ^ 2)))).add
    ((small_A hK).mul_left (-2 / (K ^ 2 * (K + 4) ^ 2)))).add
    ((small_N_div hK).mul_left ((K + 16) / (6 * K ^ 2 * (K + 4))))).add
    ((((((((small_NJ_one hK).mul_left ((5 * K + 8) / (2 * K ^ 2 * (K + 4) ^ 3))).add
    ((small_EL hK).mul_left (-(K - 8) / (6 * K ^ 2 * (K + 4) ^ 2)))).add
    ((small_QJ_two hK).mul_left (1 / (K * (K + 4))))).add
    ((small_E_sub hK).mul_left (-1 / (K * (K + 4))))).add
    ((small_QJ_one hK).mul_left (4 / (K * (K + 4))))).add
    ((small_NJ hK).mul_left (-(K + 2) / (K ^ 2 * (K + 4) ^ 2)))).add
    ((small_FJ hK).mul_left (-1 / (K ^ 2 * (K + 4) ^ 2)))) |>.of_eq fun L _ => ?_
  unfold certQ0
  field_simp
  ring

end

end

end QED.FourLoop.DressedLoop.Num.Outer

end
