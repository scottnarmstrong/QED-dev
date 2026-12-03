/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLDerivative
import QED.Polylog.ParamHPL
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Deletion formula for a moving-letter word

The parameter derivative is a sum indexed by deletion of one letter.
The coefficient of a deletion is the difference of the logarithmic
derivatives of the two neighboring pole differences. At a repeated
pole the contribution from that difference is zero.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

namespace I6MovingLetter

/-- The share derivative of a pole position. -/
@[expose] noncomputable def velocity (s : ℝ) : I6MovingLetter → ℝ
  | negShare => -1
  | negInvShare => (s ^ 2)⁻¹
  | _ => 0

/-- The logarithmic derivative of the difference of two pole positions. -/
@[expose] noncomputable def pair (s : ℝ) (a b : I6MovingLetter) : ℝ :=
  (a.velocity s - b.velocity s) / (a.location s - b.location s)

/-- The logarithmic derivative of the upper endpoint minus a pole. -/
@[expose] noncomputable def edge (s t : ℝ) (a : I6MovingLetter) : ℝ :=
  -a.velocity s * a.kernel s t

theorem pair_comm (s : ℝ) (a b : I6MovingLetter) : pair s a b = pair s b a := by
  unfold pair
  rw [← neg_sub (b.velocity s) (a.velocity s), ← neg_sub (b.location s) (a.location s),
    neg_div_neg_eq]

private theorem location_inj {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (location s) := by
  have hs0 := hs.1
  have hi : 1 < s⁻¹ := (one_lt_inv₀ hs0).2 hs.2
  intro a b h
  cases a <;> cases b <;> simp only [location] at h <;> first | rfl | linarith [hs.2]

private theorem sub_location_ne {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) : t - a.location s ≠ 0 := by
  have ht0 := ht.1
  cases a with
  | zero => simpa [location] using ht.1.ne'
  | one => exact sub_ne_zero.mpr ht.2.ne
  | negShare => simp only [location, sub_neg_eq_add]; positivity
  | negInvShare => simp only [location, sub_neg_eq_add]; positivity

theorem hasDerivAt_argument_edge {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) : HasDerivAt (fun t => edge s t a) (a.shareDerivative s t) t := by
  unfold edge kernel
  have hd := ((hasDerivAt_inv (sub_location_ne hs ht a)).comp t
    ((hasDerivAt_id' t).sub_const (a.location s))).const_mul (-a.velocity s)
  refine hd.congr_deriv ?_
  cases a <;> simp only [velocity, location, shareDerivative, sub_neg_eq_add, mul_one, neg_zero,
    zero_mul, neg_neg, one_mul]
  have hs0 := hs
  have ht0 := ht.1
  have he : 0 < 1 + s * t := by positivity
  have hh : 0 < t + s⁻¹ := by positivity
  field_simp
  ring

theorem edge_pair_mul {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a b : I6MovingLetter) :
    (edge s t a - pair s a b) * b.kernel s t + a.kernel s t * pair s a b =
      a.kernel s t * edge s t b := by
  by_cases he : a = b
  · subst b
    rw [show pair s a a = 0 by simp [pair], sub_zero, mul_zero, add_zero, mul_comm]
  have ha := sub_location_ne hs.1 ht a
  have hb := sub_location_ne hs.1 ht b
  have hab := sub_ne_zero.mpr (fun h => he (location_inj hs h))
  unfold pair edge kernel
  field_simp
  ring

end I6MovingLetter

/-- Coefficients and shortened words in the deletion formula. -/
@[expose] noncomputable def i6MovingPairTerms (s : ℝ) (p : I6MovingLetter) :
    List I6MovingLetter → List (ℝ × List I6MovingLetter)
  | [] => []
  | a :: w => (p.pair s a - a.pair s (w.headD I6MovingLetter.zero), w) ::
    ((i6MovingPairTerms s a w).map (fun c => (c.1, a :: c.2)))

/-- The value of a finite linear combination of words at a fixed share. -/
@[expose] noncomputable def i6MovingWordSum (s t : ℝ) :
    List (ℝ × List I6MovingLetter) → ℝ
  | [] => 0
  | (c,w) :: ws => c * i6MovingHPL s w t + i6MovingWordSum s t ws

/-- Deletion formula before regularizing the upper endpoint. -/
@[expose] noncomputable def i6MovingTransport (s t : ℝ) :
    List I6MovingLetter → ℝ
  | [] => 0
  | a :: w => i6MovingWordSum s t (i6MovingPairTerms s I6MovingLetter.zero (a :: w)) +
    (a.edge s t - I6MovingLetter.zero.pair s a) * i6MovingHPL s w t

private theorem i6_cons_zerofixed (a : I6MovingLetter) (w : List I6MovingLetter) :
    AllZero ((a :: w).map I6MovingLetter.fixed) ↔
      a = I6MovingLetter.zero ∧ AllZero (w.map I6MovingLetter.fixed) := by
  rw [List.map_cons, allZero_cons]
  cases a <;> simp [I6MovingLetter.fixed]

private theorem i6_head_zero_of_allZero (w : List I6MovingLetter)
    (hw : AllZero (w.map I6MovingLetter.fixed)) :
    w.headD I6MovingLetter.zero = I6MovingLetter.zero := by
  cases w with
  | nil => rfl
  | cons a w => exact (i6_cons_zerofixed a w |>.mp hw).1

private theorem i6_transport_zero_coeff (s : ℝ) (w : List I6MovingLetter)
    (c : ℝ × List I6MovingLetter) (hc : c ∈ i6MovingPairTerms s I6MovingLetter.zero w)
    (hw : AllZero (c.2.map I6MovingLetter.fixed)) : c.1 = 0 := by
  induction w generalizing c with
  | nil => simp [i6MovingPairTerms] at hc
  | cons a w ih =>
    rw [i6MovingPairTerms, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨p,hp,rfl⟩
    · rw [i6_head_zero_of_allZero w hw, I6MovingLetter.pair_comm s I6MovingLetter.zero a]
      exact sub_self _
    · obtain ⟨rfl,h⟩ := (i6_cons_zerofixed a p.2).mp hw
      exact ih p hp h

/-- A moving word with a nonzero letter vanishes at its lower argument endpoint. -/
theorem i6_movingHPL_tendsto_argument_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) (hw : ¬AllZero (w.map I6MovingLetter.fixed)) :
    Tendsto (i6MovingHPL s w) (𝓝[>] 0) (𝓝 0) := by
  have hl := ((tendsto_hpl_zero hw).abs).const_mul (s⁻¹ ^ w.length)
  simp only [abs_zero, mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.norm_eq_abs]
  exact (i6_movingHPL_control hs w).2 t ht

private theorem i6_argument_mul_movingHPL_tendsto_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) :
    Tendsto (fun t => t * i6MovingHPL s w t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := abs_hpl_le_rpow_neg (w.map I6MovingLetter.fixed)
    (δ := 1 / 2) (by norm_num) (b := 1 / 2) (by norm_num)
  let k := s⁻¹ ^ w.length * C
  have hl := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim := hl.const_mul k
  rw [zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
  calc
    _ ≤ t * (s⁻¹ ^ w.length * |hpl (w.map I6MovingLetter.fixed) t|) :=
      mul_le_mul_of_nonneg_left ((i6_movingHPL_control hs w).2 t ht') ht.1.le
    _ ≤ t * (s⁻¹ ^ w.length * (C * t ^ (-(1 / 2) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h t ⟨ht.1, ht.2.le⟩)
        (pow_nonneg (inv_nonneg.mpr hs.1.le) _)) ht.1.le
    _ = k * t ^ (1 / 2 : ℝ) := by
      unfold k
      rw [show t * (s⁻¹ ^ w.length * (C * t ^ (-(1 / 2) : ℝ))) =
        (s⁻¹ ^ w.length * C) * (t ^ (1 : ℝ) * t ^ (-(1 / 2) : ℝ)) by rw [rpow_one]; ring,
        ← rpow_add ht.1]
      norm_num

private theorem i6_edge_comp_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (a : I6MovingLetter) (w : List I6MovingLetter) :
    Tendsto (fun t => (a.edge s t - I6MovingLetter.zero.pair s a) * i6MovingHPL s w t)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = I6MovingLetter.zero
  · subst a
    simp only [I6MovingLetter.edge, I6MovingLetter.velocity, I6MovingLetter.pair, neg_zero,
      zero_mul, sub_self, zero_div]
    exact tendsto_const_nhds
  let e := a.location s
  let v := a.velocity s
  have he : e ≠ 0 := by
    have hs0 := hs.1
    cases a <;> simp_all [e, I6MovingLetter.location, hs0.ne']
  let k (t : ℝ) := -v / (e * (t - e))
  have hk : ContinuousAt k 0 := by
    unfold k
    fun_prop (disch := simp [he])
  have hl := (hk.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul
    (i6_argument_mul_movingHPL_tendsto_zero hs w)
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hn : t - e ≠ 0 := I6MovingLetter.sub_location_ne hs.1 ht a
  have hp : I6MovingLetter.zero.pair s a = v / e := by
    change (0 - v) / (0 - e) = _
    rw [zero_sub, zero_sub, neg_div_neg_eq]
  rw [hp]
  change (-v / (e * (t - e))) * (t * i6MovingHPL s w t) =
    ((-v) * (t - e)⁻¹ - v / e) * i6MovingHPL s w t
  field_simp
  ring

private theorem i6_movingWordSum_tendsto_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ws : List (ℝ × List I6MovingLetter))
    (h : ∀ c ∈ ws, AllZero (c.2.map I6MovingLetter.fixed) → c.1 = 0) :
    Tendsto (fun t => i6MovingWordSum s t ws) (𝓝[>] 0) (𝓝 0) := by
  induction ws with
  | nil => exact tendsto_const_nhds
  | cons c cs ih =>
    have hi := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hc : Tendsto (fun t => c.1 * i6MovingHPL s c.2 t) (𝓝[>] 0) (𝓝 0) := by
      by_cases hw : AllZero (c.2.map I6MovingLetter.fixed)
      · rw [h c List.mem_cons_self hw]
        simp only [zero_mul]
        exact tendsto_const_nhds
      · simpa only [mul_zero] using
          (i6_movingHPL_tendsto_argument_zero hs c.2 hw).const_mul c.1
    simpa only [i6MovingWordSum, add_zero] using hc.add hi

private theorem i6_movingTransport_tendsto_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) :
    Tendsto (fun t => i6MovingTransport s t w) (𝓝[>] 0) (𝓝 0) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    have hh := i6_movingWordSum_tendsto_zero hs
      (i6MovingPairTerms s I6MovingLetter.zero (a :: w)) (i6_transport_zero_coeff s (a :: w))
    simpa only [i6MovingTransport, add_zero] using hh.add (i6_edge_comp_zero hs a w)

private theorem i6_movingWordSum_prepend_deriv {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) (ws : List (ℝ × List I6MovingLetter)) :
    HasDerivAt (fun t => i6MovingWordSum s t (ws.map fun c => (c.1, a :: c.2)))
      (a.kernel s t * i6MovingWordSum s t ws) t := by
  induction ws with
  | nil =>
    simp only [List.map_nil, i6MovingWordSum, mul_zero]
    exact hasDerivAt_const _ _
  | cons c cs ih =>
    obtain ⟨c,w⟩ := c
    simp only [List.map_cons, i6MovingWordSum]
    refine (((i6_movingHPL_hasDerivAt_argument hs ht a w).const_mul c).fun_add ih).congr_deriv ?_
    ring

private theorem i6_movingTransport_deriv {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) (w : List I6MovingLetter) :
    HasDerivAt (fun t => i6MovingTransport s t (a :: w))
      (a.shareDerivative s t * i6MovingHPL s w t +
        a.kernel s t * i6MovingTransport s t w) t := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hE := (a.hasDerivAt_argument_edge hs.1 ht).sub_const
    (I6MovingLetter.zero.pair s a)
  cases w with
  | nil =>
    have h : (fun t => i6MovingTransport s t [a]) =
        fun t => I6MovingLetter.zero.pair s a - a.pair s I6MovingLetter.zero +
          (a.edge s t - I6MovingLetter.zero.pair s a) := by
      funext t
      simp only [i6MovingTransport, i6MovingPairTerms, List.headD_nil, List.map_nil,
        i6MovingWordSum, i6MovingHPL, mul_one, add_zero]
    rw [h]
    simp only [i6MovingHPL, i6MovingTransport, mul_one, mul_zero, add_zero]
    exact hE.const_add _
  | cons b w =>
    let p := I6MovingLetter.zero.pair s a - a.pair s b
    have hP := i6_movingWordSum_prepend_deriv hs' ht a (i6MovingPairTerms s a (b :: w))
    have hH := i6_movingHPL_hasDerivAt_argument hs' ht b w
    have e : (fun t => i6MovingTransport s t (a :: b :: w)) =
        fun t => p * i6MovingHPL s (b :: w) t +
          i6MovingWordSum s t ((i6MovingPairTerms s a (b :: w)).map fun c => (c.1, a :: c.2)) +
          (a.edge s t - I6MovingLetter.zero.pair s a) * i6MovingHPL s (b :: w) t := rfl
    rw [e]
    refine (((hH.const_mul p).fun_add hP).fun_add (hE.fun_mul hH)).congr_deriv ?_
    have he := I6MovingLetter.edge_pair_mul hs ht a b
    unfold p
    simp only [i6MovingTransport, i6MovingPairTerms, i6MovingWordSum]
    linear_combination i6MovingHPL s w t * he

/-- The recursive share derivative agrees with the deletion formula. -/
theorem i6_movingHPLD_eq_transport {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (w : List I6MovingLetter) :
    i6MovingHPLD s w t = i6MovingTransport s t w := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    apply eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
      (D := fun t => a.shareDerivative s t * i6MovingHPL s w t +
        a.kernel s t * i6MovingHPLD s w t)
      (fun z hz => i6_movingHPLD_hasDerivAt_argument hs' hz a w) ?_
      (i6_movingHPLD_tendsto_argument_zero hs' (a :: w))
      (i6_movingTransport_tendsto_zero hs' (a :: w)) ht
    intro x hx
    rw [ih hx]
    exact i6_movingTransport_deriv hs hx a w

end QED.ThreeLoopE
