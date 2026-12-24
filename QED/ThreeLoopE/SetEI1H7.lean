/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BValues
public import QED.ThreeLoopE.SetEI1Pair2
public import QED.ThreeLoopE.SetEI1Pair5
public import QED.ThreeLoopE.SetEI1Pair6
public import QED.ThreeLoopE.SetEI1ChartFubini
public import QED.ThreeLoopE.SetEI1TabWB1
public import QED.ThreeLoopE.SetEI1H2
public import QED.ThreeLoopE.SetEI1Terms

/-!
# The assembly of `I1H7`

`I1H7Term F v`: for almost every `(p, q)` and `u`, the term `F` of `J₃` has the value `v h D k u`
(finite part in `t`, principal value at the pole of `δ`). The parameters `h, D, k` are the chart
parameters `i1BTri p q`.

* `i1J3GroupRest_eq_sum`: the density of side B is the sum of the 29 terms of `i1J3_terms`.
* `i1H7_sum`: `I1H7` for `u p q` times the sum of the 29 values. The term `T(12,13;6)` is a
  hypothesis, the others are put in.
* `i1H7_of_open`: `I1H7 i1TabWB1`. One more hypothesis is the identity of this sum with the
  table.

The whole density has a finite part in `t` by the fibre split (`h2_fibre_split`), so the principal
values of the single terms at the pole of `δ` add up to it.
-/

@[expose] public section

open Set Filter Real Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopE

/-! ### The terms -/

/-- The term `T(P,Q;i)` with the pole `δ`. -/
noncomputable def i1BTD (P Q i : Fin 14) (y : Fin 8 → ℝ) : ℝ :=
  y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) * (i1J3T y P Q i / i1J3Beta y ^ 2)

/-- The term `T(P,Q;i)` without the pole `δ`. -/
noncomputable def i1BTR (P Q i : Fin 14) (y : Fin 8 → ℝ) : ℝ :=
  y 2 * (i1J3Alpha y + i1J3Beta y) / (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y P Q i

/-- The weight-one term `N(P;i)` of the row `r`. -/
noncomputable def i1BTN (r : Fin 4) (P i : Fin 14) (y : Fin 8 → ℝ) : ℝ := i1J3D y r * i1J3N y P i

/-- The sum of the 29 terms, with the signs of `i1J3_terms`. -/
noncomputable def i1BSum29 (y : Fin 8 → ℝ) : ℝ :=
  -i1BTD 10 12 2 y + i1BTD 11 13 4 y + -i1BTD 12 13 6 y + i1BTD 11 10 1 y + -i1BTD 12 10 3 y +
    i1BTD 12 13 7 y + -i1BTD 11 13 5 y +
  i1BTR 8 12 2 y + i1BTR 8 11 4 y + -i1BTR 8 12 6 y + -i1BTR 11 9 1 y + i1BTR 12 9 3 y +
    i1BTR 11 9 5 y + -i1BTR 12 9 7 y +
  i1BTN 0 8 6 y + -i1BTN 0 8 2 y + -i1BTN 0 8 4 y +
    i1BTN 1 9 1 y + i1BTN 1 9 7 y + -i1BTN 1 9 3 y + -i1BTN 1 9 5 y +
    i1BTN 2 12 2 y + i1BTN 2 12 7 y + -i1BTN 2 12 3 y + -i1BTN 2 12 6 y +
    i1BTN 3 13 4 y + i1BTN 3 13 7 y + -i1BTN 3 13 5 y + -i1BTN 3 13 6 y

/-- **The density of side B in the chart is the sum of the 29 terms.** -/
theorem i1J3GroupRest_eq_sum {p q t u : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (hu : 0 < u)
    (hb : p - u * q ≠ 0) (hd : t * (u - p * q) - q * (1 + p) ≠ 0) :
    i1J3GroupRest (i1UChart p q t u) = i1BSum29 (i1UChart p q t u) := by
  set y := i1UChart p q t u with hy
  have y0 : 0 < y 0 := by simp only [hy, i1UChart, Matrix.cons_val]; positivity
  have y1 : 0 < y 1 := by simp only [hy, i1UChart, Matrix.cons_val]; positivity
  have y2 : 0 < y 2 := by simp [hy, i1UChart]
  have y3 : 0 < y 3 := by simpa [hy, i1UChart] using ht
  have y4 : 0 < y 4 := by simp only [hy, i1UChart, Matrix.cons_val]; positivity
  have hα : i1J3Alpha y ≠ 0 := by unfold i1J3Alpha; positivity
  have hβ : i1J3Beta y ≠ 0 := by unfold i1J3Beta; positivity
  have hδ : i1J3Alpha y - i1J3Beta y ≠ 0 := by
    have e : i1J3Alpha y - i1J3Beta y = (1 + t) * (t * (u - p * q) - q * (1 + p)) := by
      simp only [hy, i1J3Alpha, i1J3Beta, i1UChart, Matrix.cons_val]; ring
    rw [e]; exact mul_ne_zero (by positivity) hd
  have h8 : i1J3Ratio y 8 ≠ 0 := by
    have e : (i1LastAffine y 8).1 = t * (1 + t) * (p - u * q) := by
      simp only [hy, i1LastAffine, i1UChart, Matrix.cons_val]; ring
    refine div_ne_zero (e ▸ mul_ne_zero (by positivity) hb) ?_
    simp only [i1LastAffine, Matrix.cons_val]; positivity
  have h9 : i1J3Ratio y 9 ≠ 0 := by
    simp only [i1J3Ratio, i1LastAffine, Matrix.cons_val]; positivity
  have h10 : i1J3Ratio y 10 ≠ 0 := by
    simp only [i1J3Ratio, i1LastAffine, Matrix.cons_val]; positivity
  have h11 : i1J3Ratio y 11 ≠ 0 := by
    simp only [i1J3Ratio, i1LastAffine, Matrix.cons_val]; positivity
  have h12 : i1J3Ratio y 12 ≠ 0 := by
    simp only [i1J3Ratio, i1LastAffine, Matrix.cons_val]; positivity
  have h13 : i1J3Ratio y 13 ≠ 0 := by
    simp only [i1J3Ratio, i1LastAffine, Matrix.cons_val]; positivity
  have H := i1J3_terms hα hβ hδ h8 h9 h10 h11 h12 h13
  rw [i1J3_eq_groupZero_add_groupRest, add_assoc, add_assoc, add_right_inj] at H
  rw [H]
  simp only [i1BSum29, i1BTD, i1BTR, i1BTN, i1J3PartD, i1J3PartR, i1J3PartN]
  ring

/-! ### The chart parameters -/

/-- The parameters `(h, D, k)` of the chart that contains `(p, q)`. -/
noncomputable def i1BTri (p q : ℝ) : ℝ × ℝ × ℝ :=
  if q < p then
    let g := i1WB2Par ((1 + p) / (1 + q))
    (q * (1 + g) ^ 2 + 2 * g + 1, -(2 * g + 1), (1 + g) ^ 2)
  else
    let g := i1WB2Par ((1 + q) / (1 + p))
    (p * ((1 + q) / (1 + p)) * g ^ 2, 2 * g + 1, g ^ 2)

theorem i1BPar_sq {r : ℝ} (hr : 1 < r) : 0 < i1WB2Par r ∧
    (1 + i1WB2Par r) ^ 2 = r * i1WB2Par r ^ 2 := by
  have h1 : 0 < √r - 1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by simpa using hr))
  have h2 : √r ^ 2 = r := Real.sq_sqrt (by linarith)
  refine ⟨by unfold i1WB2Par; positivity, ?_⟩
  unfold i1WB2Par
  field_simp
  rw [sub_add_cancel, h2]

/-- In both charts `(h, D, k) = c (p (1 + q), q - p, 1 + p)` with `c > 0`. -/
theorem i1BTri_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    ∃ c > 0, i1BTri p q = (c * (p * (1 + q)), c * (q - p), c * (1 + p)) := by
  unfold i1BTri
  split_ifs with h
  · obtain ⟨h1, h2⟩ := i1BPar_sq (r := (1 + p) / (1 + q))
      ((one_lt_div (by positivity)).2 (by linarith))
    set g := i1WB2Par ((1 + p) / (1 + q))
    have h3 : 2 * g = (1 + p) / (1 + q) * g ^ 2 - g ^ 2 - 1 := by linarith
    refine ⟨g ^ 2 / (1 + q), by positivity, ?_⟩
    simp only [Prod.mk.injEq, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · obtain ⟨h1, h2⟩ := i1BPar_sq (r := (1 + q) / (1 + p))
      ((one_lt_div (by positivity)).2 (by linarith [lt_of_le_of_ne (not_lt.1 h) hne]))
    set g := i1WB2Par ((1 + q) / (1 + p))
    have h3 : 2 * g = (1 + q) / (1 + p) * g ^ 2 - g ^ 2 - 1 := by linarith
    refine ⟨g ^ 2 / (1 + p), by positivity, ?_⟩
    simp only [Prod.mk.injEq, h3]
    refine ⟨by field_simp, by field_simp; ring, by field_simp⟩

/-- The conditions on the parameters under which the values of the terms are proved. -/
structure I1BGen (h D k u : ℝ) : Prop where
  /-- `h` is positive. -/
  hh : 0 < h
  /-- `h + D` is positive. -/
  hH : 0 < h + D
  /-- `D + k` is positive. -/
  hG : 0 < D + k
  /-- `k` is positive. -/
  hk : 0 < k
  /-- The point is not on the diagonal `p = q`. -/
  hD : D ≠ 0
  /-- The numerator of a root of the groups `4` and `6` is not zero. -/
  hN : h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 ≠ 0
  /-- `u` is positive. -/
  hu : 0 < u
  /-- The root of `δ` in `t` is finite. -/
  hd : h * (h + D) - u * (D + k) * k ≠ 0
  /-- `u` is not the pole `p / q`. -/
  hb : u * ((h + D) * (D + k)) - h * k ≠ 0

theorem I1BGen.td_pos {h D k u : ℝ} (G : I1BGen h D k u) : 0 < |lkTd u h D k| := by
  have := G.hh; have := G.hH; have := G.hG; have := G.hk
  exact abs_pos.2 (div_ne_zero (by rw [← add_assoc] at *; positivity) G.hd)

theorem i1B_ae_ne (c : ℝ) : ∀ᵐ x ∂dlogMeasure, x ≠ c :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (Measure.ae_ne volume c))

/-- Almost every `(p, q)` is positive, not on the diagonal, and not on the curve `hN`. -/
theorem i1B_ae_pq : ∀ᵐ x ∂i1fDlog2, 0 < x.1 ∧ 0 < x.2 ∧ x.1 ≠ x.2 ∧
    x.2 ^ 2 + (1 + x.1) * x.2 - x.1 ^ 2 ≠ 0 := by
  have hm : MeasurableSet {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2 ∧ x.1 ≠ x.2 ∧
      x.2 ^ 2 + (1 + x.1) * x.2 - x.1 ^ 2 ≠ 0} := by
    refine (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
          (measurableSet_eq_fun ?_ measurable_const).compl))
    fun_prop
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [ae_dlog_pos] with p hp
  filter_upwards [ae_dlog_pos, i1B_ae_ne p,
    i1B_ae_ne ((√((1 + p) ^ 2 + 4 * p ^ 2) - (1 + p)) / 2)] with q hq h1 h2
  refine ⟨hp, hq, h1.symm, fun h => h2 ?_⟩
  have e : √((1 + p) ^ 2 + 4 * p ^ 2) = 2 * q + (1 + p) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; linarith
  rw [e]; ring

theorem i1B_ae_gen {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : p ≠ q)
    (h2 : q ^ 2 + (1 + p) * q - p ^ 2 ≠ 0) :
    ∃ h D k, i1BTri p q = (h, D, k) ∧ h / (D + k) = p ∧ (h + D) / k = q ∧
      ∀ᵐ u ∂dlogMeasure, I1BGen h D k u := by
  obtain ⟨c, hc, e⟩ := i1BTri_eq hp hq h1
  have e1 : c * (p * (1 + q)) + c * (q - p) = c * (q * (1 + p)) := by ring
  have e2 : c * (q - p) + c * (1 + p) = c * (1 + q) := by ring
  refine ⟨_, _, _, e, by rw [e2]; field_simp, by rw [e1]; field_simp, ?_⟩
  filter_upwards [ae_dlog_pos, i1B_ae_ne (p * q), i1B_ae_ne (p / q)] with u hu h3 h4
  refine ⟨by positivity, by rw [e1]; positivity, by rw [e2]; positivity, by positivity,
    mul_ne_zero hc.ne' (sub_ne_zero.2 h1.symm), fun h => h2 ?_, hu, fun h => h3 ?_, fun h => h4 ?_⟩
  · have : c ^ 3 * ((1 + q) * (1 + p)) * (q ^ 2 + (1 + p) * q - p ^ 2) = 0 := by
      rw [← h]; ring
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · have : c ^ 2 * ((1 + q) * (1 + p)) * (u - p * q) = 0 := by linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  · have : c ^ 2 * ((1 + q) * (1 + p)) * (u * q - p) = 0 := by linear_combination h
    rw [eq_div_iff hq.ne']
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by positivity))

/-! ### The statement for one term -/

/-- **The value of one term**, for almost every `(p, q)` and `u`. The factor `u p q` of the density
is not included. -/
def I1H7Term (F : (Fin 8 → ℝ) → ℝ) (v : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂i1fDlog2, ∀ᵐ u ∂dlogMeasure,
    let c := i1BTri x.1 x.2
    HasPVFP (fun t => t * (t * (1 + t) ^ 2 * F (i1UChart x.1 x.2 t u))) |lkTd u c.1 c.2.1 c.2.2|
      (v c.1 c.2.1 c.2.2 u)

variable {F F' : (Fin 8 → ℝ) → ℝ} {v v' : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- From the theorem on a term at fixed parameters, outside a finite set of `u`. -/
theorem I1H7Term.of_point (Z : ℝ → ℝ → ℝ → Finset ℝ)
    (H : ∀ {h D k u : ℝ}, I1BGen h D k u → u ∉ Z h D k →
      HasPVFP (fun t => t * (t * (1 + t) ^ 2 * F (i1UChart (h / (D + k)) ((h + D) / k) t u)))
        |lkTd u h D k| (v h D k u)) : I1H7Term F v := by
  filter_upwards [i1B_ae_pq] with x ⟨hp, hq, h1, h2⟩
  obtain ⟨h, D, k, e, e1, e2, hg⟩ := i1B_ae_gen hp hq h1 h2
  have hZ : ∀ᵐ u ∂dlogMeasure, u ∉ Z h D k := by
    have h3 : ∀ᵐ u ∂dlogMeasure, ∀ c ∈ Z h D k, u ≠ c :=
      (ae_ball_iff (Z h D k).countable_toSet).2 fun c _ => i1B_ae_ne c
    exact h3.mono fun u hu hm => hu u hm rfl
  filter_upwards [hg, hZ] with u hu hz
  have := H hu hz
  rw [e1, e2] at this
  simpa only [e] using this

theorem I1H7Term.add (h : I1H7Term F v) (h' : I1H7Term F' v') :
    I1H7Term (fun y => F y + F' y) fun h D k u => v h D k u + v' h D k u := by
  filter_upwards [h, h'] with x hx hx'
  filter_upwards [hx, hx'] with u hu hu'
  convert hu.add hu' using 2 with t
  ring

theorem I1H7Term.neg (h : I1H7Term F v) :
    I1H7Term (fun y => -F y) fun h D k u => -v h D k u := by
  filter_upwards [h] with x hx
  filter_upwards [hx] with u hu
  convert hu.const_mul (-1) using 2 with t
  · ring
  · ring

/-! ### The 29 terms -/

theorem i1H7_d2 : I1H7Term (fun y => -i1BTD 10 12 2 y) i1BValG2 :=
  .of_point g2Z fun G hZ => by
    convert g2_value G.hh G.hH G.hG G.hk G.hD G.hu hZ using 2 with t
    simp only [i1BTD]; ring

theorem i1H7_d4 : I1H7Term (i1BTD 11 13 4) i1BValG4 :=
  .of_point g4Z fun G hZ => g4_value G.hh G.hH G.hG G.hk G.hD G.hN G.hu hZ

theorem i1H7_d1 : I1H7Term (i1BTD 11 10 1) i1BValP1 :=
  .of_point p1Z fun G hZ => p1_value G.hh G.hH G.hG G.hk G.hD G.hu hZ

theorem i1H7_d3 : I1H7Term (fun y => -i1BTD 12 10 3 y) i1BValP3 :=
  .of_point (fun _ _ _ => ∅) fun G _ => by
    convert p3_value G.hh G.hH G.hG G.hk G.hD G.hu G.hd using 2 with t
    · simp only [i1BTD]; ring
    · rfl

theorem i1H7_d5 : I1H7Term (fun y => -i1BTD 11 13 5 y) i1BValG5 :=
  .of_point g5Z fun G hZ => by
    convert g5_value G.hh G.hH G.hG G.hk G.hD G.hu hZ using 2 with t
    simp only [i1BTD]; ring

theorem i1H7_d7 : I1H7Term (i1BTD 12 13 7) i1BValG7 :=
  .of_point g7Z fun G hZ => g7_value G.hh G.hH G.hG G.hk G.hD G.hu hZ

theorem i1H7_r2 : I1H7Term (i1BTR 8 12 2) i1BValR8122 :=
  .of_point r8122Z fun G hZ => r8122_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_r4 : I1H7Term (i1BTR 8 11 4) i1BValR8114 :=
  .of_point r8114Z fun G hZ => r8114_value G.hh G.hH G.hG G.hk G.hD G.hN G.hu hZ G.td_pos

theorem i1H7_r1 : I1H7Term (fun y => -i1BTR 11 9 1 y) i1BValR1191 :=
  .of_point r1191Z fun G hZ => r1191_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_r3 : I1H7Term (i1BTR 12 9 3) i1BValR1293 :=
  .of_point r1293Z fun G hZ => r1293_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_r5 : I1H7Term (i1BTR 11 9 5) i1BValR1195 :=
  .of_point r1195Z fun G hZ => r1195_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_r7 : I1H7Term (fun y => -i1BTR 12 9 7 y) i1BValR1297 :=
  .of_point r1297Z fun G hZ => r1297_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.hb G.td_pos

theorem i1H7_n82 : I1H7Term (fun y => -i1BTN 0 8 2 y) i1BValN82 :=
  .of_point n82Z fun G hZ => n82_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_n84 : I1H7Term (fun y => -i1BTN 0 8 4 y) i1BValN84 :=
  .of_point n84Z fun G hZ => n84_value G.hh G.hH G.hG G.hk G.hD G.hN G.hu hZ G.td_pos

theorem i1H7_n9 (j : Fin 3) : I1H7Term (i1BTN 1 9 (![1, 3, 7] j)) (i1BValN9 j) :=
  .of_point (fun _ _ _ => ∅) fun G _ =>
    n9_value G.hh G.hH G.hG G.hk G.hD G.hu (abs_pos.1 G.td_pos) j

theorem i1H7_n95 : I1H7Term (fun y => -i1BTN 1 9 5 y) i1BValN95 :=
  .of_point n95Z fun G hZ => n95_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_n122 : I1H7Term (i1BTN 2 12 2) i1BValN122 :=
  .of_point n122Z fun G hZ => n122_value G.hh G.hH G.hG G.hk G.hu hZ G.td_pos

theorem i1H7_n126 :
    I1H7Term (fun y => -i1BTN 2 12 6 y) fun h D k u => i1BValN126 h D k √(k * (D + k)) u :=
  .of_point (fun h D k => n126Z h D k √(k * (D + k))) fun G hZ => by
    have hp := mul_pos G.hk G.hG
    exact n126_value G.hh G.hH G.hG G.hk (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le) G.hu hZ G.td_pos

theorem i1H7_n127 : I1H7Term (i1BTN 2 12 7) i1BValN127 :=
  .of_point n127Z fun G hZ => n127_value G.hh G.hH G.hG G.hk G.hu hZ G.td_pos

theorem i1H7_n123 : I1H7Term (fun y => -i1BTN 2 12 3 y) i1BValN123 :=
  .of_point n123Z fun G hZ => n123_value G.hh G.hH G.hG G.hk G.hu hZ G.td_pos

theorem i1H7_n134 : I1H7Term (i1BTN 3 13 4) i1BValN134 :=
  .of_point n134Z fun G hZ => n134_value G.hh G.hH G.hG G.hk G.hD G.hN G.hu hZ G.td_pos

theorem i1H7_n137 : I1H7Term (i1BTN 3 13 7) i1BValN137 :=
  .of_point n137Z fun G hZ => n137_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_n135 : I1H7Term (fun y => -i1BTN 3 13 5 y) i1BValN135 :=
  .of_point n135Z fun G hZ => n135_value G.hh G.hH G.hG G.hk G.hD G.hu hZ G.td_pos

theorem i1H7_n86 :
    I1H7Term (i1BTN 0 8 6) fun h D k u => i1BValN86 h D k √(k * (D + k)) u :=
  .of_point (fun h D k => n86Z h D k √(k * (D + k))) fun G hZ => by
    have hp := mul_pos G.hk G.hG
    exact n86_value G.hh G.hH G.hG G.hk (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le) G.hD G.hu hZ
      G.td_pos

theorem i1H7_n136 :
    I1H7Term (fun y => -i1BTN 3 13 6 y) fun h D k u => i1BValN136 h D k √(k * (D + k)) u :=
  .of_point (fun h D k => n136Z h D k √(k * (D + k))) fun G hZ => by
    have hp := mul_pos G.hk G.hG
    exact n136_value G.hh G.hH G.hG G.hk (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le) G.hD G.hu hZ
      G.td_pos

theorem i1H7_r6 :
    I1H7Term (fun y => -i1BTR 8 12 6 y) fun h D k u => i1BValR8126 h D k √(k * (D + k)) u :=
  .of_point (fun h D k => r8126Z h D k √(k * (D + k))) fun G hZ => by
    have hp := mul_pos G.hk G.hG
    exact r8126_value G.hh G.hH G.hG G.hk (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le) G.hD G.hu hZ
      G.td_pos

/-- The value of the term `T(12,13;6)`, with the sign of `i1J3_terms`. -/
noncomputable def i1BValT6 (h D k u : ℝ) : ℝ := i1BValG6 h D k √(k * (D + k)) u

theorem i1H7_d6 : I1H7Term (fun y => -i1BTD 12 13 6 y) i1BValT6 :=
  .of_point (fun h D k => g6Z h D k √(k * (D + k))) fun G hZ => by
    have hp := mul_pos G.hk G.hG
    convert g6_value G.hh G.hH G.hG G.hk (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le) G.hD G.hu hZ
      using 2 with t
    · simp only [i1BTD]; ring
    · rfl

/-! ### The assembly -/

/-- The sum of the 29 values. The argument is the value of `T(12,13;6)`, with its sign. -/
noncomputable def i1BVal29 (d6 : ℝ → ℝ → ℝ → ℝ → ℝ) (h D k u : ℝ) : ℝ :=
  i1BValG2 h D k u + i1BValG4 h D k u + d6 h D k u + i1BValP1 h D k u + i1BValP3 h D k u +
    i1BValG7 h D k u + i1BValG5 h D k u +
  i1BValR8122 h D k u + i1BValR8114 h D k u + i1BValR8126 h D k √(k * (D + k)) u +
    i1BValR1191 h D k u +
    i1BValR1293 h D k u + i1BValR1195 h D k u + i1BValR1297 h D k u +
  i1BValN86 h D k √(k * (D + k)) u + i1BValN82 h D k u + i1BValN84 h D k u +
    i1BValN9 0 h D k u + i1BValN9 2 h D k u + -i1BValN9 1 h D k u + i1BValN95 h D k u +
    i1BValN122 h D k u + i1BValN127 h D k u + i1BValN123 h D k u +
    i1BValN126 h D k √(k * (D + k)) u +
    i1BValN134 h D k u + i1BValN137 h D k u + i1BValN135 h D k u +
    i1BValN136 h D k √(k * (D + k)) u

variable {d6 : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- The value of the sum of the 29 terms, as a principal value at the pole of `δ`. -/
theorem i1H7_terms (hd6 : I1H7Term (fun y => -i1BTD 12 13 6 y) d6) :
    I1H7Term i1BSum29 (i1BVal29 d6) :=
  i1H7_d2.add i1H7_d4 |>.add hd6 |>.add i1H7_d1 |>.add i1H7_d3 |>.add i1H7_d7 |>.add i1H7_d5
    |>.add i1H7_r2 |>.add i1H7_r4 |>.add i1H7_r6 |>.add i1H7_r1 |>.add i1H7_r3 |>.add i1H7_r5
    |>.add i1H7_r7 |>.add i1H7_n86 |>.add i1H7_n82 |>.add i1H7_n84 |>.add (i1H7_n9 0)
    |>.add (i1H7_n9 2) |>.add (i1H7_n9 1).neg |>.add i1H7_n95 |>.add i1H7_n122 |>.add i1H7_n127
    |>.add i1H7_n123 |>.add i1H7_n126 |>.add i1H7_n134 |>.add i1H7_n137 |>.add i1H7_n135
    |>.add i1H7_n136

/-- **From the sum of the terms to the density.** Integrability of the fibre gives a finite part in
`t` of the whole density; it is the principal value of the sum. -/
theorem i1H7_of_term {v : ℝ → ℝ → ℝ → ℝ → ℝ} (hv : I1H7Term i1BSum29 v) :
    I1H7 fun p q u => u * p * q * v (i1BTri p q).1 (i1BTri p q).2.1 (i1BTri p q).2.2 u := by
  filter_upwards [i1H1.2.2, i1B_ae_pq, hv] with x hi ⟨hp, hq, hne, hN⟩ hvx
  obtain ⟨-, -, b, -, hb, -, -⟩ := h2_fibre_split hp hq hi
  obtain ⟨h, D, k, e, -, -, hg⟩ := i1B_ae_gen hp hq hne hN
  filter_upwards [hb, hvx, hg, i1B_ae_ne (x.1 / x.2)] with u hbu hvu hgu hu
  have ha : 0 < |lkTd u (i1BTri x.1 x.2).1 (i1BTri x.1 x.2).2.1 (i1BTri x.1 x.2).2.2| := by
    simpa only [e] using hgu.td_pos
  have hE : (fun t => i1BDensity x.1 x.2 t u) =ᵐ[dlogMeasure] fun t => u * x.1 * x.2 *
      (t * (t * (1 + t) ^ 2 * i1BSum29 (i1UChart x.1 x.2 t u))) := by
    filter_upwards [ae_dlog_pos, i1B_ae_ne (x.2 * (1 + x.1) / (u - x.1 * x.2))] with t ht ht'
    rw [i1BDensity, i1J3GroupRest_eq_sum hp hq ht hgu.hu]
    · ring
    · exact fun h0 => hu ((eq_div_iff hq.ne').2 (by linarith))
    · intro h0
      by_cases h3 : u - x.1 * x.2 = 0
      · have : 0 < x.2 * (1 + x.1) := by positivity
        rw [h3, mul_zero, zero_sub] at h0
        linarith
      · exact ht' ((eq_div_iff h3).2 (by linarith))
  have h4 := i1f_hasPVFP_congr_ae (hvu.const_mul (u * x.1 * x.2)) hE.symm
  exact i1f_hasPVFP_unique (h2_hasPVFP_of_hasFP ha hbu) h4 ▸ hbu

/-- **`I1H7` for the sum of the 29 values.** One term is a hypothesis. -/
theorem i1H7_sum (hd6 : I1H7Term (fun y => -i1BTD 12 13 6 y) d6) :
    I1H7 fun p q u => u * p * q * i1BVal29 d6
      (i1BTri p q).1 (i1BTri p q).2.1 (i1BTri p q).2.2 u :=
  i1H7_of_term (i1H7_terms hd6)

/-- The identity of the sum of the 29 values with the table `i1TabWB1`, almost everywhere. -/
def I1H7Table (v : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂i1fDlog2, ∀ᵐ u ∂dlogMeasure, u * x.1 * x.2 *
    v (i1BTri x.1 x.2).1 (i1BTri x.1 x.2).2.1 (i1BTri x.1 x.2).2.2 u = i1TabWB1 x.1 x.2 u

/-- **`I1H7` for the table `i1TabWB1`**, from the value of `T(12,13;6)` and the identity of the sum
of the values with the table. -/
theorem i1H7_of_open (hd6 : I1H7Term (fun y => -i1BTD 12 13 6 y) d6)
    (hT : I1H7Table (i1BVal29 d6)) : I1H7 i1TabWB1 := by
  filter_upwards [i1H7_sum hd6, hT] with x hx hTx
  filter_upwards [hx, hTx] with u hu hTu
  exact hTu ▸ hu

/-- **`I1H7` for the table `i1TabWB1`**, conditional on the identity of the sum of the 29 values
with the table. All 29 terms are put in. -/
theorem i1H7_of_table (hT : I1H7Table (i1BVal29 i1BValT6)) : I1H7 i1TabWB1 :=
  i1H7_of_open i1H7_d6 hT

end QED.ThreeLoopE

end
