/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDiagBase
public import QED.FourLoop.SetTwoB.TwinSpaceFlowValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The averages at equal squares

The averages with one common line converge absolutely at `s = t` and are continuous there. The
average of `1/C²` does not converge absolutely. A rotation of the fixed direction gives, for
`s ≠ t`, the average of `1/C²` as an average with an integrable bound, where `r = (k + l)²`:
`⟨1/C²⟩ = ⟨2/(r (r + 4)) - 1/((r + 4) C)⟩`.
The right side is continuous at `s = t` and defines the limit. The coefficient of the simple pole
of the differential system at `t = s` vanishes there.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Diag
open RotMean AverageMean
open Large (between)
variable {s t : ℝ}

/-- The square of the sum of the two momenta, in the letters. -/
def sum (x : Letters) : ℂ := x 0 + x 1 + x 2

/-- The integrand which replaces `1/C²`. -/
def lower (x : Letters) : ℂ :=
  2 * (sum x * (sum x + 4))⁻¹ - (sum x + 4)⁻¹ * (lineC x)⁻¹

/-- The function whose derivatives along a rotation of the fixed direction are averaged. -/
def seed (x : Letters) : ℂ := (sum x * (sum x + 4))⁻¹ * (lineC x)⁻¹

/-- The derivative of `seed` in `2 i k.n`. -/
def seedP (x : Letters) : ℂ := -((sum x * (sum x + 4))⁻¹ * (lineC x ^ 2)⁻¹)

/-- The derivative of `seed` in `2 k.l`. -/
def seedQ (x : Letters) : ℂ :=
  -(2 * sum x + 4) * ((sum x * (sum x + 4)) ^ 2)⁻¹ * (lineC x)⁻¹ + seedP x

theorem sum_eq (s t : ℝ) (w : ℝ × ℝ × ℝ) : sum (point s t w) = (total s t w : ℂ) := total_eq s t w

theorem sum_cont (s t : ℝ) : Continuous fun w => sum (point s t w) :=
  ((point_cont s t 0).add (point_cont s t 1)).add (point_cont s t 2)

theorem total_off (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) : 0 < total s t w := by
  rw [← total_re]; exact lineC_pos hs ht h w

theorem four_ne {r : ℝ} (hr : 0 < r) : (r : ℂ) + 4 ≠ 0 := by
  have : r + 4 ≠ 0 := by positivity
  exact_mod_cast this

theorem product_ne {r : ℝ} (hr : 0 < r) : (r : ℂ) * (r + 4) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (four_ne hr)

theorem seed_chain (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : Chain s t seed seedP seedQ := by
  have hC := lineC_ne hs ht h
  have hr (w : ℝ × ℝ × ℝ) : sum (point s t w) * (sum (point s t w) + 4) ≠ 0 := by
    rw [sum_eq]; exact product_ne (total_off hs ht h w)
  have cr := sum_cont s t
  have cq := cr.mul (cr.add (continuous_const : Continuous fun _ => (4 : ℂ)))
  have cC := lineC_cont s t
  have ci := cC.inv₀ hC
  have cP : Continuous fun w => seedP (point s t w) :=
    ((cq.inv₀ hr).mul ((cC.pow 2).inv₀ fun w => pow_ne_zero 2 (hC w))).neg
  have key {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
      (h₁ : f x * (f x + 4) ≠ 0) (h₂ : g x ≠ 0) :
      HasDerivAt (fun y => (f y * (f y + 4))⁻¹ * (g y)⁻¹)
        (-(2 * f x + 4) * ((f x * (f x + 4)) ^ 2)⁻¹ * (g x)⁻¹ * f' -
          (f x * (f x + 4))⁻¹ * (g x ^ 2)⁻¹ * g') x := by
    refine (((hf.fun_mul (hf.add_const 4)).fun_inv h₁).fun_mul (hg.fun_inv h₂)).congr_deriv ?_
    ring
  refine ⟨(cq.inv₀ hr).mul ci, cP, ((((continuous_const.mul cr).add continuous_const).neg.mul
    ((cq.pow 2).inv₀ fun w => pow_ne_zero 2 (hr w))).mul ci).add cP, fun a b c => ?_,
      fun a b c => ?_⟩
  · have h₁ := (inner_first s t a b c).const_add ((s : ℂ) + t)
    refine (key h₁ (lineC_first s t a b c) (hr _) (hC _)).congr_deriv ?_
    simp only [seedP, seedQ, sum, point_zero, point_one]
    ring
  · have h₁ := (inner_last s t a b c).const_add ((s : ℂ) + t)
    refine (key h₁ (lineC_last s t a b c) (hr _) (hC _)).congr_deriv ?_
    simp only [seedP, seedQ, sum, point_zero, point_one]
    ring

/-- **The average of `1/C²` for unequal squares**, as an average with an integrable bound. -/
theorem square_two (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    mean (power 0 0 2) s t = mean lower s t := by
  have b := seed_chain hs ht h
  have p₀ := plane₀ ht b
  have p₁ := plane₁ hs b
  have q₀ := plane₀ hs (seed_chain ht hs h.symm)
  have q₁ := plane₁ ht (seed_chain ht hs h.symm)
  rw [mean_flip] at q₀ q₁
  have fr (x : Letters) : sum (flip x) = sum x := by
    simp only [sum, RotMean.flip, Fin.isValue, Matrix.cons_val]; ring
  have fC (x : Letters) : lineC (flip x) = lineC x := by
    simp only [lineC, RotMean.flip, Fin.isValue, Matrix.cons_val]; ring
  have f₀ (x : Letters) : seed (flip x) = seed x := by simp only [seed, fr, fC]
  have fP (x : Letters) : seedP (flip x) = seedP x := by simp only [seedP, fr, fC]
  have fQ (x : Letters) : seedQ (flip x) = seedQ x := by simp only [seedQ, fP, fr, fC]
  simp only [f₀, fP, fQ] at q₀ q₁
  simp only [RotMean.flip, Fin.isValue, Matrix.cons_val] at q₀ q₁
  have x₀ := point_cont s t 0
  have x₁ := point_cont s t 1
  have x₂ := point_cont s t 2
  have x₃ := point_cont s t 3
  have x₄ := point_cont s t 4
  have c₀ := b.cont
  have cP := b.contP
  have cQ := b.contQ
  have e₁ := mean_add (s := s) (t := t)
    (F := fun x => (2 * x 2 + x 3 * x 4) * seedP x - (x 4 * x 2 - 2 * x 1 * x 3) * seedQ x)
    (G := fun x => (4 * x 0 + x 3 ^ 2) * seedP x - (2 * x 0 * x 4 - x 3 * x 2) * seedQ x +
      3 * x 3 * seed x) (by fun_prop) (by fun_prop)
  have e₂ := mean_add (s := s) (t := t)
    (F := fun x => (2 * x 2 + x 4 * x 3) * seedP x - (x 3 * x 2 - 2 * x 0 * x 4) * seedQ x)
    (G := fun x => (4 * x 1 + x 4 ^ 2) * seedP x - (2 * x 1 * x 3 - x 4 * x 2) * seedQ x +
      3 * x 4 * seed x) (by fun_prop) (by fun_prop)
  have e₃ := mean_add (s := s) (t := t)
    (F := fun x => ((2 * x 2 + x 3 * x 4) * seedP x - (x 4 * x 2 - 2 * x 1 * x 3) * seedQ x) +
      ((4 * x 0 + x 3 ^ 2) * seedP x - (2 * x 0 * x 4 - x 3 * x 2) * seedQ x + 3 * x 3 * seed x))
    (G := fun x => ((2 * x 2 + x 4 * x 3) * seedP x - (x 3 * x 2 - 2 * x 0 * x 4) * seedQ x) +
      ((4 * x 1 + x 4 ^ 2) * seedP x - (2 * x 1 * x 3 - x 4 * x 2) * seedQ x + 3 * x 4 * seed x))
    (by fun_prop) (by fun_prop)
  have cp := power_cont hs ht h 0 0 2
  have e₄ := mean_add (s := s) (t := t) (F := power 0 0 2)
    (G := fun x => (((2 * x 2 + x 3 * x 4) * seedP x -
        (x 4 * x 2 - 2 * x 1 * x 3) * seedQ x) +
      ((4 * x 0 + x 3 ^ 2) * seedP x - (2 * x 0 * x 4 - x 3 * x 2) * seedQ x + 3 * x 3 * seed x)) +
      (((2 * x 2 + x 4 * x 3) * seedP x - (x 3 * x 2 - 2 * x 0 * x 4) * seedQ x) +
      ((4 * x 1 + x 4 ^ 2) * seedP x - (2 * x 1 * x 3 - x 4 * x 2) * seedQ x + 3 * x 4 * seed x)))
    cp (by fun_prop)
  rw [e₃, e₁, e₂, p₀, p₁, q₀, q₁] at e₄
  simp only [add_zero] at e₄
  rw [← e₄]
  refine mean_congr fun w => ?_
  have hr := total_off hs ht h w
  have n₁ : sum (point s t w) ≠ 0 := by
    rw [sum_eq]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  have n₂ : sum (point s t w) + 4 ≠ 0 := by rw [sum_eq]; exact four_ne hr
  have n₃ := lineC_ne hs ht h w
  have eC : lineC (point s t w) = sum (point s t w) + (point s t w 3 + point s t w 4) := by
    simp only [lineC, sum]; ring
  have eP : power 0 0 2 (point s t w) = (lineC (point s t w) ^ 2)⁻¹ := by
    simp [power, zpow_neg]
  have core (r z C : ℂ) (h₁ : r ≠ 0) (h₂ : r + 4 ≠ 0) (h₃ : C ≠ 0) (e : C = r + z) :
      (C ^ 2)⁻¹ + ((4 * r + z ^ 2) * -((r * (r + 4))⁻¹ * (C ^ 2)⁻¹) +
        3 * z * ((r * (r + 4))⁻¹ * C⁻¹)) = 2 * (r * (r + 4))⁻¹ - (r + 4)⁻¹ * C⁻¹ := by
    obtain rfl : z = C - r := by rw [e]; ring
    field_simp
    ring
  rw [eP, lower, ← core _ _ _ n₁ n₂ n₃ eC, seed, seedP]
  simp only [sum]
  ring

theorem lower_mean_cont : ContinuousOn (fun z : ℝ × ℝ => mean lower z.1 z.2) positive := by
  refine mean_cont (fun z hz w hw => ?_) (fun z hz => ?_) fun z hz => ?_
  · have hr := total_pos hz.1 hz.2 hw
    have cr : ContinuousAt (fun z : ℝ × ℝ => sum (point z.1 z.2 w)) z :=
      (((point_left 0 w).add (point_left 1 w)).add (point_left 2 w)).continuousAt
    have n₁ : sum (point z.1 z.2 w) * (sum (point z.1 z.2 w) + 4) ≠ 0 := by
      rw [sum_eq]; exact product_ne hr
    have n₂ : sum (point z.1 z.2 w) + 4 ≠ 0 := by rw [sum_eq]; exact four_ne hr
    exact (((cr.mul (cr.add continuousAt_const)).inv₀ n₁).const_mul 2).sub
      (((cr.add continuousAt_const).inv₀ n₂).mul
        ((lineC_left w).continuousAt.inv₀ (lineC_ne' hz.1 hz.2 hw)))
  · have mr := (sum_cont z.1 z.2).measurable
    exact ((mr.mul (mr.add_const 4)).inv.const_mul 2).sub
      ((mr.add_const 4).inv.mul (lineC_cont z.1 z.2).measurable.inv)
  · obtain ⟨K, -, hn, hp, m, hm, hb⟩ := nearby hz
    refine ⟨m⁻¹, ?_⟩
    filter_upwards [hn] with y hy w _ hg
    refine le_trans ?_ (total_inv (hp hy).1 (hp hy).2 hm (hb y hy) hg)
    have hr := total_pos (hp hy).1 (hp hy).2 hg
    have hc := lineC_inv (hp hy).1 (hp hy).2 hg
    rw [lower, sum_eq]
    generalize total y.1 y.2 w = r at hr hc
    have e₁ : (2 : ℂ) * ((r : ℂ) * (r + 4))⁻¹ = ((2 * (r * (r + 4))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have e₂ : ((r : ℂ) + 4)⁻¹ = (((r + 4)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have h₄ : (r + 4)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h₅ : 0 < r⁻¹ := inv_pos.mpr hr
    refine (norm_sub_le _ _).trans ?_
    rw [e₁, e₂, norm_mul, Complex.norm_real, Complex.norm_real, norm_of_nonneg (by positivity),
      norm_of_nonneg (by positivity), mul_inv]
    have h₆ : (r + 4)⁻¹ * ‖(lineC (point y.1 y.2 w))⁻¹‖ ≤ 4⁻¹ * r⁻¹ :=
      mul_le_mul h₄ hc (norm_nonneg _) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h₄ h₅.le]

/-! ### The limits -/

/-- The average of `1/C²`, continued to equal squares. -/
def second (s t : ℝ) : ℝ := (mean lower s t).re

theorem second_eq (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : average 0 0 2 s t = second s t :=
  congrArg Complex.re (square_two hs ht h)

theorem second_cont : ContinuousOn (fun z : ℝ × ℝ => second z.1 z.2) positive :=
  Complex.continuous_re.comp_continuousOn lower_mean_cont

/-- The averages with one common line are continuous in both squares, also at `s = t`. -/
theorem average_cont (i j : ℤ) :
    ContinuousOn (fun z : ℝ × ℝ => average i j 1 z.1 z.2) positive :=
  Complex.continuous_re.comp_continuousOn (power_mean_cont i j)

/-- A function which is continuous in both squares has locally uniform limits at `t = s`. -/
theorem uniform {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive) :
    TendstoLocallyUniformlyOn (fun d s => f s (s + d)) (fun s => f s s) (𝓝 0) (Ioi 0) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε s hs
  have h₁ : ContinuousAt (fun q : ℝ × ℝ => f q.2 (q.2 + q.1)) (0, s) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.2, q.2 + q.1))
      (g := fun z : ℝ × ℝ => f z.1 z.2) (hf.continuousAt (positive_open.mem_nhds
        ⟨hs, by simpa using hs⟩)) (by fun_prop)
  have h₂ : ContinuousAt (fun q : ℝ × ℝ => f q.2 q.2) (0, s) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.2, q.2))
      (g := fun z : ℝ × ℝ => f z.1 z.2) (hf.continuousAt (positive_open.mem_nhds ⟨hs, hs⟩))
      (by fun_prop)
  have h₃ := (h₂.dist h₁).eventually_lt_const (u := ε) (by simpa using hε)
  rw [nhds_prod_eq] at h₃
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.mp h₃
  exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, hp.mono fun d hd y hy => h hd hy⟩

/-- **The averages with one common line converge as `t → s`**, locally uniformly in `s`. -/
theorem average_limit (i j : ℤ) : TendstoLocallyUniformlyOn
    (fun d s => average i j 1 s (s + d)) (fun s => average i j 1 s s) (𝓝 0) (Ioi 0) :=
  uniform (average_cont i j)

/-- A function which agrees for `s ≠ t` with a continuous one has locally uniform limits. -/
theorem continued {f g : ℝ → ℝ → ℝ} (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) positive)
    (he : ∀ s t, 0 < s → 0 < t → s ≠ t → f s t = g s t) :
    TendstoLocallyUniformlyOn (fun d s => f s (s + d)) (fun s => g s s) (𝓝[>] 0) (Ioi 0) := by
  have h := uniform hg
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε s hs
  obtain ⟨U, hU, hd⟩ := h ε hε s hs
  refine ⟨U ∩ Ioi 0, inter_mem hU self_mem_nhdsWithin, ?_⟩
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d h₁ h₂ y hy
  have h₃ : 0 < d := h₂
  have h₄ : 0 < y := hy.2
  rw [he y (y + d) h₄ (by linarith) (by linarith)]
  exact h₁ y hy.1

/-- **The average of `1/C²` converges as `t → s+`**, locally uniformly in `s`. -/
theorem second_limit : TendstoLocallyUniformlyOn
    (fun d s => average 0 0 2 s (s + d)) (fun s => second s s) (𝓝[>] 0) (Ioi 0) :=
  continued second_cont fun _ _ hs ht h => second_eq hs ht h

/-! ### The coefficient of the simple pole -/

/-- The coefficient of the simple pole of the system in `t` at `t = s`. -/
def pole (s t : ℝ) : ℝ :=
  average 0 0 1 s t + 4 * (s + 1) * second s t + 3 * average 0 (-1) 1 s t - (3 * s + 2) / s

theorem pole_cont : ContinuousOn (fun z : ℝ × ℝ => pole z.1 z.2) positive := by
  have h₁ := average_cont 0 0
  have h₂ := average_cont 0 (-1)
  have h₃ := second_cont
  have h₄ : ContinuousOn (fun z : ℝ × ℝ => (3 * z.1 + 2) / z.1) positive :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (ne_of_gt hz.1)
  unfold pole
  fun_prop

/-- The equation of the average of `1/C` with its simple pole separated. -/
theorem one_flow (hs : 0 < s) (h : s < t) : HasDerivAt (fun t => average 0 0 1 s t)
    (pole s t / ((t - s) * t) + (3 * second s t - (s - 2) / (s * t)) / t) t := by
  have ht := hs.trans h
  have hf := Flow.flow_second hs ht h.ne 0
  have hd := averages.left s t hs ht h.ne
  have he := averages.right s t hs ht h.ne
  have e : average (-1) 0 1 s t = average 0 (-1) 1 s t + (s - t) / t := by
    rw [hd, he, max_eq_right h.le]; ring
  refine HasDerivAt.congr_deriv (f := fun t => average 0 0 1 s t) hf ?_
  rw [Flow.speedOne hs ht, e, second_eq hs ht h.ne, pole]
  have h₁ : s - t ≠ 0 := sub_ne_zero.mpr h.ne
  have h₂ : t - s ≠ 0 := sub_ne_zero.mpr h.ne'
  have e₂ : s - t = -(t - s) := by ring
  rw [e₂]
  field_simp
  ring

/-- **The coefficient of the simple pole vanishes at `t = s`.** -/
theorem pole_zero (hs : 0 < s) : pole s s = 0 := by
  have line {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive) :
      Tendsto (fun t => f s t) (𝓝[>] s) (𝓝 (f s s)) :=
    (ContinuousAt.comp (f := fun t : ℝ => (s, t)) (g := fun z : ℝ × ℝ => f z.1 z.2)
      (hf.continuousAt (positive_open.mem_nhds ⟨hs, hs⟩)) (by fun_prop)).tendsto.mono_left
        nhdsWithin_le_nhds
  have a := line (average_cont 0 0)
  have b := line second_cont
  have c := line pole_cont
  have i : Tendsto (fun t : ℝ => t) (𝓝[>] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have j : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝 0) := by simpa using i.sub_const s
  have r := ((b.const_mul 3).sub ((tendsto_const_nhds (x := s - 2)).div (i.const_mul s)
    (mul_pos hs hs).ne')).div i hs.ne'
  have l : Tendsto (fun t => (1 * average 0 0 1 s t + (t - s) * (pole s t / ((t - s) * t) +
      (3 * second s t - (s - 2) / (s * t)) / t)) / 1) (𝓝[>] s)
        (𝓝 (average 0 0 1 s s + pole s s / s)) := by
    have h₁ := (a.add (c.div i hs.ne')).add (j.mul r)
    rw [zero_mul, add_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    have h₂ : t - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
    have h₃ : t ≠ 0 := (hs.trans h).ne'
    simp only [Pi.div_apply]
    field_simp
    ring
  have k := HasDerivAt.lhopital_zero_nhdsGT (f := fun t => (t - s) * average 0 0 1 s t)
    (g := fun t => t - s) (g' := fun _ => 1)
    (by
      filter_upwards [self_mem_nhdsWithin] with t h
      exact ((hasDerivAt_id t).sub_const s).fun_mul (one_flow hs h))
    (.of_forall fun t => (hasDerivAt_id t).sub_const s) (.of_forall fun _ => one_ne_zero)
    (by simpa using j.mul a) j l
  have k' : Tendsto (fun t => average 0 0 1 s t) (𝓝[>] s)
      (𝓝 (average 0 0 1 s s + pole s s / s)) := by
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt h))
  have e := tendsto_nhds_unique a k'
  have z : pole s s / s = 0 := by linarith
  exact (div_eq_zero_iff.mp z).resolve_right hs.ne'

/-- The limit of the average of `1/C²` at equal squares, in terms of averages which converge. -/
theorem second_value (hs : 0 < s) : second s s =
    ((3 * s + 2) / s - average 0 0 1 s s - 3 * average 0 (-1) 1 s s) / (4 * (s + 1)) := by
  have h := pole_zero hs
  rw [pole] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- The simple pole disappears in the limit, locally uniformly in `s`. -/
theorem pole_limit : TendstoLocallyUniformlyOn
    (fun d s => pole s (s + d)) (fun _ => 0) (𝓝 0) (Ioi 0) :=
  (uniform pole_cont).congr_right fun _ hs => pole_zero hs
/-- An average with one common line, or the continued average of `1/C²`. -/
def joined (n : Fin 7) (s t : ℝ) : ℝ := if n = 1 then second s t else Flow.entry n s t

theorem label_one {n : Fin 7} (h : n ≠ 1) : (Flow.label n).2.2 = 1 := by
  revert h
  fin_cases n <;> simp [Flow.label]

theorem joined_cont (n : Fin 7) :
    ContinuousOn (fun z : ℝ × ℝ => joined n z.1 z.2) positive := by
  by_cases h : n = 1
  · simpa only [joined, h, ite_true] using second_cont
  · simp only [joined, h, ite_false, Flow.entry, label_one h]
    exact average_cont _ _

theorem joined_eq (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (n : Fin 7) :
    Flow.entry n s t = joined n s t := by
  by_cases hn : n = 1
  · subst hn
    simp only [joined, ite_true]
    exact second_eq hs ht h
  · simp only [joined, hn, ite_false]

/-- **The seven averages of the differential system converge as `t → s+`**, locally uniformly in
`s`. The limit is the average itself, except for `1/C²`. -/
theorem entry_limit (n : Fin 7) : TendstoLocallyUniformlyOn
    (fun d s => Flow.entry n s (s + d)) (fun s => joined n s s) (𝓝[>] 0) (Ioi 0) :=
  continued (joined_cont n) fun _ _ hs ht h => joined_eq hs ht h n

/-- The limits are continuous functions of `s`. -/
theorem edge_cont (n : Fin 7) : ContinuousOn (fun s => joined n s s) (Ioi 0) :=
  ContinuousOn.comp (g := fun z : ℝ × ℝ => joined n z.1 z.2) (f := fun s : ℝ => (s, s))
    (joined_cont n) (by fun_prop) fun _ hs => ⟨hs, hs⟩
end Diag
end
end QED.ChainPilot.Twin.Space
end
