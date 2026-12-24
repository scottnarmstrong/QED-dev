/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1UStepChart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import QED.Polylog.PVClass

/-!
# The principal value of group zero

`i1U_hasPVFP`: for all `p, q, t > 0` the density `i1UDensity p q t` of group `0` has a finite part
in `dlog u` with symmetric cut at `u = p / q`, and its value `i1UValue` is a combination of words
with positive letters. The relative position of the pole `p / q` and of the removable singularity
`q (p t + p + 1) / t` plays no role.
-/

@[expose] public section

open MeasureTheory Set Filter Real Topology
open QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI dilogKer)

namespace QED.ThreeLoopE

namespace I1UData

variable (d : I1UData) {ε : ℝ}

theorem D_continuous : Continuous D :=
  i1J3_continuous_dilogI.comp (continuous_const.sub continuous_id)

theorem D_exists_deriv {z : ℝ} (h0 : z ≠ 0) : ∃ D', HasDerivAt D D' z := by
  have h : (1 : ℝ) - z ≠ 1 := by simpa using h0
  exact ⟨_, (i1J3_hasDerivAt_dilogI h).comp z ((hasDerivAt_id z).const_sub 1)⟩

/-- `log` and `D` of a ratio, cut at `a`. -/
theorem classE_ratio {a : ℝ} (ha : 0 < a) (hε : 0 < ε) {α β c : ℝ} (hc : 0 < c) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hne : ∀ u > 0, u ≠ a → α * u + β ≠ 0) :
    ClassE (pvCut a ε fun u => log ((α * u + β) / (u + c))) ∧
      ClassE (pvCut a ε fun u => D ((α * u + β) / (u + c))) := by
  have hbc : β / c ≠ 0 := div_ne_zero hβ hc.ne'
  obtain ⟨_, h1⟩ := D_exists_deriv hbc
  obtain ⟨_, h2⟩ := D_exists_deriv hα
  exact ⟨classE_pvCut_ratio ha hε measurable_log hc (fun u hu hu' =>
    continuousAt_log (div_ne_zero (hne u hu hu') (by linarith))) (hasDerivAt_log hbc)
      (hasDerivAt_log hα), classE_pvCut_ratio ha hε D_continuous.measurable hc
        (fun _ _ _ => D_continuous.continuousAt) h1 h2⟩

theorem classE_inv {a : ℝ} (ha : 0 < a) (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ClassE (pvCut a ε fun u => (u + c)⁻¹) := by
  refine (classE_pvCut_ratio (g := fun z => z) ha hε measurable_id (α := 0) (β := 1) hc
    (fun _ _ _ => continuousAt_id) (hasDerivAt_id _) (hasDerivAt_id _)).congr fun u _ => ?_
  unfold pvCut; simp

theorem classE_mul_inv {a : ℝ} (ha : 0 < a) (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ClassE (pvCut a ε fun u => u * (u + c)⁻¹) := by
  refine (classE_pvCut_ratio (g := fun z => z) ha hε measurable_id (α := 1) (β := 0) hc
    (fun _ _ _ => continuousAt_id) (hasDerivAt_id _) (hasDerivAt_id _)).congr fun u _ => ?_
  unfold pvCut; simp [div_eq_mul_inv]

theorem classE_mul {a : ℝ} {f g : ℝ → ℝ} (hf : ClassE (pvCut a ε f))
    (hg : ClassE (pvCut a ε g)) : ClassE (pvCut a ε fun u => f u * g u) :=
  (hf.mul hg).congr fun u _ => (pvCut_mul a ε f g u).symm

theorem classE_add {a : ℝ} {f g : ℝ → ℝ} (hf : ClassE (pvCut a ε f))
    (hg : ClassE (pvCut a ε g)) : ClassE (pvCut a ε fun u => f u + g u) :=
  (hf.add hg).congr fun u _ => (pvCut_add a ε f g u).symm

theorem classE_smul {a : ℝ} {f : ℝ → ℝ} (hf : ClassE (pvCut a ε f)) (k : ℝ) :
    ClassE (pvCut a ε fun u => k * f u) :=
  (hf.const_mul k).congr fun u _ => by unfold pvCut; split_ifs <;> simp

theorem classE_congr {a : ℝ} {f g : ℝ → ℝ} (hf : ClassE (pvCut a ε f))
    (h : ∀ u > 0, u ≠ a → g u = f u) (hε : 0 < ε) (ha : 0 < a) : ClassE (pvCut a ε g) :=
  hf.congr fun u hu => by
    unfold pvCut
    split_ifs with h1
    · rfl
    · refine (h u hu fun e => h1 ?_).symm
      rw [e, div_self ha.ne', log_one, abs_zero]; exact hε.le

theorem classE_pole {a : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ClassE (pvCut a ε fun u => u * (u - a)⁻¹) := by
  have h := classE_pvCut_ratio (g := fun z => z⁻¹) ha hε measurable_inv (α := 1) (β := -a)
    one_pos (fun u hu hne => continuousAt_inv₀ (div_ne_zero (by
      rw [one_mul, ← sub_eq_add_neg]; exact sub_ne_zero.2 hne) (by linarith)))
    (hasDerivAt_inv (by simpa using ha.ne')) (hasDerivAt_inv one_ne_zero)
  refine classE_congr (classE_mul (classE_mul_inv ha hε one_pos) h) (fun u hu _ => ?_) hε ha
  have h1 : u + 1 ≠ 0 := by linarith
  rw [one_mul, inv_div, ← sub_eq_add_neg]
  field_simp

theorem classE_L {a : ℝ} (ha : 0 < a) (hε : 0 < ε) : ClassE (pvCut a ε d.L) := by
  have h1 : ClassE (pvCut a ε fun _ => d.l - log d.c₄) := by
    simpa using classE_pvCut_ratio (g := fun _ => d.l - log d.c₄) ha hε measurable_const (α := 1)
      (β := 1) one_pos (fun u _ _ => continuousAt_const) (hasDerivAt_const _ _)
        (hasDerivAt_const _ _)
  refine classE_congr (classE_add h1 (classE_pvCut_log ha hε d.c₄_pos)) (fun u hu _ => ?_) hε ha
  rw [d.L_eq hu]; ring

theorem num_ne {u : ℝ} (hne : u ≠ d.a) : -d.x * u + d.x * d.a ≠ 0 := by
  rw [show -d.x * u + d.x * d.a = d.x * (d.a - u) by ring]
  exact mul_ne_zero d.x_pos.ne' (sub_ne_zero.2 hne.symm)

theorem classE_Y (hε : 0 < ε) : ClassE (pvCut d.a ε d.Y) := by
  have hx := d.x_pos
  have ha := d.a_pos
  refine classE_congr (classE_ratio ha hε d.c₄_pos (neg_ne_zero.2 hx.ne') (by positivity)
    fun u _ hne => d.num_ne hne).1 (fun u hu hne => ?_) hε ha
  rw [d.Y_eq hu hne, show -d.x * u + d.x * d.a = d.x * (d.a - u) by ring]

theorem classE_D {a α β c : ℝ} (ha : 0 < a) (hε : 0 < ε) (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) :
    ClassE (pvCut a ε fun u => D ((α * u + β) / (u + c))) :=
  (classE_ratio ha hε hc hα.ne' hβ.ne' fun u hu _ => by positivity).2

theorem classE_M (hε : 0 < ε) : ClassE (pvCut d.a ε d.M) := by
  have hx := d.x_pos
  have ha := d.a_pos
  have h1 := classE_ratio ha hε d.c₂_pos (neg_ne_zero.2 hx.ne')
    (by positivity : d.x * d.a ≠ 0) fun u _ hne => d.num_ne hne
  have h2 := classE_ratio ha hε d.c₄_pos (neg_ne_zero.2 hx.ne')
    (by positivity : d.x * d.a ≠ 0) fun u _ hne => d.num_ne hne
  refine classE_congr (classE_add (classE_add (classE_mul (d.classE_L ha hε) h1.1)
    (classE_smul h2.2 (-1))) (classE_D ha hε d.c₄_pos one_pos d.c₂_pos)) (fun u _ _ => ?_) hε ha
  rw [M, show -d.x * u + d.x * d.a = d.x * (d.a - u) by ring, one_mul]; ring

theorem classE_N {a : ℝ} (ha : 0 < a) (hε : 0 < ε) : ClassE (pvCut a ε d.N) := by
  have hk := d.k_pos
  have h2 := d.c₂_pos
  have h3 := d.c₃_pos
  have h1 := classE_ratio ha hε h3 (α := d.k⁻¹) (β := d.k⁻¹ * d.c₂) (by positivity)
    (by positivity) fun u hu _ => by positivity
  refine classE_congr (classE_add (classE_add (classE_mul (d.classE_L ha hε) h1.1)
    (classE_smul (classE_D ha hε d.c₄_pos one_pos h2) (-1)))
      (classE_D ha hε d.c₄_pos hk (by positivity : 0 < d.k * d.c₃))) (fun u _ _ => ?_) hε ha
  rw [N, ← mul_add, ← mul_add, inv_mul_eq_div, div_div, one_mul]; ring

/-- The quotient `N / (u - b)` has no pole. -/
theorem classE_N_div {a : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ClassE (pvCut a ε fun u => u * ((u - d.b)⁻¹ * d.N u)) := by
  have hb := d.b_pos
  -- a measurable version of `N`
  set N' : ℝ → ℝ := fun u => (d.l + (log (u + d.c₄) - log d.c₄)) *
    log ((u + d.c₂) / (d.k * (u + d.c₃))) - D ((u + d.c₂) / (u + d.c₄)) +
      D (d.k * (u + d.c₃) / (u + d.c₄)) with hN'
  have e (u : ℝ) (hu : 0 < u) : N' u = d.N u := by rw [N, d.L_eq hu]
  have hm' : Measurable N' := by
    have hD := D_continuous.measurable
    exact ((measurable_const.add ((measurable_log.comp (by fun_prop)).sub measurable_const)).mul
      (measurable_log.comp (by fun_prop))).sub (hD.comp (by fun_prop)) |>.add
        (hD.comp (by fun_prop))
  set T : ℝ → ℝ := fun u => u * ((u - d.b)⁻¹ * N' u) with hT
  have hTm : Measurable T := measurable_id.mul ((measurable_id.sub_const _).inv.mul hm')
  have hg : ClassE (pvCut d.b 1 T) := by
    refine classE_congr (classE_mul (classE_pole hb one_pos) (d.classE_N hb one_pos))
      (fun u hu _ => ?_) one_pos hb
    rw [hT, ← e u hu]; ring
  have hTb : BddLoc T := by
    refine bddLoc_of_nhds fun u hu => ?_
    have hev : N' =ᶠ[𝓝 u] d.N := by filter_upwards [Ioi_mem_nhds hu] with x hx using e x hx
    have hN := (d.N_hasDerivAt hu).congr_of_eventuallyEq hev
    by_cases h : u = d.b
    · obtain ⟨C, hC⟩ := hN.isBigO_sub.bound
      refine ⟨(|u| + 1) * |C|, ?_⟩
      filter_upwards [hC, Metric.ball_mem_nhds u one_pos] with x hx hx1
      rw [e u hu, h, N_b, sub_zero, ← h, norm_eq_abs, norm_eq_abs] at hx
      have h1 : |x| ≤ |u| + 1 := by
        have h2 : |x - u| < 1 := by simpa [Real.dist_eq] using hx1
        linarith [abs_sub_abs_le_abs_sub x u]
      have h2 : |(x - d.b)⁻¹ * N' x| ≤ |C| := by
        rw [← h, abs_mul, abs_inv]
        rcases eq_or_ne x u with rfl | hne
        · simp
        · have h3 : 0 < |x - u| := abs_pos.2 (sub_ne_zero.2 hne)
          rw [inv_mul_le_iff₀ h3, mul_comm]
          exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h3.le)
      rw [hT, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · have h1 : u - d.b ≠ 0 := sub_ne_zero.2 h
      have hc : ContinuousAt T u := continuousAt_id.mul
        (((continuousAt_id.sub continuousAt_const).inv₀ h1).mul hN.continuousAt)
      exact ⟨|T u| + 1, (hc.abs.eventually_lt continuousAt_const (by linarith)).mono
        fun x hx => le_of_lt hx⟩
  have h1 : ClassE (pvCut a ε T) := by
    refine hg.of_eventuallyEq (pvCut_measurable _ _ hTm) (fun m M hm => ?_)
      ((pvCut_zero ha ε T).trans (pvCut_zero hb 1 T).symm)
        ((pvCut_atTop ha ε T).trans (pvCut_atTop hb 1 T).symm)
    obtain ⟨C, hC⟩ := hTb m M hm
    refine ⟨C, fun u hu => ?_⟩
    unfold pvCut
    split_ifs
    · simpa using (abs_nonneg _).trans (hC u hu)
    · exact hC u hu
  exact classE_congr h1 (fun u hu _ => by
    change _ = u * ((u - d.b)⁻¹ * N' u)
    rw [e u hu]) hε ha

/-- The total derivative of `-M / (u + c)`. -/
theorem pvPrim_exact {c : ℝ} (hc : 0 < c) :
    PVPrim d.a (fun u => ((u + c) ^ 2)⁻¹ * d.M u - (u + c)⁻¹ * d.dM u)
      (-((d.a + c)⁻¹ * d.L d.a)) (d.M 0 / c) := by
  have ha := d.a_pos
  have hi {u : ℝ} (hu : 0 ≤ u) : HasDerivAt (fun u => (u + c)⁻¹) (-((u + c) ^ 2)⁻¹) u := by
    have h : u + c ≠ 0 := by linarith
    refine (((hasDerivAt_id u).add_const c).inv h).congr_deriv ?_
    simp [neg_div]
  obtain ⟨ℓ, hℓ⟩ := d.M_tendsto
  refine ⟨fun u => d.M 0 / c - (u + c)⁻¹ * d.M u, d.M 0 / c - (d.a + c)⁻¹ * ℓ,
    fun u hu hne => ?_, ?_, ?_, ?_⟩
  · refine (((hi hu.le).mul (d.M_hasDerivAt hu hne)).const_sub _).congr_deriv ?_
    ring
  · have h := (mwordReg_const (𝓝[>] 0) (d.M 0 / c)).sub
      ((mwordReg_of_hasDerivAt (hi le_rfl)).mul d.M_reg_zero)
    simpa [div_eq_inv_mul] using h
  · have h1 : MwordReg atTop (fun u : ℝ => (u + c)⁻¹) 0 := by
      refine ⟨0, Polynomial.coeff_zero 0, fun n => ?_⟩
      simp only [Polynomial.eval_zero, sub_zero]
      refine mword_remainder_atTop (A := 1) (δ := 1) one_pos ?_ n
      filter_upwards [eventually_gt_atTop 0] with u hu
      rw [abs_of_pos (by positivity), one_mul, rpow_neg_one]
      exact inv_anti₀ hu (by linarith)
    simpa using (mwordReg_const atTop (d.M 0 / c)).sub (h1.mul d.M_reg_atTop)
  · have h1 := (hi ha.le).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {d.a}ᶜ))
    have h2 := ((h1.mul hℓ).add ((pv_sub_mul_log_tendsto (hi ha.le)).const_mul (d.L d.a))).const_sub
      (d.M 0 / c)
    rw [mul_zero, add_zero] at h2
    refine h2.congr fun u => ?_
    ring

end I1UData

open I1UData

/-- The value of the principal value of group `0`, in words with positive letters. -/
noncomputable def i1UValue (d : I1UData) (p q t : ℝ) : ℝ :=
  p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * (d.valMc p + d.valN) +
    q / (2 * (t + 1) * i1UDen p q t) * d.M 0 -
      q * t / (2 * (t + 1) * i1UDen p q t) * (d.valLa - d.valL d.c₂) -
        p * q / (2 * i1UDen p q t) * d.valY d.c₅ -
          p * (q * t + q + t) / (2 * i1UDen p q t) * d.valLa

/-- **The principal value of group `0`**, for all `p, q, t > 0`. -/
theorem i1U_hasPVFP {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    HasPVFP (i1UDensity p q t) (p / q) (i1UValue (i1UData hp hq ht) p q t) := by
  set d := i1UData hp hq ht with hd
  have ha : 0 < d.a := d.a_pos
  have hb : 0 < d.b := d.b_pos
  have h1 := ((((d.pvPrim_M hp).const_mul (p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2))).add
    ((d.pvPrim_exact hp).const_mul (p * q / (2 * (t + 1) * i1UDen p q t)))).sub
      ((d.pvPrim_La.sub (d.pvPrim_L d.c₂_pos ha)).const_mul
        (q * t / (2 * (t + 1) * i1UDen p q t)))).sub
          ((d.pvPrim_Y d.c₅_pos).const_mul (p * q / (2 * i1UDen p q t))) |>.sub
            (d.pvPrim_La.const_mul (p * (q * t + q + t) / (2 * i1UDen p q t)))
  have h2 := d.pvPrim_N.const_mul (p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2))
  rw [mul_zero] at h2
  have key := hasPVFP_of_prims (φ := i1UDensity p q t) ha hb h1 h2
    (fun u hu hna hnb => i1UDensity_eq hp hq ht hu hna hnb) fun ε hε => ?_
  · have e : p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * d.valMc p +
        p * q / (2 * (t + 1) * i1UDen p q t) * (d.M 0 / p) -
          q * t / (2 * (t + 1) * i1UDen p q t) * (d.valLa - d.valL d.c₂) -
            p * q / (2 * i1UDen p q t) * d.valY d.c₅ -
              p * (q * t + q + t) / (2 * i1UDen p q t) * d.valLa +
                p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * d.valN = i1UValue d p q t := by
      rw [i1UValue]
      field_simp
      ring
    rwa [e] at key
  · -- the cut function has a finite part
    have cL := d.classE_L ha hε
    have cM := d.classE_M hε
    have cY := d.classE_Y hε
    have cp := classE_pole ha hε
    have cdM := classE_add (classE_add (classE_mul cp cL) (classE_smul (classE_mul
      (classE_mul_inv ha hε d.c₂_pos) cL) (-1))) (classE_mul (classE_mul_inv ha hε d.c₅_pos) cY)
    have hE := classE_add (classE_add (classE_add (classE_add (classE_add (classE_add
      (classE_smul (classE_mul (classE_mul_inv ha hε hp) cM)
        (p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2)))
      (classE_smul (classE_mul (classE_mul (classE_mul_inv ha hε hp) (classE_inv ha hε hp)) cM)
        (p * q / (2 * (t + 1) * i1UDen p q t))))
      (classE_smul (classE_mul (classE_inv ha hε hp) cdM)
        (-(p * q / (2 * (t + 1) * i1UDen p q t)))))
      (classE_smul (classE_add (classE_mul cp cL) (classE_smul (classE_mul
        (classE_mul_inv ha hε d.c₂_pos) cL) (-1))) (-(q * t / (2 * (t + 1) * i1UDen p q t)))))
      (classE_smul (classE_mul (classE_mul_inv ha hε d.c₅_pos) cY)
        (-(p * q / (2 * i1UDen p q t)))))
      (classE_smul (classE_mul cp cL) (-(p * (q * t + q + t) / (2 * i1UDen p q t)))))
      (classE_smul (d.classE_N_div ha hε) (p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2)))
    obtain ⟨c, P, Q, hi, hv⟩ := hE.fpable
    have hae : ∀ᵐ u ∂dlogMeasure, 0 < u ∧ u ≠ d.b := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (Measure.ae_ne volume d.b)] with u h1 h2 using ⟨h1, h2⟩
    refine ⟨_, P, Q, hi.congr ?_, rfl⟩
    filter_upwards [hae] with u ⟨hu, hub⟩
    congr 1
    unfold pvCut
    split_ifs with h
    · rfl
    · have hna : u ≠ d.a := by
        rintro rfl
        rw [div_self ha.ne', log_one, abs_zero] at h
        exact h hε.le
      rw [i1UDensity_eq hp hq ht hu hna hub, ← hd, i1UF₁, i1UF₂, I1UData.dM, ← inv_pow]
      ring

end QED.ThreeLoopE
