/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWord
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Calculus of primitives through a pole

Linear combinations, words without a vanishing letter, integration by parts across the pole, and
the regularised value at infinity of a function known by its derivative on both sides of the pole.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace QED.Polylog

variable {a κ κ' v v' : ℝ} {f g : ℝ → ℝ} {w : List ℝ}

theorem PVPrim.congr (h : PVPrim a f κ v) (e : ∀ u > 0, u ≠ a → g u = f u) :
    PVPrim a g κ v := by
  obtain ⟨G, ℓ, hd, h0, h1, hl⟩ := h
  exact ⟨G, ℓ, fun u hu hne => by rw [e u hu hne]; exact hd u hu hne, h0, h1, hl⟩

theorem PVPrim.add (h : PVPrim a f κ v) (h' : PVPrim a g κ' v') :
    PVPrim a (fun u => f u + g u) (κ + κ') (v + v') := by
  obtain ⟨G, ℓ, hd, h0, h1, hl⟩ := h
  obtain ⟨G', ℓ', hd', h0', h1', hl'⟩ := h'
  refine ⟨fun u => G u + G' u, ℓ + ℓ', fun u hu hne => (hd u hu hne).add (hd' u hu hne),
    by simpa using h0.add h0', h1.add h1', (hl.add hl').congr fun u => ?_⟩
  ring

theorem PVPrim.const_mul (h : PVPrim a f κ v) (k : ℝ) :
    PVPrim a (fun u => k * f u) (k * κ) (k * v) := by
  obtain ⟨G, ℓ, hd, h0, h1, hl⟩ := h
  refine ⟨fun u => k * G u, k * ℓ, fun u hu hne => (hd u hu hne).const_mul k,
    by simpa using h0.const_mul k, h1.const_mul k, (hl.const_mul k).congr fun u => ?_⟩
  ring

theorem PVPrim.sub (h : PVPrim a f κ v) (h' : PVPrim a g κ' v') :
    PVPrim a (fun u => f u - g u) (κ - κ') (v - v') := by
  have := (h.add (h'.const_mul (-1))).congr (g := fun u => f u - g u) fun u _ _ => by ring
  simpa [sub_eq_add_neg] using this

/-- A word without a vanishing letter. -/
theorem pvPrim_pos (ha : 0 < a) {c : ℝ} (hc : 0 < c) (hw : ∀ r ∈ w, 0 ≤ r) :
    PVPrim a (fun u => (u + c)⁻¹ * mword w u) 0 (mwordInf (c :: w)) := by
  have hw' : ∀ r ∈ c :: w, 0 ≤ r := by simpa [hc.le] using hw
  refine ⟨mword (c :: w), mword (c :: w) a, fun u hu _ => mword_hasDerivAt hw' hu,
    by simpa using mword_reg_zero hw', mword_reg_atTop hw', ?_⟩
  simpa using ((mword_continuousOn hw').continuousAt (Ioi_mem_nhds ha)).tendsto.mono_left
    nhdsWithin_le_nhds

/-- `(x - a) log |x - a| → 0`, with a differentiable factor. -/
theorem pv_sub_mul_log_tendsto {F : ℝ → ℝ} {f' : ℝ} (hF : HasDerivAt F f' a) :
    Tendsto (fun u => (F u - F a) * log |u - a|) (𝓝[≠] a) (𝓝 0) := by
  have h1 : Tendsto (fun u => (F u - F a) / (u - a)) (𝓝[≠] a) (𝓝 f') := by
    refine (hasDerivAt_iff_tendsto_slope.1 hF).congr fun u => ?_
    rw [slope_def_field]
  have h2 : Tendsto (fun u => (u - a) * log (u - a)) (𝓝[≠] a) (𝓝 0) := by
    have h3 := Real.continuous_mul_log.tendsto 0
    rw [zero_mul] at h3
    refine h3.comp ?_
    exact (Continuous.tendsto' (continuous_id.sub continuous_const) a 0 (sub_self a)).mono_left
      nhdsWithin_le_nhds
  have h := h1.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : u - a ≠ 0 := sub_ne_zero.2 hu
  rw [log_abs]
  field_simp

/-- **Integration by parts through the pole.** -/
theorem PVPrim.parts {F M m : ℝ → ℝ} {μ ℓ F₁ M₀ M₁ : ℝ} (ha : 0 < a)
    (hF : ∀ u > 0, HasDerivAt F (f u) u) (hF0 : MwordReg (𝓝[>] 0) F 0)
    (hF1 : MwordReg atTop F F₁) (hM : ∀ u > 0, u ≠ a → HasDerivAt M (m u) u)
    (hM0 : MwordReg (𝓝[>] 0) M M₀) (hM1 : MwordReg atTop M M₁)
    (hl : Tendsto (fun u => M u - μ * log |u - a|) (𝓝[≠] a) (𝓝 ℓ))
    (h : PVPrim a (fun u => F u * m u) κ v) :
    PVPrim a (fun u => f u * M u) (F a * μ - κ) (F₁ * M₁ - v) := by
  obtain ⟨G, k, hd, h0, h1, hk⟩ := h
  refine ⟨fun u => F u * M u - G u, F a * ℓ - k, fun u hu hne => ?_, ?_, (hF1.mul hM1).sub h1,
    ?_⟩
  · refine (((hF u hu).mul (hM u hu hne)).sub (hd u hu hne)).congr_deriv ?_
    ring
  · simpa using (hF0.mul hM0).sub h0
  · have hc : Tendsto F (𝓝[≠] a) (𝓝 (F a)) :=
      (hF a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 := (((hc.mul hl).add ((pv_sub_mul_log_tendsto (hF a ha)).const_mul μ))).sub hk
    rw [mul_zero, add_zero] at h2
    refine h2.congr fun u => ?_
    ring

/-- **Continuation through the pole.** A function with a known derivative on both sides of `a` and
the same logarithm at `a` as the primitive has the expected regularised value at infinity. -/
theorem PVPrim.reg_atTop {M : ℝ → ℝ} {ℓ M₀ : ℝ} (ha : 0 < a) (h : PVPrim a f κ v)
    (hM : ∀ u > 0, u ≠ a → HasDerivAt M (f u) u) (hM0 : MwordReg (𝓝[>] 0) M M₀)
    (hl : Tendsto (fun u => M u - κ * log |u - a|) (𝓝[≠] a) (𝓝 ℓ)) :
    MwordReg atTop M (M₀ + v) := by
  obtain ⟨G, k, hd, h0, h1, hk⟩ := h
  have hD (u : ℝ) (hu : 0 < u) (hne : u ≠ a) : HasDerivAt (fun u => M u - G u) 0 u :=
    ((hM u hu hne).sub (hd u hu hne)).congr_deriv (sub_self _)
  have hlim : Tendsto (fun u => M u - G u) (𝓝[≠] a) (𝓝 (ℓ - k)) :=
    (hl.sub hk).congr fun u => by ring
  have const {s : Set ℝ} (hs : Convex ℝ s) (ho : IsOpen s) (h : ∀ x ∈ s, 0 < x ∧ x ≠ a) {x y : ℝ}
      (hx : x ∈ s) (hy : y ∈ s) : M x - G x = M y - G y :=
    ho.is_const_of_deriv_eq_zero hs.isPreconnected
      (fun z hz => (hD z (h z hz).1 (h z hz).2).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z (h z hz).1 (h z hz).2).deriv) hx hy
  have hL {x : ℝ} (hx : x ∈ Ioo 0 a) : M x - G x = ℓ - k := by
    refine tendsto_nhds_unique (l := 𝓝[<] a) (tendsto_const_nhds.congr' ?_)
      (hlim.mono_left (nhdsLT_le_nhdsNE a))
    filter_upwards [Ioo_mem_nhdsLT ha] with y hy
    exact const (convex_Ioo 0 a) isOpen_Ioo (fun z hz => ⟨hz.1, hz.2.ne⟩) hx hy
  have hR {x : ℝ} (hx : x ∈ Ioi a) : M x - G x = ℓ - k := by
    refine tendsto_nhds_unique (l := 𝓝[>] a) (tendsto_const_nhds.congr' ?_)
      (hlim.mono_left (nhdsGT_le_nhdsNE a))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact const (convex_Ioi a) isOpen_Ioi (fun z hz => ⟨ha.trans hz, ne_of_gt hz⟩) hx hy
  have e : M₀ = ℓ - k := by
    have h2 := (hM0.sub h0).congr (g := fun _ => ℓ - k) (by
      filter_upwards [Ioo_mem_nhdsGT ha] with x hx using hL hx)
    simpa using h2.unique_zero (mwordReg_const _ _)
  rw [e]
  refine ((mwordReg_const atTop (ℓ - k)).add h1).congr ?_
  filter_upwards [Ioi_mem_atTop a] with x hx
  rw [← hR hx]; ring

theorem log_one_sub_div_hasDerivAt (ha : 0 < a) {u : ℝ} (hu : u ≠ a) :
    HasDerivAt (fun u => log (1 - u / a)) (u - a)⁻¹ u := by
  have h0 : 1 - u / a ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq ha.ne']; exact hu
  have h1 : u - a ≠ 0 := sub_ne_zero.2 hu
  refine ((((hasDerivAt_id u).div_const a).const_sub 1).log h0).congr_deriv ?_
  simp only [id]
  rw [show 1 - u / a = -(u - a) / a by field_simp; ring]
  field_simp

/-- **A word times the vanishing logarithm** `log |1 - u / a|`. The residue is `0`. -/
theorem pvPrim_log (ha : 0 < a) {c : ℝ} (hc : 0 < c) (hw : ∀ r ∈ w, 0 < r) :
    PVPrim a (fun u => (u + c)⁻¹ * mword w u * log (1 - u / a)) 0
      (mwordInf (c :: w) * -log a - pvWord a (c :: w)) := by
  have hw' : ∀ r ∈ c :: w, 0 < r := by simpa [hc] using hw
  have hw0 : ∀ r ∈ c :: w, 0 ≤ r := fun r hr => (hw' r hr).le
  have h1 : MwordReg (𝓝[>] 0) (fun u => log (1 - u / a)) 0 := by
    have h := (log_one_sub_div_hasDerivAt ha (u := 0) ha.ne).differentiableAt.hasDerivAt
    simpa using mwordReg_of_hasDerivAt h
  have hlog (u : ℝ) (hu : u ≠ a) : log (1 - u / a) = log |u - a| - log a := by
    have h2 : u - a ≠ 0 := sub_ne_zero.2 hu
    rw [log_abs, ← log_div h2 ha.ne', ← log_neg_eq_log]
    congr 1
    field_simp
    ring
  have h3 : MwordReg atTop (fun u => log (1 - u / a)) (-log a) := by
    have h4 := (log_sub_reg a).sub (mwordReg_const _ (log a))
    rw [zero_sub] at h4
    refine h4.congr ?_
    filter_upwards [eventually_gt_atTop a] with u hu
    rw [hlog u hu.ne', log_abs]
  have h5 : Tendsto (fun u => log (1 - u / a) - 1 * log |u - a|) (𝓝[≠] a) (𝓝 (-log a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hlog u hu]; ring
  have h := PVPrim.parts (F := mword (c :: w)) ha (fun u hu => mword_hasDerivAt hw0 hu)
    (by simpa using mword_reg_zero hw0) (mword_reg_atTop hw0)
    (fun u _ hne => log_one_sub_div_hasDerivAt ha hne) h1 h3 h5
    ((pvPrim_word ha hw').congr fun u _ _ => mul_comm _ _)
  rwa [mul_one, sub_self] at h

end QED.Polylog
