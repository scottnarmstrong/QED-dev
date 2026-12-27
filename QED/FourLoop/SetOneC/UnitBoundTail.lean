/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetAKSKVLog

/-!
# Decay in one variable that survives one derivative and an integral

Functions `f s u` of `s ≥ 0` and `u > 0`.

* `Smooth f`: `f` is differentiable in `u`, and `f` and `∂f/∂u` are jointly continuous.
* `Tame k f`: moreover `f ≥ 0` and `u |∂f/∂u| ≤ k f`. Products, sums, inverses and `log (1 + f)` of
  such functions are again of this kind (`Tame.mul`, `Tame.add`, `Tame.inv`, `Tame.log`), so a bound
  on `f` gives a bound on `∂f/∂u` with one more power of `1/u`.
* `Tail W f`: `|f| ≤ W u ^ (-3/2)` and `u |∂f/∂u| ≤ 4 W u ^ (-3/2)`, for all `s ≥ 0` and `u > 0`.
* `Tail.integral`: the integral of a family with `Tail (W n)`, `W` integrable, has `Tail (∫ W)`.
* `envelope_*`: the weights `p ^ (-3/4) u ^ (-3/2)` for the denominator `q ≥ r² + p u`, `p = 1 - r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace QED.FourLoop.DressedLoop.UnitBound

noncomputable section

/-- The domain `s ≥ 0`, `u > 0`. -/
def quad : Set (ℝ × ℝ) := Ici 0 ×ˢ Ioi 0

/-- `f s u` is differentiable in `u`, and it and its derivative are jointly continuous. -/
structure Smooth (f : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) quad
  dcont : ContinuousOn (fun p : ℝ × ℝ => deriv (f p.1) p.2) quad
  diff : ∀ s u, 0 ≤ s → 0 < u → DifferentiableAt ℝ (f s) u

/-- `f ≥ 0` and `u |∂f/∂u| ≤ k f`. -/
structure Tame (k : ℝ) (f : ℝ → ℝ → ℝ) : Prop extends Smooth f where
  nonneg : ∀ s u, 0 ≤ s → 0 < u → 0 ≤ f s u
  slope : ∀ s u, 0 ≤ s → 0 < u → u * |deriv (f s) u| ≤ k * f s u

/-- `|f| ≤ W u ^ (-3/2)` and `u |∂f/∂u| ≤ 4 W u ^ (-3/2)`. -/
structure Tail (W : ℝ) (f : ℝ → ℝ → ℝ) : Prop extends Smooth f where
  bound : ∀ s u, 0 ≤ s → 0 < u → |f s u| ≤ W * u ^ (-1 - 1 / 2 : ℝ)
  slope : ∀ s u, 0 ≤ s → 0 < u → u * |deriv (f s) u| ≤ 4 * W * u ^ (-1 - 1 / 2 : ℝ)

variable {f g : ℝ → ℝ → ℝ} {k l W V : ℝ}

/-! ### Smooth functions -/

theorem Smooth.of {f f' : ℝ → ℝ → ℝ} (h : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) quad)
    (h' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) quad)
    (hd : ∀ s u, 0 ≤ s → 0 < u → HasDerivAt (f s) (f' s u) u) : Smooth f where
  cont := h
  dcont := h'.congr fun p hp => (hd p.1 p.2 hp.1 hp.2).deriv
  diff s u hs hu := (hd s u hs hu).differentiableAt

theorem Smooth.has (h : Smooth f) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    HasDerivAt (f s) (deriv (f s) u) u := (h.diff s u hs hu).hasDerivAt

/-- Continuity in `s` at fixed `u`. -/
theorem Smooth.slice (h : Smooth f) {u : ℝ} (hu : 0 < u) : ContinuousOn (fun s => f s u) (Ici 0) :=
  h.cont.comp (f := fun s => (s, u)) (continuousOn_id.prodMk continuousOn_const)
    fun _ hs => ⟨hs, hu⟩

theorem Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth fun s u => f s u + g s u :=
  .of (hf.cont.add hg.cont) (hf.dcont.add hg.dcont) fun _ _ hs hu =>
    (hf.has hs hu).add (hg.has hs hu)

theorem Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth fun s u => f s u * g s u :=
  .of (hf.cont.mul hg.cont) ((hf.dcont.mul hg.cont).add (hf.cont.mul hg.dcont)) fun _ _ hs hu =>
    (hf.has hs hu).mul (hg.has hs hu)

theorem Smooth.inv (hf : Smooth f) (h0 : ∀ s u, 0 ≤ s → 0 < u → f s u ≠ 0) :
    Smooth fun s u => (f s u)⁻¹ :=
  .of (hf.cont.inv₀ fun _ hp => h0 _ _ hp.1 hp.2)
    (hf.dcont.neg.div (hf.cont.pow 2) fun _ hp => pow_ne_zero 2 (h0 _ _ hp.1 hp.2))
    fun _ _ hs hu => (hf.has hs hu).inv (h0 _ _ hs hu)

theorem Smooth.log (hf : Smooth f) (h0 : ∀ s u, 0 ≤ s → 0 < u → f s u ≠ 0) :
    Smooth fun s u => Real.log (f s u) :=
  .of (hf.cont.log fun _ hp => h0 _ _ hp.1 hp.2)
    (hf.dcont.div hf.cont fun _ hp => h0 _ _ hp.1 hp.2)
    fun _ _ hs hu => (hf.has hs hu).log (h0 _ _ hs hu)

theorem Smooth.coef {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) : Smooth fun s _ => c s :=
  .of (f' := fun _ _ => 0) (hc.comp continuousOn_fst fun _ hp => hp.1) continuousOn_const
    fun s u _ _ => hasDerivAt_const u (c s)

theorem Smooth.var : Smooth fun _ u => u :=
  .of (f' := fun _ _ => 1) continuousOn_snd continuousOn_const fun _ u _ _ => hasDerivAt_id' u

/-! ### Tame functions -/

theorem Tame.mono (h : Tame k f) (hk : k ≤ l) : Tame l f where
  toSmooth := h.toSmooth
  nonneg := h.nonneg
  slope s u hs hu := (h.slope s u hs hu).trans
    (mul_le_mul_of_nonneg_right hk (h.nonneg s u hs hu))

theorem Tame.coef {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) (h0 : ∀ s, 0 ≤ s → 0 ≤ c s) :
    Tame 0 fun s _ => c s where
  toSmooth := .coef hc
  nonneg s _ hs _ := h0 s hs
  slope s u _ _ := by simp

theorem Tame.const {c : ℝ} (h0 : 0 ≤ c) : Tame 0 fun _ _ => c :=
  .coef continuousOn_const fun _ _ => h0

theorem Tame.var : Tame 1 fun _ u => u where
  toSmooth := .var
  nonneg _ _ _ hu := hu.le
  slope _ u _ _ := by simp

theorem Tame.add (hf : Tame k f) (hg : Tame k g) : Tame k fun s u => f s u + g s u where
  toSmooth := hf.toSmooth.add hg.toSmooth
  nonneg s u hs hu := add_nonneg (hf.nonneg s u hs hu) (hg.nonneg s u hs hu)
  slope s u hs hu := by
    rw [((hf.has hs hu).fun_add (hg.has hs hu)).deriv]
    have h1 := hf.slope s u hs hu
    have h2 := hg.slope s u hs hu
    have h3 := mul_le_mul_of_nonneg_left (abs_add_le (deriv (f s) u) (deriv (g s) u)) hu.le
    linarith

theorem Tame.mul (hf : Tame k f) (hg : Tame l g) : Tame (k + l) fun s u => f s u * g s u where
  toSmooth := hf.toSmooth.mul hg.toSmooth
  nonneg s u hs hu := mul_nonneg (hf.nonneg s u hs hu) (hg.nonneg s u hs hu)
  slope s u hs hu := by
    have f0 := hf.nonneg s u hs hu
    have g0 := hg.nonneg s u hs hu
    rw [((hf.has hs hu).fun_mul (hg.has hs hu)).deriv]
    have h1 := mul_le_mul_of_nonneg_right (hf.slope s u hs hu) g0
    have h2 := mul_le_mul_of_nonneg_left (hg.slope s u hs hu) f0
    have h3 := mul_le_mul_of_nonneg_left
      (abs_add_le (deriv (f s) u * g s u) (f s u * deriv (g s) u)) hu.le
    rw [abs_mul, abs_mul, abs_of_nonneg f0, abs_of_nonneg g0] at h3
    linarith

theorem Tame.inv (hf : Tame k f) (h0 : ∀ s u, 0 ≤ s → 0 < u → 0 < f s u) :
    Tame k fun s u => (f s u)⁻¹ where
  toSmooth := hf.toSmooth.inv fun s u hs hu => (h0 s u hs hu).ne'
  nonneg s u hs hu := (inv_pos.2 (h0 s u hs hu)).le
  slope s u hs hu := by
    have f0 := h0 s u hs hu
    rw [((hf.has hs hu).fun_inv f0.ne').deriv, abs_div, abs_neg, abs_of_pos (pow_pos f0 2),
      ← mul_div_assoc, div_le_iff₀ (pow_pos f0 2)]
    refine (hf.slope s u hs hu).trans (le_of_eq ?_)
    field_simp

theorem Tame.div (hf : Tame k f) (hg : Tame l g) (h0 : ∀ s u, 0 ≤ s → 0 < u → 0 < g s u) :
    Tame (k + l) fun s u => f s u / g s u := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h0)

theorem Tame.pow (hf : Tame k f) : ∀ n : ℕ, Tame (n * k) fun s u => f s u ^ n
  | 0 => by simpa using Tame.const (c := 1) zero_le_one
  | n + 1 => by
      have := (hf.pow n).mul hf
      simpa only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using this

/-- `log (1 + f)` is tame with the same constant, since `x / (1 + x) ≤ log (1 + x)`. -/
theorem Tame.log (hf : Tame k f) (hk : 0 ≤ k) : Tame k fun s u => Real.log (1 + f s u) := by
  have h1 : Smooth fun s u => 1 + f s u := (Smooth.coef (c := fun _ => 1) continuousOn_const).add
    hf.toSmooth
  have pos : ∀ s u, 0 ≤ s → 0 < u → 0 < 1 + f s u := fun s u hs hu => by
    linarith [hf.nonneg s u hs hu]
  refine ⟨h1.log fun s u hs hu => (pos s u hs hu).ne', fun s u hs hu =>
    Real.log_nonneg (by linarith [hf.nonneg s u hs hu]), fun s u hs hu => ?_⟩
  have f0 := hf.nonneg s u hs hu
  have p0 := pos s u hs hu
  rw [(((hf.has hs hu).const_add 1).log p0.ne').deriv, abs_div, abs_of_pos p0,
    ← mul_div_assoc]
  have h2 : f s u / (1 + f s u) ≤ Real.log (1 + f s u) := by
    have := Real.one_sub_inv_le_log_of_pos p0
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  calc u * |deriv (f s) u| / (1 + f s u) ≤ k * f s u / (1 + f s u) :=
        div_le_div_of_nonneg_right (hf.slope s u hs hu) p0.le
    _ = k * (f s u / (1 + f s u)) := by ring
    _ ≤ _ := by gcongr

/-! ### Tails -/

theorem Tame.tail (hf : Tame k f) (hk : k ≤ 4)
    (h : ∀ s u, 0 ≤ s → 0 < u → f s u ≤ W * u ^ (-1 - 1 / 2 : ℝ)) : Tail W f where
  toSmooth := hf.toSmooth
  bound s u hs hu := by rw [abs_of_nonneg (hf.nonneg s u hs hu)]; exact h s u hs hu
  slope s u hs hu := by
    have := hf.nonneg s u hs hu
    have := h s u hs hu
    have := hf.slope s u hs hu
    nlinarith

theorem Tail.add (hf : Tail W f) (hg : Tail V g) : Tail (W + V) fun s u => f s u + g s u where
  toSmooth := hf.toSmooth.add hg.toSmooth
  bound s u hs hu := by
    have := abs_add_le (f s u) (g s u)
    have := hf.bound s u hs hu
    have := hg.bound s u hs hu
    linarith
  slope s u hs hu := by
    rw [((hf.has hs hu).fun_add (hg.has hs hu)).deriv]
    have h1 := hf.slope s u hs hu
    have h2 := hg.slope s u hs hu
    have h3 := mul_le_mul_of_nonneg_left (abs_add_le (deriv (f s) u) (deriv (g s) u)) hu.le
    linarith

/-- A bounded continuous coefficient that depends on `s` only. -/
theorem Tail.coef (hf : Tail W f) {c : ℝ → ℝ} {K : ℝ} (hc : ContinuousOn c (Ici 0))
    (hK : ∀ s, 0 ≤ s → |c s| ≤ K) : Tail (K * W) fun s u => c s * f s u where
  toSmooth := (Smooth.coef hc).mul hf.toSmooth
  bound s u hs hu := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hK s hs) (hf.bound s u hs hu) (abs_nonneg _) ((abs_nonneg _).trans (hK s hs))
  slope s u hs hu := by
    rw [((hf.has hs hu).const_mul (c s)).deriv, abs_mul]
    have := mul_le_mul (hK s hs) (hf.slope s u hs hu) (by positivity)
      ((abs_nonneg _).trans (hK s hs))
    linarith

theorem Tail.congr (hf : Tail W f) (h : ∀ s u, f s u = g s u) : Tail W g := by
  have : f = g := funext fun s => funext (h s)
  exact this ▸ hf

/-- `u ^ (-3/2)` near `u` is at most `4` times its value. -/
theorem rate_near {u v : ℝ} (hu : 0 < u) (hv : u / 2 < v) :
    v ^ (-1 - 1 / 2 : ℝ) ≤ 4 * u ^ (-1 - 1 / 2 : ℝ) := by
  have h1 : v ^ (-1 - 1 / 2 : ℝ) ≤ (u / 2) ^ (-1 - 1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hv.le (by norm_num)
  have h2 : (2 : ℝ) ^ (1 + 1 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + 1 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have h3 : (u / 2) ^ (-1 - 1 / 2 : ℝ) = 2 ^ (1 + 1 / 2 : ℝ) * u ^ (-1 - 1 / 2 : ℝ) := by
    rw [Real.div_rpow hu.le (by norm_num), div_eq_inv_mul, ← Real.rpow_neg (by norm_num)]
    norm_num
  rw [h3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu.le _))

/-- **An integral of tails is a tail.** -/
theorem Tail.integral {N : Type*} [MeasurableSpace N] {ν : Measure N} {F : N → ℝ → ℝ → ℝ}
    {W : N → ℝ} (hW : Integrable W ν) (hF : ∀ᵐ n ∂ν, Tail (W n) (F n))
    (hm : ∀ s u, 0 ≤ s → 0 < u → AEStronglyMeasurable (fun n => F n s u) ν) :
    Tail (∫ n, W n ∂ν) fun s u => ∫ n, F n s u ∂ν := by
  -- the derivative is measurable in `n`, as a limit of difference quotients
  have hm' : ∀ s u, 0 ≤ s → 0 < u →
      AEStronglyMeasurable (fun n => deriv (F n s) u) ν := by
    intro s u hs hu
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (j : ℕ) n => ((j : ℝ) + 1) * (F n s (u + ((j : ℝ) + 1)⁻¹) - F n s u))
      (fun j => ((hm s _ hs (by positivity)).sub (hm s u hs hu)).const_mul _) ?_
    filter_upwards [hF] with n hn
    have h := (hn.has hs hu).tendsto_slope_zero_right
    have hj : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ?_⟩
      · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · exact mem_Ioi.2 (by positivity)
    refine (h.comp hj).congr fun j => ?_
    simp [smul_eq_mul]
  have hint : ∀ s u, 0 ≤ s → 0 < u → Integrable (fun n => F n s u) ν := fun s u hs hu =>
    (hW.mul_const (u ^ (-1 - 1 / 2 : ℝ))).mono' (hm s u hs hu) (by
      filter_upwards [hF] with n hn using hn.bound s u hs hu)
  -- bounds near a point
  have near : ∀ {s u v}, 0 ≤ s → 0 < u → u / 2 < v → ∀ᵐ n ∂ν,
      |F n s v| ≤ 4 * u ^ (-1 - 1 / 2 : ℝ) * W n ∧
        |deriv (F n s) v| ≤ 32 / u * u ^ (-1 - 1 / 2 : ℝ) * W n := by
    intro s u v hs hu hv
    filter_upwards [hF] with n hn
    have hv0 : 0 < v := by linarith
    have hr := rate_near hu hv
    have hr0 := Real.rpow_pos_of_pos hv0 (-1 - 1 / 2 : ℝ)
    have h1 := hn.bound s v hs hv0
    have h2 := hn.slope s v hs hv0
    have hWn : 0 ≤ W n := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) hr0
      linarith [abs_nonneg (F n s v)]
    have h3 := mul_le_mul_of_nonneg_left hr hWn
    refine ⟨by linarith, ?_⟩
    have h4 : u / 2 * |deriv (F n s) v| ≤ v * |deriv (F n s) v| := by gcongr
    have h5 : u / 2 * |deriv (F n s) v| ≤ 16 * u ^ (-1 - 1 / 2 : ℝ) * W n := by linarith
    calc |deriv (F n s) v| = 2 / u * (u / 2 * |deriv (F n s) v|) := by field_simp
      _ ≤ 2 / u * (16 * u ^ (-1 - 1 / 2 : ℝ) * W n) := by gcongr
      _ = _ := by ring
  have hder : ∀ s u, 0 ≤ s → 0 < u →
      HasDerivAt (fun u => ∫ n, F n s u ∂ν) (∫ n, deriv (F n s) u ∂ν) u := by
    intro s u hs hu
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (u / 2))
      (F := fun u n => F n s u) (F' := fun u n => deriv (F n s) u)
      (bound := fun n => 32 / (u / 2) * (u / 2) ^ (-1 - 1 / 2 : ℝ) * W n)
      (Ioi_mem_nhds (by linarith)) ?_ (hint s u hs hu) (hm' s u hs hu) ?_
      (hW.const_mul _) ?_).2
    · filter_upwards [Ioi_mem_nhds (show u / 2 < u by linarith)] with v hv
      exact hm s v hs (by have := mem_Ioi.1 hv; linarith)
    · filter_upwards [hF] with n hn v hv
      have hv' := mem_Ioi.1 hv
      have hv0 : 0 < v := by linarith
      have hr0 := Real.rpow_pos_of_pos hv0 (-1 - 1 / 2 : ℝ)
      have h1 := hn.bound s v hs hv0
      have h2 := hn.slope s v hs hv0
      have hr := rate_near (show 0 < u / 2 by linarith) (show u / 2 / 2 < v by linarith)
      have hWn : 0 ≤ W n := by
        by_contra h
        have := mul_neg_of_neg_of_pos (not_le.1 h) hr0
        linarith [abs_nonneg (F n s v)]
      have h3 := mul_le_mul_of_nonneg_left hr hWn
      have h4 : u / 2 * |deriv (F n s) v| ≤ v * |deriv (F n s) v| := by gcongr
      have h6 : 0 ≤ (u / 2) ^ (-1 - 1 / 2 : ℝ) * W n := by positivity
      rw [Real.norm_eq_abs]
      calc |deriv (F n s) v| = 1 / (u / 2) * (u / 2 * |deriv (F n s) v|) := by field_simp
        _ ≤ 1 / (u / 2) * (32 * ((u / 2) ^ (-1 - 1 / 2 : ℝ) * W n)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · filter_upwards [hF] with n hn v hv
      exact hn.has hs (by have := mem_Ioi.1 hv; linarith)
  -- joint continuity by domination on `u > u₀ / 2`
  have hc : ∀ (G : N → ℝ → ℝ → ℝ) (c : ℝ → ℝ),
      (∀ s u, 0 ≤ s → 0 < u → AEStronglyMeasurable (fun n => G n s u) ν) →
      (∀ᵐ n ∂ν, ContinuousOn (fun p : ℝ × ℝ => G n p.1 p.2) quad) →
      (∀ s u v, 0 ≤ s → 0 < u → u / 2 < v → ∀ᵐ n ∂ν, |G n s v| ≤ c u * W n) →
      ContinuousOn (fun p : ℝ × ℝ => ∫ n, G n p.1 p.2 ∂ν) quad := by
    intro G c h1 h2 h3 p hp
    have hp2 : 0 < p.2 := hp.2
    have e : ∀ᶠ q : ℝ × ℝ in 𝓝[quad] p, q ∈ quad ∧ p.2 / 2 < q.2 := by
      refine (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds ?_)
      exact (isOpen_lt continuous_const continuous_snd).mem_nhds
        (show p.2 / 2 < p.2 by linarith)
    refine continuousWithinAt_of_dominated (bound := fun n => c p.2 * W n) ?_ ?_
      (hW.const_mul _) ?_
    · filter_upwards [e] with q hq using h1 _ _ hq.1.1 hq.1.2
    · filter_upwards [e] with q hq using h3 _ _ _ hq.1.1 hp2 hq.2
    · filter_upwards [h2] with n hn using hn p hp
  refine ⟨.of (hc F _ hm (hF.mono fun n hn => hn.cont) fun s u v hs hu hv =>
      (near hs hu hv).mono fun n hn => hn.1)
    (hc (fun n s u => deriv (F n s) u) _ hm' (hF.mono fun n hn => hn.dcont) fun s u v hs hu hv =>
      (near hs hu hv).mono fun n hn => hn.2) hder, fun s u hs hu => ?_, fun s u hs hu => ?_⟩
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hW.mul_const (u ^ (-1 - 1 / 2 : ℝ))) ?_).trans_eq
      (integral_mul_const _ _)
    filter_upwards [hF] with n hn using hn.bound s u hs hu
  · rw [(hder s u hs hu).deriv]
    have h : |∫ n, deriv (F n s) u ∂ν| ≤ ∫ n, W n * (4 / u * u ^ (-1 - 1 / 2 : ℝ)) ∂ν := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hW.mul_const _) ?_
      filter_upwards [hF] with n hn
      have := hn.slope s u hs hu
      rw [Real.norm_eq_abs]
      calc |deriv (F n s) u| = 1 / u * (u * |deriv (F n s) u|) := by field_simp
        _ ≤ 1 / u * (4 * W n * u ^ (-1 - 1 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    rw [integral_mul_const] at h
    calc u * |∫ n, deriv (F n s) u ∂ν|
        ≤ u * ((∫ n, W n ∂ν) * (4 / u * u ^ (-1 - 1 / 2 : ℝ))) := by gcongr
      _ = _ := by field_simp

/-! ### The weights -/

/-- The weight `p ^ (-3/4)` at `p = 1 - r`. -/
def edge (r : ℝ) : ℝ := (1 - r) ^ (-(3 / 4) : ℝ)

theorem edge_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < edge r :=
  Real.rpow_pos_of_pos (by linarith [hr.2]) _

theorem integrableOn_edge : IntegrableOn edge (Ioo 0 1) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := (h.comp_sub_left 1).symm
  simp only [sub_zero, sub_self] at h2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h2
  exact h2

variable {r u q : ℝ}

/-- `r p (q / (r p)) ^ (1/4) / q² ≤ p ^ (-3/4) u ^ (-3/2)` when `q ≥ r² + p u`. -/
theorem envelope_log (hr : r ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (hq : r ^ 2 + (1 - r) * u ≤ q) :
    r * (1 - r) / q ^ 2 * (q / (r * (1 - r))) ^ (1 / 4 : ℝ) ≤
      edge r * u ^ (-1 - 1 / 2 : ℝ) := by
  obtain ⟨h0, h1⟩ := hr
  have hp : 0 < 1 - r := by linarith
  have hpu : 0 < (1 - r) * u := by positivity
  have hq0 : 0 < q := by nlinarith [sq_nonneg r]
  have e1 : r * (1 - r) / q ^ 2 * (q / (r * (1 - r))) ^ (1 / 4 : ℝ) =
      (r * (1 - r)) ^ (3 / 4 : ℝ) * q ^ (-(7 / 4) : ℝ) := by
    have hrp : 0 < r * (1 - r) := by positivity
    rw [Real.div_rpow hq0.le hrp.le,
      show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hrp, Real.rpow_one,
      show (-(7 / 4) : ℝ) = 1 / 4 - (2 : ℕ) by norm_num, Real.rpow_sub hq0, Real.rpow_natCast]
    field_simp
  have e2 : q ^ (-(7 / 4) : ℝ) ≤
      ((1 - r) * u) ^ (-1 - 1 / 2 : ℝ) * (r ^ 2) ^ (-(1 / 4) : ℝ) := by
    rw [show (-(7 / 4) : ℝ) = (-1 - 1 / 2) + (-(1 / 4)) by norm_num, Real.rpow_add hq0]
    have hr2 : 0 < r ^ 2 := by positivity
    gcongr ?_ * ?_
    · exact Real.rpow_le_rpow_of_nonpos hpu (by linarith) (by norm_num)
    · exact Real.rpow_le_rpow_of_nonpos hr2 (by linarith) (by norm_num)
  have e3 : (r * (1 - r)) ^ (3 / 4 : ℝ) *
      (((1 - r) * u) ^ (-1 - 1 / 2 : ℝ) * (r ^ 2) ^ (-(1 / 4) : ℝ)) =
      r ^ (1 / 4 : ℝ) * (edge r * u ^ (-1 - 1 / 2 : ℝ)) := by
    rw [Real.mul_rpow h0.le hp.le, Real.mul_rpow hp.le hu.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul h0.le, edge, show (1 / 4 : ℝ) = 3 / 4 + ((2 : ℕ) : ℝ) * -(1 / 4) by norm_num,
      Real.rpow_add h0, show (-(3 / 4) : ℝ) = 3 / 4 + (-1 - 1 / 2) by norm_num, Real.rpow_add hp]
    norm_num
    ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans ?_
  rw [e3]
  have : 0 < edge r := edge_pos ⟨h0, h1⟩
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one h0.le h1.le (by norm_num))

/-- `√(p u) r ≤ q`, in the form `r / q ≤ p ^ (-3/4) √u⁻¹`. -/
theorem envelope_half (hr : r ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (hq : r ^ 2 + (1 - r) * u ≤ q) :
    r / q ≤ (1 - r) ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ) := by
  obtain ⟨h0, h1⟩ := hr
  have hp : 0 < 1 - r := by linarith
  have hpu : 0 < (1 - r) * u := by positivity
  have hq0 : 0 < q := by nlinarith [sq_nonneg r]
  rw [← Real.mul_rpow hp.le hu.le, Real.rpow_neg hpu.le, ← Real.sqrt_eq_rpow, ← one_div,
    div_le_div_iff₀ hq0 (Real.sqrt_pos.2 hpu)]
  have := Real.sq_sqrt hpu.le
  nlinarith [sq_nonneg (r - √((1 - r) * u)), Real.sqrt_nonneg ((1 - r) * u)]

theorem edge_half (hr : r ∈ Ioo (0 : ℝ) 1) : (1 - r) ^ (-(1 / 2) : ℝ) ≤ edge r :=
  Real.rpow_le_rpow_of_exponent_ge (by linarith [hr.2]) (by linarith [hr.1]) (by norm_num)

theorem rate_split (hu : 0 < u) : u ^ (-1 - 1 / 2 : ℝ) = u ^ (-(1 / 2) : ℝ) / u := by
  rw [show (-1 - 1 / 2 : ℝ) = -(1 / 2) - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one]

/-- `r p / q² ≤ p ^ (-3/4) u ^ (-3/2)`. -/
theorem envelope_sq (hr : r ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (hq : r ^ 2 + (1 - r) * u ≤ q) :
    r * (1 - r) / q ^ 2 ≤ edge r * u ^ (-1 - 1 / 2 : ℝ) := by
  have h := envelope_half hr hu hq
  have h' := edge_half hr
  obtain ⟨h0, h1⟩ := hr
  have hp : 0 < 1 - r := by linarith
  have hq0 : 0 < q := by nlinarith [sq_nonneg r, mul_pos hp hu]
  have h2 : (1 - r) / q ≤ 1 / u := by
    rw [div_le_div_iff₀ hq0 hu]; nlinarith [sq_nonneg r]
  have hu' := Real.rpow_pos_of_pos hu (-(1 / 2) : ℝ)
  calc r * (1 - r) / q ^ 2 = r / q * ((1 - r) / q) := by field_simp
    _ ≤ (1 - r) ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ) * (1 / u) := by gcongr
    _ ≤ edge r * u ^ (-(1 / 2) : ℝ) * (1 / u) := by gcongr
    _ = _ := by rw [rate_split hu]; ring

/-- `r / (u q) ≤ p ^ (-3/4) u ^ (-3/2)`. -/
theorem envelope_lin (hr : r ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (hq : r ^ 2 + (1 - r) * u ≤ q) :
    r / (u * q) ≤ edge r * u ^ (-1 - 1 / 2 : ℝ) := by
  have h := envelope_half hr hu hq
  have h' := edge_half hr
  have hu' := Real.rpow_pos_of_pos hu (-(1 / 2) : ℝ)
  calc r / (u * q) = r / q * (1 / u) := by rw [div_mul_div_comm, mul_one, mul_comm u]
    _ ≤ (1 - r) ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ) * (1 / u) := by gcongr
    _ ≤ edge r * u ^ (-(1 / 2) : ℝ) * (1 / u) := by gcongr
    _ = _ := by rw [rate_split hu]; ring

/-- `log (1 + x) ≤ 4 x ^ (1/4)`. -/
theorem log_le_quarter {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ 4 * x ^ (1 / 4 : ℝ) := by
  set y := x ^ (1 / 4 : ℝ) with hy
  have y0 : 0 ≤ y := Real.rpow_nonneg hx _
  have h4 : y ^ 4 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have h : 1 + x ≤ (1 + y) ^ 4 := by
    rw [← h4]
    nlinarith [pow_nonneg y0 2, pow_nonneg y0 3]
  calc Real.log (1 + x) ≤ Real.log ((1 + y) ^ 4) := Real.log_le_log (by linarith) h
    _ = 4 * Real.log (1 + y) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * y := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
        linarith

end

end QED.FourLoop.DressedLoop.UnitBound

end
