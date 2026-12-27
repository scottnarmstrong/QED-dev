/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestEdge
public import QED.FourLoop.SetOneC.VertexNestGap
public import QED.FourLoop.SetOneC.Interfaces
public import QED.TwoLoop.JointIntegral

/-!
# The nested form of a vertex from its form at tilted energies

If a polarization has a spectral representation, then its continuation to tilted photon energies is
the spectral one, and the outer loop at tilted energies is the energy-first integral at real
energies. So a vertex in nested form at tilted energies is the one-loop vertex whose photon carries
the polarization. This holds for a polarization of any order.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open Complex (I)
open QED.ChainPilot.Spectral QED.ChainPilot.Dispersion
open QED.ChainProof.RepsIntBB QED.WickModel QED.Integration.ThreeLoop QED.PowerCounting
open QED.TwoLoop

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

/-! ### The strip of tilted energies -/

theorem mem_tiltStrip {s : ℝ} (hs : 0 < s) (x : ℂ) :
    x ∈ tiltStrip s ↔ |x.re - x.im / s| < 1 := by
  constructor
  · rintro ⟨t, b, hb, rfl⟩
    have e : ((1 + (s : ℂ) * I) * t + b).re - ((1 + (s : ℂ) * I) * t + b).im / s = b := by
      simp
      field_simp
      ring
    rwa [e]
  · intro h
    refine ⟨x.im / s, x.re - x.im / s, h, ?_⟩
    apply Complex.ext
    · simp
    · simp
      field_simp

theorem isOpen_tiltStrip {s : ℝ} (hs : 0 < s) : IsOpen (tiltStrip s) := by
  have e : tiltStrip s = {x : ℂ | |x.re - x.im / s| < 1} := Set.ext (mem_tiltStrip hs)
  rw [e]
  exact isOpen_lt (by fun_prop) continuous_const

theorem isPreconnected_tiltStrip (s : ℝ) : IsPreconnected (tiltStrip s) := by
  refine Convex.isPreconnected ?_
  rintro _ ⟨t, b, hb, rfl⟩ _ ⟨t', b', hb', rfl⟩ α β hα hβ hαβ
  refine ⟨α * t + β * t', α * b + β * b', ?_, ?_⟩
  · have h := (convex_ball (0 : ℝ) 1) (x := b) (by simpa using hb) (y := b') (by simpa using hb')
      hα hβ hαβ
    simpa using h
  · simp only [Complex.real_smul]
    push_cast
    ring

/-- **Two continuations to the strip are equal.** -/
theorem Continues.unique {s : ℝ} (hs : 0 < s) {T : Vec → Fin 4 → Fin 4 → ℂ}
    {H H' : ℂ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℂ} (h : Continues s T H) (h' : Continues s T H')
    {x : ℂ} (hx : x ∈ tiltStrip s) (y : Fin 3 → ℝ) (a b : Fin 4) : H x y a b = H' x y a b := by
  have ho := isOpen_tiltStrip hs
  have h0 : (0 : ℂ) ∈ tiltStrip s := ⟨0, 0, by simp, by simp⟩
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((h.holomorphic y a b).analyticOnNhd ho) ((h'.holomorphic y a b).analyticOnNhd ho)
    (isPreconnected_tiltStrip s) h0 ?_ hx
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using Complex.ofReal_ne_zero.2 hr
  refine hr.frequently (Eventually.frequently ?_)
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, |r| < 1 := by
    have := (continuous_abs : Continuous fun r : ℝ => |r|).tendsto 0
    exact this.eventually_lt_const (by simp)
  filter_upwards [nhdsWithin_le_nhds h1] with r hr
  rw [h.real r y a b hr, h'.real r y a b hr]

/-! ### The invariant at tilted energies -/

theorem below_tilt {ε s : ℝ} (hs : 0 < s) (hse : s ≤ ε / 4) {x : ℂ}
    (hx : x ∈ tiltStrip s) (y : Fin 3 → ℝ) : dotC (mk x y) (mk x y) ∈ below ε := by
  obtain ⟨t, b, hb, rfl⟩ := hx
  have h1 : b ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hb]
  change (dotC (mk _ y) (mk _ y)).im < ε
  rw [dotC_mk]
  have e : (-((1 + (s : ℂ) * I) * t + b) ^ 2 + (sq3 y : ℂ)).im = -(2 * (t + b) * (s * t)) := by
    simp [sq]
    ring
  rw [e]
  nlinarith [mul_nonneg hs.le (sq_nonneg (2 * t + b)), mul_le_mul_of_nonneg_left h1 hs.le]

theorem below_rect {ε h : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ rotRect h) (t : ℝ) (y : Fin 3 → ℝ) :
    dotC (mk (z * t) y) (mk (z * t) y) ∈ below ε := by
  change (dotC (mk _ y) (mk _ y)).im < ε
  rw [dotC_mk]
  have e : (-(z * t) ^ 2 + (sq3 y : ℂ)).im = -(2 * z.re * z.im * t ^ 2) := by
    simp [sq]
    ring
  rw [e]
  have h1 : 0 ≤ z.re * z.im * t ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith [hz.1]) hz.2.2.1) (sq_nonneg t)
  linarith

theorem nz_strip {ε s : ℝ} (hs : 0 < s) (hε : 0 < ε) (hse : s ≤ ε / 4) {x : ℂ}
    (hx : x ∈ tiltStrip s) (y : Fin 3 → ℝ) : NZ ε (mk x y) := by
  obtain ⟨t, b, hb, rfl⟩ := hx
  have h1 : b ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hb]
  exact nz_rot hs hε (by nlinarith) y t rfl

theorem differentiableAt_mk (x : ℂ) (y : Fin 3 → ℝ) :
    DifferentiableAt ℂ (fun x : ℂ => mk x y) x :=
  differentiableAt_cons differentiableAt_id (differentiableAt_const _)

variable {P : Params} {ε : ℝ} {n : ℕ} {f g : ℂ → ℂ} {F G : ℝ → ℂ}

/-- **The spectral tensor continues itself** to the strip. -/
theorem continues_gapC (hε : 0 < ε) (hf : Extends ε (2 * n) F f)
    (hg : Extends ε (2 * n - 1) G g) {s : ℝ} (hs : 0 < s) (hse : s ≤ ε / 4)
    {T : Vec → Fin 4 → Fin 4 → ℂ} (hT : ∀ k a b, gapC P ε n f g (cv k) a b = T k a b) :
    Continues s T fun x y => gapC P ε n f g (mk x y) where
  holomorphic y a b x hx := by
    have h := differentiableAt_gapC (P := P) (n := n) hf.diff hg.diff
      (nz_strip hs hε hse hx y) (below_tilt hs hse hx y) a b
    exact (DifferentiableAt.comp (f := fun x : ℂ => mk x y) x h
      (differentiableAt_mk x y)).differentiableWithinAt
  real x y a b _ := by rw [← hT, cv_cons]

/-! ### The rotation of the outer loop -/

section Rotation

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem cv_add_mk (p : Vec) (x : ℂ) (y : Fin 3 → ℝ) :
    cv p + mk x y = mk (x + (p 0 : ℝ)) (y + Fin.tail p) := by
  rw [cv_eq_mk, mk_add, add_comm x, add_comm y]

/-- The bound of the outer loop on the rectangle of tilts, at fixed photon space momentum. -/
theorem exists_loopC_rect (hε : 0 < ε) (hn : 1 ≤ n) (hf : Extends ε (2 * n) F f)
    (hg : Extends ε (2 * n - 1) G g) (p' p : Vec) (μ i j : Fin 4) {h : ℝ} (hh : h ≤ 1)
    (hp' : h * p' 0 ^ 2 ≤ ε / 4) (hp : h * p 0 ^ 2 ≤ ε / 4) (y : Fin 3 → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ rotRect h, ∀ t : ℝ,
      ‖loopC P ε n f g p' p μ i j (mk (z * t) y)‖ ≤ C * (1 + |t|)⁻¹ ^ 6 := by
  obtain ⟨A, hA, ha⟩ := exists_epC_rect P.m ε (p' 0) (y + Fin.tail p') hε hh hp'
  obtain ⟨B, hB, hb⟩ := exists_epC_rect P.m ε (p 0) (y + Fin.tail p) hε hh hp
  set k₁ := kRect 0 (sq3 y + P.mγ ^ 2) ε
  set k₂ := kRect 0 (sq3 y + P.Λ ^ 2) ε
  have hk₁ : 0 < k₁ := kRect_pos (add_nonneg (sq3_nonneg y) (sq_nonneg _)) hε
  have hk₂ : 0 < k₂ := kRect_pos (add_nonneg (sq3_nonneg y) (sq_nonneg _)) hε
  set K := A + B + 2 * k₁ + 2 * k₂ + (3 + ‖y‖)
  have hK : 0 ≤ K := by positivity
  obtain ⟨C, hC, hc⟩ := exists_loopC_le (P := P) hn hf hg p' p μ i j hK
  refine ⟨C, hC, fun z hz t => ?_⟩
  have h00 : h * (0 : ℝ) ^ 2 ≤ ε / 4 := by simp; positivity
  have hX : z * (t : ℂ) = z * t + ((0 : ℝ) : ℂ) := by simp
  have hR : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hy := norm_nonneg y
  have inv (M : ℝ) : ‖(denC M ε (mk (z * t) y))⁻¹‖ ≤
      2 * kRect 0 (sq3 y + M ^ 2) ε * (1 + |t|)⁻¹ ^ 2 := by
    refine (norm_inv_denC_rect hz hε h00 M y t hX).trans ?_
    have hk : 0 < kRect 0 (sq3 y + M ^ 2) ε :=
      kRect_pos (add_nonneg (sq3_nonneg y) (sq_nonneg _)) hε
    have h2 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
      nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]
  refine hc _ (1 + |t|) hR (nz_rect hz hε h00 y t hX) (below_rect hε hz t y) (fun ν => ?_) ?_ ?_
    ?_ ?_
  · refine (norm_mk_le _ y ν).trans ?_
    have h3 : ‖z * (t : ℂ)‖ ≤ 3 * |t| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_le_of_mem_rotRect hz hh) (abs_nonneg t)
    have h4 : 3 + ‖y‖ ≤ K := by
      simp only [K]
      linarith
    have h5 : (3 + ‖y‖) * (1 + |t|) ≤ K * (1 + |t|) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    nlinarith [mul_nonneg hy (abs_nonneg t)]
  · refine (inv P.mγ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [K]
    linarith
  · refine (inv P.Λ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [K]
    linarith
  · rw [cv_add_mk]
    refine (ha z hz t _ rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [K]
    linarith
  · rw [cv_add_mk]
    refine (hb z hz t _ rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [K]
    linarith

/-- The bound of the outer loop at a fixed tilt, uniform in the photon momentum. -/
theorem exists_loopC_rot (hε : 0 < ε) (hn : 1 ≤ n) (hf : Extends ε (2 * n) F f)
    (hg : Extends ε (2 * n - 1) G g) (p' p : Vec) (μ i j : Fin 4) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (hp' : s * p' 0 ^ 2 ≤ ε / 4) (hp : s * p 0 ^ 2 ≤ ε / 4) :
    ∃ C, 0 ≤ C ∧ ∀ (t : ℝ) (y : Fin 3 → ℝ),
      ‖loopC P ε n f g p' p μ i j (mk ((1 + (s : ℂ) * I) * t) y)‖ ≤ C * (sig t y)⁻¹ ^ 6 := by
  obtain ⟨A, hA, ha⟩ := exists_epC_rot P.m ε (p' 0) hs hs1 hε hp'
  obtain ⟨B, hB, hb⟩ := exists_epC_rot P.m ε (p 0) hs hs1 hε hp
  set k := 3 * kRot s 0 ε
  have hk : 0 < k := by
    have := kRot_pos (a := 0) hs hε
    positivity
  set c' := 1 + ‖Fin.tail p'‖
  set c := 1 + ‖Fin.tail p‖
  have hc' : 1 ≤ c' := le_add_of_nonneg_right (norm_nonneg _)
  have hc : 1 ≤ c := le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 0 ≤ A * c' := by positivity
  have hB' : 0 ≤ B * c := by positivity
  set K := A * c' + B * c + k + 2
  have hK : 0 ≤ K := by positivity
  obtain ⟨C, hC, h⟩ := exists_loopC_le (P := P) hn hf hg p' p μ i j hK
  refine ⟨C, hC, fun t y => ?_⟩
  have hz : (1 + (s : ℂ) * I) ∈ rotRect s := one_add_mem_rotRect hs.le le_rfl
  have h00 : s * (0 : ℝ) ^ 2 ≤ ε / 4 := by simp; positivity
  have hX : (1 + (s : ℂ) * I) * (t : ℂ) = (1 + s * I) * t + ((0 : ℝ) : ℂ) := by simp
  have hσ := one_le_sig t y
  have shift (q : Vec) : (1 + |t| + ‖y + Fin.tail q‖)⁻¹ ≤ (1 + ‖Fin.tail q‖) * (sig t y)⁻¹ := by
    have h1 : ‖y‖ ≤ ‖y + Fin.tail q‖ + ‖Fin.tail q‖ := by
      simpa using norm_sub_le (y + Fin.tail q) (Fin.tail q)
    have h2 : 0 < 1 + |t| + ‖y + Fin.tail q‖ := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2 (sig_pos t y)]
    unfold sig
    nlinarith [mul_nonneg (norm_nonneg (Fin.tail q)) (abs_nonneg t),
      mul_nonneg (norm_nonneg (Fin.tail q)) (norm_nonneg (y + Fin.tail q))]
  have inv (M : ℝ) : ‖(denC M ε (mk ((1 + (s : ℂ) * I) * t) y))⁻¹‖ ≤ K * (sig t y)⁻¹ ^ 2 := by
    rw [hX]
    refine (norm_inv_denC_rot' hs hε M y t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [K, k]
    linarith
  have hi : 0 ≤ (sig t y)⁻¹ := inv_nonneg.2 (sig_pos t y).le
  refine h _ (sig t y) hσ (nz_rect hz hε h00 y t hX) (below_rect hε hz t y) (fun ν => ?_)
    (inv _) (inv _) ?_ ?_
  · rw [hX]
    refine (norm_mk_rot_le hs.le hs1 t y ν).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    simp only [K]
    linarith
  · rw [cv_add_mk]
    refine (ha _ t _ rfl).trans ((mul_le_mul_of_nonneg_left (shift p') hA).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hi
    simp only [K]
    linarith
  · rw [cv_add_mk]
    refine (hb _ t _ rfl).trans ((mul_le_mul_of_nonneg_left (shift p) hB).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hi
    simp only [K]
    linarith

theorem differentiableAt_loopC_rect (hε : 0 < ε) (hf : Extends ε (2 * n) F f)
    (hg : Extends ε (2 * n - 1) G g) (p' p : Vec) (μ i j : Fin 4) {h : ℝ}
    (hp' : h * p' 0 ^ 2 ≤ ε / 4) (hp : h * p 0 ^ 2 ≤ ε / 4) {z : ℂ} (hz : z ∈ rotRect h) (t : ℝ)
    (y : Fin 3 → ℝ) : DifferentiableAt ℂ (loopC P ε n f g p' p μ i j) (mk (z * t) y) := by
  have h00 : h * (0 : ℝ) ^ 2 ≤ ε / 4 := by simp; positivity
  refine differentiableAt_loopC hf.diff hg.diff p' p μ i j
    (nz_rect hz hε h00 y t (by simp)) ?_ ?_ (below_rect hε hz t y)
  · rw [cv_add_mk]
    exact nz_rect hz hε hp' _ t rfl
  · rw [cv_add_mk]
    exact nz_rect hz hε hp _ t rfl

/-- **The outer loop is rotated**: its energy-first integral is the integral at tilted energies. -/
theorem outer_rotation (hε : 0 < ε) (hn : 1 ≤ n) (hf : Extends ε (2 * n) F f)
    (hg : Extends ε (2 * n - 1) G g) (p' p : Vec) (μ i j : Fin 4) {h s : ℝ} (hh : h ≤ 1)
    (hs : 0 < s) (hsh : s < h) (hp' : h * p' 0 ^ 2 ≤ ε / 4) (hp : h * p 0 ^ 2 ≤ ε / 4) :
    OneLoop.energyFirstIntegral (fun k => loopC P ε n f g p' p μ i j (cv k)) =
      (1 + (s : ℂ) * I) * ∫ k : Vec,
        loopC P ε n f g p' p μ i j (mk ((1 + (s : ℂ) * I) * k 0) (Fin.tail k)) := by
  set Φ := loopC P ε n f g p' p μ i j
  have h0 : 0 < h := hs.trans hsh
  have hd (v : Fin 1 → Fin 3 → ℝ) (τ : Fin 1 → ℝ) : ∀ z ∈ rotRect h,
      DifferentiableAt ℂ (fun w : CLoops 1 => Φ (w 0)) (tilt z τ v) := fun z hz =>
    DifferentiableAt.comp (f := fun w : CLoops 1 => w 0) (tilt z τ v)
      (differentiableAt_loopC_rect hε hf hg p' p μ i j hp' hp hz (τ 0) (v 0))
      (differentiableAt_apply 0 _)
  have he := volume_preserving_funUnique (Fin 1) Vec
  obtain ⟨C, hC, hc⟩ := exists_loopC_rot (P := P) hε hn hf hg p' p μ i j hs (hsh.le.trans hh)
    ((mul_le_mul_of_nonneg_right hsh.le (sq_nonneg _)).trans hp')
    ((mul_le_mul_of_nonneg_right hsh.le (sq_nonneg _)).trans hp)
  have h1 : Integrable fun τ : Fin 1 → ℝ => ((1 + |τ 0|) ^ 6)⁻¹ :=
    (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable
      (integrable_inv_one_add_abs_pow (k := 6) (by norm_num))
  have h4 : Integrable fun ℓ : Fin 1 → Vec => C * jb 6 (ℓ 0) :=
    (he.integrable_comp_of_integrable (integrable_jb (k := 6) (by norm_num))).const_mul C
  have hr : Rotates (L := 1) s fun ℓ => Φ (cv (ℓ 0)) := by
    refine jef_of_rot (fun w : CLoops 1 => Φ (w 0)) h0 hs hsh hd h1 (fun v => ?_) h4 fun ℓ => ?_
    · obtain ⟨K, -, hk⟩ := exists_loopC_rect (P := P) hε hn hf hg p' p μ i j hh hp' hp (v 0)
      refine ⟨K, fun z hz τ => ?_⟩
      rw [← inv_pow]
      exact hk z hz (τ 0)
    · refine (hc (ℓ 0 0) (Fin.tail (ℓ 0))).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have := inv_sig_pow_le (ℓ 0 0) (Fin.tail (ℓ 0)) 6
      rwa [Fin.cons_self_tail] at this
  have hv := (eval hr hs (G := fun w : CLoops 1 => Φ (w 0)) (fun _ => rfl) fun v τ z hz =>
    hd v τ z ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hsh.le⟩).2
  rw [jointEnergyFirstIntegral_one_eq fun k => Φ (cv k), pow_one] at hv
  rw [hv]
  congr 1
  exact he.integral_comp' fun k : Vec => Φ (mk ((1 + (s : ℂ) * I) * k 0) (Fin.tail k))

end Rotation

/-! ### The meeting theorem -/

/-- **The tilted outer loop is the one-loop vertex** whose photon carries the polarization, for
every small tilt and every continuation of a polarization with a spectral representation. -/
theorem tiltedLoop_eq_vertex (hn : 1 ≤ n) {T : Current} (hT : HasSpectrum P n T) (hε : 0 < ε)
    (h1 : ε ≤ 1) (p' p : Vec) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ H, Continues s (T ε) H → ∀ μ i j,
      (1 / I) * tiltedLoop P ε p' p μ i j s H =
        ChainPilot.Dispersion.vertex P (dressed P T) p' p ε μ i j := by
  obtain ⟨U, hU⟩ := hT
  obtain ⟨f, hf⟩ := exists_extends U.metric hε h1
  obtain ⟨g, hg⟩ := exists_extends U.longitudinal hε h1
  have hr (k : Vec) (a b : Fin 4) : gapC P ε n f g (cv k) a b = T ε k a b := by
    rw [gapC_cv U hf.real hg.real, hU ε hε h1]
  set r := 1 + p' 0 ^ 2 + p 0 ^ 2
  have hr0 : 0 < r := by positivity
  set h := min 1 (ε / (4 * r))
  have h0 : 0 < h := lt_min one_pos (by positivity)
  have key (a : ℝ) (ha : a ^ 2 ≤ r) : h * a ^ 2 ≤ ε / 4 := by
    refine (mul_le_mul (min_le_right _ _) ha (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have k1 : h ≤ ε / 4 := by
    have := key 1 (by simp only [r]; nlinarith [sq_nonneg (p' 0), sq_nonneg (p 0)])
    simpa using this
  have k2 := key (p' 0) (by simp only [r]; nlinarith [sq_nonneg (p 0)])
  have k3 := key (p 0) (by simp only [r]; nlinarith [sq_nonneg (p' 0)])
  filter_upwards [Ioo_mem_nhdsGT h0] with s hs H hH μ i j
  have hrot := outer_rotation (P := P) hε hn hf hg p' p μ i j (min_le_left _ _) hs.1 hs.2 k2 k3
  have hc := continues_gapC (P := P) hε hf hg hs.1 (hs.2.le.trans k1) (T := T ε) hr
  have e : tiltedLoop P ε p' p μ i j s H = (1 + (s : ℂ) * I) * ∫ k : Vec,
      loopC P ε n f g p' p μ i j (mk ((1 + (s : ℂ) * I) * k 0) (Fin.tail k)) := by
    unfold tiltedLoop loopC
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hH.unique hs.1 hc ⟨k 0, 0, by simp, by simp⟩]
  rw [e, ← hrot]
  simp only [ChainPilot.Dispersion.vertex, Matrix.of_apply]
  congr 2
  funext k
  exact loopC_cv p' p μ i j k (hr k)

/-- **The nested form of a vertex.** If the vertex `Y` is in nested form at tilted energies around a
polarization with a spectral representation of any order, then `Y` is the one-loop vertex whose
photon carries this polarization. -/
theorem TiltedForm.eq_vertex (hn : 1 ≤ n) {T : Current} (hT : HasSpectrum P n T) (hε : 0 < ε)
    (h1 : ε ≤ 1) {p' p : Vec} {Y : OrderNine.Vertex} (h : TiltedForm P ε p' p (T ε) Y) :
    Y = ChainPilot.Dispersion.vertex P (dressed P T) p' p ε := by
  obtain ⟨s, ⟨H, hH, hY⟩, hs⟩ := (h.and (tiltedLoop_eq_vertex hn hT hε h1 p' p)).exists
  funext μ
  ext i j
  exact (hY μ i j).trans (hs H hH μ i j)

/-- The same for all small `ε`, for a vertex and a polarization that depend on `ε`. -/
theorem eventually_eq_vertex (hn : 1 ≤ n) {T : Current} (hT : HasSpectrum P n T) {p' p : Vec}
    {Y : ℝ → OrderNine.Vertex} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), TiltedForm P ε p' p (T ε) (Y ε)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Y ε = ChainPilot.Dispersion.vertex P (dressed P T) p' p ε := by
  filter_upwards [h, Ioc_mem_nhdsGT one_pos] with ε hY hε
  exact hY.eq_vertex hn hT hε.1 hε.2

/-- **The nested form of group I(c)** follows from its form at tilted energies and the spectral
representation of the dressed polarization. -/
theorem nestedVertex_of_tiltedForm (hS : SpectrumStatement)
    (h : ∀ (X : Params) (D : OrderNine.Ct), ChainPilot.KS.Physical X → OrderNine.lower X D →
      ∀ p' p, ChainProof.IsPairQ X.m p' p → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        TiltedForm X ε p' p (dressedPolarization X D ε) (dressedVertex X D p' p ε)) :
    NestedVertexStatement := fun X D hX hD p' p hp =>
  eventually_eq_vertex le_rfl (hS X D hX hD) (h X D hX hD p' p hp)

end

end QED.FourLoop.DressedLoop.Nest

end
