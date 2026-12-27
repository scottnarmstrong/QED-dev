/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Contour argument adapted from QED/FourLoop/PowerCounting/FlowContour.lean.
-/
module

public import QED.FourLoop.SetOneC.SpectrumCone

/-!
# Feynman parameters at any loop order

Consider a product of `m + 1` line factors `N i (k i) / (k i ² + M i ² - i ε)` with numerators of
degree `d i ≤ 2`, where the line momenta `k i` are affine in `L` loop momenta. If the power
counting majorant is integrable, then the energy-first loop integral of the product is `m!` times
the integral over the simplex of the energy-first loop integral with the combined denominator
(`feynman`).

The exchange of the integrals is done at rotated energies, where the double integral converges
absolutely (`integrable_joint`). The contour is turned back at each fixed point of the simplex.
-/

@[expose] public section

open Complex MeasureTheory Filter
open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.ChainProof.SetALinkV (nu nu_pos one_le_nu inv_pow_sub_mul one_add_abs_sq_le
  norm_factor_rot norm_factor_rect sq_le_shift dProdC differentiable_denC)
open QED.WickModel QED.PowerCounting QED.GradedProof.X0 QED.TwoLoop
open QED.TwoLoop.Bridge (propDenom)
open QED.TwoLoop.JointIntegralInvariance (joinMomenta)
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex simplexComb
  simplexComb_eq_sum_simplexPoint prod_inv_eq_factorial_mul_integral_simplex)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ}

/-- The contour formula with the rotated integrand displayed. -/
theorem rotate (G : CLoops L → ℂ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hsh : s < h)
    (hd : ∀ v τ, ∀ z ∈ rotRect h, DifferentiableAt ℂ G (tilt z τ v))
    {g : (Fin L → ℝ) → ℝ} (hg : Integrable g)
    (hb : ∀ v, ∃ K, ∀ z ∈ rotRect h, ∀ τ, ‖G (tilt z τ v)‖ ≤ K * g τ)
    {g₄ : Loops L → ℝ} (hg₄ : Integrable g₄) (hb₄ : ∀ ℓ, ‖G (tilted s ℓ)‖ ≤ g₄ ℓ) :
    jointEnergyFirstIntegrable L (fun ℓ => G fun i => cv (ℓ i)) ∧
      jointEnergyFirstIntegral L (fun ℓ => G fun i => cv (ℓ i)) =
        (1 + (s : ℂ) * I) ^ L * ∫ ℓ, G (tilted s ℓ) := by
  have hreal : ∀ (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ),
      (G fun s => cv (Fin.cons (τ s) (v s) : Fin 4 → ℝ)) = G (tilt 1 τ v) := fun τ v => by
    rw [tilt_one]
  have hcont : ∀ z ∈ rotRect h, ∀ v, Continuous fun τ => G (tilt z τ v) := fun z hz v =>
    continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (f := fun τ => tilt z τ v)
      (hd v τ z hz).continuousAt (continuous_tilt_tau z v).continuousAt
  have hrot : ∀ v, ∫ τ, G (tilt 1 τ v) = (1 + s * I) ^ L * ∫ τ, G (tilt (1 + s * I) τ v) := by
    intro v
    obtain ⟨K, hK'⟩ := hb v
    exact integral_eq_rotate (f := fun z' τ => G (tilt z' τ v))
      (fun z' τ r _ => by simp only [tilt_smul]) hh (hg.const_mul K) hK'
      (fun τ z' hz => DifferentiableAt.comp (g := G) (f := fun w => tilt w τ v) z'
        (hd v τ z' hz) (differentiableAt_tilt τ v z'))
      (fun z' hz => (hcont z' hz v).aestronglyMeasurable) hs hsh
  have hz : (1 + (s : ℂ) * I) ∈ rotRect h := one_add_mem_rotRect hs.le hsh.le
  have hK : Integrable fun ℓ : Loops L => G (tilted s ℓ) := by
    refine hg₄.mono' ?_ (Eventually.of_forall hb₄)
    refine (continuous_iff_continuousAt.2 fun ℓ => ContinuousAt.comp (g := G)
      (f := fun ℓ : Loops L => tilted s ℓ) ?_ (continuous_tilt _).continuousAt).aestronglyMeasurable
    exact (hd _ _ _ hz).continuousAt
  have hjoin : ∀ v, (fun τ => G (tilted s (joinMomenta τ v))) =
      fun τ => G (tilt (1 + s * I) τ v) := by
    intro v
    funext τ
    simp [joinMomenta, tilted]
  have ha := join hK
  simp only [hjoin] at ha
  refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
  · simp only [hreal]
    obtain ⟨K, hK'⟩ := hb v
    exact (hg.const_mul K).mono' (hcont 1 (one_mem_rotRect hh.le) v).aestronglyMeasurable
      (Eventually.of_forall fun τ => hK' 1 (one_mem_rotRect hh.le) τ)
  · simp only [hreal, hrot]
    exact ha.1.const_mul _
  · simp only [jointEnergyFirstIntegral, hreal, hrot, integral_const_mul, ha.2]

/-! ### The two integrands -/

variable (Nc : Fin (m + 1) → (Fin 4 → ℂ) → ℂ) (a : Fin (m + 1) → Fin L → ℤ)
  (q : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ) (ε : ℝ)

/-- The combined denominator at a point of the simplex. -/
def combD (x : Fin m → ℝ) (w : CLoops L) : ℂ :=
  ∑ i, (simplexPoint x i : ℂ) * denC (M i) ε (lc (a i) (q i) w)

/-- The product of the line factors. -/
def fullG (w : CLoops L) : ℂ :=
  ∏ i, (Nc i (lc (a i) (q i) w) * (denC (M i) ε (lc (a i) (q i) w))⁻¹)

/-- The numerators over the power of the combined denominator. -/
def combG (x : Fin m → ℝ) (w : CLoops L) : ℂ :=
  (∏ i, Nc i (lc (a i) (q i) w)) * (combD a q M ε x w ^ (m + 1))⁻¹

theorem fullG_eq (w : CLoops L) :
    fullG Nc a q M ε w = lineG Nc a q (fun i => [M i]) ε 1 w := by
  simp [fullG, lineG, dProdC]

/-- The factor of a line with one mass. -/
theorem line_real (N : Fin (m + 1) → (Fin 4 → ℝ) → ℂ) (hN : ∀ i k, Nc i (cv k) = N i k)
    (ℓ : Loops L) : fullG Nc a q M ε (fun s => cv (ℓ s)) =
      ∏ i, (N i (momentum (a i) (q i) ℓ) * (propDenom (M i) ε (momentum (a i) (q i) ℓ))⁻¹) := by
  simp only [fullG, lc_cv, hN, denC_cv]
  rfl

theorem comb_real (N : Fin (m + 1) → (Fin 4 → ℝ) → ℂ) (hN : ∀ i k, Nc i (cv k) = N i k)
    (x : Fin m → ℝ) (ℓ : Loops L) : combG Nc a q M ε x (fun s => cv (ℓ s)) =
      (∏ i, N i (momentum (a i) (q i) ℓ)) * ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (q i) ℓ)) ^ (m + 1))⁻¹ := by
  simp only [combG, combD, lc_cv, hN, denC_cv]
  rfl

variable {Nc a q M ε}

theorem comb_differentiable (hN : ∀ i, Differentiable ℂ (Nc i)) {x : Fin m → ℝ} {w : CLoops L}
    (hw : combD a q M ε x w ≠ 0) : DifferentiableAt ℂ (combG Nc a q M ε x) w := by
  classical
  unfold combG
  have h1 : DifferentiableAt ℂ (fun w => ∏ i, Nc i (lc (a i) (q i) w)) w :=
    (HasFDerivAt.finsetProd fun i _ =>
      (((hN i) _).comp w (differentiable_lc _ _ w)).hasFDerivAt).differentiableAt
  have h2 : DifferentiableAt ℂ (combD a q M ε x) w := by
    unfold combD
    refine DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul ?_
    exact ((differentiable_denC (M i) ε) _).comp w (differentiable_lc _ _ w)
  exact h1.mul ((h2.pow _).inv (pow_ne_zero _ hw))

theorem comb_continuous : Continuous fun p : (Fin m → ℝ) × CLoops L => combD a q M ε p.1 p.2 := by
  unfold combD
  refine continuous_finsetSum _ fun i _ => ?_
  refine (continuous_ofReal.comp
    ((QED.Integration.TwoLoop.continuous_simplexPoint i).comp continuous_fst)).mul ?_
  exact (differentiable_denC (M i) ε).continuous.comp
    ((differentiable_lc (a i) (q i)).continuous.comp continuous_snd)

/-! ### Bounds -/

/-- An inverse power of a sum is at most the product of the inverse terms. -/
theorem inv_pow_le_prod {u : Fin (m + 1) → ℝ} (hu : ∀ i, 0 < u i) {c R : ℝ} (hc : 0 < c)
    (h : ∑ i, u i ≤ c * R) : (R ^ (m + 1))⁻¹ ≤ c ^ (m + 1) * ∏ i, (u i)⁻¹ := by
  have hs : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hR : 0 < R := by
    by_contra hR
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hR)
    linarith
  have h1 : ∏ i, u i ≤ (c * R) ^ (m + 1) := by
    calc ∏ i, u i ≤ ∏ _i : Fin (m + 1), (c * R) := by
          refine Finset.prod_le_prod₀ (fun i _ => (hu i).le) fun i _ => ?_
          exact (Finset.single_le_sum (fun j _ => (hu j).le) (Finset.mem_univ i)).trans h
      _ = _ := by simp
  have h2 : 0 < ∏ i, u i := Finset.prod_pos fun i _ => hu i
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h2,
    one_mul, ← mul_pow]
  exact h1

/-- The combined denominator does not vanish in the rotated region. -/
theorem combD_ne (hε : 0 < ε) {h : ℝ} (hq : ∀ i, h * (q i 0) ^ 2 ≤ ε / 4) {x : Fin m → ℝ}
    (hx : x ∈ simplexSet m) {z : ℂ} (hz : z ∈ rotRect h) (τ : Fin L → ℝ)
    (v : Fin L → Fin 3 → ℝ) : combD a q M ε x (tilt z τ v) ≠ 0 := by
  obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
  have hu : ∀ i, ε / 2 ≤ 0 * (denC (M i) ε (lc (a i) (q i) (tilt z τ v))).re +
      (-1) * (denC (M i) ε (lc (a i) (q i) (tilt z τ v))).im := by
    intro i
    rw [lc_tilt]
    have h2 := den_im_le (t := ∑ s, (a i s : ℝ) * τ s)
      (y := ∑ s, (a i s : ℝ) • v s + Fin.tail (q i))
      hz.1 hz.2.2.1
      ((mul_le_mul_of_nonneg_right hz.2.2.2 (sq_nonneg (q i 0))).trans (hq i)) (M i)
    have h3 : 0 ≤ z.im * (∑ s, (a i s : ℝ) * τ s) ^ 2 := mul_nonneg hz.2.2.1 (sq_nonneg _)
    linarith
  have h2 := comb_lower h0 hu
  rw [← Finset.sum_mul, h1] at h2
  intro hD
  unfold combD at hD
  rw [hD, norm_zero, mul_zero] at h2
  linarith

variable {C : Fin (m + 1) → ℝ} {d : Fin (m + 1) → ℕ}

theorem nu_quot {E : Type*} [NormedAddCommGroup E] (y : E) {d : ℕ} (hd : d ≤ 2) :
    nu y ^ d * (nu y ^ 2)⁻¹ = (nu y ^ (2 - d))⁻¹ :=
  inv_pow_sub_mul (nu_pos y) hd

/-- The bound on the rectangle at fixed spatial momenta and at an interior point. -/
theorem comb_rect (hC : ∀ i, 0 ≤ C i) (hN : ∀ i w, ‖Nc i w‖ ≤ C i * (1 + ‖w‖) ^ d i)
    (hd : ∀ i, d i ≤ 2) (hε : 0 < ε) {h : ℝ} (hh : h ≤ 1) (hq : ∀ i, h * (q i 0) ^ 2 ≤ ε / 4)
    {x : Fin m → ℝ} (hx : x ∈ openSimplex m) (v : Fin L → Fin 3 → ℝ) :
    ∃ K, ∀ z ∈ rotRect h, ∀ τ, ‖combG Nc a q M ε x (tilt z τ v)‖ ≤
      K * factorBound (E := ℝ) a (fun i => 2 - d i) τ := by
  classical
  let y : Fin (m + 1) → Fin 3 → ℝ := fun i => ∑ s, (a i s : ℝ) • v s + Fin.tail (q i)
  choose B hB0 hB using fun i => num_rect (hC i) (hN i) (q i 0) (y i)
  choose K₀ hK₀ hK using fun i => rect_lower ε (q i 0) hε (y i) (M i)
  set K := ∑ i, K₀ i
  have hKi : ∀ i, K₀ i ≤ K := fun i =>
    Finset.single_le_sum (fun j _ => hK₀ j) (Finset.mem_univ i)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hK₀ i
  have hp := point_pos hx
  refine ⟨(∏ i, B i) * ((|(-1 : ℝ)| + |-K|) ^ (m + 1) * ∏ i, (simplexPoint x i)⁻¹ * 16),
    fun z hz τ => ?_⟩
  have hz1 : z ∈ rotRect 1 := ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hh⟩
  let t : Fin (m + 1) → ℝ := fun i => ∑ s, (a i s : ℝ) * τ s
  have hl : ∀ i, lc (a i) (q i) (tilt z τ v) = mk (z * t i + q i 0) (y i) := fun i =>
    lc_tilt _ _ _ _ _
  have h1 := comb_lower (fun i => (hp i).le) (u := fun i => (1 + t i ^ 2) / 8)
    (D := fun i => denC (M i) ε (lc (a i) (q i) (tilt z τ v))) (α := -1) (β := -K) (by
      intro i
      rw [hl]
      exact hK i K (hKi i) z hz.1 hz.2.2.1 (hz.2.2.2.trans hh)
        ((mul_le_mul_of_nonneg_right hz.2.2.2 (sq_nonneg (q i 0))).trans (hq i)) (t i))
  have hc : 0 < |(-1 : ℝ)| + |-K| := by simp only [abs_neg, abs_one]; positivity
  have h2 := inv_pow_le_prod (fun i => mul_pos (hp i) (by positivity)) hc h1
  unfold combG
  rw [norm_mul, norm_prod, norm_inv, norm_pow]
  have h3 : ∏ i, ‖Nc i (lc (a i) (q i) (tilt z τ v))‖ ≤ ∏ i, B i * nu (t i) ^ d i := by
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [hl]
    exact hB i z hz1 (t i)
  refine (mul_le_mul h3 h2 (by positivity) (Finset.prod_nonneg fun i _ =>
    mul_nonneg (hB0 i) (pow_nonneg (nu_pos _).le _))).trans ?_
  have h4 : ∀ i, nu (t i) ^ d i * (simplexPoint x i * ((1 + t i ^ 2) / 8))⁻¹ ≤
      (simplexPoint x i)⁻¹ * 16 * (nu (t i) ^ (2 - d i))⁻¹ := by
    intro i
    rw [← nu_quot (t i) (hd i), mul_inv]
    have h5 : ((1 + t i ^ 2) / 8)⁻¹ ≤ 16 * (nu (t i) ^ 2)⁻¹ := by
      have h6 := one_add_abs_sq_le (t i)
      have h7 : nu (t i) ^ 2 ≤ 2 * (1 + t i ^ 2) := h6
      have h8 : 0 < nu (t i) ^ 2 := pow_pos (nu_pos _) 2
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h8]
      linarith
    have h9 : 0 ≤ nu (t i) ^ d i * (simplexPoint x i)⁻¹ :=
      mul_nonneg (pow_nonneg (nu_pos _).le _) (inv_nonneg.mpr (hp i).le)
    nlinarith [mul_le_mul_of_nonneg_left h5 h9]
  have h5 := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => mul_nonneg
    (pow_nonneg (nu_pos (t i)).le (d i)) (inv_nonneg.mpr (mul_nonneg (hp i).le
      (by positivity : 0 ≤ (1 + t i ^ 2) / 8)))) fun i _ => h4 i
  simp only [Finset.prod_mul_distrib] at h5 ⊢
  have h6 : factorBound (E := ℝ) a (fun i => 2 - d i) τ = ∏ i, (nu (t i) ^ (2 - d i))⁻¹ := by
    simp only [factorBound, reading_real]
    rfl
  rw [h6]
  have hB' : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => hB0 i
  have h7 := mul_le_mul_of_nonneg_left h5
    (mul_nonneg hB' (pow_nonneg hc.le (m + 1)))
  calc _ = (∏ i, B i) * (|(-1 : ℝ)| + |-K|) ^ (m + 1) * ((∏ i, nu (t i) ^ d i) *
        ∏ i, (simplexPoint x i * ((1 + t i ^ 2) / 8))⁻¹) := by ring
    _ ≤ _ := h7
    _ = _ := by ring

/-- The bound at the energy factor `1 + s i`, uniformly on the simplex. -/
theorem comb_tilt (hC : ∀ i, 0 ≤ C i) (hN : ∀ i w, ‖Nc i w‖ ≤ C i * (1 + ‖w‖) ^ d i)
    (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : ∀ i, s * (q i 0) ^ 2 ≤ ε / 4) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ simplexSet m, ∀ ℓ : Loops L, ‖combG Nc a q M ε x (tilted s ℓ)‖ ≤
      K * ((∏ i, nu (reading (a i) ℓ) ^ d i) *
        halfKernel ∅ (fun i => nu (reading (a i) ℓ) ^ 2) x) := by
  classical
  choose B hB0 hB using fun i => num_tilt (hC i) (hN i) hs hs1 (q i 0) (Fin.tail (q i))
  choose κ₀ hκ₀ hκ using fun i => tilt_lower hs hε (hq i) (Fin.tail (q i))
  obtain ⟨κ, hκ0, hκi⟩ : ∃ κ, 0 < κ ∧ ∀ i, κ ≤ κ₀ i := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty κ₀, ?_, fun i =>
      Finset.inf'_le _ (Finset.mem_univ i)⟩
    exact (Finset.lt_inf'_iff _).mpr fun i _ => hκ₀ i
  choose c hc0 hc using fun i => hκ i κ hκ0 (hκi i)
  obtain ⟨c₁, hc₁, hci⟩ : ∃ c₁, 0 < c₁ ∧ ∀ i, c₁ ≤ c i := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty c, ?_, fun i =>
      Finset.inf'_le _ (Finset.mem_univ i)⟩
    exact (Finset.lt_inf'_iff _).mpr fun i _ => hc0 i
  have hB' : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => hB0 i
  refine ⟨(∏ i, B i) * ((|κ| + |(-1 : ℝ)|) / c₁) ^ (m + 1), by positivity, fun x hx ℓ => ?_⟩
  obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
  have hl : ∀ i, lc (a i) (q i) (tilted s ℓ) =
      mk ((1 + s * I) * ((∑ j, (a i j : ℝ) * ℓ j 0 : ℝ) : ℂ) + q i 0)
        (∑ j, (a i j : ℝ) • Fin.tail (ℓ j) + Fin.tail (q i)) := fun i => lc_tilt _ _ _ _ _
  have hr : ∀ i, reading (a i) ℓ = Fin.cons (∑ j, (a i j : ℝ) * ℓ j 0)
      (∑ j, (a i j : ℝ) • Fin.tail (ℓ j)) := fun i => reading_cons _ _
  have h2 := comb_lower h0 (u := fun i => c₁ * nu (reading (a i) ℓ) ^ 2)
    (D := fun i => denC (M i) ε (lc (a i) (q i) (tilted s ℓ))) (α := κ) (β := -1) (by
      intro i
      rw [hl, hr]
      exact (mul_le_mul_of_nonneg_right (hci i) (by positivity)).trans (hc i _ _ (M i)))
  have h3 : ∏ i, ‖Nc i (lc (a i) (q i) (tilted s ℓ))‖ ≤
      ∏ i, B i * nu (reading (a i) ℓ) ^ d i := by
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [hl, hr]
    exact hB i _ _
  set R := ∑ i, simplexPoint x i * nu (reading (a i) ℓ) ^ 2 with hR
  have hR1 : 1 ≤ R := one_le_comb (fun i => one_le_pow₀ (one_le_nu _)) hx
  have h4 : c₁ * R ≤ (|κ| + |(-1 : ℝ)|) * ‖combD a q M ε x (tilted s ℓ)‖ := by
    refine le_trans (le_of_eq ?_) h2
    rw [hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA : 0 < |κ| + |(-1 : ℝ)| := by positivity
  have h5 : (‖combD a q M ε x (tilted s ℓ)‖ ^ (m + 1))⁻¹ ≤
      ((|κ| + |(-1 : ℝ)|) / c₁) ^ (m + 1) * (R ^ (m + 1))⁻¹ := by
    have hR0 : 0 < R := one_pos.trans_le hR1
    rw [← inv_pow, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h6 : c₁ * R / (|κ| + |(-1 : ℝ)|) ≤ ‖combD a q M ε x (tilted s ℓ)‖ := by
      rw [div_le_iff₀ hA]; linarith
    refine (inv_anti₀ (by positivity) h6).trans (le_of_eq ?_)
    field_simp
  unfold combG halfKernel
  rw [norm_mul, norm_prod, norm_inv, norm_pow, Finset.prod_empty, one_mul]
  refine (mul_le_mul h3 h5 (by positivity) (Finset.prod_nonneg fun i _ =>
    mul_nonneg (hB0 i) (pow_nonneg (nu_pos _).le _))).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib]
  ring

/-! ### The exchange -/

theorem measurable_reading (r : Fin L → ℤ) : Measurable fun ℓ : Loops L => reading r ℓ := by
  unfold reading
  fun_prop

/-- **Absolute convergence over the simplex and the loop momenta** of the majorants, with inverse
square roots of the Feynman parameters on a set `S`. On `S` the degree `r` of the numerator is at
least one less than the degree `d` for which the power counting holds. -/
theorem integrable_joint (hm : 0 < m) (S : Finset (Fin (m + 1))) (hd : ∀ i, d i ≤ 2)
    {r : Fin (m + 1) → ℕ} (hr : ∀ i, r i ≤ d i) (hS : ∀ i ∈ S, r i + 1 ≤ d i)
    (h₄ : Integrable (factorBound (E := Fin 4 → ℝ) a fun i => 2 - d i)) :
    Integrable (fun p : (Fin m → ℝ) × Loops L => (∏ i, nu (reading (a i) p.2) ^ r i) *
      halfKernel S (fun i => nu (reading (a i) p.2) ^ 2) p.1)
      ((volume.restrict (simplexSet m)).prod volume) := by
  classical
  obtain ⟨K, hK0, hK⟩ := half_simplex hm S
  have hre := fun i => measurable_reading (L := L) (a i)
  have hn : ∀ i, Measurable fun p : (Fin m → ℝ) × Loops L => nu (reading (a i) p.2) := fun i => by
    unfold nu
    exact measurable_const.add ((hre i).comp measurable_snd).norm
  have hp : ∀ i, Measurable fun p : (Fin m → ℝ) × Loops L => simplexPoint p.1 i := fun i =>
    (measurable_point i).comp measurable_fst
  have hmeas : Measurable fun p : (Fin m → ℝ) × Loops L =>
      (∏ i, nu (reading (a i) p.2) ^ r i) *
        halfKernel S (fun i => nu (reading (a i) p.2) ^ 2) p.1 := by
    unfold halfKernel
    fun_prop
  have h1 : ∀ (ℓ : Loops L) i, 1 ≤ nu (reading (a i) ℓ) ^ 2 := fun ℓ i =>
    one_le_pow₀ (one_le_nu _)
  have hpos : ∀ ℓ : Loops L, 0 ≤ ∏ i, nu (reading (a i) ℓ) ^ r i := fun ℓ =>
    Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun ℓ =>
      (hK _ (h1 ℓ)).1.const_mul (∏ i, nu (reading (a i) ℓ) ^ r i), ?_⟩
  refine (h₄.const_mul K).mono' ?_ (Eventually.of_forall fun ℓ => ?_)
  · exact hmeas.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
  · rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    have h2 : ∫ x in simplexSet m, ‖(∏ i, nu (reading (a i) ℓ) ^ r i) *
        halfKernel S (fun i => nu (reading (a i) ℓ) ^ 2) x‖ =
        ∫ x in simplexSet m, (∏ i, nu (reading (a i) ℓ) ^ r i) *
        halfKernel S (fun i => nu (reading (a i) ℓ) ^ 2) x := by
      refine setIntegral_congr_fun ?_ fun x hx => Real.norm_of_nonneg
        (mul_nonneg (hpos ℓ) (halfKernel_nonneg S (h1 ℓ) hx))
      exact QED.Integration.Feynman.measurableSet_simplexSet m
    rw [h2, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hK _ (h1 ℓ)).2 (hpos ℓ)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    unfold factorBound
    rw [← Finset.prod_mul_prod_compl S fun i => (nu (reading (a i) ℓ) ^ (2 - d i))⁻¹,
      ← Finset.prod_mul_prod_compl S fun i => nu (reading (a i) ℓ) ^ r i, mul_mul_mul_comm,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => mul_nonneg
      (pow_nonneg (nu_pos _).le _) (inv_nonneg.mpr (by positivity)))
      (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg (nu_pos _).le _))
    · refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg
        (pow_nonneg (nu_pos _).le _) (inv_nonneg.mpr (Real.sqrt_nonneg _))) fun i hi => ?_
      have h3 := hS i hi
      have h4 := hd i
      rw [Real.sqrt_sq (nu_pos _).le]
      have h5 : nu (reading (a i) ℓ) ^ r i * (nu (reading (a i) ℓ))⁻¹ =
          (nu (reading (a i) ℓ) ^ (1 - r i))⁻¹ := by
        have := inv_pow_sub_mul (nu_pos (reading (a i) ℓ)) (show r i ≤ 1 by omega)
        rwa [pow_one] at this
      rw [h5]
      exact inv_anti₀ (pow_pos (nu_pos _) _) (pow_le_pow_right₀ (one_le_nu _) (by omega))
    · refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg
        (pow_nonneg (nu_pos _).le _) (inv_nonneg.mpr (by positivity))) fun i _ => ?_
      have h3 := hr i
      rw [nu_quot _ (h3.trans (hd i))]
      exact inv_anti₀ (pow_pos (nu_pos _) _) (pow_le_pow_right₀ (one_le_nu _) (by omega))

/-- **Feynman parameters for the energy-first integral.** -/
theorem feynman (hm : 0 < m) (N : Fin (m + 1) → (Fin 4 → ℝ) → ℂ) (hN : ∀ i, AffPoly (d i) (N i))
    (hd : ∀ i, d i ≤ 2) (hε : 0 < ε)
    (h₁ : Integrable (factorBound (E := ℝ) a fun i => 2 - d i))
    (h₄ : Integrable (factorBound (E := Fin 4 → ℝ) a fun i => 2 - d i)) :
    jointEnergyFirstIntegral L (fun ℓ => ∏ i, (N i (momentum (a i) (q i) ℓ) *
      (propDenom (M i) ε (momentum (a i) (q i) ℓ))⁻¹)) =
    (m.factorial : ℂ) * ∫ x in simplexSet m, jointEnergyFirstIntegral L (fun ℓ =>
      (∏ i, N i (momentum (a i) (q i) ℓ)) * ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (q i) ℓ)) ^ (m + 1))⁻¹) := by
  classical
  choose Nc hNc using fun i => QED.ChainProof.SetALinkV.AffPoly.exists_cx (hN i)
  choose C hC0 hCb using fun i => (hNc i).2.2
  have hw := width_pos hε q
  have hw1 : width ε q ≤ 1 := min_le_left _ _
  set s := width ε q / 2 with hs
  have hs0 : 0 < s := half_pos hw
  have hsw : s < width ε q := half_lt_self hw
  have hs1 : s ≤ 1 := hsw.le.trans hw1
  have hq : ∀ i, width ε q * (q i 0) ^ 2 ≤ ε / 4 := sq_le_shift q hε le_rfl
  have hqs : ∀ i, s * (q i 0) ^ 2 ≤ ε / 4 := sq_le_shift q hε hsw.le
  obtain ⟨K, hK0, hK⟩ := comb_tilt (M := M) hC0 hCb hε hs0 hs1 hqs
  have hj := integrable_joint (a := a) (d := d) hm ∅ hd (fun _ => le_rfl) (by simp) h₄
  have hz : (1 + (s : ℂ) * I) ∈ rotRect (width ε q) := one_add_mem_rotRect hs0.le hsw.le
  -- the joint integrand at the rotated energies
  have hnum : ∀ i, Continuous fun p : (Fin m → ℝ) × Loops L =>
      Nc i (lc (a i) (q i) (tilted s p.2)) := fun i =>
    (hNc i).2.1.continuous.comp ((differentiable_lc _ _).continuous.comp
      ((continuous_tilt _).comp continuous_snd))
  have hden : Continuous fun p : (Fin m → ℝ) × Loops L => combD a q M ε p.1 (tilted s p.2) :=
    comb_continuous.comp (continuous_fst.prodMk ((continuous_tilt _).comp continuous_snd))
  have hG : Integrable (fun p : (Fin m → ℝ) × Loops L => combG Nc a q M ε p.1 (tilted s p.2))
      ((volume.restrict (simplexSet m)).prod volume) := by
    refine (hj.const_mul K).mono' ?_ ?_
    · unfold combG
      exact ((continuous_finsetProd _ fun i _ => hnum i).measurable.mul
        ((hden.measurable.pow_const _).inv)).aestronglyMeasurable
    · have hae : ∀ᵐ p ∂((volume.restrict (simplexSet m)).prod (volume : Measure (Loops L))),
          p.1 ∈ simplexSet m := by
        have := (ae_restrict_mem (μ := (volume : Measure (Fin m → ℝ)))
          (QED.Integration.Feynman.measurableSet_simplexSet m))
        exact Measure.quasiMeasurePreserving_fst.ae this
      filter_upwards [hae] with p hp
      exact hK p.1 hp p.2
  -- the full product
  have e1 : (fun ℓ => ∏ i, (N i (momentum (a i) (q i) ℓ) *
      (propDenom (M i) ε (momentum (a i) (q i) ℓ))⁻¹)) =
      fun ℓ : Loops L => fullG Nc a q M ε fun i => cv (ℓ i) := by
    funext ℓ
    rw [line_real Nc a q M ε N fun i => (hNc i).1]
  have hfey : ∀ ℓ : Loops L, fullG Nc a q M ε (tilted s ℓ) =
      (m.factorial : ℂ) * ∫ x in simplexSet m, combG Nc a q M ε x (tilted s ℓ) := by
    intro ℓ
    have him : ∀ i, (denC (M i) ε (lc (a i) (q i) (tilted s ℓ))).im < 0 := by
      intro i
      have h2 := den_im_le (z := 1 + s * I) (a := q i 0) (ε := ε)
        (t := ∑ j, (a i j : ℝ) * ℓ j 0)
        (y := ∑ j, (a i j : ℝ) • Fin.tail (ℓ j) + Fin.tail (q i)) hz.1 hz.2.2.1
        (by simpa using hqs i) (M i)
      rw [tilted, lc_tilt]
      have h3 : 0 ≤ (1 + (s : ℂ) * I).im * (∑ j, (a i j : ℝ) * ℓ j 0) ^ 2 :=
        mul_nonneg hz.2.2.1 (sq_nonneg _)
      linarith
    rw [fullG, Finset.prod_mul_distrib, prod_inv_eq_factorial_mul_integral_simplex him]
    simp only [combG, integral_const_mul, simplexComb_eq_sum_simplexPoint, combD]
    ring
  have hfull : jointEnergyFirstIntegral L (fun ℓ => fullG Nc a q M ε fun i => cv (ℓ i)) =
      (1 + (s : ℂ) * I) ^ L * ∫ ℓ, fullG Nc a q M ε (tilted s ℓ) := by
    have hfac : ∀ i z' τ v, lc (a i) (q i) (tilt z' τ v) =
        mk (z' * ((∑ s, (a i s : ℝ) * τ s : ℝ) : ℂ) + ((q i 0 : ℝ) : ℂ))
          (∑ s, (a i s : ℝ) • v s + Fin.tail (q i)) := fun i z' τ v => lc_tilt _ _ _ _ _
    choose K' hK0' hK' using fun i => norm_factor_rot (hC0 i) (hCb i) [M i]
      (by simpa using hd i) hs0 hs1 hε (hqs i) (Fin.tail (q i))
    have hl : ∀ i, 2 * [M i].length - d i = 2 - d i := fun i => by simp
    refine (rotate (fullG Nc a q M ε) hw hs0 hsw (fun v τ z' hz' => ?_) h₁ (fun v => ?_)
      (h₄.const_mul (‖(1 : ℂ)‖ * ∏ i, K' i)) fun ℓ => ?_).2
    · rw [show fullG Nc a q M ε = lineG Nc a q (fun i => [M i]) ε 1 from
        funext (fullG_eq Nc a q M ε)]
      refine differentiableAt_lineG (fun i => (hNc i).2.1) a q _ ε 1 fun i M' => ?_
      rw [hfac]
      exact nz_rect hz' hε (hq i) _ _ rfl M'
    · choose K' hK0' hK' using fun i => norm_factor_rect (hC0 i) (hCb i) [M i]
        (by simpa using hd i) hw1 hε (hq i) (∑ s, (a i s : ℝ) • v s + Fin.tail (q i))
      refine ⟨‖(1 : ℂ)‖ * ∏ i, K' i, fun z' hz' τ => ?_⟩
      rw [fullG_eq]
      unfold factorBound
      refine norm_lineG_le a q _ ε 1 _ K' _ fun i => ?_
      rw [hfac]
      refine (hK' i z' hz' _).trans (le_of_eq ?_)
      simp only [nu, reading_real, Real.norm_eq_abs, hl]
    · rw [fullG_eq]
      unfold factorBound
      refine norm_lineG_le a q _ ε 1 _ K' _ fun i => ?_
      rw [tilted, hfac]
      refine (hK' i _ (∑ s, (a i s : ℝ) • Fin.tail (ℓ s))).trans (le_of_eq ?_)
      simp only [nu, reading_cons, hl]
  have hcomb : ∀ x ∈ openSimplex m,
      jointEnergyFirstIntegral L (fun ℓ => combG Nc a q M ε x fun i => cv (ℓ i)) =
        (1 + (s : ℂ) * I) ^ L * ∫ ℓ, combG Nc a q M ε x (tilted s ℓ) := by
    intro x hx
    have hx' := open_mem hm hx
    have hp := point_pos hx
    refine (rotate (combG Nc a q M ε x) hw hs0 hsw (fun v τ z' hz' =>
      comb_differentiable (fun i => (hNc i).2.1) (combD_ne hε hq hx' hz' τ v)) h₁
      (comb_rect hC0 hCb hd hε hw1 hq hx)
      (h₄.const_mul (K * ∏ i, (simplexPoint x i)⁻¹)) fun ℓ => ?_).2
    refine (hK x hx' ℓ).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have h2 := inv_pow_le_prod (u := fun i => simplexPoint x i * nu (reading (a i) ℓ) ^ 2)
      (fun i => mul_pos (hp i) (pow_pos (nu_pos _) 2)) one_pos (one_mul _).ge
    rw [one_pow, one_mul] at h2
    have h3 : 0 ≤ ∏ i, nu (reading (a i) ℓ) ^ d i :=
      Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _
    unfold halfKernel
    rw [Finset.prod_empty, one_mul]
    refine (mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq ?_)
    unfold factorBound
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← nu_quot _ (hd i), mul_inv]
    ring
  rw [e1, hfull]
  simp only [hfey, integral_const_mul]
  rw [integral_integral_swap (f := fun ℓ x => combG Nc a q M ε x (tilted s ℓ)) hG.swap,
    mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_open hm] with x hx
  rw [← hcomb x hx]
  congr 1
  funext ℓ
  exact comb_real Nc a q M ε N (fun i => (hNc i).1) x ℓ

end

end QED.FourLoop.DressedLoop.Spectrum

end
