/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumOuterSlope
public import QED.Quadrature.BoundaryParameter

/-!
# Group I(c), decimals: the outer functions are differentiable

For `0 < K` each outer function, an integral over `L`, is differentiable at `K`, and its derivative
is the integral of the derivative of the integrand. The latter exists for `L ≠ K` only. The
hypothesis `hD` is that the inner functions have the derivatives of `InnerDerivs` off the diagonal.
It is proved as `innerDerivs` in NumFlow.lean.

`hasDerivAt_outE`, ..., `hasDerivAt_outSg` hold for every function `g` that is the derivative of the
integrand for `L ≠ K`; the integrability of `g` is part of the conclusion.
`hasDerivAt_outZero` is the statement for `∫ (E - J(L) / 2) dL`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Outer

open QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K : ℝ}

/-- Continuity in the first variable. -/
theorem slice_left {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) quadrant)
    {L : ℝ} (hL : 0 < L) : ContinuousOn (fun x => f x L) (Ioi 0) :=
  hf.comp (f := fun x : ℝ => (x, L)) (by fun_prop) fun _ hx => ⟨le_of_lt hx, hL.le⟩

/-- **Derivative of an integral of `f K L * w L`**, where the derivative of `f` in `K` exists off
the diagonal and is bounded near every `K > 0`, with the weight `(1 + L) ^ (-3 / 2)`. -/
theorem hasDerivAt_product {h f f' : ℝ → ℝ → ℝ} {w g : ℝ → ℝ} (hK : 0 < K)
    (e : ∀ x L, h x L = f x L * w L)
    (hi : ∀ x, 0 < x → IntegrableOn (h x) (Ioi 0))
    (hc : ∀ L, 0 < L → ContinuousOn (fun x => f x L) (Ioi 0))
    (hd : ∀ x L, 0 < x → 0 < L → x ≠ L → HasDerivAt (fun x => f x L) (f' x L) x)
    (hb : ∃ C, ∀ x L, K / 2 ≤ x → x ≤ 2 * K → 0 < L → x ≠ L →
      |f' x L * w L| ≤ C * (half L * half L))
    (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => h x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧
      HasDerivAt (fun x => ∫ L in Ioi (0 : ℝ), h x L) (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, hC⟩ := hb
  have hball : ∀ x ∈ Metric.ball K (K / 2), K / 2 < x ∧ x < 2 * K := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨r1, r2⟩ := QED.Quadrature.Boundary.hasDerivAt_integral_off_diagonal
    (h := h) (h' := fun x L => f' x L * w L)
    (c := fun L => C * (1 + L) ^ (-(3 / 2) : ℝ)) (S := Ioi 0) (x₀ := K) (ε := K / 2)
    measurableSet_Ioi (by linarith)
    (by
      filter_upwards [Ioi_mem_nhds hK] with x hx
      exact (hi x hx).aestronglyMeasurable)
    (hi K hK)
    (fun L hL => by
      simp only [e]
      exact ((hc L hL).mono fun x hx => (by linarith [(hball x hx).1] : (0 : ℝ) < x)).mul
        continuousOn_const)
    (fun L hL x hx hne => by
      simp only [e]
      exact (hd x L (by linarith [(hball x hx).1]) hL hne).mul_const _)
    (fun L hL x hx hne => by
      rw [← half_sq hL]
      exact hC x L (hball x hx).1.le (hball x hx).2.le hL hne)
    (weight_facts.1.const_mul C)
  have ae : (fun L => f' K L * w L) =ᵐ[volume.restrict (Ioi 0)] g := by
    have h0 : ∀ᵐ L : ℝ ∂volume.restrict (Ioi 0), L ≠ K :=
      ae_restrict_of_ae (Measure.ae_ne volume K)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h0] with L hL hne
    refine HasDerivAt.unique ?_ (hg L hL hne.symm)
    simp only [e]
    exact (hd K L hK hL hne.symm).mul_const _
  exact ⟨r1.congr ae, by rwa [integral_congr_ae ae] at r2⟩

/-! ### Products of the bounds with the weights -/

/-- A product of the bounds of the two factors. -/
theorem weight_le {x y a b c H : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (h : a * b ≤ c * H) :
    |x * y| ≤ c * H := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans h

theorem abs_J {L : ℝ} (hL : 0 < L) : |loopJ L| ≤ 30 * half L := by
  rw [abs_of_pos (loopJ_pos hL)]
  exact loopJ_le_half hL

theorem abs_inv {L : ℝ} (hL : 0 < L) : |1 / (L + 4)| ≤ 1 * half L := by
  rw [abs_of_pos (by positivity)]
  exact inv_half hL

theorem abs_div_four {x C L : ℝ} (hL : 0 < L) (h : |x| ≤ C * half L) :
    |x / (L + 4)| ≤ C * half L := div_le_bound hL h

theorem sq_sq_le {L c d : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    c * (half L * half L) * (d * half L) ≤ c * d * (half L * half L) := by
  have h1 := half_pos' hL
  have h2 := half_le_one hL
  calc _ = c * d * (half L * half L) * half L := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h2

/-! ### The outer functions -/

section

variable {g : ℝ → ℝ} (hK : 0 < K)
  (hD : ∀ x L : ℝ, 0 < x → 0 < L → x ≠ L → InnerDerivs x L)

include hK hD

/-- Outer functions with `E`, whose derivative is `O(half²)`. -/
theorem outer_E {h : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {d : ℝ} (e : ∀ x L, h x L = funE x L * w L)
    (hw : ∀ L, 0 < L → |w L| ≤ d) (hi : ∀ x, 0 < x → IntegrableOn (h x) (Ioi 0))
    (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => h x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧
      HasDerivAt (fun x => ∫ L in Ioi (0 : ℝ), h x L) (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, -, H⟩ := slope_E (by linarith : 0 ≤ 2 * K)
  refine hasDerivAt_product hK e hi (fun L hL => slice_left continuousOn_funE hL)
    (fun x L hx hL hne => (hD x L hx hL hne).KE) ⟨C * d, fun x L h1 h2 hL hne => ?_⟩ hg
  have hx : 0 < x := by linarith
  exact weight_le (H x L hx h2 hL (hD x L hx hL hne)) (hw L hL) (le_of_eq (by ring))

/-- Outer functions with `N`. -/
theorem outer_N {h : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {d : ℝ} (e : ∀ x L, h x L = funN x L * w L)
    (hw : ∀ L, 0 < L → L / (L + 4) * |w L| ≤ d * half L)
    (hi : ∀ x, 0 < x → IntegrableOn (h x) (Ioi 0))
    (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => h x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧
      HasDerivAt (fun x => ∫ L in Ioi (0 : ℝ), h x L) (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, hC, H⟩ := slope_N (by linarith : 0 ≤ 2 * K)
  refine hasDerivAt_product hK e hi (fun L hL => slice_left continuousOn_funN hL)
    (fun x L hx hL hne => (hD x L hx hL hne).KN) ⟨C * d, fun x L h1 h2 hL hne => ?_⟩ hg
  have hx : 0 < x := by linarith
  have hh := half_pos' hL
  refine weight_le (H x L hx h2 hL (hD x L hx hL hne)) le_rfl ?_
  calc _ = C * half L * (L / (L + 4) * |w L|) := by ring
    _ ≤ C * half L * (d * half L) := by
      have := hw L hL
      gcongr
    _ = _ := by ring

/-- Outer functions with `Q`. -/
theorem outer_Q {h : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {d : ℝ} (e : ∀ x L, h x L = funQ x L * w L)
    (hw : ∀ L, 0 < L → |w L| ≤ d * half L * (L + 4))
    (hi : ∀ x, 0 < x → IntegrableOn (h x) (Ioi 0))
    (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => h x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧
      HasDerivAt (fun x => ∫ L in Ioi (0 : ℝ), h x L) (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, hC, H⟩ := slope_Q (by linarith : 0 ≤ 2 * K)
  refine hasDerivAt_product hK e hi (fun L hL => slice_left continuousOn_funQ hL)
    (fun x L hx hL hne => (hD x L hx hL hne).KQ) ⟨C * d, fun x L h1 h2 hL hne => ?_⟩ hg
  have hx : 0 < x := by linarith
  have hh := half_pos' hL
  have hd : 0 ≤ d := by
    have h3 := (abs_nonneg _).trans (hw L hL)
    have h4 : 0 < half L * (L + 4) := by positivity
    rw [mul_assoc] at h3
    exact nonneg_of_mul_nonneg_left h3 h4
  refine weight_le (H x L hx h2 hL (hD x L hx hL hne)) (hw L hL) ?_
  calc _ = C * d * half L * (1 / (L + 4)) := by field_simp
    _ ≤ C * d * half L * half L := by
      have := inv_le_half hL
      gcongr
    _ = _ := by ring

/-- Outer functions with `A`. -/
theorem outer_A {h : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {d : ℝ} (e : ∀ x L, h x L = funA x L * w L)
    (hw : ∀ L, 0 < L → |w L| ≤ d * half L)
    (hi : ∀ x, 0 < x → IntegrableOn (h x) (Ioi 0))
    (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => h x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧
      HasDerivAt (fun x => ∫ L in Ioi (0 : ℝ), h x L) (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, -, H⟩ := slope_A (by linarith : 0 ≤ 2 * K)
  refine hasDerivAt_product hK e hi (fun L hL => slice_left continuousOn_funA hL)
    (fun x L hx hL hne => (hD x L hx hL hne).KA) ⟨C * d, fun x L h1 h2 hL hne => ?_⟩ hg
  exact weight_le (H x L (by linarith) h2 hL) (hw L hL) (le_of_eq (by ring))

/-- The integral of `E - J(L) / 2`. -/
theorem hasDerivAt_outZero
    (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intZero x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧
      HasDerivAt (fun x => ∫ L in Ioi (0 : ℝ), intZero x L) (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, -, H⟩ := slope_E (by linarith : 0 ≤ 2 * K)
  refine hasDerivAt_product (f := intZero) (w := fun _ => 1) hK (fun x L => (mul_one _).symm)
    (fun x hx => integrable_zero hx.le)
    (fun L hL => (slice_left continuousOn_funE hL).sub continuousOn_const)
    (fun x L hx hL hne => (hD x L hx hL hne).KE.sub_const _) ⟨C, fun x L h1 h2 hL hne => ?_⟩ hg
  have hx : 0 < x := by linarith
  rw [mul_one]
  exact H x L hx h2 hL (hD x L hx hL hne)

theorem hasDerivAt_outE (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intE x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outE (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_E (h := intE) (w := fun L => 1 / (L + 4)) (d := 1) hK hD
    (fun x L => by unfold intE; ring)
    (fun L hL => (abs_inv hL).trans (by linarith [half_le_one hL]))
    (fun x hx => integrable_e hx.le) hg

theorem hasDerivAt_outU0 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intU0 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outU0 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_E (h := intU0) (w := loopJ) (d := 30) hK hD (fun _ _ => rfl)
    (fun L hL => (abs_J hL).trans (by linarith [half_le_one hL]))
    (fun x hx => integrable_u0 hx.le) hg

theorem hasDerivAt_outU1 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intU1 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outU1 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_E (h := intU1) (w := fun L => loopJ L / (L + 4)) (d := 30) hK hD
    (fun x L => by unfold intU1; ring)
    (fun L hL => (abs_div_four hL (abs_J hL)).trans (by linarith [half_le_one hL]))
    (fun x hx => integrable_u1 hx.le) hg

omit hK hD in
theorem ratio_mul_le {L x C : ℝ} (hL : 0 < L) (h : |x| ≤ C * half L) :
    L / (L + 4) * |x| ≤ C * half L :=
  (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by linarith)).2 (by linarith))).trans h

theorem hasDerivAt_outN2 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intN2 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outN2 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_N (h := intN2) (w := fun L => 1 / (L + 4) / (L + 4)) (d := 1) hK hD
    (fun x L => by unfold intN2; rw [div_div, mul_one_div, ← pow_two])
    (fun L hL => ratio_mul_le hL (abs_div_four hL (abs_inv hL)))
    (fun x hx => integrable_n2 hx.le) hg

theorem hasDerivAt_outN1 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intN1 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outN1 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_N (h := intN1) (w := fun L => 1 / (L + 4)) (d := 1) hK hD
    (fun x L => by unfold intN1; ring) (fun L hL => ratio_mul_le hL (abs_inv hL))
    (fun x hx => integrable_n1 hx.le) hg

theorem hasDerivAt_outNl (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intNL x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outNl (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_N (h := intNL) (w := fun L => 1 / L) (d := 1) hK hD
    (fun x L => by unfold intNL; ring)
    (fun L hL => by
      rw [abs_of_pos (by positivity)]
      refine le_of_eq_of_le ?_ (inv_half hL)
      field_simp)
    (fun x hx => integrable_nl hx.le) hg

theorem hasDerivAt_outV0 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intV0 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outV0 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_N (h := intV0) (w := loopJ) (d := 30) hK hD (fun _ _ => rfl)
    (fun _ hL => ratio_mul_le hL (abs_J hL)) (fun _ hx => integrable_v0 hx.le) hg

theorem hasDerivAt_outV1 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intV1 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outV1 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_N (h := intV1) (w := fun L => loopJ L / (L + 4)) (d := 30) hK hD
    (fun x L => by unfold intV1; ring)
    (fun L hL => ratio_mul_le hL (abs_div_four hL (abs_J hL)))
    (fun x hx => integrable_v1 hx.le) hg

theorem hasDerivAt_outF (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intF x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outF (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, hC, H⟩ := slope_F (by linarith : 0 ≤ 2 * K)
  refine hasDerivAt_product (h := intF) (w := fun L => loopJ L / (L + 4)) hK
    (fun x L => by unfold intF; ring) (fun x hx => integrable_f hx.le)
    (fun L hL => slice_left continuousOn_funF hL)
    (fun x L hx hL hne => (hD x L hx hL hne).KF) ⟨C * 30, fun x L h1 h2 hL hne => ?_⟩ hg
  have hh := half_pos' hL
  have hj := loopJ_pos hL
  refine weight_le (H x L (by linarith) h2 hL) le_rfl ?_
  rw [abs_of_pos (by positivity)]
  calc _ = C * half L * (L / (L + 4)) * loopJ L := by ring
    _ ≤ C * half L * 1 * (30 * half L) := by
      have := loopJ_le_half hL
      have : L / (L + 4) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      gcongr
    _ = _ := by ring

theorem hasDerivAt_outQ0 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intQ0 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outQ0 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_Q (h := intQ0) (w := loopJ) (d := 30) hK hD (fun _ _ => rfl)
    (fun L hL => (abs_J hL).trans (le_mul_of_one_le_right
      (by have := half_pos' hL; positivity) (by linarith)))
    (fun x hx => integrable_q0 hx.le) hg

theorem hasDerivAt_outQl (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intQL x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outQl (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_Q (h := intQL) (w := fun L => loopJ L * L) (d := 30) hK hD
    (fun x L => by unfold intQL; ring)
    (fun L hL => by
      rw [abs_mul, abs_of_pos hL]
      have := abs_J hL
      have := half_pos' hL
      gcongr
      linarith)
    (fun x hx => integrable_ql hx.le) hg

theorem hasDerivAt_outXx (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intX x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outXx (∫ L in Ioi (0 : ℝ), g L) K := by
  obtain ⟨C, -, H⟩ := slope_X (by linarith : 0 < K / 2) (by linarith : K / 2 ≤ 2 * K)
  refine hasDerivAt_product (h := intX) (f := fun x L => funQ x L * L ^ 2 - loopJ x / 2)
    (w := loopJ) hK (fun _ _ => rfl) (fun x hx => integrable_xx hx)
    (fun L hL => ((slice_left continuousOn_funQ hL).mul continuousOn_const).sub
      (continuousOn_loopJ.div_const _))
    (fun x L hx hL hne => ((hD x L hx hL hne).KQ.mul_const _).sub
      ((hD x L hx hL hne).KJ.div_const 2)) ⟨C * 30, fun x L h1 h2 hL hne => ?_⟩ hg
  exact weight_le (H x L h1 h2 hL (hD x L (by linarith) hL hne)) (abs_J hL)
    (le_of_eq (by ring))

theorem hasDerivAt_outB0 (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intB0 x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outB0 (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_A (h := intB0) (w := loopJ) (d := 30) hK hD (fun _ _ => rfl) (fun _ hL => abs_J hL)
    (fun _ hx => integrable_b0 hx.le) hg

theorem hasDerivAt_outSg (hg : ∀ L, 0 < L → K ≠ L → HasDerivAt (fun x => intS x L) (g L) K) :
    IntegrableOn g (Ioi 0) ∧ HasDerivAt outSg (∫ L in Ioi (0 : ℝ), g L) K :=
  outer_A (h := intS) (w := fun L => (1 + loopJ L) * (1 / (L + 4))) (d := 2) hK hD
    (fun x L => by unfold intS; ring)
    (fun L hL => by
      have h1 := loopJ_pos hL
      have h2 := loopJ_le_one hL
      have h3 := half_pos' hL
      refine weight_le (a := 2) (b := 1 * half L) ?_ (abs_inv hL) (le_of_eq (by ring))
      rw [abs_of_pos (by linarith)]
      linarith)
    (fun x hx => integrable_sg hx.le) hg

end

end

end QED.FourLoop.DressedLoop.Num.Outer

end
