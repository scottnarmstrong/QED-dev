/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.ProperTimes
public import QED.FourLoop.GroupV.Link.RotatedBound

/-!
# The rotation of the photon energies
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.ChainPilot.KS (Physical)
open Filter Topology Set MeasureTheory
open scoped BigOperators Classical Matrix.Norms.Operator

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Below threshold, every pole stays away from a ray in the closed first quadrant. -/
private theorem turnDenom_lower (Q a ε : ℝ)
    {z : ℂ} (hzr : 0 ≤ z.re) (hzi : 0 ≤ z.im) (t : ℝ) :
    min (Q-a^2) ε ≤ ‖turnDenom Q a ε z t‖ := by
  let x := a + z.re * t
  let y := z.im * t
  have hRe : (turnDenom Q a ε z t).re = Q - x^2 + y^2 := by
    simp only [turnDenom, x, y, pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
    ring
  have hIm : (turnDenom Q a ε z t).im = -(2 * x * y) - ε := by
    simp only [turnDenom, x, y, pow_two, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
    ring
  by_cases hx : 0 ≤ t*x
  · have hxy : 0 ≤ x*y := by dsimp [y]; nlinarith [mul_nonneg hzi hx]
    calc
      _ ≤ ε := min_le_right _ _
      _ ≤ -(turnDenom Q a ε z t).im := by rw [hIm]; linarith
      _ ≤ _ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  · have ht : x * (x-a) ≤ 0 := by
      have h : t*x ≤ 0 := le_of_not_ge hx
      dsimp only [x] at *
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hzr h]
    have hsq : x^2 ≤ a^2 := by nlinarith only [ht, sq_nonneg (x-a)]
    calc
      _ ≤ Q-a^2 := min_le_left _ _
      _ ≤ (turnDenom Q a ε z t).re := by rw [hRe]; nlinarith [sq_nonneg y]
      _ ≤ _ := Complex.re_le_norm _

/-- A nonzero scale with nonnegative real and imaginary parts gives a uniform quadratic bound. -/
private theorem turnDenom_inv {Q a ε : ℝ} (hQ : a^2 < Q) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → 1/2 ≤ ‖z‖ → ∀ t : ℝ,
      ‖(turnDenom Q a ε z t)⁻¹‖ ≤ K * (1+t^2)⁻¹ := by
  let δ := min (Q-a^2) ε
  let c : ℂ := ((Q-a^2 : ℝ) : ℂ) - (ε : ℂ) * Complex.I
  let B := 1 + 8*‖c‖ + 16*|a|^2
  have hδ : 0 < δ := lt_min (sub_pos.mpr hQ) hε
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨8 + B/δ, by positivity, fun z hzr hzi hz t => ?_⟩
  let W := turnDenom Q a ε z t
  let s := z * (t : ℂ)
  have hW : δ ≤ ‖W‖ := turnDenom_lower Q a ε hzr hzi t
  have hWpos : 0 < ‖W‖ := hδ.trans_le hW
  have hlarge : ‖s‖^2 ≤ ‖W‖ + (‖c‖ + 2 * |a| * ‖s‖) := by
    have heq : -(s^2) = W - (c - 2*(a : ℂ)*s) := by
      simp only [s, W, turnDenom, c, Complex.ofReal_sub, Complex.ofReal_pow]
      ring
    have h := norm_sub_le W (c - 2 * (a : ℂ) * s)
    rw [← heq, norm_neg, norm_pow] at h
    apply h.trans
    apply add_le_add_right
    refine (norm_sub_le ..).trans_eq ?_
    simp [Real.norm_eq_abs]
  have hz' : |t|/2 ≤ ‖s‖ := by
    rw [show ‖s‖ = ‖z‖ * |t| by simp [s, Real.norm_eq_abs]]
    nlinarith only [mul_le_mul_of_nonneg_right hz (abs_nonneg t)]
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ |t|/2) (norm_nonneg _)).2 hz'
  rw [div_pow, sq_abs] at hsquare
  have hfinal : 1+t^2 ≤ (8 + B/δ) * ‖W‖ := by
    calc
      _ ≤ 8*‖W‖ + B := by
        dsimp [B]
        nlinarith only [hlarge, hsquare, sq_nonneg (‖s‖ - 2 * |a|)]
      _ ≤ _ := by
        rw [add_mul]
        apply add_le_add_right
        calc
          B = (B/δ)*δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  change ‖W⁻¹‖ ≤ _
  rw [norm_inv, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hWpos, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), one_mul]
  exact hfinal

/-- A bounded energy scale keeps the numerator linear in the real energy variable. -/
private theorem energyMom_bound (a R : ℝ) (v : Fin 3 → ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) (t : ℝ) :
    ‖energyMom a z (Fin.cons t v)‖ ≤ (1+|a|+R+‖v‖) * (1+|t|) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [energyMom, ite_true, Fin.cons_zero]
    calc
      _ ≤ ‖(a : ℂ)‖ + ‖z * (t : ℂ)‖ := norm_add_le _ _
      _ ≤ |a|+R*|t| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) _
      _ ≤ _ := by
        nlinarith only [abs_nonneg a, abs_nonneg t, norm_nonneg v, hR,
          mul_nonneg (abs_nonneg a) (abs_nonneg t), mul_nonneg (norm_nonneg v) (abs_nonneg t)]
  · simp only [energyMom, Fin.succ_ne_zero, ite_false, Fin.cons_succ, Complex.norm_real]
    apply (norm_le_pi_norm v j).trans
    nlinarith only [abs_nonneg a, abs_nonneg t, norm_nonneg v, hR,
      mul_nonneg (abs_nonneg a) (abs_nonneg t), mul_nonneg (norm_nonneg v) (abs_nonneg t),
      mul_nonneg hR (abs_nonneg t)]

/-- The closed quarter ring in which the contour is rotated. -/
private def scaleDomain (R : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- Rotate a homogeneous family to the imaginary axis, taking its endpoint by dominated
convergence. -/
private theorem rotate_axis {n : ℕ} (f : ℂ → (Fin n → ℝ) → ℂ)
    (hom : ∀ z t (r : ℝ), 0 < r → f z (r • t) = f (r * z) t)
    (hb : ∀ R : ℝ, ∃ g : (Fin n → ℝ) → ℝ, Integrable g ∧
      ∀ z ∈ scaleDomain R, ∀ t, ‖f z t‖ ≤ g t)
    (hd : ∀ t z, 0 ≤ z.re → 0 ≤ z.im → DifferentiableAt ℂ (fun w => f w t) z)
    (hm : ∀ z, 0 ≤ z.re → 0 ≤ z.im → AEStronglyMeasurable (f z) volume) :
    (∫ t, f 1 t) = Complex.I ^ n * ∫ t, f Complex.I t := by
  let G := QED.Integration.ThreeLoop.scaledIntegral f
  have hslope (x : ℝ) (hx : 0 < x) : G (x + Complex.I) = G 1 := by
    let s := x⁻¹
    let h := s + 1
    have hs : 0 < s := inv_pos.mpr hx
    have hsh : s < h := lt_add_of_pos_right _ zero_lt_one
    obtain ⟨g, hg, hbound⟩ := hb (2+h)
    have hrect (z : ℂ) (hz : z ∈ QED.Integration.ThreeLoop.rotRect h) :
        z ∈ scaleDomain (2+h) := by
      rcases hz with ⟨ha, hb', hc, hd'⟩
      have ha' : 0 ≤ z.re := by linarith
      refine ⟨ha', hc, ha.trans (Complex.re_le_norm _), ?_⟩
      exact (Complex.norm_le_abs_re_add_abs_im z).trans
        (by rw [abs_of_nonneg ha', abs_of_nonneg hc]; linarith)
    have hEq := QED.Integration.ThreeLoop.integral_eq_rotate hom (hs.trans hsh) hg
      (fun z hz => hbound z (hrect z hz))
      (fun t z hz => hd t z (hrect z hz).1 (hrect z hz).2.1)
      (fun z hz => hm z (hrect z hz).1 (hrect z hz).2.1) hs hsh
    have hG : G 1 = G (1 + (s : ℂ) * Complex.I) := by
      simpa [G, QED.Integration.ThreeLoop.scaledIntegral] using hEq
    have hScale := QED.Integration.ThreeLoop.scaledIntegral_mul_ofReal hom
      (1 + (s : ℂ) * Complex.I) hx
    have hx' : (x : ℂ) * (1 + (s : ℂ) * Complex.I) = (x : ℂ) + Complex.I := by
      rw [mul_add, mul_one, ← mul_assoc, ← Complex.ofReal_mul]
      simp [s, hx.ne']
    rw [hx'] at hScale
    exact hScale.trans hG.symm
  obtain ⟨g, hg, hbound⟩ := hb 2
  have hmem (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      (x : ℂ) + Complex.I ∈ scaleDomain 2 := by
    have hzr : ((x : ℂ) + Complex.I).re = x := by simp
    have hzi : ((x : ℂ) + Complex.I).im = 1 := by simp
    refine ⟨by simpa [hzr], by simp [hzi], ?_, ?_⟩
    · have hi := Complex.abs_im_le_norm ((x : ℂ) + Complex.I)
      rw [hzi, abs_one] at hi
      linarith
    · have hz := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + Complex.I)
      rw [hzr, hzi, abs_one, abs_of_nonneg hx] at hz
      linarith
  have hc : Tendsto (fun x : ℝ => (x : ℂ) + Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) := by
    have h : Continuous fun x : ℝ => (x : ℂ) + Complex.I := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hint : Tendsto (fun x : ℝ => ∫ t, f ((x : ℂ) + Complex.I) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, f Complex.I t)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact hm _ (hmem x hx.1.le hx.2.le).1 (hmem x hx.1.le hx.2.le).2.1
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact ae_of_all _ (hbound _ (hmem x hx.1.le hx.2.le))
    · exact ae_of_all _ fun t =>
        ((hd t Complex.I (by simp) (by simp)).continuousAt.tendsto).comp hc
  have hlim : Tendsto (fun x : ℝ => G ((x : ℂ) + Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (G Complex.I)) := (hc.pow n).mul hint
  have hlim' : Tendsto (fun x : ℝ => G ((x : ℂ) + Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (G 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact (hslope x hx.1).symm
  simpa [G, QED.Integration.ThreeLoop.scaledIntegral] using tendsto_nhds_unique hlim' hlim

/-- The shifted complex denominators stay nonzero throughout the closed quadrant. -/
private theorem energy_pole_free {M a ε : ℝ} (ha : a^2 < M^2) (hε : 0 < ε)
    {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (v : Momentum) :
    denom M ε (energyMom a z v) ≠ 0 := by
  have hQ : a^2 < M^2 + ∑ i : Fin 3, (v i.succ)^2 :=
    ha.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [denom_energyMom]
  exact norm_pos_iff.mp ((lt_min (sub_pos.mpr hQ) hε).trans_le
    (turnDenom_lower _ _ _ hr hi (v 0)))

/-- For fixed spatial momentum each scalar propagator decays quadratically in its energy. -/
private theorem energy_inverse {M a ε : ℝ} (ha : a^2 < M^2) (hε : 0 < ε) (v : Fin 3 → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → 1/2 ≤ ‖z‖ → ∀ t : ℝ,
      ‖(denom M ε (energyMom a z (Fin.cons t v)))⁻¹‖ ≤ K * (1+t^2)⁻¹ := by
  have hQ : a^2 < M^2 + ∑ i : Fin 3, (v i)^2 :=
    ha.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨K, hK, h⟩ := turnDenom_inv hQ hε
  refine ⟨K, hK, fun z hr hi hs t => ?_⟩
  simpa only [denom_energyMom, Fin.cons_succ, Fin.cons_zero] using h z hr hi hs t

/-- At fixed spatial momentum the photon subtraction gives fourth-order energy decay. -/
private theorem energy_photon_bound (P : Params) {a ε : ℝ}
    (hγ : a^2 < P.mγ^2) (hΛ : a^2 < P.Λ^2) (hε : 0 < ε) (v : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → 1/2 ≤ ‖z‖ → ∀ t : ℝ,
      ‖(1 / Complex.I) * photonDifference P ε (energyMom a z (Fin.cons t v))‖ ≤ C * ((1+t^2)⁻¹)^2
          := by
  obtain ⟨K, hK, hk⟩ := energy_inverse hγ hε v
  obtain ⟨L, hL, hl⟩ := energy_inverse hΛ hε v
  let c : ℂ := (P.Λ : ℂ)^2 - (P.mγ : ℂ)^2
  refine ⟨(‖c‖+1)*K*L, by positivity, fun z hr hi hs t => ?_⟩
  let p := energyMom a z (Fin.cons t v)
  let A := denom P.mγ ε p
  let B := denom P.Λ ε p
  have hA : A ≠ 0 := energy_pole_free hγ hε hr hi _
  have hB : B ≠ 0 := energy_pole_free hΛ hε hr hi _
  change ‖(1 / Complex.I) * photonDifference P ε p‖ ≤ _
  rw [norm_pvAt P ε p hA hB]
  calc
    _ ≤ (‖c‖+1) * (K*(1+t^2)⁻¹) * (L*(1+t^2)⁻¹) := by
      gcongr
      · linarith
      · exact hk z hr hi hs t
      · exact hl z hr hi hs t
    _ = _ := by ring

/-- A bounded scale and fixed spatial momentum give a uniform bound on an entire gap. -/
private theorem energy_line_bound (P : Params) (D : Ct) {a ε : ℝ} (ha : a^2 < P.m^2)
    (hε : 0 < ε) (R : ℝ) (v : Fin 3 → ℝ) (L : List ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ scaleDomain R, ∀ t : ℝ,
      ‖lineProduct (propPart P ε (energyMom a z (Fin.cons t v)))
        (contactPart P D (energyMom a z (Fin.cons t v))) L‖ ≤ C := by
  obtain ⟨K, hK, hK'⟩ := energy_inverse ha hε v
  obtain ⟨S, hS, hS'⟩ := slash_bound
  let X := {z : ℂ // z ∈ scaleDomain R} × ℝ
  let p : X → Reference.ComplexMomentum := fun x => energyMom a x.1 (Fin.cons x.2 v)
  let s : X → ℝ := fun x => 1 + |x.2|
  let W := 1+|a|+|R|+‖v‖
  have hW : 0 < W := by dsimp [W]; positivity
  have hs (x : X) : 0 < s x := by dsimp [s]; positivity
  have hslash (x : X) : ‖slashV (p x)‖ ≤ S * W * s x := by
    have hmem : x.1.val ∈ scaleDomain R := x.1.2
    refine (hS' _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hS.le
    exact energyMom_bound a _ v _ (hmem.2.2.2.trans (le_abs_self R)) x.2
  have hA : ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖propPart P ε (p x)‖ ≤ C * (s x)⁻¹ := by
    let B := 1+|P.m|+S*W
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨2*K*B, by positivity, fun x => ?_⟩
    have hz : x.1.val ∈ scaleDomain R := x.1.2
    have hInv := hK' x.1 hz.1 hz.2.1 hz.2.2.1 x.2
    have hn : ‖(P.m : ℂ) • (1 : SeSpinMatrix) - slashV (p x)‖ ≤ B * s x := by
      apply (norm_sub_le ..).trans
      simp only [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      refine (add_le_add_right (hslash x) _).trans ?_
      dsimp [s, B]
      nlinarith only [abs_nonneg x.2, abs_nonneg P.m, mul_nonneg (abs_nonneg P.m) (abs_nonneg x.2)]
    have hratio : (1+x.2^2)⁻¹ * s x ≤ 2 * (s x)⁻¹ := by
      simpa only [s, sq_abs] using decay_ratio |x.2| (abs_nonneg x.2)
    simp only [propPart, norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    calc
      _ ≤ (K*(1+x.2^2)⁻¹)*(B*s x) :=
        mul_le_mul hInv hn (norm_nonneg _) (by positivity)
      _ = K*B*((1+x.2^2)⁻¹*s x) := by ring
      _ ≤ 2*K*B*(s x)⁻¹ := by
        have hh := mul_le_mul_of_nonneg_left hratio (mul_nonneg hK.le hB.le)
        convert hh using 1
        ring
  have hB (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖contactPart P D (p x) k‖ ≤ C * s x := by
    let A := ‖gradedCounterterm P D.d₂ k‖
    let B := ‖gradedCounterterm P D.dm k * (P.m : ℂ)‖
    refine ⟨1 + A*(S*W) + B, by dsimp [A, B]; positivity, fun x => ?_⟩
    simp only [contactPart, norm_smul, norm_neg, Complex.norm_I, one_mul]
    apply (norm_add_le ..).trans
    simp only [norm_smul, norm_one, mul_one]
    have h : A * ‖slashV (p x)‖ ≤ A * (S*W*s x) :=
      mul_le_mul_of_nonneg_left (hslash x) (norm_nonneg _)
    have h1 : B ≤ B * s x := le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg _))
    change A * ‖slashV (p x)‖ + B ≤ _
    calc
      _ ≤ A * (S*W*s x) + B*s x := add_le_add h h1
      _ = (A*(S*W)+B)*s x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hs x).le
  obtain ⟨C, hC, h⟩ := line_bound (X := X) _ _ s hs hA hB L
  refine ⟨C, hC, fun z hz t => (h (⟨z,hz⟩,t)).trans ?_⟩
  exact mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (abs_nonneg _)))

/-- The enumeration used by the real routing agrees with the photon labels. -/
private def tagEquiv (u : PlacedWord) (h : u.photons = firstPhotons u.photonCount) (ho :
    u.photonCount ≤ 4) :
    ↥u.photons ≃ Fin u.photonCount where
  toFun i := ⟨i.val.val, by simpa [h, firstPhotons] using i.2⟩
  invFun j := ⟨⟨j.val, j.isLt.trans_le ho⟩, by simp [h, firstPhotons, j.isLt]⟩
  left_inv i := Subtype.ext (Fin.ext rfl)
  right_inv j := Fin.ext rfl

/-- Momenta from energies and spatial components. -/
private def combine (u : PlacedWord) (e : ↥u.photons ≃ Fin u.photonCount)
    (t : Fin u.photonCount → ℝ) (v : Fin u.photonCount → Fin 3 → ℝ) : ↥u.photons → Momentum :=
  fun i => Fin.cons (t (e i)) (v (e i))

/-- The integrand as a function of the direction of the contour. -/
private def turnKernel (P : Params) (D : Ct) (q : Projection) (z₀ : ℝ) (u : PlacedWord) (r :
    Contacts)
    (e : ↥u.photons ≃ Fin u.photonCount) (ε : ℝ) (v : Fin u.photonCount → Fin 3 → ℝ)
    (z : ℂ) (t : Fin u.photonCount → ℝ) : ℂ :=
  physicalKernel P D q z₀ u r ε (contour u (P.m*contourShift P) z (combine u e t v))

/-- A common scaling of all real energy variables is equivalent to scaling the complex parameter.
-/
private theorem turnKernel_hom (P : Params) (D : Ct) (q : Projection) (z₀ : ℝ) (u :
    PlacedWord) (r : Contacts)
    (e : ↥u.photons ≃ Fin u.photonCount) (ε : ℝ) (v : Fin u.photonCount → Fin 3 → ℝ)
    (z : ℂ) (t : Fin u.photonCount → ℝ) (s : ℝ) :
    turnKernel P D q z₀ u r e ε v z (s • t) = turnKernel P D q z₀ u r e ε v ((s : ℂ)*z) t := by
  unfold turnKernel
  congr 1
  funext i
  unfold contour
  split
  · rename_i hi
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [energyMom, combine, ite_true, Fin.cons_zero, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
      ring
    · simp [energyMom, combine, Fin.succ_ne_zero]
  · rfl

/-- The time and spatial components of a gap are the same signed sums of the active photons. -/
private theorem velocity_combine (u : PlacedWord) (e : ↥u.photons ≃ Fin u.photonCount)
    (t : Fin u.photonCount → ℝ) (v : Fin u.photonCount → Fin 3 → ℝ) (j : ℕ) :
    velocity u (combine u e t v) j =
      Fin.cons (-∑ i ∈ active u j, t (e i)) (-∑ i ∈ active u j, v (e i)) := by
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp only [velocity, Fin.cons_zero, Pi.neg_apply]
    congr 1
    exact map_sum (Pi.evalAddMonoidHom (fun _ : Fin 4 => ℝ) 0) (combine u e t v) (active u j)
  · simp only [velocity, Fin.cons_succ, Pi.neg_apply]
    congr 1
    have h1 := map_sum (Pi.evalAddMonoidHom (fun _ : Fin 4 => ℝ) k.succ)
      (combine u e t v) (active u j)
    have h2 := map_sum (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℝ) k)
      (fun i => v (e i)) (active u j)
    exact h1.trans h2.symm

/-- The contour bounds apply to every photon and gap in the deformed kernel. -/
private theorem contour_poles (P : Params) (u : PlacedWord) (hP : Physical P)
    {q : Projection} (hu : u.IsFor q) {z₀ : ℝ} (hz : IsNearShell P q z₀) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (y : ↥u.photons → Momentum) :
    (∀ i : ↥u.photons, denom P.mγ ε (contour u (P.m*contourShift P) z y i) ≠ 0) ∧
    (∀ i : ↥u.photons, denom P.Λ ε (contour u (P.m*contourShift P) z y i) ≠ 0) ∧
    (∀ i : Fin u.sites.length, i.val+1 ≠ u.sites.length →
      denom P.m ε (lineMomentum u (P.m*z₀) (contour u (P.m*contourShift P) z y) i) ≠ 0) := by
  obtain ⟨hγ, hΛ⟩ := photon_mass_bounds hP
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [contour, dite_eq_left i.2]
    exact energy_pole_free hγ hε hr hi _
  · intro i
    simp only [contour, dite_eq_left i.2]
    exact energy_pole_free hΛ hε hr hi _
  · intro i h
    rw [contour_mom (u := u)]
    exact energy_pole_free (gap_mass_bound hP hu hz i h) hε hr hi _

/-- For every admissible complex scale the energy slice is a continuous function of the real
inputs. -/
private theorem continuous_turnKernel (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts)
    (e : ↥u.photons ≃ Fin u.photonCount) (hP : Physical P)
    {q : Projection} (hq : q ≠ .pauli) (hu : u.IsFor q) {z₀ : ℝ} (hz : IsNearShell P q z₀)
    {ε : ℝ} (hε : 0 < ε)
    (v : Fin u.photonCount → Fin 3 → ℝ) {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    Continuous (turnKernel P D q z₀ u r e ε v z) := by
  unfold turnKernel
  have hpole (t : Fin u.photonCount → ℝ) :=
    contour_poles P u hP hu hz hε hr hi (combine u e t v)
  refine continuous_scalar_kernel P D hq z₀ u r continuous_const (fun i => ?_)
    (fun t => (hpole t).1) (fun t => (hpole t).2.1) (fun t => (hpole t).2.2)
  unfold contour
  split
  · rename_i hm
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [energyMom, combine, ite_true, Fin.cons_zero]
      have ht : Continuous fun t : Fin u.photonCount → ℝ => (t (e ⟨i,hm⟩) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_apply (e ⟨i,hm⟩))
      exact (ht.const_mul z).const_add ((P.m*contourShift P : ℝ) : ℂ)
    · simp only [energyMom, combine, Fin.succ_ne_zero, ite_false, Fin.cons_succ]
      exact continuous_const
  · exact continuous_const

/-- On a bounded set of scales the spin product has a bound independent of the energies. -/
private theorem turn_spin_bound (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts) (e :
    ↥u.photons ≃ Fin u.photonCount)
    (hP : Physical P) {q : Projection} (hu : u.IsFor q) {z₀ : ℝ} (hz₀ : IsNearShell P q z₀)
    {ε : ℝ} (hε : 0 < ε) (v : Fin u.photonCount → Fin 3 → ℝ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ scaleDomain R, ∀ t : Fin u.photonCount → ℝ,
      ‖spinPart u (vertexFactor P D r) (gaps P D u r z₀ ε
        (contour u (P.m*contourShift P) z (combine u e t v)))‖ ≤ C := by
  let a := P.m * contourShift P
  have hsite (i : Fin u.sites.length) : ∃ C : ℝ, 1 ≤ C ∧
      (i.val + 1 ≠ u.sites.length → ∀ z ∈ scaleDomain R, ∀ t : Fin u.photonCount → ℝ,
        ‖gaps P D u r z₀ ε (contour u a z (combine u e t v)) i‖ ≤ C) := by
    by_cases hi : i.val + 1 = u.sites.length
    · exact ⟨1, le_rfl, fun h => (h hi).elim⟩
    · obtain ⟨C, _, hC⟩ := energy_line_bound P D (gap_mass_bound hP hu hz₀ i hi)
        hε R (-∑ k ∈ active u (i.val+1), v (e k)) (contactsAt r i).2
      refine ⟨max C 1, le_max_right _ _, fun _ z hz t => ?_⟩
      dsimp only [gaps]
      rw [contour_mom (u := u), velocity_combine]
      exact (hC z hz _).trans (le_max_left _ _)
  choose A hA hgap using hsite
  let C := (‖sdRestSpinSum‖ * Fintype.card (↥u.photons → Fin 4)) *
    ∏ i : Fin u.sites.length, ((‖vertexFactor P D r i‖ * gammaBoundRot) * A i)
  have hC : 0 ≤ C := by
    have hγ : 0 ≤ gammaBoundRot := by unfold gammaBoundRot; positivity
    have hA0 (i : Fin u.sites.length) : 0 ≤ A i := zero_le_one.trans (hA i)
    dsimp [C]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) hγ) (hA0 i))
  refine ⟨C+1, by positivity, fun z hz t => ?_⟩
  have hnorm := spinTrace_bound u (vertexFactor P D r)
    (gaps P D u r z₀ ε (contour u a z (combine u e t v))) A
    (fun i => zero_le_one.trans (hA i)) (fun i _ => hA i) (fun i hi => hgap i hi z hz t)
  exact hnorm.trans (le_add_of_nonneg_right zero_le_one)

/-- The energy slice is dominated by a product of integrable one-variable photon weights. -/
private theorem turn_kernel_bound (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts) (e :
    ↥u.photons ≃ Fin u.photonCount)
    (hP : Physical P) {q : Projection} (hq : q ≠ .pauli) (hu : u.IsFor q)
    {z₀ : ℝ} (hz₀ : IsNearShell P q z₀) {ε : ℝ} (hε : 0 < ε) (v : Fin u.photonCount → Fin 3 →
        ℝ) (R : ℝ) :
    ∃ g : (Fin u.photonCount → ℝ) → ℝ, Integrable g ∧
      ∀ z ∈ scaleDomain R, ∀ t, ‖turnKernel P D q z₀ u r e ε v z t‖ ≤ g t := by
  let a := P.m * contourShift P
  obtain ⟨hγ, hΛ⟩ := photon_mass_bounds hP
  obtain ⟨S, hS, hspin⟩ := turn_spin_bound P D u r e hP hu hz₀ hε v R
  choose A hA hphoton using fun i : ↥u.photons => energy_photon_bound P hγ hΛ hε (v (e i))
  let G := fun t : ℝ => ((1+t^2)⁻¹)^2
  let C := (‖prefactor u‖ * (∏ i, A i) * S)
  have hG : Integrable G := by
    simpa only [G, inv_pow] using QED.Integration.integrable_inv_one_add_sq_pow 2 (by decide)
  have hprod : Integrable fun t : Fin u.photonCount → ℝ => ∏ i, G (t i) :=
    Integrable.fintype_prod (fun _ => hG)
  refine ⟨fun t => C * ∏ i, G (t i), hprod.const_mul C, fun z hz t => ?_⟩
  have hph : ‖∏ i : ↥u.photons, (1/Complex.I) *
      photonDifference P ε (contour u a z (combine u e t v) i)‖ ≤ (∏ i, A i) * ∏ i, G (t i) := by
    rw [norm_prod, ← e.prod_comp (fun i => G (t i)), ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    simp only [contour, dite_eq_left i.2, combine]
    exact hphoton i z hz.1 hz.2.1 hz.2.2.1 (t (e i))
  have hprodA : 0 ≤ ∏ i, A i := Finset.prod_nonneg fun i _ => (hA i).le
  have hprodG : 0 ≤ ∏ i, G (t i) := Finset.prod_nonneg fun i _ => by dsimp [G]; positivity
  unfold turnKernel
  rw [scalar_kernel P D hq, norm_mul, norm_mul]
  calc
    _ ≤ ‖prefactor u‖ * (((∏ i, A i) * ∏ i, G (t i)) * S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hph (hspin z hz t) (norm_nonneg _)
        (mul_nonneg hprodA hprodG)) (norm_nonneg _)
    _ = _ := by dsimp [C]; ring

/-- The momentum and slash operations preserve complex differentiability. -/
private theorem differentiable_mom {u : PlacedWord} {m : ℝ} {ξ : ℂ → Photon →
    Reference.ComplexMomentum} {z : ℂ}
    (h : ∀ i, DifferentiableAt ℂ (fun w => ξ w i) z) (j : ℕ) :
    DifferentiableAt ℂ (fun w => lineMomentum u m (ξ w) j) z := by
  unfold lineMomentum
  refine (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun i _ => ?_)
  split
  · exact h i
  · exact differentiableAt_const _

/-- Slashing is complex linear in the momentum components. -/
private theorem differentiable_slash {p : ℂ → Reference.ComplexMomentum} {z : ℂ}
    (hp : DifferentiableAt ℂ p z) : DifferentiableAt ℂ (fun w => slashV (p w)) z := by
  unfold slashV
  refine DifferentiableAt.fun_sum fun i _ => ?_
  exact (DifferentiableAt.fun_sum fun j _ =>
    ((differentiableAt_pi.1 hp j)).const_mul (Minkowski.metric i j : ℂ)).smul_const (gamma i)

/-- The denominator is a complex polynomial in the deformed momentum. -/
private theorem differentiable_denom {M ε : ℝ} {p : ℂ → Reference.ComplexMomentum} {z : ℂ}
    (hp : DifferentiableAt ℂ p z) : DifferentiableAt ℂ (fun w => denom M ε (p w)) z := by
  simp only [denom, dot_self]
  have h (i : Fin 4) := differentiableAt_pi.1 hp i
  exact (((h 0).pow 2).neg.add (DifferentiableAt.fun_sum fun i _ =>
    (h i.succ).pow 2)).add_const _ |>.sub_const _

/-- The ordered gap product is holomorphic at a scale where its denominator is nonzero. -/
private theorem differentiable_line (P : Params) (D : Ct) (ε : ℝ) {p : ℂ →
    Reference.ComplexMomentum} {z : ℂ}
    (hp : DifferentiableAt ℂ p z) (hn : denom P.m ε (p z) ≠ 0) (L : List ℕ) :
    DifferentiableAt ℂ (fun w => lineProduct (propPart P ε (p w)) (contactPart P D (p w)) L) z := by
  have hA : DifferentiableAt ℂ (fun w => propPart P ε (p w)) z := by
    unfold propPart
    exact (differentiableAt_const (1/Complex.I)).smul
      (((differentiable_denom hp).inv hn).smul ((differentiableAt_const _).sub
          (differentiable_slash hp)))
  have hB (k : ℕ) : DifferentiableAt ℂ (fun w => contactPart P D (p w) k) z := by
    unfold contactPart
    exact (differentiableAt_const (-Complex.I)).smul
      (((differentiableAt_const (gradedCounterterm P D.d₂ k)).smul (differentiable_slash
          hp)).add_const _)
  induction L with
  | nil => exact hA
  | cons k ks ih => exact (ih.mul (hB k)).mul hA

/-- A product along a fixed finite list of holomorphic matrices is holomorphic. -/
private theorem differentiable_matrix_prod {ι : Type*} (F : ι → ℂ → SeSpinMatrix) (z : ℂ)
    (hF : ∀ i, DifferentiableAt ℂ (F i) z) (L : List ι) :
    DifferentiableAt ℂ (fun w => (L.map fun i => F i w).prod) z := by
  induction L with
  | nil => exact differentiableAt_const _
  | cons i is ih => exact (hF i).mul ih

/-- Holomorphic gap matrices give a holomorphic spin trace. -/
private theorem differentiable_spin (u : PlacedWord) (V : ℕ → ℂ) {J : ℂ → ℕ → SeSpinMatrix} {z : ℂ}
    (hJ : ∀ i : Fin u.sites.length, i.val+1 ≠ u.sites.length →
      DifferentiableAt ℂ (fun w => J w i) z) :
    DifferentiableAt ℂ (fun w => spinPart u V (J w)) z := by
  have hchain (ρ : ↥u.photons → Fin 4) :
      DifferentiableAt ℂ (fun w => (List.ofFn (sitePart u V (J w) ρ)).reverse.prod) z := by
    have hsite (i : Fin u.sites.length) : DifferentiableAt ℂ (fun w => sitePart u V (J w) ρ i) z :=
        by
      unfold sitePart
      dsimp only
      split
      · exact differentiableAt_const _
      · rename_i hi
        exact (hJ i hi).mul (differentiableAt_const _)
    simpa only [List.map_reverse, List.map_ofFn, Function.comp_def, id] using
      differentiable_matrix_prod (fun i w => sitePart u V (J w) ρ i) z hsite
        (List.ofFn (id : Fin u.sites.length → Fin u.sites.length)).reverse
  have hs : DifferentiableAt ℂ (fun w => ∑ ρ : ↥u.photons → Fin 4,
      (∏ l, sdTraceMetricSign (ρ l)) • (List.ofFn (sitePart u V (J w) ρ)).reverse.prod) z :=
    DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_const (∏ l, sdTraceMetricSign (ρ l))).smul (hchain ρ)
  let tr : SeSpinMatrix →L[ℂ] ℂ := (Matrix.traceLinearMap (n := Fin 4) (R :=
      ℂ) ℂ).toContinuousLinearMap
  unfold spinPart restTrace
  exact (tr.differentiableAt.comp z (hs.const_mul sdRestSpinSum)).div_const _

/-- The first quadrant keeps the deformed factors away from their poles. -/
private theorem differentiable_turnKernel (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts)
    (e : ↥u.photons ≃ Fin u.photonCount) (hP : Physical P)
    {q : Projection} (hq : q ≠ .pauli) (hu : u.IsFor q) {z₀ : ℝ} (hz : IsNearShell P q z₀)
    {ε : ℝ} (hε : 0 < ε)
    (v : Fin u.photonCount → Fin 3 → ℝ) (t : Fin u.photonCount → ℝ) {z : ℂ}
    (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    DifferentiableAt ℂ (fun w => turnKernel P D q z₀ u r e ε v w t) z := by
  let ξ := fun w : ℂ => contour u (P.m*contourShift P) w (combine u e t v)
  have hξ (i : Photon) : DifferentiableAt ℂ (fun w => ξ w i) z := by
    dsimp only [ξ, contour]
    split
    · apply differentiableAt_pi.2
      intro j
      by_cases hj : j = 0
      · simp only [energyMom, ite_eq_left hj]
        exact (differentiableAt_id.mul_const _).const_add _
      · simp only [energyMom, ite_eq_right hj]
        exact differentiableAt_const _
    · exact differentiableAt_const _
  have hPole := contour_poles P u hP hu hz hε hr hi (combine u e t v)
  have hph : DifferentiableAt ℂ (fun w => ∏ i : ↥u.photons,
      (1/Complex.I) * photonDifference P ε (ξ w i)) z := by
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    apply DifferentiableAt.const_mul
    change DifferentiableAt ℂ (fun w => (denom P.mγ ε (ξ w i))⁻¹ -
      (denom P.Λ ε (ξ w i))⁻¹) z
    exact ((differentiable_denom (hξ i)).inv (hPole.1 i)).sub
      ((differentiable_denom (hξ i)).inv (hPole.2.1 i))
  have hspin : DifferentiableAt ℂ (fun w =>
      spinPart u (vertexFactor P D r) (gaps P D u r z₀ ε (ξ w))) z := by
    refine differentiable_spin u _ fun i h => ?_
    exact differentiable_line P D ε (differentiable_mom hξ i) (hPole.2.2 i h) (contactsAt r i).2
  simp only [turnKernel, scalar_kernel P D hq]
  exact (hph.mul hspin).const_mul _

/-! ## Coordinate changes and the full integral -/

/-- The energies and the spatial components of all momenta. -/
private def momentumSplit (L : ℕ) :
    (Fin L → Momentum) ≃ᵐ ((Fin L → ℝ) × (Fin L → Fin 3 → ℝ)) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin L =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L))

/-- Energy and spatial coordinates give a product decomposition of Lebesgue measure. -/
private theorem momentumSplit_preserving (L : ℕ) :
    MeasurePreserving (momentumSplit L) volume (volume.prod volume) := by
  have h₁ := volume_preserving_pi (ι := Fin L) (fun _ =>
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have h₂ := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L)
  exact h₂.comp h₁

/-- The inverse coordinate split inserts the energy at coordinate zero. -/
private theorem momentumSplit_symm (L : ℕ) (p : (Fin L → ℝ) × (Fin L → Fin 3 → ℝ)) :
    (momentumSplit L).symm p = fun i => Fin.cons (p.1 i) (p.2 i) := by
  apply (momentumSplit L).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rfl
  · funext i j
    rfl

/-- The energies and the spatial components of the photon momenta. -/
private def photonSplit (u : PlacedWord) (e : ↥u.photons ≃ Fin u.photonCount) :
    ((Fin u.photonCount → ℝ) × (Fin u.photonCount → Fin 3 → ℝ)) ≃ᵐ (↥u.photons → Momentum) :=
  (momentumSplit u.photonCount).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ↥u.photons => Momentum) e.symm)

/-- Reindexing the photons also preserves volume. -/
private theorem photonSplit_preserving (u : PlacedWord) (e : ↥u.photons ≃ Fin u.photonCount) :
    MeasurePreserving (photonSplit u e) (volume.prod volume) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : ↥u.photons => Momentum) e.symm).comp
    ((momentumSplit_preserving u.photonCount).symm (momentumSplit u.photonCount))

/-- The measure-preserving coordinate map has the same routing as the energy slice. -/
private theorem photonSplit_apply (u : PlacedWord) (e : ↥u.photons ≃ Fin u.photonCount)
    (p : (Fin u.photonCount → ℝ) × (Fin u.photonCount → Fin 3 → ℝ)) :
    photonSplit u e p = combine u e p.1 p.2 := by
  unfold photonSplit
  rw [MeasurableEquiv.trans_apply, momentumSplit_symm]
  funext i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp [combine]

/-- The real-axis representation is obtained by reflection and translation of the energies. -/
private theorem realMom_contour (u : PlacedWord) (h : u.photons = firstPhotons u.photonCount) (ho :
    u.photonCount ≤ 4)
    (b : ℝ) (t : Fin u.photonCount → ℝ) (v : Fin u.photonCount → Fin 3 → ℝ) :
    unrotatedMomenta u.photonCount (fun i => Fin.cons (t i) (v i)) =
      contour u b 1 (combine u (tagEquiv u h ho) (-(t + fun _ => b)) (-v)) := by
  funext i
  have he : i ∈ u.photons ↔ i.val < u.photonCount := by simp [h, firstPhotons]
  by_cases hi : i ∈ u.photons
  · simp only [unrotatedMomenta, contour, dite_eq_left (he.mp hi), dite_eq_left hi]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [energyMom, combine, ite_true, Fin.cons_zero, one_mul, tagEquiv, Equiv.coe_fn_mk,
        Pi.neg_apply, Pi.add_apply, Complex.ofReal_neg, Complex.ofReal_add]
      ring
    · simp only [energyMom, combine, Fin.succ_ne_zero, ite_false, Fin.cons_succ, tagEquiv,
        Equiv.coe_fn_mk, Pi.neg_apply, Complex.ofReal_neg]
  · simp [unrotatedMomenta, contour, hi, (he.not.mp hi)]

/-- Rotation of each energy slice gives the shifted energy-first integral. -/
private theorem rotated_iterated (P : Params) (D : Ct) (u : PlacedWord) (r : Contacts)
    (hP : Physical P) {q : Projection} (hq : q ≠ .pauli) (hu : u.IsFor q)
    {z₀ : ℝ} (hz : IsNearShell P q z₀) (ht : u.photons = firstPhotons u.photonCount) {ε : ℝ} (hε :
        0 < ε) :
    TwoLoop.jointEnergyFirstIntegral u.photonCount (unrotatedIntegrand P D q z₀ u r ε) =
      ∫ v : Fin u.photonCount → Fin 3 → ℝ, ∫ t : Fin u.photonCount → ℝ,
        rotatedIntegrand P D q z₀ u r ε (combine u (tagEquiv u ht (Finset.card_le_univ u.photons))
            t v) := by
  have ho' : u.photonCount ≤ 4 := Finset.card_le_univ u.photons
  let e := tagEquiv u ht ho'
  let b := P.m * contourShift P
  let G := turnKernel P D q z₀ u r e ε
  have hrot (v : Fin u.photonCount → Fin 3 → ℝ) :
      (∫ t, G v 1 t) = Complex.I ^ u.photonCount * ∫ t, G v Complex.I t :=
    rotate_axis (G v) (fun z t s _ => turnKernel_hom P D q z₀ u r e ε v z t s)
      (turn_kernel_bound P D u r e hP hq hu hz hε v)
      (fun t z hr hi => differentiable_turnKernel P D u r e hP hq hu hz hε v t hr hi)
      (fun z hr hi => (continuous_turnKernel P D u r e hP hq hu hz hε v hr hi).aestronglyMeasurable)
  -- A real translation only changes the parametrization of the initial real axis.
  have href (v : Fin u.photonCount → Fin 3 → ℝ) :
      (∫ t : Fin u.photonCount → ℝ, G v 1 (-(t + fun _ => b))) = ∫ t : Fin u.photonCount → ℝ,
          G v 1 t := by
    calc
      _ = ∫ t : Fin u.photonCount → ℝ, G v 1 (-t) :=
        integral_add_right_eq_self (fun t : Fin u.photonCount → ℝ => G v 1 (-t)) (fun _ => b)
      _ = _ := integral_neg_eq_self _ volume
  unfold TwoLoop.jointEnergyFirstIntegral
  calc
    _ = ∫ v : Fin u.photonCount → Fin 3 → ℝ, ∫ t : Fin u.photonCount → ℝ, G (-v) 1 (-(t +
        fun _ => b)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [unrotatedIntegrand]
      rw [realMom_contour u ht ho' b t v]
      rfl
    _ = ∫ v : Fin u.photonCount → Fin 3 → ℝ, ∫ t : Fin u.photonCount → ℝ, G (-v) 1 t := by
      simp_rw [href]
    _ = ∫ v : Fin u.photonCount → Fin 3 → ℝ, ∫ t : Fin u.photonCount → ℝ, G v 1 t :=
      integral_neg_eq_self (fun v : Fin u.photonCount → Fin 3 → ℝ => ∫ t, G v 1 t) volume
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun v => ?_
      change (∫ t, G v 1 t) =
        ∫ t, rotatedIntegrand P D q z₀ u r ε (combine u e t v)
      rw [hrot v, ← integral_const_mul]
      rfl

/-- **The rotation of the photon energies** at a fixed Feynman prescription `ε`. -/
theorem integral_rotate : IntegralRotate := by
  intro P D hP q n _ hq u r hm z₀ hz ε hε _
  obtain ⟨hu, ht⟩ := member_key hm
  obtain ⟨C, _, hb⟩ := rotated_bound P D u r hP hq hu hz
  have hc := continuous_rotated P D u r hP hq hu hz
  have hI : Integrable (rotatedIntegrand P D q z₀ u r ε) :=
    ((integrable_majorant u.w).const_mul C).mono'
      ((hc.comp (continuous_const.prodMk continuous_id : Continuous fun y :
          Reference.PhotonMomenta u.w => (ε,y)))
        |>.aestronglyMeasurable) (ae_of_all _ (hb ε))
  refine ⟨hI, ?_⟩
  let e := tagEquiv u ht (Finset.card_le_univ u.photons)
  let E := photonSplit u e
  have hE := photonSplit_preserving u e
  have hpair : Integrable (rotatedIntegrand P D q z₀ u r ε ∘ E) (volume.prod volume) :=
    (hE.integrable_comp_emb E.measurableEmbedding).2 hI
  rw [rotated_iterated P D u r hP hq hu hz ht hε]
  calc
    _ = ∫ v, ∫ t, (rotatedIntegrand P D q z₀ u r ε ∘ E) (t,v) := by
      apply integral_congr_ae
      refine ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun t => ?_)
      exact congrArg (rotatedIntegrand P D q z₀ u r ε) ((photonSplit_apply u e (t,v)).symm)
    _ = ∫ p, (rotatedIntegrand P D q z₀ u r ε ∘ E) p ∂(volume.prod volume) :=
      (integral_prod_symm _ hpair).symm
    _ = _ := hE.integral_comp' _

end

end QED.FourLoop.GroupV.Link
