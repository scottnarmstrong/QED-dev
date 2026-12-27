/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphContour
public import QED.FourLoop.SetFour.JointSoft

/-!
# The contour without shift, with the size of the denominators at rest

`Touches.bound` bounds a line which touches the mass shell by `|k|⁻²`. The denominator is smaller
than that only for energies of order `|k|²`: its size is at least a constant times `|k|² + |k₀|`.
`restSize k` is the factor which this leaves, and a derivative in the transfer costs only its square
root, since `|k| ≤ |D|^(1/2)`.

* `drift`: the logarithmic derivative of the product of the denominators in the transfer;
* `bound_rest`: the bound of the integrand and of its derivative in the transfer, if the
  contributions to `drift` of the touching lines outside the set `r` cancel;
* `tendsto_rest`: if this bound is integrable, the integral over the shifted contour tends to the
  absolutely convergent integral over the contour without shift.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.ChainProof.SetECtProj
open QED.TotalProof.Lbl (electronDen sqE)
open QED.FourLoop.OpenPhoton (restSize one_le_restSize restSize_pos)

namespace QED.FourLoop.Ring

/-- **The contour without shift**, for an arbitrary integrable bound `G`. -/
theorem tendsto_of_bound (F : Integrand) {b : Fin F.L → ℝ} {s : F.ι → Bool} {β₀ : ℝ}
    (h : Touches F.lines b s β₀) {G : (Fin F.L → Fin 4 → ℝ) → ℝ} (hi : Integrable G)
    (hG : ∀ {a : Fin 3} {P : ℂ → (Fin F.L → Fin 4 → ℂ) → ℂ}, F.lines.Numer a P F.deg →
      ∃ K, 0 ≤ K ∧ ∀ β, 0 ≤ β → β ≤ β₀ → ∀ ℓ : Fin F.L → Fin 4 → ℝ,
        (∀ i, s i = true → rowv (F.lines.row i) ℓ ≠ 0) →
          (∀ i, F.lines.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i ≠ 0) ∧
          ‖F.lines.ratF a P 0 0 (shiftPt I (fun k => β * b k) ℓ)‖ ≤ K * G ℓ ∧
          ‖F.lines.dratF a P (shiftPt I (fun k => β * b k) ℓ)‖ ≤ K * G ℓ) (m : ℝ) :
    Integrable (fun ℓ => F.proj m (shiftPt I 0 ℓ)) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, F.proj m (shiftPt I (fun k => β * b k) ℓ)) (𝓝[>] 0)
        (𝓝 (∫ ℓ, F.proj m (shiftPt I 0 ℓ))) := by
  have hzero : (fun k => (0 : ℝ) * b k) = 0 := by funext; simp
  -- one component
  have key (x : ProjIx) : (∃ K, ∀ β, 0 ≤ β → β ≤ β₀ → ∀ᵐ ℓ,
        ‖F.vec m (shiftPt I (fun k => β * b k) ℓ) x‖ ≤ K * G ℓ) ∧
      ∀ᵐ ℓ, Tendsto (fun β : ℝ => F.vec m (shiftPt I (fun k => β * b k) ℓ) x) (𝓝[>] 0)
        (𝓝 (F.vec m (shiftPt I 0 ℓ) x)) := by
    have hw (ℓ : Fin F.L → Fin 4 → ℝ) :
        Continuous fun β : ℝ => shiftPt I (fun k => β * b k) ℓ := by
      refine continuous_pi fun r => continuous_pi fun μ => ?_
      refine Fin.cases ?_ (fun j => ?_) μ <;> simp only [shiftPt, Fin.cons_zero, Fin.cons_succ] <;>
        fun_prop
    rcases x with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
    · obtain ⟨K, -, hK⟩ := hG (F.numer 0 μ i j)
      refine ⟨⟨K, fun β h0 h1 => h.ae_ne.mono fun ℓ hℓ => (hK β h0 h1 ℓ hℓ).2.1⟩,
        h.ae_ne.mono fun ℓ hℓ => ?_⟩
      have h1 := (hK 0 le_rfl h.pos.le ℓ hℓ).1
      have h2 := (ProjLines.analyticAt_ratF (F.numer 0 μ i j) (x := (0, _)) h1).continuousAt.comp
        (f := fun β : ℝ => ((0 : ℂ), shiftPt I (fun k => β * b k) ℓ)) (x := 0)
        (continuous_const.prodMk (hw ℓ)).continuousAt
      have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [Function.comp_def, hzero] at h3
      exact h3
    · obtain ⟨K, hK0, hK⟩ := hG (F.numer a μ i j)
      refine ⟨⟨|m| * K, fun β h0 h1 => h.ae_ne.mono fun ℓ hℓ => ?_⟩, h.ae_ne.mono fun ℓ hℓ => ?_⟩
      · simp only [Integrand.vec, Sum.elim_inr]
        rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK β h0 h1 ℓ hℓ).2.2 (abs_nonneg _)
      · have h1 := (hK 0 le_rfl h.pos.le ℓ hℓ).1
        have h2 := ((ProjLines.analyticAt_ratF (F.numer a μ i j)
          (x := (0, _)) h1).fderiv.continuousAt.comp
            (f := fun β : ℝ => ((0 : ℂ), shiftPt I (fun k => β * b k) ℓ)) (x := 0)
            (continuous_const.prodMk (hw ℓ)).continuousAt).clm_apply
              (continuousAt_const (y := ((1 : ℂ), (0 : Fin F.L → Fin 4 → ℂ))))
        have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simp only [Function.comp_def, hzero] at h3
        exact h3.const_mul (m : ℂ)
  have hev : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β ∧ β ≤ β₀ := Ioc_mem_nhdsGT h.pos
  have hmeas (x : ProjIx) : ∀ᶠ β : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      fun ℓ => F.vec m (shiftPt I (fun k => β * b k) ℓ) x :=
    hev.mono fun β hβ => (Integrand.integrable_vec (h.gap β hβ.1 hβ.2) x).aestronglyMeasurable
  have hint (x : ProjIx) : Integrable fun ℓ => F.vec m (shiftPt I 0 ℓ) x := by
    obtain ⟨⟨K, hK⟩, hl⟩ := key x
    obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    have hu' := hu.eventually (hmeas x)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hu'
    refine (hi.const_mul K).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ℓ => F.vec m (shiftPt I (fun k => u (n + N) * b k) ℓ) x)
      (fun n => hN _ (Nat.le_add_left _ _)) ?_) ?_
    · exact hl.mono fun ℓ hℓ => hℓ.comp (hu.comp (tendsto_add_atTop_nat N))
    · have := hK 0 le_rfl h.pos.le
      simpa only [hzero] using this
  have hlim (x : ProjIx) : Tendsto (fun β : ℝ => ∫ ℓ, F.vec m (shiftPt I (fun k => β * b k) ℓ) x)
      (𝓝[>] 0) (𝓝 (∫ ℓ, F.vec m (shiftPt I 0 ℓ) x)) := by
    obtain ⟨⟨K, hK⟩, hl⟩ := key x
    exact tendsto_integral_filter_of_dominated_convergence _ (hmeas x)
      (hev.mono fun β hβ => hK β hβ.1.le hβ.2) (hi.const_mul K) hl
  constructor
  · simp only [Integrand.proj, seLin_eq_sum (F.vec _ _)]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  · have h1 := (seLin.continuous_of_finiteDimensional.tendsto
      (fun x => ∫ ℓ, F.vec m (shiftPt I 0 ℓ) x)).comp (tendsto_pi_nhds.2 hlim)
    rw [seLin_integral hint] at h1
    refine h1.congr' (hev.mono fun β hβ => ?_)
    exact seLin_integral fun x => Integrand.integrable_vec (h.gap β hβ.1 hβ.2) x

/-! ### The size of the lines -/

variable {L : ℕ} {ι : Type*} {S : ProjLines L ι} {b : Fin L → ℝ} {s : ι → Bool} {β₀ : ℝ}

/-- The factor of a line: `restSize` if it touches the mass shell. -/
noncomputable def restWeightOf (S : ProjLines L ι) (s : ι → Bool) (i : ι)
    (ℓ : Fin L → Fin 4 → ℝ) : ℝ := if s i then restSize (rowv (S.row i) ℓ) else 1

theorem restWeightOf_pos (i : ι) (ℓ : Fin L → Fin 4 → ℝ) : 0 < restWeightOf S s i ℓ := by
  unfold restWeightOf
  split_ifs
  exacts [restSize_pos _, one_pos]

theorem electronDen_le (k : Fin 4 → ℝ) : ‖electronDen 1 k‖ ≤ 4 * ‖k‖ ^ 2 + 2 * |k 0| := by
  have h (μ) : k μ ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k μ) 2
  have h1 : sqE k ≤ 4 * ‖k‖ ^ 2 := by
    calc sqE k ≤ ∑ _μ : Fin 4, ‖k‖ ^ 2 := Finset.sum_le_sum fun μ _ => h μ
      _ = _ := by simp
  have h0 : 0 ≤ sqE k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold electronDen
  refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · rwa [norm_real, Real.norm_of_nonneg h0]
  · simp

/-- **The size of the denominators**, uniform in the shift. -/
theorem Touches.inv_den_le [Fintype ι] (h : Touches S b s β₀) {e : ℝ} (he : 0 < e)
    (hoff : ∀ β, 0 ≤ β → β ≤ β₀ → ∀ i, s i = true → e ≤ |S.off (fun k => β * b k) i|)
    (a : Fin 3) : ∃ K, 0 < K ∧ ∀ β, 0 ≤ β → β ≤ β₀ → ∀ (ℓ : Fin L → Fin 4 → ℝ) (i : ι),
      (s i = true → rowv (S.row i) ℓ ≠ 0) →
        S.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i ≠ 0 ∧
        ‖(S.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i)⁻¹‖ ≤
          K * (((1 + ‖rowv (S.row i) ℓ‖) ^ 2)⁻¹ * restWeightOf S s i ℓ) ∧
        ‖rowv (S.row i) ℓ‖ * ‖(S.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i)⁻¹‖ ≤
          K * √(restWeightOf S s i ℓ) := by
  obtain ⟨c, δ, hc, hδ, hδ1, hden⟩ := h.le_den a
  set A := 4 / c + 1 / e
  have hA : 0 < A := by positivity
  have hsq : 0 ≤ A / c := by positivity
  refine ⟨2 * A + 2 / c + 1 / c + √(A / c), by positivity, fun β h0 h1 ℓ i hk => ?_⟩
  set k := rowv (S.row i) ℓ with hkdef
  set D := S.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i with hD
  have hn := norm_nonneg k
  have hl := hden β h0 h1 ℓ 0 i (by
    rw [norm_zero]
    exact mul_nonneg hδ.le lineSize_nonneg)
  have hA2 : 0 ≤ 2 * A := by positivity
  have hc1 : 0 < 1 / c := by positivity
  have hc2 : 0 < 2 / c := by positivity
  have hs0 := Real.sqrt_nonneg (A / c)
  cases hs : s i
  · -- a line off the mass shell
    simp only [lineSize, hs, Bool.false_eq_true, ite_false, ← hkdef] at hl
    change c * (1 + ‖k‖) ^ 2 ≤ ‖D‖ at hl
    have hp : 0 < c * (1 + ‖k‖) ^ 2 := by positivity
    have hDp := hp.trans_le hl
    have h2 : ‖D⁻¹‖ ≤ 1 / c * ((1 + ‖k‖) ^ 2)⁻¹ := by
      rw [norm_inv]
      refine (inv_anti₀ hp hl).trans (le_of_eq ?_)
      field_simp
    refine ⟨norm_pos_iff.1 hDp, h2.trans ?_, ?_⟩
    · simp only [restWeightOf, hs, Bool.false_eq_true, ite_false, mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    · simp only [restWeightOf, hs, Bool.false_eq_true, ite_false, Real.sqrt_one, mul_one]
      refine (mul_le_mul_of_nonneg_left h2 hn).trans ?_
      have h3 : ‖k‖ * ((1 + ‖k‖) ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        nlinarith
      calc ‖k‖ * (1 / c * ((1 + ‖k‖) ^ 2)⁻¹) = 1 / c * (‖k‖ * ((1 + ‖k‖) ^ 2)⁻¹) := by ring
        _ ≤ 1 / c * 1 := mul_le_mul_of_nonneg_left h3 hc1.le
        _ ≤ _ := by linarith
  · -- a line which touches it
    simp only [lineSize, hs, ite_true, zero_add, ← hkdef] at hl
    change c * ‖k‖ ^ 2 ≤ ‖D‖ at hl
    have hk0 : 0 < ‖k‖ := norm_pos_iff.2 (hk hs)
    have hDp : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hl
    have him : 2 * e * |k 0| ≤ ‖D‖ := by
      have h2 := Complex.abs_im_le_norm D
      have h3 : D = S.den a 0 ((0 : ℝ) : ℂ) (shiftPt I (fun k => β * b k) ℓ) i := by simp [hD]
      have h4 : D.im = -(2 * S.off (fun k => β * b k) i * k 0) := by
        rw [h3, ProjLines.den_shiftPt_real, shiftDen_im]
        simp only [I_re, I_im, zero_mul, zero_add, one_mul, sub_zero, hkdef]
      rw [h4, abs_neg, abs_mul, abs_mul, abs_two] at h2
      refine le_trans ?_ h2
      have := hoff β h0 h1 i hs
      gcongr
    have hE := electronDen_le k
    have hEp : 0 < ‖electronDen 1 k‖ :=
      lt_of_lt_of_le (by positivity) (LoopB.sq_le_electronDen 1 k)
    have h4 : ‖electronDen 1 k‖ ≤ A * ‖D‖ := by
      have e1 : ‖k‖ ^ 2 ≤ 1 / c * ‖D‖ := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
        linarith
      have e2 : 2 * |k 0| ≤ 1 / e * ‖D‖ := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ he]
        linarith
      calc _ ≤ 4 * (1 / c * ‖D‖) + 1 / e * ‖D‖ := by linarith
        _ = _ := by simp only [A]; ring
    have hinv : ‖D‖⁻¹ ≤ A * ‖electronDen 1 k‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hEp, inv_mul_le_iff₀ hDp]
      linarith
    have hW : restWeightOf S s i ℓ = 1 + ‖electronDen 1 k‖⁻¹ := by
      simp only [restWeightOf, hs, ite_true, restSize, ← hkdef]
    have hEi : 0 < ‖electronDen 1 k‖⁻¹ := inv_pos.2 hEp
    have hkD : ‖k‖ ^ 2 * ‖D‖⁻¹ ≤ 1 / c := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hDp hc]
      linarith
    refine ⟨norm_pos_iff.1 hDp, ?_, ?_⟩
    · rw [hW, norm_inv, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc ‖D‖⁻¹ * (1 + ‖k‖) ^ 2 ≤ ‖D‖⁻¹ * (2 + 2 * ‖k‖ ^ 2) := by
            gcongr
            nlinarith [sq_nonneg (1 - ‖k‖)]
        _ = 2 * ‖D‖⁻¹ + 2 * (‖k‖ ^ 2 * ‖D‖⁻¹) := by ring
        _ ≤ 2 * (A * ‖electronDen 1 k‖⁻¹) + 2 * (1 / c) := by gcongr
        _ = 2 * A * ‖electronDen 1 k‖⁻¹ + 2 / c := by ring
        _ ≤ _ := by nlinarith
    · rw [norm_inv]
      have h5 : (‖k‖ * ‖D‖⁻¹) ^ 2 ≤ A / c * restWeightOf S s i ℓ := by
        rw [hW]
        calc (‖k‖ * ‖D‖⁻¹) ^ 2 = (‖k‖ ^ 2 * ‖D‖⁻¹) * ‖D‖⁻¹ := by ring
          _ ≤ 1 / c * (A * ‖electronDen 1 k‖⁻¹) := by gcongr
          _ = A / c * ‖electronDen 1 k‖⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hsq
      refine (Real.le_sqrt_of_sq_le h5).trans ?_
      rw [Real.sqrt_mul hsq]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-! ### The derivative in the transfer -/

variable [Fintype ι]

/-- Half the logarithmic derivative of the product of the denominators in the transfer. -/
noncomputable def drift (S : ProjLines L ι) (T : Finset ι) (a : Fin 3) (b : Fin L → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  ∑ i ∈ T, ((S.c i * rowv (S.row i) ℓ a.succ : ℝ) : ℂ) * (S.den a 0 0 (shiftPt I b ℓ) i)⁻¹

theorem hasDerivAt_den (hq : ∀ i (j : Fin 3), S.q i j.succ = 0) (a : Fin 3) (b : Fin L → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (i : ι) : HasDerivAt (fun t : ℂ => S.den a 0 t (shiftPt I b ℓ) i)
      (2 * ((S.c i * rowv (S.row i) ℓ a.succ : ℝ) : ℂ)) 0 := by
  have e : (fun t : ℂ => S.den a 0 t (shiftPt I b ℓ) i) = fun t : ℂ =>
      S.den a 0 ((0 : ℝ) : ℂ) (shiftPt I b ℓ) i +
        (t * (2 * ((S.c i * rowv (S.row i) ℓ a.succ : ℝ) : ℂ)) + t ^ 2 * (S.c i : ℂ) ^ 2) := by
    funext t
    rw [ProjLines.den_shiftPt_sub, hq]
    push_cast
    ring
  rw [e]
  have h := (((hasDerivAt_id (0 : ℂ)).mul_const
    (2 * ((S.c i * rowv (S.row i) ℓ a.succ : ℝ) : ℂ))).add
      (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const ((S.c i : ℂ) ^ 2))).const_add
        (S.den a 0 ((0 : ℝ) : ℂ) (shiftPt I b ℓ) i)
  simpa using h

/-- The derivative of the integrand in the transfer. -/
theorem dratF_eq (hq : ∀ i (j : Fin 3), S.q i j.succ = 0) {a : Fin 3} {d : ι → ℕ}
    {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} (hP : S.Numer a P d) (b : Fin L → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (h0 : ∀ i, S.den a 0 0 (shiftPt I b ℓ) i ≠ 0) :
    S.dratF a P (shiftPt I b ℓ) =
      deriv (fun t => P t (shiftPt I b ℓ)) 0 * ∏ i, (S.den a 0 0 (shiftPt I b ℓ) i)⁻¹ -
        2 * S.ratF a P 0 0 (shiftPt I b ℓ) * drift S Finset.univ a b ℓ := by
  classical
  set w := shiftPt I b ℓ
  have h1 : HasDerivAt (fun t => P t w) (deriv (fun t => P t w) 0) 0 :=
    ((hP.an (0, w)).differentiableAt.comp (0 : ℂ) (f := fun t : ℂ => (t, w))
      (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
  have h2 := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => (S.den a 0 t w i)⁻¹) fun i _ => (hasDerivAt_den hq a b ℓ i).fun_inv (h0 i)
  have h3 := h1.mul h2
  refine (ProjLines.hasDerivAt_ratF_point hP h0).unique (h3.congr_deriv ?_)
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl ?_
  rw [ProjLines.ratF, drift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ (fun i => (S.den a 0 0 w i)⁻¹) (Finset.mem_univ i), smul_eq_mul]
  simp only [show shiftPt I b ℓ = w from rfl]
  have := h0 i
  field_simp

/-- The bound of the integrand and of its derivative on the contour without shift. -/
noncomputable def restBound (S : ProjLines L ι) (d : ι → ℕ) (s r : ι → Bool)
    (ℓ : Fin L → Fin 4 → ℝ) : ℝ :=
  S.maj d ℓ * (∏ i, restWeightOf S s i ℓ) *
    (1 + ∑ i with r i = true, √(restWeightOf S s i ℓ))

/-- **The bound of the integrand and of its derivative**, uniform in the shift. In the derivative
the touching lines outside the set `r` do not contribute. -/
theorem Touches.bound_rest (h : Touches S b s β₀) {e : ℝ} (he : 0 < e)
    (hoff : ∀ β, 0 ≤ β → β ≤ β₀ → ∀ i, s i = true → e ≤ |S.off (fun k => β * b k) i|)
    {r : ι → Bool} (hr : ∀ β, 0 ≤ β → β ≤ β₀ → ∀ (a : Fin 3) (ℓ : Fin L → Fin 4 → ℝ),
      drift S {i | s i = true ∧ r i = false} a (fun k => β * b k) ℓ = 0)
    {a : Fin 3} {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ} (hP : S.Numer a P d) :
    ∃ K, 0 ≤ K ∧ ∀ β, 0 ≤ β → β ≤ β₀ → ∀ ℓ : Fin L → Fin 4 → ℝ,
      (∀ i, s i = true → rowv (S.row i) ℓ ≠ 0) →
        (∀ i, S.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i ≠ 0) ∧
        ‖S.ratF a P 0 0 (shiftPt I (fun k => β * b k) ℓ)‖ ≤ K * restBound S d s r ℓ ∧
        ‖S.dratF a P (shiftPt I (fun k => β * b k) ℓ)‖ ≤ K * restBound S d s r ℓ := by
  classical
  obtain ⟨K₁, hK₁, hden⟩ := h.inv_den_le he hoff a
  obtain ⟨K₂, hK₂, hqx⟩ := h.qx_le a
  obtain ⟨C, hC, hg⟩ := hP.growth
  set B := C * ∏ i, (K₂ ^ d i * K₁)
  have hB : 0 ≤ B := by positivity
  set N : ℝ := ∑ i, |S.c i|
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set T : ℝ := ∑ i : ι, N * K₁
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨B * (1 + 2 * (T + N * K₁)), by positivity, fun β h0 h1 ℓ hℓ => ?_⟩
  set w := shiftPt I (fun k => β * b k) ℓ
  have hD (i) := hden β h0 h1 ℓ i (hℓ i)
  have hne (i) : S.den a 0 0 w i ≠ 0 := (hD i).1
  have hW (i) : 0 < restWeightOf S s i ℓ := restWeightOf_pos i ℓ
  have hm : 0 ≤ S.maj d ℓ := ProjLines.maj_nonneg d ℓ
  set M := S.maj d ℓ * ∏ i, restWeightOf S s i ℓ
  have hM : 0 ≤ M := mul_nonneg hm (Finset.prod_nonneg fun i _ => (hW i).le)
  set V := ∑ i with r i = true, √(restWeightOf S s i ℓ)
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  -- the numerator times the denominators
  have key {x : ℂ} (hx : ‖x‖ ≤ C * ∏ i, (K₂ * (1 + ‖rowv (S.row i) ℓ‖)) ^ d i) :
      ‖x * ∏ i, (S.den a 0 0 w i)⁻¹‖ ≤ B * M := by
    rw [norm_mul, norm_prod]
    calc _ ≤ (C * ∏ i, (K₂ * (1 + ‖rowv (S.row i) ℓ‖)) ^ d i) *
          ∏ i, (K₁ * (((1 + ‖rowv (S.row i) ℓ‖) ^ 2)⁻¹ * restWeightOf S s i ℓ)) := by
          refine mul_le_mul hx (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
            fun i _ => (hD i).2.1) (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      _ = B * M := by
          simp only [B, M, ProjLines.maj]
          rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
            ← Finset.prod_mul_distrib]
          refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
          rw [mul_pow]
          ring
  have hPt (t : ℂ) (ht : ‖t‖ ≤ 1) :
      ‖P t w‖ ≤ C * ∏ i, (K₂ * (1 + ‖rowv (S.row i) ℓ‖)) ^ d i := by
    refine (hg t w ht).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => by positivity) fun i _ => ?_) hC)
    exact pow_le_pow_left₀ (by positivity) (hqx β h0 h1 ℓ t i ht) _
  have hrat : ‖S.ratF a P 0 0 w‖ ≤ B * M := key (hPt 0 (by simp))
  have hder : ‖deriv (fun t => P t w) 0‖ ≤ C * ∏ i, (K₂ * (1 + ‖rowv (S.row i) ℓ‖)) ^ d i := by
    have hd : Differentiable ℂ fun t : ℂ => P t w := fun t =>
      (hP.an (t, w)).differentiableAt.comp t (f := fun t : ℂ => (t, w))
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have := norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl
      fun t ht => hPt t (mem_sphere_zero_iff_norm.1 ht).le
    simpa using this
  -- the logarithmic derivative
  have hone (i) : ‖((S.c i * rowv (S.row i) ℓ a.succ : ℝ) : ℂ) * (S.den a 0 0 w i)⁻¹‖ ≤
      N * K₁ * √(restWeightOf S s i ℓ) := by
    have h2 : |S.c i| ≤ N := Finset.single_le_sum (f := fun i => |S.c i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
    calc _ ≤ N * ‖rowv (S.row i) ℓ‖ * ‖(S.den a 0 0 w i)⁻¹‖ := by
          gcongr
          exact ProjLines.norm_succ_le _ _
      _ = N * (‖rowv (S.row i) ℓ‖ * ‖(S.den a 0 0 w i)⁻¹‖) := mul_assoc _ _ _
      _ ≤ N * (K₁ * √(restWeightOf S s i ℓ)) := mul_le_mul_of_nonneg_left (hD i).2.2 hN
      _ = _ := (mul_assoc _ _ _).symm
  have hdrift : ‖drift S Finset.univ a (fun k => β * b k) ℓ‖ ≤ T + N * K₁ * V := by
    have e1 : drift S Finset.univ a (fun k => β * b k) ℓ =
        drift S {i | ¬(s i = true ∧ r i = false)} a (fun k => β * b k) ℓ := by
      have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => s i = true ∧ r i = false) fun i =>
          ((S.c i * rowv (S.row i) ℓ a.succ : ℝ) : ℂ) * (S.den a 0 0 w i)⁻¹
      have h3 := hr β h0 h1 a ℓ
      unfold drift at h3 ⊢
      rw [← h2, h3, zero_add]
    rw [e1]
    calc _ ≤ ∑ i with ¬(s i = true ∧ r i = false), N * K₁ * √(restWeightOf S s i ℓ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hone i)
      _ ≤ ∑ i, (N * K₁ + if r i = true then N * K₁ * √(restWeightOf S s i ℓ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun i _ => ?_
          have p1 : 0 ≤ N * K₁ := by positivity
          have p2 : 0 ≤ N * K₁ * √(restWeightOf S s i ℓ) := by positivity
          cases hsi : s i <;> cases hri : r i <;> simp [restWeightOf, hsi]
          · linarith
          · linarith
          · linarith
      _ = T + N * K₁ * V := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [T, V, Finset.mul_sum]
  have hR : restBound S d s r ℓ = M * (1 + V) := rfl
  have hBM : 0 ≤ B * M := mul_nonneg hB hM
  refine ⟨hne, hrat.trans ?_, ?_⟩
  · rw [hR]
    calc B * M = B * M * (1 * 1) := by ring
      _ ≤ B * M * ((1 + 2 * (T + N * K₁)) * (1 + V)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ zero_le_one (by positivity)) hBM
          · linarith [mul_nonneg hN hK₁.le]
          · linarith
      _ = _ := by ring
  · rw [dratF_eq h.rest hP _ ℓ hne, hR]
    refine (norm_sub_le _ _).trans ((add_le_add (key hder) (?_ : _ ≤ 2 * (B * M) *
      (T + N * K₁ * V))).trans ?_)
    · rw [norm_mul, norm_mul, norm_ofNat]
      gcongr
    · calc B * M + 2 * (B * M) * (T + N * K₁ * V) = B * M * (1 + 2 * (T + N * K₁ * V)) := by ring
        _ ≤ B * M * ((1 + 2 * (T + N * K₁)) * (1 + V)) := by
            refine mul_le_mul_of_nonneg_left ?_ hBM
            nlinarith [mul_nonneg hT hV, mul_nonneg hN hK₁.le, mul_nonneg (mul_nonneg hN hK₁.le) hV]
        _ = _ := by ring

/-- **The contour without shift**, with the bound `restBound`. -/
theorem tendsto_rest (F : Integrand) {b : Fin F.L → ℝ} {s r : F.ι → Bool} {β₀ : ℝ}
    (h : Touches F.lines b s β₀) {e : ℝ} (he : 0 < e)
    (hoff : ∀ β, 0 ≤ β → β ≤ β₀ → ∀ i, s i = true → e ≤ |F.lines.off (fun k => β * b k) i|)
    (hr : ∀ β, 0 ≤ β → β ≤ β₀ → ∀ (a : Fin 3) (ℓ : Fin F.L → Fin 4 → ℝ),
      drift F.lines {i | s i = true ∧ r i = false} a (fun k => β * b k) ℓ = 0)
    (hi : Integrable (restBound F.lines F.deg s r)) (m : ℝ) :
    Integrable (fun ℓ => F.proj m (shiftPt I 0 ℓ)) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, F.proj m (shiftPt I (fun k => β * b k) ℓ)) (𝓝[>] 0)
        (𝓝 (∫ ℓ, F.proj m (shiftPt I 0 ℓ))) :=
  tendsto_of_bound F h hi (fun hP => h.bound_rest he hoff hr hP) m

end QED.FourLoop.Ring

end
