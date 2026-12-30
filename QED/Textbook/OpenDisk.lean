/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyAmplitude

/-! # Uniform analytic bounds for propagator products on imaginary energies -/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical

namespace QED.PowerCounting

noncomputable section

variable {L : ℕ} {a : Row L} {q : Vec} {θ : Shift L} {m δ : ℝ}

private def imaginaryGrowth (m : ℝ) (q : Vec) : ℝ := 14 + |m| + 3*‖Fin.tail q‖

private theorem imaginaryGrowth_pos (m : ℝ) (q : Vec) : 0 < imaginaryGrowth m q := by
  unfold imaginaryGrowth
  positivity

private theorem imaginary_growth (h : Gap a q θ m δ) (x : Loops L) :
    1 + ‖lc a q (move θ I (times x) (spaces x))‖ ≤
      imaginaryGrowth m q * nu (reading a x) := by
  rw [move_line, time_space]
  let t := reading a (times x)
  let r := reading a (spaces x)
  let b := offset a q θ (spaces x)
  let y := Fin.tail q
  change 1 + ‖mk (I*t+b) (r+y)‖ ≤ imaginaryGrowth m q * (1+‖pack t r‖)
  have hb := (h.strict le_rfl (spaces x)).le
  have hnorm : ‖I*t+b‖ ≤ 10*|t|+|b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, norm_I]
    simp only [Real.norm_eq_abs]
    linarith [abs_nonneg t]
  have hi := components t r
  unfold imaginaryGrowth
  change 1 + ‖mk (I*t+b) (r+y)‖ ≤ (14+|m|+3*‖y‖)*(1+‖pack t r‖)
  linarith only [QED.ChainProof.SetALinkV.norm_mk_le (I*t+b) (r+y), hnorm,
    norm_add_le r y, hi.1, hi.2, norm_nonneg (pack t r), offset_bound hb,
    mul_nonneg (abs_nonneg m) (norm_nonneg (pack t r)),
    mul_nonneg (norm_nonneg y) (norm_nonneg (pack t r))]

private theorem imaginary_coercive (h : Gap a q θ m δ) {M : ℝ}
    (hm : m^2 ≤ M^2) (x : Loops L) :
    (nu (reading a x))^2 ≤
      (3840/δ) * ‖denC M 0 (lc a q (move θ I (times x) (spaces x)))‖ := by
  simp only [move_line, nu, time_space (x := x)]
  exact energy_space_bound energySlope_I h.positive h.small (h.margin _) hm _

variable {ι : Type} [Fintype ι] {rows : ι → Row L} {path : ℝ → ι → Vec}
variable {mass gap : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

/-- A Pauli–Villars subtracted product on the displaced imaginary-energy contour
admits a complex analytic extension in a common disk of the external parameter,
with an integrable majorant independent of that parameter. -/
theorem imaginary_disk_product (hθ : Continuous θ)
    (hl : ∀ i, ∀ M ∈ ms i, (mass i)^2 ≤ M^2)
    (hg : ∀ i, Gap (rows i) (path 0 i) θ (mass i) (gap i))
    (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₄ : Integrable (factorBound (E:=Vec) rows (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ)
    (hq : ∀ i, EntireLift (fun t => cv (path t i))) :
    UniformDisk (fun t x => lineG N rows (path t) ms 0 c (move θ I (times x) (spaces x))) := by
  choose u hu he using hq
  choose C hC hNc using hp
  let K (i : ι) : ℝ := 3840 / gap i
  let B (i : ι) := imaginaryGrowth (mass i) (path 0 i)
  have hK (i : ι) : 0 < K i := div_pos (by norm_num) (hg i).positive
  have hB (i : ι) : 0 < B i := imaginaryGrowth_pos _ _
  let U (i : ι) := prices (C i) (B i + 1) (d i) (ms i) (fun _ => 2*K i)
  let base (i : ι) (x : Loops L) := lc (rows i) (path 0 i) (move θ I (times x) (spaces x))
  let w (i : ι) (z : ℂ) (x : Loops L) := base i x + (u i z - cv (path 0 i))
  let F (z : ℂ) (x : Loops L) := c * ∏ i, N i (w i z x) * dProdC 0 (ms i) (w i z x)
  refine ⟨F, ⟨_, h₄.const_mul (‖c‖ * ∏ i, U i), ?_⟩, ?_⟩
  · have hv : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i,
        ‖u i z - cv (path 0 i)‖ ≤ PowerCounting.reach (K i) (B i) := by
      apply eventually_all.mpr
      intro i
      have hz : ‖u i 0 - cv (path 0 i)‖ < PowerCounting.reach (K i) (B i) := by
        rw [show u i 0 = cv (path 0 i) by simpa only [ofReal_zero] using he i 0,
          sub_self, norm_zero]
        exact reach_pos (hK i) (hB i)
      exact (((hu i).continuous.sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const hz).mono fun _ h => h.le
    filter_upwards [hv] with z hz
    have hco (i : ι) (M : ℝ) (hM : M ∈ ms i) (x : Loops L) :
        nu (reading (rows i) x)^2 ≤ 2*K i * ‖denC M 0 (w i z x)‖ :=
      shifted_bound (hK i) (hB i) (one_le_nu _) (hz i) (imaginary_growth (hg i) x)
        (imaginary_coercive (hg i) (hl i M hM) x)
    have hD (i : ι) (x : Loops L) : DifferentiableAt ℂ (dProdC 0 (ms i)) (w i z x) := by
      apply diff_list
      intro M hM hn
      have ht := hco i M hM x
      rw [hn, norm_zero, mul_zero] at ht
      exact (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_nu _))).not_ge ht
    refine ⟨continuous_const.mul (continuous_finsetProd _ fun i _ => ?_), fun x => ⟨?_, ?_⟩⟩
    · have hw : Continuous (w i z) :=
        ((differentiable_lc _ _).continuous.comp (energy_move_cont hθ I)).add continuous_const
      apply Continuous.mul ((hN i).continuous.comp hw)
      exact continuous_iff_continuousAt.mpr fun x =>
        (hD i x).continuousAt.comp (f := w i z) hw.continuousAt
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_finsetProd fun i _ => ?_) c
      have hw : DifferentiableAt ℂ (fun v => w i v x) z :=
        (differentiableAt_const _).add ((hu i z).sub_const _)
      exact ((hN i _).comp z hw).mul
        ((hD i x).comp (f := fun v => w i v x) (g := dProdC 0 (ms i)) z hw)
    · simp only [F, norm_mul, norm_prod, factorBound, mul_assoc, ← Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => by
          rw [← norm_mul]
          apply price_bound (hC i) (hNc i) (hd i) 0 _ (lt_of_lt_of_le one_pos (one_le_nu _))
          · have hδ := (le_min_iff.mp (hz i)).1
            have hb := imaginary_growth (hg i) x
            have hn := norm_add_le (base i x) (u i z - cv (path 0 i))
            change 1 + ‖w i z x‖ ≤ (B i + 1) * nu (reading (rows i) x)
            rw [add_mul, one_mul]
            dsimp only [w, B, base] at *
            linarith only [hδ, hb, hn, one_le_nu (reading (rows i) x)]
          · intro M
            exact (mul_pos (by norm_num) (hK i)).le
          · exact fun M hM => hco i M hM x)
        (norm_nonneg _)
  · intro t
    funext x
    have hh (i : ι) : w i t x = lc (rows i) (path t i) (move θ I (times x) (spaces x)) := by
      unfold w base
      rw [he, lc_shift (rows i) _ (path 0 i) (path t i)]
    simp only [F, lineG, hh]

end

end QED.PowerCounting

end
