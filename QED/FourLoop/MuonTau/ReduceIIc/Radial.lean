module

public import QED.FourLoop.MuonTau.ReduceIIc.Selection
public import QED.FourLoop.MuonTau.ReduceIIc.Profile

/-! Exchange the folded line with the radial shell functionals. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.ChainPilot.Same.Folded (mass mass_pos supported)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
open QED.ChainProof.SetCRegDisp
open QED.FourLoop.Shares (tail_eq radial_shell radialD_shell Near kappa kappaD flip flipD cut gap)
open QFT.Corner (J square both)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

private theorem triple_integrable (hp : Physical P H) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (triple P T) (Ioi 0) := by
  have h := ChainPilot.Cubic.integrableOn_line3_shift hp.photon (hp.photon.trans hp.ordered)
    hT hp.hm (le_refl 0)
  simpa only [zero_add, triple] using h

/-- The full folded line can be integrated jointly with any bounded radial kernel. -/
theorem Physical.chainWeight_radial (hp : Physical P H) {κ : ℝ → ℝ} {B : ℝ}
    (hκ : Measurable κ) (hB : ∀ K > 0, |κ K| ≤ B) :
    Integrable (fun w : (ℝ × ℝ) × ℝ => chainWeight P H w.1 *
      triple P (mass w.1.1) w.2 * κ w.2) (square.prod (volume.restrict (Ioi 0))) := by
  let F := fun w : (ℝ × ℝ) × ℝ => chainWeight P H w.1 * triple P (mass w.1.1) w.2 * κ w.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 one_pos)
  have hma := hp.toFermions.chainWeight_measurable
  have hmm : Measurable mass := by unfold mass; fun_prop
  have hF : Measurable F := ((hma.comp measurable_fst).mul
    ((ChainPilot.Cubic.measurable_line3 P.m P.mγ P.Λ).comp
      ((hmm.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))).mul
    (hκ.comp measurable_snd)
  have hT {v : ℝ × ℝ} (hv : v.1 ∈ J) : 1 ≤ mass v.1 :=
    (by norm_num : (1 : ℝ) ≤ 4).trans (supported hv)
  have hb {v : ℝ × ℝ} (hv : v.1 ∈ J) (K : ℝ) (hK : K ∈ Ioi (0 : ℝ)) :
      ‖F (v,K)‖ ≤ |chainWeight P H v| * B * triple P (mass v.1) K := by
    have hk : 0 ≤ triple P (mass v.1) K := ChainPilot.Cubic.line3_nonneg hp.photon (hp.photon.trans hp.ordered)
      (mass_pos hv) hp.hm hK.le
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_left (hB K hK) (by positivity)).trans_eq (by ring)
  have hi {v : ℝ × ℝ} (hv : v.1 ∈ J) : Integrable (fun K => F (v,K)) (volume.restrict (Ioi 0)) :=
    ((triple_integrable hp (mass_pos hv)).const_mul (|chainWeight P H v| * B)).mono'
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (fun K hK => hb hv K hK))
  refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨both.mono fun v hv => hi hv.1, ?_⟩
  refine (hp.toFermions.chainWeight_integrable.abs.mul_const (B * cap P)).mono'
    hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [both] with v hv
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (setIntegral_mono_on (hi hv.1).norm
    ((triple_integrable hp (mass_pos hv.1)).const_mul (|chainWeight P H v| * B))
    measurableSet_Ioi (fun K hK => hb hv.1 K hK)).trans ?_
  rw [integral_const_mul, mul_assoc]
  have ht := (tail_bound hp.electronPhysical (hT hv.1)).2
  rw [tail_eq] at ht
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB0) (abs_nonneg _)

/-- Absolute convergence of the normalized chain line. -/
theorem Physical.chainLine_integrable (hp : Physical P H) : IntegrableOn (lineC P H) (Ioi 0) := by
  have hi := hp.chainWeight_radial (κ := fun _ => 1) measurable_const (B := 1) (by simp)
  have hh := hi.integral_prod_right
  refine hh.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
  change (∫ v, chainWeight P H v * triple P (mass v.1) K * 1 ∂square) = _
  simp only [mul_one]
  exact hp.chainLine_spectral hK

/-- Integrating a bounded radial test commutes with the signed folded line. -/
theorem Physical.chainLine_radial (hp : Physical P H) {κ : ℝ → ℝ} {B : ℝ}
    (hκ : Measurable κ) (hB : ∀ K > 0, |κ K| ≤ B) :
    ∫ K in Ioi (0 : ℝ), lineC P H K * κ K =
      ∫ v, chainWeight P H v * (∫ K in Ioi (0 : ℝ), triple P (mass v.1) K * κ K) ∂square := by
  have hi := hp.chainWeight_radial hκ hB
  refine Eq.trans ?_ ((integral_integral_swap (f := fun v K => chainWeight P H v *
    triple P (mass v.1) K * κ K) hi).symm.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
    rw [integral_mul_const, hp.chainLine_spectral hK]
  · exact integral_congr_ae (.of_forall fun v => by simp only [mul_assoc]; exact integral_const_mul _ _)

/-- The slope reading of the full line is the folded average of the slopes. -/
theorem Physical.chainDerivative (hp : Physical P H) :
    derivative P (lineC P H) = ∫ v, chainWeight P H v * slope P (mass v.1) ∂square := by
  have hm := hp.hm
  have hn : Near P.m (-P.m) := ⟨hm, le_rfl, by linarith⟩
  have hk : Measurable (kappaD P.m (-P.m)) := by
    unfold kappaD flipD Shares.flip cut gap
    fun_prop
  rw [derivative, ← radialD_shell hm hp.chainLine_integrable]
  refine (hp.chainLine_radial hk (fun K hK => hn.slope hK)).trans ?_
  refine integral_congr_ae (both.mono fun v hv => ?_)
  exact congrArg (chainWeight P H v * ·) (radialD_shell hm (triple_integrable hp (mass_pos hv.1)))

/-- The value reading of the full line is the folded average of the shell values. -/
theorem Physical.chainShellVal (hp : Physical P H) :
    seShellVal (lineC P H) P.m = ∫ v, chainWeight P H v * shift P (mass v.1) ∂square := by
  have hm := hp.hm
  have hn : Near P.m (-P.m) := ⟨hm, le_rfl, by linarith⟩
  have hk : Measurable (kappa P.m (-P.m)) := by
    unfold kappa Shares.flip cut gap
    fun_prop
  apply mul_left_cancel₀ (neg_ne_zero.mpr hm.ne')
  rw [← radial_shell hm hp.chainLine_integrable, ← integral_const_mul]
  refine (hp.chainLine_radial hk (fun K hK => hn.bound hK)).trans ?_
  refine integral_congr_ae (both.mono fun v hv => ?_)
  refine (congrArg (chainWeight P H v * ·) (radial_shell hm (triple_integrable hp (mass_pos hv.1)))).trans ?_
  unfold shift
  ring

end QED.FourLoop.MuonTau

end

end
