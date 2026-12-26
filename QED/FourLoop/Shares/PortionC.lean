/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.PortionA
public import QED.FourLoop.SetTwo.BalanceShares
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The portion of group II(c) is the on-shell share

The spectral form of the squared second-order polarization, `∫ adjusted · line₃ = K² π₁² D³`,
turns the shell functionals of the photon function into the superposition that defines the portion.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked.Coil
open QED.Numerical.Level (cleared)
open QED.ChainPilot.KS (Physical)
open Panel.Ports (Balance.derivative Single.units Balance.integrated Balance.band Balance.cap
  Balance.triple Balance.tail_bound Balance.slope Balance.shift)
open Panel.Photon (adjusted)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Corner (square J)
open QED.TwoLoop.UnitVPLink (photonD)
open QED.ChainProof.SetCRegDisp MeasureTheory QED.PowerCounting Set
noncomputable section

variable {P : Params} {D : Ct} {K T : ℝ} {κ : ℝ → ℝ} {C : ℝ}

/-- The photon function of group II(c). -/
def lineC (P : Params) (K : ℝ) : ℝ := K^2*KS.bubble P P K^2*photonD P.mγ P.Λ K^3

theorem at_mass (hp : Physical P) (hK : 0 < K) {v : ℝ × ℝ} (hv : v.1 ∈ J) :
    adjusted P v * Balance.triple P (mass v.1) K =
      K^2*photonD P.mγ P.Λ K^3 *
        QFT.Fold.applyTo (profileAt P) (QFT.Fold.resolvent (K/P.m^2)) v := by
  have hm := hp.hm
  have hγ := hp.hγ
  have hΛ := hp.hΛ
  have hx := hv.1
  have hb : 0 ≤ P.Λ^2-P.mγ^2 := by nlinarith [hp.hL]
  have hD : photonD P.mγ P.Λ K = (P.Λ^2-P.mγ^2)/((K+P.mγ^2)*(K+P.Λ^2)) := by
    rw [photonD]
    field_simp
    ring
  rw [adjusted,Balance.triple,Cubic.line3,QFT.Fold.applyTo,QFT.Fold.resolvent,hD,mass,
    abs_of_nonneg hb]
  field_simp

/-- **The spectral form of the photon function.** -/
theorem spectral_line (hp : Physical P) (hd : lower P D) (hK : 0 < K) :
    ∫ v, adjusted P v * Balance.triple P (mass v.1) K ∂square = lineC P K := by
  have hm := hp.hm
  have h := QFT.Fold.square_formula (Panel.Photon.suitable hp.toRegulated)
    (show 0 ≤ K/P.m^2 by positivity)
  rw [integral_congr_ae (g:=fun v => K^2*photonD P.mγ P.Λ K^3 *
    QFT.Fold.applyTo (profileAt P) (QFT.Fold.resolvent (K/P.m^2)) v)
    (QFT.Corner.both.mono fun v hv => at_mass hp hK hv.1),integral_const_mul]
  change _*QFT.Fold.fold _ _ = _
  rw [h.2,Panel.Photon.scaled hp hd hK.le,lineC]
  ring

/-- Fubini for a bounded kernel. -/
theorem spectral_radial (hp : Physical P) (hd : lower P D) (hκ : Measurable κ)
    (hC : ∀ K > 0, |κ K| ≤ C) :
    ∫ K in Ioi (0:ℝ), lineC P K*κ K =
      ∫ v, adjusted P v * (∫ K in Ioi (0:ℝ), Balance.triple P (mass v.1) K*κ K) ∂square := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
  have hma : Measurable (adjusted P) :=
    (QFT.Fold.weight_meas (Panel.Photon.suitable hp.toRegulated)).div (measurable_fst.pow_const _)
  have hmm : Measurable (fun v : ℝ × ℝ => mass v.1) := by unfold mass; fun_prop
  let F : (ℝ × ℝ) × ℝ → ℝ := fun w => adjusted P w.1 * Balance.triple P (mass w.1.1) w.2 * κ w.2
  have hF : Measurable F := ((hma.comp measurable_fst).mul
    ((Cubic.measurable_line3 P.m P.mγ P.Λ).comp
      ((hmm.comp measurable_fst).prodMk measurable_snd))).mul (hκ.comp measurable_snd)
  have hpos {T : ℝ} (hT : 0 < T) {K : ℝ} (hK : 0 < K) : 0 ≤ Balance.triple P T K :=
    Cubic.line3_nonneg hp.hγ hp.hΛ hT hp.hm hK.le
  have hti {T : ℝ} (hT : 0 < T) : IntegrableOn (Balance.triple P T) (Ioi 0) := by
    have h := Cubic.integrableOn_line3_shift hp.hγ hp.hΛ hT hp.hm le_rfl
    simp only [zero_add] at h
    exact h
  have hT {v : ℝ × ℝ} (hv : v.1 ∈ J) : 1 ≤ mass v.1 :=
    (by norm_num : (1:ℝ) ≤ 4).trans (Same.Folded.supported hv)
  have hkey {v : ℝ × ℝ} (hv : v.1 ∈ J) : ∀ K ∈ Ioi (0:ℝ),
      ‖F (v,K)‖ ≤ |adjusted P v| * C*Balance.triple P (mass v.1) K := by
    intro K hK
    have h0 := hpos (zero_lt_one.trans_le (hT hv)) hK
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg h0]
    calc _ ≤ |adjusted P v| * Balance.triple P (mass v.1) K*C :=
          mul_le_mul_of_nonneg_left (hC K hK) (by positivity)
      _ = _ := by ring
  have hs {v : ℝ × ℝ} (hv : v.1 ∈ J) : Integrable (fun K => F (v,K)) (volume.restrict (Ioi 0)) :=
    ((hti (zero_lt_one.trans_le (hT hv))).const_mul (|adjusted P v| * C)).mono'
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (hkey hv))
  have hi : Integrable F (square.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨QFT.Corner.both.mono fun v hv => hs hv.1,?_⟩
    refine ((Panel.Photon.adjusted_int hp.toRegulated).abs.mul_const (C*Balance.cap P)).mono'
      hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [QFT.Corner.both] with v hv
    have ht := hT hv.1
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (setIntegral_mono_on (hs hv.1).norm
      ((hti (zero_lt_one.trans_le ht)).const_mul (|adjusted P v| * C))
      measurableSet_Ioi (hkey hv.1)).trans ?_
    rw [integral_const_mul,mul_assoc]
    have hb := (Balance.tail_bound hp ht).2
    rw [tail_eq] at hb
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC0) (abs_nonneg _)
  have hsw := integral_integral_swap (f:=fun v K => F (v,K)) hi
  refine Eq.trans ?_ (hsw.symm.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
    simp only [F]
    rw [integral_mul_const,spectral_line hp hd hK]
  · refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [F,mul_assoc]
    exact integral_const_mul _ _

theorem shareOf_lineC (hp : Physical P) (hd : lower P D) (hi : IntegrableOn (lineC P) (Ioi 0)) :
    shareOf P (lineC P) = triple (Panel.Ports.Balance.portion P) := by
  have hm := hp.hm
  have hn : Near P.m (-P.m) := ⟨hm,le_rfl,by linarith⟩
  have hti (v : ℝ × ℝ) (hv : v.1 ∈ J) : IntegrableOn (Balance.triple P (mass v.1)) (Ioi 0) := by
    have hT : 0 < mass v.1 := Same.Folded.mass_pos hv
    have h := Cubic.integrableOn_line3_shift hp.hγ hp.hΛ hT hp.hm le_rfl
    simp only [zero_add] at h
    exact h
  have hk1 : Measurable (kappa P.m (-P.m)) := by
    unfold kappa flip cut gap
    fun_prop
  have hk2 : Measurable (kappaD P.m (-P.m)) := by
    unfold kappaD flipD flip cut gap
    fun_prop
  have h1 : Balance.derivative P (lineC P) = Balance.integrated P (Balance.slope P) := by
    rw [Balance.derivative,← radialD_shell hm hi]
    refine (spectral_radial hp hd hk2 fun K hK => hn.slope hK).trans ?_
    refine integral_congr_ae (QFT.Corner.both.mono fun v hv => ?_)
    exact congrArg (adjusted P v * ·) (radialD_shell hm (hti v hv.1))
  have h2 : -P.m*seShellVal (lineC P) P.m = -P.m*Balance.integrated P (Balance.shift P) := by
    rw [← radial_shell hm hi,Balance.integrated,← integral_const_mul]
    refine (spectral_radial hp hd hk1 fun K hK => hn.bound hK).trans ?_
    refine integral_congr_ae (QFT.Corner.both.mono fun v hv => ?_)
    refine (congrArg (adjusted P v * ·) (radial_shell hm (hti v hv.1))).trans ?_
    simp only [Balance.band,Balance.shift]
    ring
  have h3 := mul_left_cancel₀ (neg_ne_zero.mpr hm.ne') h2
  simp only [shareOf,triple,Panel.Ports.Balance.portion,h1,h3]

/-- **The portion of group II(c) is the on-shell share of the chain of two second-order
polarizations.** -/
theorem portion_isVPChainTwoShareOnShell (hp : Physical P) (hd : lower P D) :
    IsVPChainTwoShareOnShell P (flavors P) D (triple (Panel.Ports.Balance.portion P)) := by
  have hp' := hp.toRegulated
  have hR := realC hp hd
  have hi := tame_int (R:=lineC P) (tameC hp') (inv_ne_zero (units_ne hp')) hR
  rw [← shareOf_lineC hp hd hi]
  have hr := share_of hp' hd (S:=selfC) (V:=vertexC) (withTree_proper _) (withTree_proper _)
    (tameC hp') (dressedC hp (clear_lower hd)) hR (selfC_form hp' hd) (vertexC_form hp' hd)
  exact (chain_iff _).mpr hr

end
end QED.FourLoop.Shares
end
