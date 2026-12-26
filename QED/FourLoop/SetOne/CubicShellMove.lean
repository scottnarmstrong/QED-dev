/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicMain
public import QED.FourLoop.SetOne.CubicKernel
import all QED.ChainProof.SetCRegBndShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same divided differences for the two shell shares
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open Sample
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink

theorem Sample.extra_interval {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ t, 0 < t → IntervalIntegrable (f t) volume 0 1)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, extra a b T (fun c => f c x) = g x) :
    extra a b T (fun c => ∫ x in (0:ℝ)..1, f c x) = ∫ x in (0:ℝ)..1, g x := by
  have hi' (t : ℝ) (h : 0 < t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hi t h)
  simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact (extra_integral (hi' T ht) (hi' a ha) (hi' b hb)).2.trans
    (setIntegral_congr_fun measurableSet_Ioo h)

variable {m p q T : ℝ}

theorem scaled_extra (hm : 0 < m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/m)^2 ≠ T) (hb : (q/m)^2 ≠ T) {s : ℝ} (hs : 0 < s) :
    extra ((p/m)^2) ((q/m)^2) T (fun c => vpPhotonT m p q c s) = line3 m p q T s := by
  let a := p / m
  let b := q / m
  let r := s / m^2
  have hr : 0 < r := div_pos hs (sq_pos_of_pos hm)
  have hy : m^2*r = s := mul_div_cancel₀ _ (sq_pos_of_pos hm).ne'
  have h (c : ℝ) (hc : 0 < c) :
      m^2 * vpPhotonT m p q c s = vpPhotonT 1 a b c r := by
    simpa only [hy] using vpPhotonT_scale hm hp (hp.trans hpq) hc hr.le
  have hx := line3_scale hm hp (hp.trans hpq) ht hr.le
  rw [hy] at hx
  have ha' : 0 < a := div_pos hp hm
  have hab : a < b := div_lt_div_of_pos_right hpq hm
  apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
  rw [hx,line_extra ha' hab.le ht ha hb hr]
  dsimp only [extra]
  rw [← h T ht, ← h (b^2) (sq_pos_of_pos (ha'.trans hab)), ← h (a^2) (sq_pos_of_pos ha')]
  unfold a b
  ring

theorem tail_move (hm : 0 < m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/m)^2 ≠ T) (hb : (q/m)^2 ≠ T) {s : ℝ} (hs : 0 ≤ s) :
    extra ((p/m)^2) ((q/m)^2) T (fun c => photonTail (vpPhotonT m p q c) s) =
      photonTail (line3 m p q T) s := by
  let f := fun t u => vpPhotonT m p q t (s+u)
  have hi (t : ℝ) (h : 0 < t) : IntegrableOn (f t) (Ioi 0) :=
    integrableOn_vpPhotonT_shift hp (hp.trans hpq) h hm hs
  refine (extra_integral (hi T ht) (hi _ (sq_pos_of_pos (div_pos hp hm)))
    (hi _ (sq_pos_of_pos (div_pos (hp.trans hpq) hm)))).2.trans ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hu =>
    scaled_extra hm hp hpq ht ha hb (add_pos_of_nonneg_of_pos hs hu)

theorem int_single_shell (hm : 0 < m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T) :
    IntervalIntegrable (fun x => vpPhotonT m p q T (shellArg m x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 1 / (T*m^2)) (by simp) ?_ ?_
  · exact ((measurable_vpPhotonT m p q).comp
      (measurable_const.prodMk (measurable_shellArg m))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hs := shellArg_nonneg m (Ioo_subset_Icc_self hx)
  rw [Real.norm_of_nonneg (vpPhotonT_nonneg hp (hp.trans hpq) ht hm hs)]
  exact (vpPhotonT_le_single hm hp hpq.le ht hs).trans
    (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left hs))

theorem shares_move (hm : 0 < m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/m)^2 ≠ T) (hb : (q/m)^2 ≠ T) :
    extra ((p/m)^2) ((q/m)^2) T (fun c => seShellVal (vpPhotonT m p q c) m) =
      seShellVal (line3 m p q T) m ∧
    extra ((p/m)^2) ((q/m)^2) T (fun c => seShellSlope (vpPhotonT m p q c) m) =
      seShellSlope (line3 m p q T) m := by
  have h₁ := sq_pos_of_pos (div_pos hp hm)
  have h₂ := sq_pos_of_pos (div_pos (hp.trans hpq) hm)
  have hR (t : ℝ) (ht : 0 < t) :=
    QED.ChainProof.SetCRegDisp.intervalIntegrable_tail_shell hm hp (hp.trans hpq) ht
  constructor
  · unfold seShellVal
    refine extra_interval h₁ h₂ ht (fun t h => (hR t h).continuousOn_mul
      (show Continuous (fun x : ℝ => 1+x) by fun_prop).continuousOn) ?_
    intro x hx
    rw [extra_mul,tail_move hm hp hpq ht ha hb (shellArg_nonneg m (Ioo_subset_Icc_self hx))]
  · unfold seShellSlope
    refine extra_interval h₁ h₂ ht ?_ ?_
    · intro t h
      exact ((int_single_shell hm hp hpq h).continuousOn_mul
        (show Continuous (fun x : ℝ => 2*m^2*x*(1+x)) by fun_prop).continuousOn).sub
        ((hR t h).continuousOn_mul
          (show Continuous (fun x : ℝ => 1-x) by fun_prop).continuousOn)
    intro x hx
    have hs : 0 < shellArg m x := by
      unfold shellArg photonVar
      exact mul_pos (sq_pos_of_pos hm) (div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2))
    rw [extra_sub,extra_mul,extra_mul,tail_move hm hp hpq ht ha hb hs.le,
      scaled_extra hm hp hpq ht ha hb hs]

end
end QED.ChainPilot.Cubic
end
