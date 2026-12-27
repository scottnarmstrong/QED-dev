/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceAverages
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Averages over the directions: reflections, vanishing averages and one singular average

Reflecting the fixed direction or the second momentum does not change an average. Rotating the
fixed direction with both momenta held shows that the squares of its components average to the
squares of the momenta. The same rotation applied to a logarithm bounds the average of
`1 / |C|²` near equal squares.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section
open RotMean AverageMean

variable {s t : ℝ} {F G P Q H : Letters → ℂ}

/-! ### The Schwarz lemma for the even part -/

/-- The even part of a bounded holomorphic function differs from its value at the centre by the
second inverse power of the radius. -/
theorem even_schwarz {f : ℂ → ℂ} {R M : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hM : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ M) :
    ‖(f 1 + f (-1)) / 2 - f 0‖ ≤ 2 * M / R ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  have hn : MapsTo (fun z : ℂ => -z) (Metric.ball 0 R) (Metric.ball 0 R) := fun z hz => by
    simpa using hz
  have hU : Metric.ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds h0
  set g : ℂ → ℂ := fun z => (f z + f (-z)) / 2 - f 0 with hg
  have g0 : g 0 = 0 := by simp only [hg, neg_zero]; ring
  have dg : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    ((hf.add (hf.comp differentiable_neg.differentiableOn hn)).div_const 2).sub_const _
  have bg : MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) (2 * M)) := fun z hz => by
    rw [g0, mem_closedBall_zero_iff]
    calc ‖g z‖ ≤ ‖(f z + f (-z)) / 2‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ (‖f z‖ + ‖f (-z)‖) / 2 + ‖f 0‖ := by
        rw [norm_div, Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
      _ ≤ 2 * M := by linarith [hM z hz, hM _ (hn hz), hM 0 h0]
  have ge (z : ℂ) : g (-z) = g z := by simp only [hg, neg_neg]; ring
  have d0 : deriv g 0 = 0 := by
    have h := deriv_comp_neg g (0 : ℂ)
    rw [funext ge, neg_zero] at h
    linear_combination h / 2
  have dG : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 R) :=
    (_root_.Complex.differentiableOn_dslope hU).2 dg
  have G0 : dslope g 0 0 = 0 := by rw [dslope_same, d0]
  have bG : MapsTo (dslope g 0) (Metric.ball 0 R)
      (Metric.closedBall (dslope g 0 0) (2 * M / R)) := fun z hz => by
    rw [G0, mem_closedBall_zero_iff]
    exact Complex.norm_dslope_le_div_of_mapsTo_ball dg bg hz
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball dG bG h1
  rw [dslope_of_ne _ one_ne_zero, slope_def_field, G0, dslope_of_ne _ one_ne_zero,
    slope_def_field, g0] at h
  simp only [sub_zero, div_one] at h
  calc ‖(f 1 + f (-1)) / 2 - f 0‖ ≤ 2 * M / R / R := h
    _ = 2 * M / R ^ 2 := by rw [div_div, sq]

/-! ### Reflections -/

/-- Reflection of an interval of angles. -/
def mirror : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft π

theorem mirror_apply (a : ℝ) : mirror a = π - a := rfl

theorem mirror_measure : MeasurePreserving mirror := Measure.measurePreserving_sub_left volume π

theorem mirror_mem (a : ℝ) : mirror a ∈ Icc 0 π ↔ a ∈ Icc 0 π := by
  rw [mirror_apply, mem_Icc, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem mean_map (e : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ) (he : MeasurePreserving e)
    (hm : ∀ w, e w ∈ angles ↔ w ∈ angles) (hj : ∀ w, jacobian (e w) = jacobian w)
    (σ : Letters → Letters) (hσ : ∀ w, point s t (e w) = σ (point s t w)) (F : Letters → ℂ) :
    mean (fun x => F (σ x)) s t = mean F s t := by
  have h := he.setIntegral_preimage_emb e.measurableEmbedding
    (fun w => (jacobian w : ℂ) * F (point s t w)) angles
  rw [show e ⁻¹' angles = angles from Set.ext hm] at h
  simp only [hj, hσ] at h
  rw [mean, mean, h]

/-- The letters after reflection of the fixed direction. -/
def negN (x : Letters) : Letters := ![x 0, x 1, x 2, -x 3, -x 4]
/-- The letters after reflection of the second momentum. -/
def negL (x : Letters) : Letters := ![x 0, x 1, -x 2, x 3, -x 4]

theorem mean_negN (F : Letters → ℂ) (s t : ℝ) :
    mean (fun x => F (negN x)) s t = mean F s t := by
  refine mean_map (mirror.prodCongr (mirror.prodCongr (MeasurableEquiv.refl ℝ)))
    (mirror_measure.prod (mirror_measure.prod (MeasurePreserving.id volume))) ?_ ?_ negN ?_ F
  · rintro ⟨a, b, c⟩
    simp only [angles, mem_prod]
    exact and_congr (mirror_mem a) (and_congr (mirror_mem b) Iff.rfl)
  · rintro ⟨a, b, c⟩
    change jacobian (π - a, π - b, c) = _
    simp only [jacobian, sin_pi_sub]
  · rintro ⟨a, b, c⟩
    change point s t (π - a, π - b, c) = _
    ext n
    fin_cases n <;> simp [point, negN, cos_pi_sub, sin_pi_sub]

theorem mean_negL (F : Letters → ℂ) (s t : ℝ) :
    mean (fun x => F (negL x)) s t = mean F s t := by
  refine mean_map ((MeasurableEquiv.refl ℝ).prodCongr (mirror.prodCongr mirror))
    ((MeasurePreserving.id volume).prod (mirror_measure.prod mirror_measure)) ?_ ?_ negL ?_ F
  · rintro ⟨a, b, c⟩
    simp only [angles, mem_prod]
    exact and_congr Iff.rfl (and_congr (mirror_mem b) (mirror_mem c))
  · rintro ⟨a, b, c⟩
    change jacobian (a, π - b, π - c) = _
    simp only [jacobian, sin_pi_sub]
  · rintro ⟨a, b, c⟩
    change point s t (a, π - b, π - c) = _
    ext n
    fin_cases n <;> simp [point, negL, cos_pi_sub, sin_pi_sub]
    ring

/-! ### Linearity and monotonicity -/

theorem mean_sub (hf : Continuous fun w => F (point s t w))
    (hg : Continuous fun w => G (point s t w)) :
    mean (fun x => F x - G x) s t = mean F s t - mean G s t := by
  have h := mean_add (F := F) (G := fun x => -1 * G x) hf (continuous_const.mul hg)
  rw [mean_mul] at h
  rw [mean_congr (G := fun x => F x + -1 * G x) fun w => by ring, h]
  ring

theorem jacobian_nn {w : ℝ × ℝ × ℝ} (hw : w ∈ angles) : 0 ≤ jacobian w :=
  mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hw.2.2)

/-- An average is bounded by the average of a bound. -/
theorem norm_mean_le (hg : Continuous fun w => G (point s t w))
    (h : ∀ w, ‖F (point s t w)‖ ≤ (G (point s t w)).re) : ‖mean F s t‖ ≤ (mean G s t).re := by
  have hp : 0 ≤ 2 / π ^ 2 := by positivity
  have ig := mean_int hg
  rw [mean, mean, norm_mul, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have hr : (∫ w in angles, (jacobian w : ℂ) * G (point s t w)).re =
      ∫ w in angles, ((jacobian w : ℂ) * G (point s t w)).re :=
    (integral_re ig).symm
  rw [hr]
  refine norm_integral_le_of_norm_le ig.re ?_
  filter_upwards [ae_restrict_mem (by unfold angles; measurability)] with w hw
  have hj := jacobian_nn hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hj]
  simp only [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (h w) hj

theorem mean_re_mono (hf : Continuous fun w => F (point s t w))
    (hg : Continuous fun w => G (point s t w))
    (h : ∀ w, (F (point s t w)).re ≤ (G (point s t w)).re) : (mean F s t).re ≤ (mean G s t).re := by
  have hp : 0 ≤ 2 / π ^ 2 := by positivity
  have ig := mean_int hg
  have jf := mean_int hf
  rw [mean, mean, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have hr (K : Letters → ℂ) (hK : IntegrableOn (fun w => (jacobian w : ℂ) * K (point s t w))
    angles) :
      (∫ w in angles, (jacobian w : ℂ) * K (point s t w)).re =
      ∫ w in angles, ((jacobian w : ℂ) * K (point s t w)).re := (integral_re hK).symm
  rw [hr F jf, hr G ig]
  refine integral_mono_ae jf.re ig.re ?_
  filter_upwards [ae_restrict_mem (by unfold angles; measurability)] with w hw
  simp only [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (h w) (jacobian_nn hw)

/-! ### Rotation of the fixed direction -/

theorem point_flip (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    ∃ v, RotMean.flip (point s t w) = point t s v ∧ RotMean.flip (point t s v) = point s t w := by
  obtain ⟨a, b, c⟩ := w
  refine ⟨(b, a, c), ?_, ?_⟩ <;>
  · ext n
    fin_cases n <;> simp only [point, RotMean.flip, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val]
    all_goals congr 1
    all_goals ring

/-- The fixed direction is rotated towards the first momentum, with both momenta held. `P`, `H`
and `Q` are the derivatives of `F` in the letters `2 i k.n`, `2 i l.n` and `2 k.l`. -/
theorem spin (hs : 0 < s) (h : Chain s t F P Q)
    (h' : Chain t s (fun x => F (RotMean.flip x)) (fun x => H (RotMean.flip x)) fun x => Q
      (RotMean.flip x)) :
    mean (fun x => (4 * x 0 + x 3 ^ 2) * P x + (2 * x 2 + x 3 * x 4) * H x + 3 * x 3 * F x) s t =
      0 := by
  have h₁ := plane₁ hs h
  have h₂ := plane₀ hs h'
  rw [mean_flip] at h₂
  have hf (x : Letters) : RotMean.flip (RotMean.flip x) = x := by
    ext n; fin_cases n <;> simp [RotMean.flip]
  simp only [hf] at h₂
  have c (i : Fin 5) := point_cont s t i
  have cH : Continuous fun w => H (point s t w) := by
    have hc := h'.contP
    have hm : Continuous fun w : ℝ × ℝ × ℝ => (w.2.1, w.1, w.2.2) := by fun_prop
    refine (hc.comp hm).congr fun w => ?_
    obtain ⟨a, b, d⟩ := w
    simp only [Function.comp_apply]
    congr 1
    ext n
    fin_cases n <;> simp only [point, RotMean.flip, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val]
    congr 1
    ring
  have cF := h.cont
  have cP := h.contP
  have cQ := h.contQ
  have n (k : ℂ) : Continuous fun _ : ℝ × ℝ × ℝ => k := continuous_const
  have hadd := mean_add (s := s) (t := t)
    (F := fun x => (4 * x 0 + x 3 ^ 2) * P x - (2 * x 0 * x 4 - x 3 * x 2) * Q x + 3 * x 3 * F x)
    (G := fun x => (2 * RotMean.flip x 2 + RotMean.flip x 3 * RotMean.flip x 4) * H x -
      (RotMean.flip x 4 * RotMean.flip x 2 - 2 * RotMean.flip x 1 * RotMean.flip x 3) * Q x)
    (((((n 4).mul (c 0)).add ((c 3).pow 2)).mul cP).sub ((((n 2).mul (c 0)).mul (c 4)).sub
      ((c 3).mul (c 2)) |>.mul cQ) |>.add (((n 3).mul (c 3)).mul cF))
    ((((n 2).mul (c 2)).add ((c 4).mul (c 3))).mul cH |>.sub ((((c 3).mul (c 2)).sub
      (((n 2).mul (c 0)).mul (c 4))).mul cQ))
  rw [h₁, h₂, add_zero] at hadd
  rw [← hadd]
  refine mean_congr fun w => ?_
  simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
  ring

/-- A function of the letter `2 k.l` times a function of the letter `2 i k.n`. -/
theorem chain_side (g g' p p' : ℂ → ℂ)
    (hg : ∀ w, HasDerivAt g (g' (point s t w 2)) (point s t w 2))
    (cg' : Continuous fun w => g' (point s t w 2)) (hp : ∀ z, HasDerivAt p (p' z) z)
    (cp' : Continuous p') : Chain s t (fun x => p (x 3) * g (x 2)) (fun x => p' (x 3) * g (x 2))
      fun x => p (x 3) * g' (x 2) := by
  have c₂ := point_cont s t 2
  have c₃ := point_cont s t 3
  have cp : Continuous p := continuous_iff_continuousAt.2 fun z => (hp z).continuousAt
  have cg : Continuous fun w => g (point s t w 2) := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w => point s t w 2) (hg w).continuousAt c₂.continuousAt
  refine ⟨(cp.comp c₃).mul cg, (cp'.comp c₃).mul cg, (cp.comp c₃).mul cg', fun a b c => ?_,
    fun a b c => ?_⟩
  · refine (((hp _).comp a (letter_first s t a b c)).mul
      ((hg (a, b, c)).comp a (inner_first s t a b c))).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  · refine (((hg (a, b, c)).comp c (inner_last s t a b c)).const_mul
      (p (point s t (a, b, c) 3))).congr_deriv ?_
    ring

/-- A function of the letter `2 k.l` times a function of the letter `2 i l.n`. -/
theorem chain_other (g g' p : ℂ → ℂ)
    (hg : ∀ w, HasDerivAt g (g' (point s t w 2)) (point s t w 2))
    (cg' : Continuous fun w => g' (point s t w 2)) (cp : Continuous p) :
    Chain s t (fun x => p (x 4) * g (x 2)) (fun _ => 0) fun x => p (x 4) * g' (x 2) := by
  have c₂ := point_cont s t 2
  have c₄ := point_cont s t 4
  have cg : Continuous fun w => g (point s t w 2) := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w => point s t w 2) (hg w).continuousAt c₂.continuousAt
  refine ⟨(cp.comp c₄).mul cg, continuous_const, (cp.comp c₄).mul cg', fun a b c => ?_,
    fun a b c => ?_⟩
  · refine (((hg (a, b, c)).comp a (inner_first s t a b c)).const_mul
      (p (point s t (a, b, c) 4))).congr_deriv ?_
    ring
  · refine (((hg (a, b, c)).comp c (inner_last s t a b c)).const_mul
      (p (point s t (a, b, c) 4))).congr_deriv ?_
    ring

theorem inner_flip (s t : ℝ) (w : ℝ × ℝ × ℝ) : ∃ v, point t s w 2 = point s t v 2 := by
  obtain ⟨v, hv, -⟩ := point_flip t s w
  exact ⟨v, by rw [← hv]; rfl⟩

/-- A differentiable function of the letter `2 k.l`. -/
structure Inner (s t : ℝ) (g g' : ℂ → ℂ) : Prop where
  here : ∀ w, HasDerivAt g (g' (point s t w 2)) (point s t w 2)
  cont : Continuous fun w => g' (point s t w 2)

theorem Inner.swap {g g' : ℂ → ℂ} (h : Inner s t g g') : Inner t s g g' := by
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := inner_flip s t w
    rw [hv]
    exact h.here v
  · have hm : Continuous fun w : ℝ × ℝ × ℝ => (w.2.1, w.1, w.2.2) := by fun_prop
    refine (h.cont.comp hm).congr fun w => ?_
    obtain ⟨a, b, d⟩ := w
    simp only [Function.comp_apply, point, Fin.isValue, Matrix.cons_val]
    congr 2
    ring

theorem Inner.cont₀ {g g' : ℂ → ℂ} (h : Inner s t g g') :
    Continuous fun w => g (point s t w 2) := continuous_iff_continuousAt.2 fun w =>
  ContinuousAt.comp (f := fun w => point s t w 2) (h.here w).continuousAt
    (point_cont s t 2).continuousAt

/-- The square of `2 i k.n` averages to `-k²`. -/
theorem spin_first (hs : 0 < s) {g g' : ℂ → ℂ} (h : Inner s t g g') :
    mean (fun x => (x 3 ^ 2 + x 0) * g (x 2)) s t = 0 := by
  have h₁ := chain_side g g' id (fun _ => 1) h.here h.cont hasDerivAt_id continuous_const
  have h₂ := chain_other g g' id h.swap.here h.swap.cont continuous_id
  have e := spin (F := fun x => id (x 3) * g (x 2)) (P := fun x => 1 * g (x 2))
    (Q := fun x => id (x 3) * g' (x 2)) (H := fun _ => 0) hs h₁ h₂
  have e' : mean (fun x => (x 3 ^ 2 + x 0) * g (x 2)) s t = (1 / 4 : ℂ) * mean (fun x =>
      (4 * x 0 + x 3 ^ 2) * (1 * g (x 2)) + (2 * x 2 + x 3 * x 4) * 0 +
        3 * x 3 * (id (x 3) * g (x 2))) s t := by
    rw [← mean_mul]
    refine mean_congr fun w => ?_
    simp only [id]
    ring
  rw [e', e, mul_zero]

/-- The square of `2 i l.n` averages to `-l²`. -/
theorem spin_second (ht : 0 < t) {g g' : ℂ → ℂ} (h : Inner s t g g') :
    mean (fun x => (x 4 ^ 2 + x 1) * g (x 2)) s t = 0 := by
  rw [mean_flip]
  exact spin_first ht h.swap

/-- The product of `2 i k.n` and `2 i l.n` averages to `-k.l`. -/
theorem spin_mixed (hs : 0 < s) {g g' : ℂ → ℂ} (h : Inner s t g g') :
    mean (fun x => (x 3 * x 4 + x 2 / 2) * g (x 2)) s t = 0 := by
  have h₁ := chain_other g g' id h.here h.cont continuous_id
  have h₂ := chain_side g g' id (fun _ => 1) h.swap.here h.swap.cont hasDerivAt_id continuous_const
  have e := spin (F := fun x => id (x 4) * g (x 2)) (P := fun _ => 0)
    (Q := fun x => id (x 4) * g' (x 2)) (H := fun x => 1 * g (x 2)) hs h₁ h₂
  have e' : mean (fun x => (x 3 * x 4 + x 2 / 2) * g (x 2)) s t = (1 / 4 : ℂ) * mean (fun x =>
      (4 * x 0 + x 3 ^ 2) * 0 + (2 * x 2 + x 3 * x 4) * (1 * g (x 2)) +
        3 * x 3 * (id (x 4) * g (x 2))) s t := by
    rw [← mean_mul]
    refine mean_congr fun w => ?_
    simp only [id]
    ring
  rw [e', e, mul_zero]

/-! ### Average over the second momentum -/

section Second
variable {p : ℂ → ℂ}

theorem other_cont (hp : Continuous p) : Continuous fun w => p (point s t w 3) :=
  hp.comp (point_cont s t 3)

private theorem frozen (hp : Continuous p) (g g' q q' : ℂ → ℂ) (hg : ∀ z, HasDerivAt g (g' z) z)
    (cg' : Continuous g') (hq : ∀ z, HasDerivAt q (q' z) z) (cq' : Continuous q') :
    Chain t s (fun x => p (x 4) * (q (x 3) * g (x 2))) (fun x => p (x 4) * (q' (x 3) * g (x 2)))
      fun x => p (x 4) * (q (x 3) * g' (x 2)) := by
  have h := chain_side (s := t) (t := s) g g' q q' (fun w => hg _)
    (cg'.comp (point_cont t s 2)) hq cq'
  have c₄ : Continuous fun w => p (point t s w 4) := hp.comp (point_cont t s 4)
  refine ⟨c₄.mul h.cont, c₄.mul h.contP, c₄.mul h.contQ, fun a b c => ?_, fun a b c => ?_⟩
  · refine ((h.first a b c).const_mul (p (point t s (a, b, c) 4))).congr_deriv ?_
    ring
  · refine ((h.last a b c).const_mul (p (point t s (a, b, c) 4))).congr_deriv ?_
    ring

theorem second_inner (hs : 0 < s) (ht : 0 < t) (hp : Continuous p) :
    mean (fun x => x 2 * p (x 3)) s t = 0 := by
  have h := plane₂ ht hs (frozen (s := s) (t := t) hp (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun z => hasDerivAt_const z 1) continuous_const (fun z => hasDerivAt_const z 1)
    continuous_const)
  rw [mean_flip] at h
  have e : mean (fun x => x 2 * p (x 3)) s t = (-1 / 3 : ℂ) * 0 := by
    rw [← h, ← mean_mul]
    refine mean_congr fun w => ?_
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
    ring
  rw [e, mul_zero]

theorem second_side (ht : 0 < t) (hp : Continuous p) :
    mean (fun x => x 4 * p (x 3)) s t = 0 := by
  have h := plane₁ ht (frozen (s := s) (t := t) hp (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun z => hasDerivAt_const z 1) continuous_const (fun z => hasDerivAt_const z 1)
    continuous_const)
  rw [mean_flip] at h
  have e : mean (fun x => x 4 * p (x 3)) s t = (1 / 3 : ℂ) * 0 := by
    rw [← h, ← mean_mul]
    refine mean_congr fun w => ?_
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
    ring
  rw [e, mul_zero]

theorem second_inner_sq (hs : 0 < s) (ht : 0 < t) (hp : Continuous p) :
    mean (fun x => (x 2 ^ 2 - x 0 * x 1) * p (x 3)) s t = 0 := by
  have h := plane₂ ht hs (frozen (s := s) (t := t) hp id (fun _ => 1) (fun _ => 1)
    (fun _ => 0) hasDerivAt_id continuous_const (fun z => hasDerivAt_const z 1) continuous_const)
  rw [mean_flip] at h
  have e : mean (fun x => (x 2 ^ 2 - x 0 * x 1) * p (x 3)) s t = (-1 / 4 : ℂ) * 0 := by
    rw [← h, ← mean_mul]
    refine mean_congr fun w => ?_
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val, id]
    ring
  rw [e, mul_zero]

theorem second_inner_side (hs : 0 < s) (ht : 0 < t) (hp : Continuous p) :
    mean (fun x => (x 2 * x 4 - x 1 * x 3 / 2) * p (x 3)) s t = 0 := by
  have h := plane₂ ht hs (frozen (s := s) (t := t) hp (fun _ => 1) (fun _ => 0) id
    (fun _ => 1) (fun z => hasDerivAt_const z 1) continuous_const hasDerivAt_id continuous_const)
  rw [mean_flip] at h
  have e : mean (fun x => (x 2 * x 4 - x 1 * x 3 / 2) * p (x 3)) s t = (-1 / 4 : ℂ) * 0 := by
    rw [← h, ← mean_mul]
    refine mean_congr fun w => ?_
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val, id]
    ring
  rw [e, mul_zero]

theorem second_side_sq (ht : 0 < t) (hp : Continuous p) :
    mean (fun x => (x 4 ^ 2 + x 1) * p (x 3)) s t = 0 := by
  have h := plane₁ ht (frozen (s := s) (t := t) hp (fun _ => 1) (fun _ => 0) id
    (fun _ => 1) (fun z => hasDerivAt_const z 1) continuous_const hasDerivAt_id continuous_const)
  rw [mean_flip] at h
  have e : mean (fun x => (x 4 ^ 2 + x 1) * p (x 3)) s t = (1 / 4 : ℂ) * 0 := by
    rw [← h, ← mean_mul]
    refine mean_congr fun w => ?_
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val, id]
    ring
  rw [e, mul_zero]
end Second

end
end QED.ChainPilot.Twin.Space.Decay
end
