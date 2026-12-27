/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetThree.RotateLimit
public import QED.GradedProof.X0OneLoop
public import QED.GradedProof.X1CFactor

/-!
# Removing a loop that is not connected

`spare ε k = (k · k + 4 - iε)⁻⁴`. An integrand `F` with `L` loops is multiplied by `spare ε` of one
more loop momentum. The energy integral of `spare` is explicit and does not vanish, and the integral
over the rotated path has a positive real part. So the statement `Turns`, that the integrand can be
rotated with the limit `ε → 0` and the first derivative in the external momenta, passes from the
product to `F` (`Turns.drop`).

`Flow.turns`: an integrand with three loops in the class `Flow` with an integrable majorant has the
property `Turns`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero)
open QED.GradedProof.X0
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

/-! ### The spare loop -/

/-- The integrand of the spare loop. -/
noncomputable def spare (ε : ℝ) (k : Fin 4 → ℂ) : ℂ := (denC 2 ε k)⁻¹ ^ 4

/-- `spare` on the rotated path. -/
noncomputable def spareTurn (ε : ℝ) (k : Fin 4 → ℝ) : ℂ := spare ε (mk (I * k 0) (Fin.tail k))

/-- The integral of `spare` over the rotated path. -/
noncomputable def spareInt (ε : ℝ) : ℂ := ∫ ℓ : Fin 1 → Fin 4 → ℝ, spareTurn ε (ℓ 0)

theorem spare_cv (ε : ℝ) (k : Fin 4 → ℝ) : spare ε (cv k) = ((propDenom 2 ε k)⁻¹) ^ 4 := by
  rw [spare, denC_cv]
  rfl

/-- The denominator on the rotated path. -/
theorem denC_turn (ε : ℝ) (k : Fin 4 → ℝ) : denC 2 ε (mk (I * k 0) (Fin.tail k)) =
    ((k 0 ^ 2 + sq3 (Fin.tail k) + 4 : ℝ) : ℂ) - ε * I := by
  rw [QED.ChainProof.RepsIntBB.denC_mk]
  push_cast
  linear_combination -((k 0 : ℂ) ^ 2) * I_sq

theorem sq_norm_le (k : Fin 4 → ℝ) : ‖k‖ ^ 2 ≤ k 0 ^ 2 + sq3 (Fin.tail k) := by
  have h (μ : Fin 4) : |k μ| ^ 2 ≤ k 0 ^ 2 + sq3 (Fin.tail k) := by
    refine Fin.cases ?_ (fun j => ?_) μ
    · rw [sq_abs]
      linarith [sq3_nonneg (Fin.tail k)]
    · exact (abs_le_sq3 (Fin.tail k) j).trans (le_add_of_nonneg_left (sq_nonneg _))
  have h0 : 0 ≤ k 0 ^ 2 + sq3 (Fin.tail k) := (sq_nonneg _).trans (h 0)
  have h1 : ‖k‖ ≤ √(k 0 ^ 2 + sq3 (Fin.tail k)) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun μ => Real.le_sqrt_of_sq_le (h μ)
  calc ‖k‖ ^ 2 ≤ √(k 0 ^ 2 + sq3 (Fin.tail k)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt h0

theorem den_turn_ge (ε : ℝ) (k : Fin 4 → ℝ) :
    (1 + ‖k‖) ^ 2 / 2 ≤ ‖denC 2 ε (mk (I * k 0) (Fin.tail k))‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  rw [denC_turn]
  have h1 := sq_norm_le k
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, I_im]
  refine le_trans ?_ (le_abs_self _)
  nlinarith [sq_nonneg (‖k‖ - 1)]

theorem den_turn_ne (ε : ℝ) (k : Fin 4 → ℝ) : denC 2 ε (mk (I * k 0) (Fin.tail k)) ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (den_turn_ge ε k))

theorem spareTurn_ne (ε : ℝ) (k : Fin 4 → ℝ) : spareTurn ε k ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (den_turn_ne ε k))

theorem continuous_spareTurn : Continuous fun x : ℝ × (Fin 4 → ℝ) => spareTurn x.1 x.2 := by
  have h0 : (fun x : ℝ × (Fin 4 → ℝ) => denC 2 x.1 (mk (I * x.2 0) (Fin.tail x.2))) =
      fun x => ((x.2 0 ^ 2 + ∑ i : Fin 3, x.2 i.succ ^ 2 + 4 : ℝ) : ℂ) - x.1 * I :=
    funext fun x => denC_turn x.1 x.2
  have h1 : Continuous fun x : ℝ × (Fin 4 → ℝ) =>
      denC 2 x.1 (mk (I * x.2 0) (Fin.tail x.2)) := by
    rw [h0]
    fun_prop
  exact (h1.inv₀ fun x => den_turn_ne x.1 x.2).pow 4

theorem norm_spareTurn_le (ε : ℝ) (k : Fin 4 → ℝ) :
    ‖spareTurn ε k‖ ≤ 16 * (1 + ‖k‖) ^ (-(8 : ℝ)) := by
  have h0 : 0 < 1 + ‖k‖ := by positivity
  have h1 : ‖(denC 2 ε (mk (I * k 0) (Fin.tail k)))⁻¹‖ ≤ ((1 + ‖k‖) ^ 2 / 2)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (den_turn_ge ε k)
  rw [spareTurn, spare, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans (le_of_eq ?_)
  rw [Real.rpow_neg h0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  norm_num

theorem integrable_one_of {G : (Fin 4 → ℝ) → ℂ} (h : Integrable G) :
    Integrable fun ℓ : Fin 1 → Fin 4 → ℝ => G (ℓ 0) :=
  ((volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 h

theorem integrable_bound : Integrable fun k : Fin 4 → ℝ => 16 * (1 + ‖k‖) ^ (-(8 : ℝ)) :=
  (integrable_one_add_norm (E := Fin 4 → ℝ) (μ := volume) (r := 8)
    (by simp; norm_num)).const_mul 16

theorem integrable_spareTurn (ε : ℝ) : Integrable (spareTurn ε) :=
  integrable_bound.mono' (continuous_spareTurn.comp (f := fun k => (ε, k))
    (by fun_prop)).aestronglyMeasurable (.of_forall (norm_spareTurn_le ε))

theorem spareInt_eq (ε : ℝ) : spareInt ε = ∫ k, spareTurn ε k :=
  (volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)).integral_comp' (g := spareTurn ε)

theorem continuous_spareInt : Continuous spareInt := by
  simp only [funext spareInt_eq]
  refine continuous_of_dominated (bound := fun k => 16 * (1 + ‖k‖) ^ (-(8 : ℝ)))
    (fun ε => (integrable_spareTurn ε).aestronglyMeasurable)
    (fun ε => .of_forall (norm_spareTurn_le ε)) integrable_bound (.of_forall fun k => ?_)
  exact continuous_spareTurn.comp (f := fun ε => (ε, k)) (by fun_prop)

theorem spareTurn_re_pos {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (k : Fin 4 → ℝ) :
    0 < (spareTurn ε k).re := by
  set a : ℝ := k 0 ^ 2 + sq3 (Fin.tail k) + 4 with ha
  have h4 : 4 ≤ a := by
    have := sq3_nonneg (Fin.tail k)
    have := sq_nonneg (k 0)
    linarith
  set z : ℂ := (a : ℂ) - ε * I with hz
  have hz0 : z ≠ 0 := by
    have := den_turn_ne ε k
    rwa [denC_turn] at this
  have h1 : spareTurn ε k = (((normSq z) ^ 4)⁻¹ : ℝ) * ((a : ℂ) + ε * I) ^ 4 := by
    have hc : (starRingEnd ℂ) z = (a : ℂ) + ε * I := by simp [hz]
    rw [spareTurn, spare, denC_turn, ← hz, inv_def, hc]
    push_cast
    ring
  have h2 : (((a : ℂ) + ε * I) ^ 4).re = a ^ 4 - 6 * a ^ 2 * ε ^ 2 + ε ^ 4 := by
    have : ((a : ℂ) + ε * I) ^ 4 = ((a ^ 4 - 6 * a ^ 2 * ε ^ 2 + ε ^ 4 : ℝ) : ℂ) +
        ((4 * a ^ 3 * ε - 4 * a * ε ^ 3 : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (6 * (a : ℂ) ^ 2 * ε ^ 2 + 4 * a * ε ^ 3 * I +
        ε ^ 4 * (I ^ 2 - 1)) * I_sq
    rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  rw [h1, re_ofReal_mul, h2]
  refine mul_pos (inv_pos.2 (pow_pos (normSq_pos.2 hz0) 4)) ?_
  have h5 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
  have h6 : 16 ≤ a ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h5), sq_nonneg (ε ^ 2), sq_nonneg a]

theorem spareInt_ne {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) : spareInt ε ≠ 0 := fun h => by
  have h1 : 0 < ∫ k, (spareTurn ε k).re := by
    refine (integral_pos_iff_support_of_nonneg (fun k => (spareTurn_re_pos hε k).le)
      (integrable_spareTurn ε).re).2 ?_
    rw [show Function.support (fun k => (spareTurn ε k).re) = univ from
      eq_univ_iff_forall.2 fun k => (spareTurn_re_pos hε k).ne']
    simp
  have h2 : ∫ k, (spareTurn ε k).re = (spareInt ε).re := by
    rw [spareInt_eq]
    exact integral_re (integrable_spareTurn ε)
  rw [h2, h, zero_re] at h1
  exact h1.false

/-! ### The energy integral of the spare loop -/

theorem neg_cpow_half {w : ℂ} (hw : w.im < 0) :
    (-w) ^ ((1 / 2 : ℂ) - (4 : ℕ)) = I * w ^ ((1 / 2 : ℂ) - (4 : ℕ)) := by
  have h0 : w ≠ 0 := fun h => by simp [h] at hw
  have h1 : log (-w) = log w + Real.pi * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hw]
    push_cast
    ring
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, h1, add_mul, exp_add,
    mul_comm (exp _)]
  congr 1
  rw [show (Real.pi : ℂ) * I * ((1 / 2 : ℂ) - (4 : ℕ)) =
      Real.pi / 2 * I + ((-2 : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, exp_pi_div_two_mul_I, mul_one]

/-- **The rotation of the energy of the spare loop.** -/
theorem integral_spare_time {ε : ℝ} (hε : 0 < ε) (v : Fin 3 → ℝ) :
    ∫ t : ℝ, spare ε (cv (Fin.cons t v)) = I * ∫ t : ℝ, spareTurn ε (Fin.cons t v) := by
  set w : ℂ := (((∑ k, v k ^ 2 + 2 ^ 2 : ℝ)) : ℂ) - (ε : ℂ) * I with hw
  have him : w.im = -ε := by
    rw [hw, sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_sub]
  have h1 (t : ℝ) : spareTurn ε (Fin.cons t v) = ((t : ℂ) ^ 2 + w) ^ (-((4 : ℕ) : ℤ)) := by
    rw [spareTurn, spare, denC_turn, inv_pow, zpow_neg, zpow_natCast, hw]
    simp only [Fin.cons_zero, Fin.tail_cons, sq3]
    push_cast
    congr 2
    ring
  simp only [spare_cv, h1]
  rw [integral_aux4_eq 2 hε v, ← hw, neg_cpow_half (by rw [him]; linarith),
    QED.Integration.integral_sq_add_zpow_of_real 4 (by norm_num) _
      (fun a ha => QED.Integration.integral_sq_add_zpow_ofReal 4 ha rfl)
      (mem_slitPlane_iff.2 (.inr (by rw [him]; exact (neg_neg_of_pos hε).ne)))]
  ring

theorem integral_one_time (g : ℝ → ℂ) : ∫ t : Fin 1 → ℝ, g (t 0) = ∫ t, g t :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (g := g)

/-- The energy integral over one loop momentum. -/
theorem time_spare {ε : ℝ} (hε : 0 < ε) (v : Fin 1 → Fin 3 → ℝ) :
    ∫ t : Fin 1 → ℝ, spare ε (cv (Fin.cons (t 0) (v 0))) =
      I * ∫ t : Fin 1 → ℝ, spareTurn ε (Fin.cons (t 0) (v 0)) := by
  rw [integral_one_time fun t => spare ε (cv (Fin.cons t (v 0))),
    integral_one_time fun t => spareTurn ε (Fin.cons t (v 0)), integral_spare_time hε]

theorem time_spare_ne {ε : ℝ} (hε : 0 < ε) (v : Fin 1 → Fin 3 → ℝ) :
    ∫ t : Fin 1 → ℝ, spare ε (cv (Fin.cons (t 0) (v 0))) ≠ 0 := by
  rw [integral_one_time fun t => spare ε (cv (Fin.cons t (v 0)))]
  simp only [spare_cv]
  exact integral_aux4_ne_zero 2 hε (v 0)

/-- **The energy-first integral of the spare loop.** -/
theorem spare_value {ε : ℝ} (hε : 0 < ε) :
    jointEnergyFirstIntegral 1 (fun ℓ => spare ε (cv (ℓ 0))) = I * spareInt ε := by
  have h1 := QED.ChainProof.SetECtProj.integral_join (L := 1)
    (integrable_one_of (integrable_spareTurn ε))
  unfold jointEnergyFirstIntegral spareInt
  rw [← h1, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun v => time_spare hε v)

/-! ### Products over separated loop momenta -/

theorem integrable_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] [NeZero ν] {f : X → ℂ} {g : Y → ℂ}
    (h : Integrable (fun z : X × Y => f z.1 * g z.2) (μ.prod ν)) (hg : ∀ y, g y ≠ 0) :
    Integrable f μ := by
  obtain ⟨y, hy⟩ := h.prod_left_ae.exists
  refine (hy.mul_const (g y)⁻¹).congr (.of_forall fun x => ?_)
  exact mul_inv_cancel_right₀ (hg y) _

section Split

variable {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {L : ℕ}
  {f : (Fin L → X) → ℂ} {g : X → ℂ}

omit [SigmaFinite (volume : Measure X)] in
theorem split_comp (f : (Fin L → X) → ℂ) (g : X → ℂ) :
    (fun ℓ : Fin (L + 1) → X => f (fun s => ℓ s.castSucc) * g (ℓ (Fin.last L))) =
      (fun z : (Fin L → X) × (Fin 1 → X) => f z.1 * g (z.2 0)) ∘ splitE X L 1 := by
  funext ℓ
  simp only [Function.comp_apply, splitE_apply]
  rfl

theorem integral_split (f : (Fin L → X) → ℂ) (g : X → ℂ) :
    ∫ ℓ : Fin (L + 1) → X, f (fun s => ℓ s.castSucc) * g (ℓ (Fin.last L)) =
      (∫ ℓ, f ℓ) * ∫ ℓ : Fin 1 → X, g (ℓ 0) := by
  rw [split_comp, Function.comp_def, (measurePreserving_splitE X L 1).integral_comp'
    (g := fun z : (Fin L → X) × (Fin 1 → X) => f z.1 * g (z.2 0))]
  exact integral_prod_mul (μ := volume) (ν := volume) f fun ℓ : Fin 1 → X => g (ℓ 0)

theorem integrable_split [NeZero (volume : Measure (Fin 1 → X))] (hg : ∀ x, g x ≠ 0)
    (h : Integrable fun ℓ : Fin (L + 1) → X => f (fun s => ℓ s.castSucc) * g (ℓ (Fin.last L))) :
    Integrable f := by
  rw [split_comp] at h
  have h1 := ((measurePreserving_splitE X L 1).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).1 h
  exact integrable_left (g := fun ℓ : Fin 1 → X => g (ℓ 0)) h1 fun ℓ => hg _

end Split

/-! ### The statement and the removal of a loop -/

/-- **The integrand `F` with `L` loops can be rotated**, for the prescriptions in `[0, 1]` and the
external momenta in the closed ball around `y₀`; the contour has the constant shifts `c` of the loop
energies. The last three fields are the first derivative in the external momenta at `y₀`. -/
structure Turns {L : ℕ} (c : Fin L → ℝ) (y₀ : Ext) (ρ : ℝ)
    (F : ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ) : Prop where
  exist : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall y₀ ρ,
    jointEnergyFirstIntegrable L fun ℓ => F ε y fun s => cv (ℓ s)
  value : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall y₀ ρ,
    (jointEnergyFirstIntegral L fun ℓ => F ε y fun s => cv (ℓ s)) =
      I ^ L * ∫ ℓ, F ε y (shiftPt I c ℓ)
  flat : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall y₀ ρ,
    Integrable fun ℓ => F ε y (shiftPt I c ℓ)
  limit : ∀ y ∈ Metric.closedBall y₀ ρ, Tendsto (fun ε => ∫ ℓ, F ε y (shiftPt I c ℓ)) (𝓝[>] 0)
    (𝓝 (∫ ℓ, F 0 y (shiftPt I c ℓ)))
  diff : DifferentiableAt ℝ (fun y => ∫ ℓ, F 0 y (shiftPt I c ℓ)) y₀
  point : ∀ ℓ, DifferentiableAt ℝ (fun y => F 0 y (shiftPt I c ℓ)) y₀
  curve : ∀ {γ : ℝ → Ext} {v : Ext}, HasDerivAt γ v 0 → γ 0 = y₀ →
    (Integrable fun ℓ => deriv (fun t => F 0 (γ t) (shiftPt I c ℓ)) 0) ∧
      HasDerivAt (fun t => ∫ ℓ, F 0 (γ t) (shiftPt I c ℓ))
        (∫ ℓ, deriv (fun t => F 0 (γ t) (shiftPt I c ℓ)) 0) 0

variable {L : ℕ} {c : Fin L → ℝ} {y₀ : Ext} {ρ : ℝ} {F : ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ}

/-- The integrand with one spare loop. -/
noncomputable def pad (F : ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ) :
    ℝ → Ext → (Fin (L + 1) → Fin 4 → ℂ) → ℂ :=
  fun ε y w => F ε y (fun s => w s.castSucc) * spare ε (w (Fin.last L))

theorem pad_shift (c : Fin L → ℝ) (F : ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ) (ε : ℝ) (y : Ext)
    (ℓ : Fin (L + 1) → Fin 4 → ℝ) :
    pad F ε y (shiftPt I (Fin.snoc c 0 : Fin (L + 1) → ℝ) ℓ) =
      F ε y (shiftPt I c fun s => ℓ s.castSucc) * spareTurn ε (ℓ (Fin.last L)) := by
  unfold pad spareTurn
  congr 2
  · funext s
    simp [shiftPt]
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ <;>
      simp [shiftPt, QED.ChainProof.RepsIntBB.mk, Fin.tail]

/-- **Removal of the spare loop.** -/
theorem Turns.drop (h : Turns (Fin.snoc c 0 : Fin (L + 1) → ℝ) y₀ ρ (pad F)) :
    Turns c y₀ ρ F := by
  have hv (ε : ℝ) (y : Ext) : ∫ ℓ, pad F ε y (shiftPt I (Fin.snoc c 0 : Fin (L + 1) → ℝ) ℓ) =
      (∫ ℓ, F ε y (shiftPt I c ℓ)) * spareInt ε := by
    simp only [pad_shift]
    exact integral_split (fun ℓ => F ε y (shiftPt I c ℓ)) (spareTurn ε)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 := spareInt_ne h01
  have hv0 (y : Ext) : ∫ ℓ, F 0 y (shiftPt I c ℓ) =
      (∫ ℓ, pad F 0 y (shiftPt I (Fin.snoc c 0 : Fin (L + 1) → ℝ) ℓ)) * (spareInt 0)⁻¹ := by
    rw [hv, mul_inv_cancel_right₀ h0]
  refine ⟨fun ε hε y hy => ?_, fun ε hε y hy => ?_, fun ε hε y hy => ?_, fun y hy => ?_, ?_,
    fun ℓ => ?_, fun {γ v} hγ h1 => ?_⟩
  · have hp := h.exist ε hε y hy
    refine ⟨fun v => ?_, ?_⟩
    · have h1 := hp.1 (Fin.snoc v 0)
      refine integrable_split (X := ℝ) (L := L)
        (f := fun t => F ε y fun s => cv (Fin.cons (t s) (v s)))
        (g := fun t => spare ε (cv (Fin.cons t 0))) (fun t => ?_) ?_
      · rw [spare_cv]
        exact pow_ne_zero _ (inv_ne_zero (propDenom_ne_zero hε.1.ne' _))
      · simpa only [pad, Fin.snoc_castSucc, Fin.snoc_last] using h1
    · refine integrable_split (X := Fin 3 → ℝ) (L := L)
        (f := fun v => ∫ t : Fin L → ℝ, F ε y fun s => cv (Fin.cons (t s) (v s)))
        (g := fun v => ∫ t : Fin 1 → ℝ, spare ε (cv (Fin.cons (t 0) v)))
        (fun v => time_spare_ne hε.1 fun _ => v) ?_
      refine hp.2.congr (.of_forall fun v => ?_)
      exact integral_split (X := ℝ) (L := L)
        (fun t => F ε y fun s => cv (Fin.cons (t s) (v s.castSucc)))
        (fun t => spare ε (cv (Fin.cons t (v (Fin.last L)))))
  · have h1 := h.value ε hε y hy
    have h2 : (jointEnergyFirstIntegral (L + 1) fun ℓ => pad F ε y fun s => cv (ℓ s)) =
        (jointEnergyFirstIntegral L fun ℓ => F ε y fun s => cv (ℓ s)) * (I * spareInt ε) := by
      rw [← spare_value hε.1]
      exact QED.GradedProof.X1C.jointEnergyFirstIntegral_mul
        (fun ℓ => F ε y fun s => cv (ℓ s)) fun ℓ => spare ε (cv (ℓ 0))
    rw [h2, hv] at h1
    refine mul_right_cancel₀ (mul_ne_zero I_ne_zero (spareInt_ne ⟨hε.1.le, hε.2⟩)) (h1.trans ?_)
    ring
  · have h1 := h.flat ε hε y hy
    simp only [pad_shift] at h1
    exact integrable_split (f := fun ℓ => F ε y (shiftPt I c ℓ)) (spareTurn_ne ε) h1
  · have h1 := (h.limit y hy).div (continuous_spareInt.tendsto 0 |>.mono_left nhdsWithin_le_nhds) h0
    simp only [hv, mul_div_cancel_right₀ _ h0] at h1
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    exact mul_div_cancel_right₀ _ (spareInt_ne ⟨hε.1.le, hε.2⟩)
  · rw [funext hv0]
    exact h.diff.mul_const _
  · have h1 := (h.point (Fin.snoc ℓ 0)).mul_const (spareTurn 0 0)⁻¹
    simp only [pad_shift, Fin.snoc_castSucc, Fin.snoc_last,
      mul_inv_cancel_right₀ (spareTurn_ne 0 0)] at h1
    exact h1
  · obtain ⟨h2, h3⟩ := h.curve hγ h1
    have hd (ℓ : Fin (L + 1) → Fin 4 → ℝ) :
        deriv (fun t => pad F 0 (γ t) (shiftPt I (Fin.snoc c 0 : Fin (L + 1) → ℝ) ℓ)) 0 =
          deriv (fun t => F 0 (γ t) (shiftPt I c fun s => ℓ s.castSucc)) 0 *
            spareTurn 0 (ℓ (Fin.last L)) := by
      simp only [pad_shift]
      exact deriv_mul_const_field _
    simp only [hd] at h2 h3
    refine ⟨integrable_split (f := fun ℓ => deriv (fun t => F 0 (γ t) (shiftPt I c ℓ)) 0)
      (spareTurn_ne 0) h2, ?_⟩
    rw [funext fun t => hv0 (γ t)]
    refine (h3.mul_const (spareInt 0)⁻¹).congr_deriv ?_
    rw [integral_split (fun ℓ => deriv (fun t => F 0 (γ t) (shiftPt I c ℓ)) 0) (spareTurn 0)]
    exact mul_inv_cancel_right₀ h0 _

/-- **Three loops**: the class `Flow` with an integrable majorant. -/
theorem Flow.turns {c : Fin 3 → ℝ} {n : ℕ} {a : Fin n → Fin 3 → ℤ} {e : Fin n → ℕ}
    {F : ℝ → Ext → CLoops → ℂ} (h : Flow c y₀ ρ a e F) (hf : Fair a e) (hρ : 0 < ρ) :
    Turns c y₀ ρ F := by
  obtain ⟨g, hg⟩ := id h
  have e1 (ε : ℝ) (y : Ext) : (fun ℓ => F ε y (shiftPt I c ℓ)) = fun ℓ => F ε y (turnPt c ℓ) :=
    funext fun ℓ => by rw [turnPt_eq]
  refine ⟨fun ε hε y hy => h.integrable hf hε hy, fun ε hε y hy => ?_, fun ε hε y hy => ?_,
    fun y hy => ?_, ?_, fun ℓ => ?_, fun {γ v} hγ h1 => ?_⟩
  · rw [e1]
    exact (hg.1.rotates hf).eq (near ⟨hε.1.le, hε.2⟩ hy) hε.1
  · rw [e1]
    exact hg.1.turned_integrable_of hf (near hε hy)
  · have h1 := (hg.tendsto hf hy).const_mul (I ^ 3)⁻¹
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ I_ne_zero)] at h1
    rw [e1]
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    rw [e1]
    have h2 : (jointEnergyFirstIntegral 3 fun ℓ => F ε y fun s => cv (ℓ s)) =
        I ^ 3 * ∫ ℓ, F ε y (turnPt c ℓ) :=
      (hg.1.rotates hf).eq (near ⟨hε.1.le, hε.2⟩ hy) hε.1
    rw [h2, inv_mul_cancel_left₀ (pow_ne_zero _ I_ne_zero)]
  · simp only [e1]
    exact (hg.hasFDerivAt hf hρ).differentiableAt
  · simp only [← turnPt_eq]
    exact (hg.2.2 y₀ (Metric.mem_ball_self hρ) ℓ).differentiableAt
  · have h2 := h.hasDerivAt hf hρ hγ h1
    simp only [turnPt_eq] at h2
    exact h2

end QED.FourLoop.SetThree

end
