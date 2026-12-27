/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingRegular
public import QED.FourLoop.SetFour.RingEnergy
public import QED.FourLoop.SetFour.RingIterate
public import QED.FourLoop.SetFour.BubbleGrowth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The electron bubble in group IV(a) can be integrated first

`separated`: at every `ε > 0` and for all external momenta, the four-loop integral of a
light-by-light diagram with the electron bubble on one photon is the three-loop integral in which
the bubble is replaced by its integral, and all three-loop integrands with an integrated insertion
are integrable in the energy-first sense.

The proof bounds the integrand after the integral over the loop energy of the bubble. At fixed
spatial momenta of the three outer loops it is integrable in the three outer energies and the
spatial momentum of the bubble together (`bubble_integrable`): the energy integral of the bubble
grows like the sixth power of the photon momentum, and the two regulated propagators next to it
decay like the eighth power.

Two consequences:
* `alwaysReplaced`: the condition of `isOrderNineLimit_IVa_iff` holds;
* `isOrderNineLimit_IVa_iff_photon`: the coefficient of group IV(a) is `A` if and only if the
  light-by-light diagrams with the renormalized one-loop vacuum polarization in one photon have the
  coefficient `A`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends light input inner)
open QED.ChainPilot.KS (Physical VertexValue)
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop QED.OneLoop
open QED.WickModel.VacuumPolarizationLimit (spatialG)
open Complex Filter Topology MeasureTheory

namespace QED.FourLoop.Ring

variable (P : Params) (D : Ct) (i : Fin 6) (j : Fin 3) (p' p : Momentum) (t : Ends)

/-- All factors of the diagram `i` except the insertion on the photon `j`: the electron lines, the
two other photons, and the two propagators next to the insertion. -/
noncomputable def coupling (z : (Fin 6 → Id) × Duo) (k : Fin 3 → Momentum) : ℂ :=
  (Mixed.norm 3 * (openChain P D (plainHost i) p' p k t (z.1, fun j => j.elim0) *
      ringLoop P D (plainHost i) p' p k t.2.2 (z.1, fun j => j.elim0)) *
    ∏ e ∈ Finset.univ.erase j, light P (photonMomentum p' p k e) (z.1 (e.castAdd 3))
      (z.1 ((partner i e).natAdd 3))) *
    (light P (photonMomentum p' p k j) (z.1 (j.castAdd 3)) z.2.1 *
      light P (photonMomentum p' p k j) z.2.2 (z.1 ((partner i j).natAdd 3)))

theorem onPhoton_dressed (Y : Momentum → Duo → ℂ) (k : Fin 3 → Momentum) :
    onPhoton P D i j (dressed P Y) p' p t k =
      ∑ z, coupling P D i j p' p t z k * Y (photonMomentum p' p k j) z.2 := by
  rw [onPhoton_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dressed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold coupling
  ring

section Bounds

variable {P D i j p' p t}

theorem still_joined (v : Fin 3 → Fin 3 → ℝ) (e : Fin 3) :
    Still fun x : Fin 3 → ℝ => joined x v e :=
  ⟨Continuous.finCons (A := fun _ : Fin 4 => ℝ) (continuous_apply e) continuous_const,
    v e, fun _ _ => rfl⟩

theorem still_photon (v : Fin 3 → Fin 3 → ℝ) (e : Fin 3) :
    Still fun x : Fin 3 → ℝ => photonMomentum p' p (joined x v) e := by
  fin_cases e
  · exact still_joined v 0
  · exact still_joined v 1
  · exact ((Still.const (p' - p)).sub (still_joined v 0)).sub (still_joined v 1)

/-- The product of the six photon factors, with six powers of the momentum of the photon `j` left
over for the insertion. -/
private theorem photon_powers (a : Fin 3 → ℝ) (h₀ : ∀ e, 0 < a e) (h₁ : ∀ e, a e ≤ 1) (j : Fin 3) :
    (∏ e ∈ Finset.univ.erase j, a e ^ 4) * (a j ^ 4 * a j ^ 4) ≤ a j ^ 6 * (a 0 ^ 2 * a 1 ^ 2) := by
  have q (e : Fin 3) : a e ^ 4 ≤ a e ^ 2 := pow_le_pow_of_le_one (h₀ e).le (h₁ e) (by norm_num)
  have hj : a 0 ^ 2 * a 1 ^ 2 = a 0 ^ 2 * a 1 ^ 2 * 1 := (mul_one _).symm
  calc _ ≤ (∏ e ∈ Finset.univ.erase j, a e ^ 2) * (a j ^ 4 * a j ^ 4) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun e _ => (pow_pos (h₀ e) 4).le) fun e _ => q e) ?_
        · exact (mul_pos (pow_pos (h₀ j) 4) (pow_pos (h₀ j) 4)).le
    _ = a j ^ 6 * (a j ^ 2 * ∏ e ∈ Finset.univ.erase j, a e ^ 2) := by ring
    _ = a j ^ 6 * (a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2) := by
        rw [Finset.mul_prod_erase Finset.univ (fun e => a e ^ 2) (Finset.mem_univ j),
          Fin.prod_univ_three]
    _ ≤ a j ^ 6 * (a 0 ^ 2 * a 1 ^ 2 * 1) := by
        have := h₀ 0
        have := h₀ 1
        have := h₀ j
        gcongr
        exact pow_le_one₀ (h₀ 2).le (h₁ 2)
    _ = _ := by rw [mul_one]

/-- The factors of the diagram at fixed spatial momenta, for large energies. -/
theorem tame_coupling (hε : 0 < P.ε) (v : Fin 3 → Fin 3 → ℝ) (z : (Fin 6 → Id) × Duo) :
    Tame (fun x : Fin 3 → ℝ => coupling P D i j p' p t z (joined x v)) fun x =>
      ((1 + ‖photonMomentum p' p (joined x v) j‖) ^ 6)⁻¹ * ∏ s, ((1 + |x s|) ^ 2)⁻¹ := by
  have ho := tame_open P D i p' p hε (still_joined v) t (z.1, fun j => j.elim0)
  have hr := tame_ring P D i p' p hε (still_joined v) t.2.2 (z.1, fun j => j.elim0)
  have hl (e : Fin 3) (a b : Id) := Tame.photon (still_photon (p' := p') (p := p) v e) P hε a b
  have h := (((ho.mul hr).const_mul (Mixed.norm 3)).mul (Tame.prod (Finset.univ.erase j)
    fun e _ => hl e (z.1 (e.castAdd 3)) (z.1 ((partner i e).natAdd 3)))).mul
    ((hl j (z.1 (j.castAdd 3)) z.2.1).mul (hl j z.2.2 (z.1 ((partner i j).natAdd 3))))
  refine h.weaken 1 (fun x => by positivity) fun x => ?_
  set K := photonMomentum p' p (joined x v)
  have hb (e : Fin 3) : |x e| ≤ ‖joined x v e‖ := by
    simpa only [joined, Fin.cons_zero, Real.norm_eq_abs] using norm_le_pi_norm (joined x v e) 0
  have hc (e : Fin 3) : ((1 + ‖joined x v e‖) ^ 2)⁻¹ ≤ ((1 + |x e|) ^ 2)⁻¹ := by
    have := hb e
    gcongr
  have hp := photon_powers (fun e => (1 + ‖K e‖)⁻¹) (fun e => by positivity)
    (fun e => inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))) j
  simp only [inv_pow] at hp
  rw [one_mul, one_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  rw [Fin.prod_univ_three, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact mul_le_mul (mul_le_mul (hc 0) (hc 1) (by positivity) (by positivity)) (hc 2)
    (by positivity) (by positivity)

private theorem integrable_energy : Integrable fun s : ℝ => ((1 + |s|) ^ 2)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' ?_ (ae_of_all _ fun s => ?_)
  · exact (Continuous.inv₀ (by fun_prop) fun s => by positivity).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_abs s, abs_nonneg s]

private theorem integrable_spatial : Integrable fun w : Fin 3 → ℝ => ((1 + ‖w‖) ^ 4)⁻¹ := by
  refine (integrable_one_add_norm (E := Fin 3 → ℝ) (μ := volume) (r := 4)
    (by simp; norm_num)).congr (ae_of_all _ fun w => ?_)
  change (1 + ‖w‖) ^ (-(4 : ℝ)) = _
  rw [Real.rpow_neg (by positivity)]
  norm_cast

/-- **The bubble and the outer energies together.** At fixed spatial momenta of the outer loops, the
diagram with the energy integral of the bubble is integrable in the outer energies and the spatial
momentum of the bubble. -/
theorem bubble_integrable (hp : Regulated P) (hε : 0 < P.ε) (v : Fin 3 → Fin 3 → ℝ)
    (z : (Fin 6 → Id) × Duo) :
    Integrable fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      coupling P D i j p' p t z (joined x.1 v) *
        spatialG P P.ε (-photonMomentum p' p (joined x.1 v) j) z.2.1 z.2.2 x.2 := by
  have h := tame_coupling (D := D) (i := i) (j := j) (p' := p') (p := p) (t := t) hε v z
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_top.mp h.bound
  obtain ⟨B, hB, hb⟩ := VacuumPolarizationLimit.exists_spatialG_le hp.hm hp.h₁ hp.h₂ hp.ha hp.hb hε
    z.2.1 z.2.2
  have hi : Integrable fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (∏ s, ((1 + |x.1 s|) ^ 2)⁻¹) * ((1 + ‖x.2‖) ^ 4)⁻¹ :=
    (Integrable.fintype_prod (f := fun (_ : Fin 3) (s : ℝ) => ((1 + |s|) ^ 2)⁻¹)
      fun _ => integrable_energy).mul_prod integrable_spatial
  refine (hi.const_mul (|A| * B)).mono' ?_ (ae_of_all _ fun x => ?_)
  · have hc := (still_photon (p' := p') (p := p) v j).continuous.neg
    have hm : Measurable fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (-photonMomentum p' p (joined x.1 v) j, x.2) :=
      ((hc.comp continuous_fst).prodMk continuous_snd).measurable
    exact ((h.continuous.comp continuous_fst).stronglyMeasurable.mul
      ((VacuumPolarizationLimit.stronglyMeasurable_spatialG hε P z.2.1 z.2.2).comp_measurable
        hm)).aestronglyMeasurable
  · set K := photonMomentum p' p (joined x.1 v) j with hK
    have h₁ := hA x.1
    rw [Real.norm_of_nonneg (by positivity), ← hK] at h₁
    have h₂ := hb (-K) x.2
    rw [norm_neg] at h₂
    have hk : ((1 + ‖K‖) ^ 6)⁻¹ * (1 + ‖K‖) ^ 6 = 1 := inv_mul_cancel₀ (by positivity)
    rw [norm_mul]
    calc _ ≤ (|A| * (((1 + ‖K‖) ^ 6)⁻¹ * ∏ s, ((1 + |x.1 s|) ^ 2)⁻¹)) *
          (B * ((1 + ‖K‖) ^ 6 * ((1 + ‖x.2‖) ^ 4)⁻¹)) := by
          refine mul_le_mul (h₁.trans ?_) h₂ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      _ = |A| * B * ((∏ s, ((1 + |x.1 s|) ^ 2)⁻¹) * ((1 + ‖x.2‖) ^ 4)⁻¹) *
          (((1 + ‖K‖) ^ 6)⁻¹ * (1 + ‖K‖) ^ 6) := by ring
      _ = _ := by rw [hk, mul_one]

end Bounds

/-- The integrand of the diagram with the bubble, as a sum over the photon indices. -/
theorem raw_bubble (k : Fin 3 → Momentum) (q : Momentum) :
    raw P D (pieceHost i j .bubble) p' p t (Fin.snoc k q : Fin 4 → Momentum) =
      ∑ z, coupling P D i j p' p t z k *
        vacuumPolarizationIntegrand P P.ε (-photonMomentum p' p k j) q z.2.1 z.2.2 := by
  have h := raw_piece P D i j .bubble p' p t (Fin.snoc k q : Fin 4 → Momentum)
  have hk : (Fin.snoc k q : Fin 4 → Momentum) ∘ Fin.castAdd 1 = k := by
    funext s
    exact Fin.snoc_castSucc (α := fun _ => Momentum) q k s
  have hq : ((Fin.snoc k q : Fin 4 → Momentum) ∘ Fin.natAdd 3 : Fin 1 → Momentum) 0 = q :=
    Fin.snoc_last (α := fun _ => Momentum) q k
  refine h.trans ?_
  change onPhoton P D i j (dressed P fun k' c => I * inner P D .bubble k'
    ((Fin.snoc k q : Fin 4 → Momentum) ∘ Fin.natAdd 3) c) p' p t
    ((Fin.snoc k q : Fin 4 → Momentum) ∘ Fin.castAdd 1) = _
  rw [hk, onPhoton_dressed]
  refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
  rw [Mixed.inner_bubble, hq, ← mul_assoc, mul_one_div_cancel I_ne_zero, one_mul]

variable {P D}

/-- The energy integral of the bubble in the diagram. -/
theorem raw_bubble_energy (hε : 0 < P.ε) (k : Fin 3 → Momentum) (w : Fin 3 → ℝ) :
    ∫ s : ℝ, raw P D (pieceHost i j .bubble) p' p t
        (Fin.snoc k (Fin.cons s w : Fin 4 → ℝ) : Fin 4 → Momentum) =
      ∑ z, coupling P D i j p' p t z k *
        spatialG P P.ε (-photonMomentum p' p k j) z.2.1 z.2.2 w := by
  refine (integral_congr_ae (ae_of_all _ fun s =>
    raw_bubble P D i j p' p t k (Fin.cons s w))).trans ?_
  rw [integral_finsetSum _ fun z _ =>
    (VacuumPolarizationLimit.integrable_vacuumPolarizationIntegrand_time hε P _ _ _ w).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul,
    VacuumPolarizationLimit.integral_vacuumPolarizationIntegrand_time hε P _ _ _ w]

/-- The integral over the loop momentum of the bubble gives the photon line with the integrated
insertion. -/
theorem raw_bubble_integral (hp : Regulated P) (hε : 0 < P.ε) (k : Fin 3 → Momentum) :
    energyFirstIntegral (fun q => raw P D (pieceHost i j .bubble) p' p t
        (Fin.snoc k q : Fin 4 → Momentum)) =
      onPhoton P D i j (insertedPhoton P D .bubble) p' p t k := by
  unfold energyFirstIntegral insertedPhoton
  rw [onPhoton_dressed]
  simp only [raw_bubble_energy i j p' p t hε]
  rw [integral_finsetSum _ fun z _ => (VacuumPolarizationLimit.integrable_spatialG hp.hm hp.h₁ hp.h₂
    hp.ha hp.hb hε _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul, Mixed.input_bubble, ← mul_assoc I, mul_one_div_cancel I_ne_zero, one_mul]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun w => ?_))
  exact (VacuumPolarizationLimit.integral_vacuumPolarizationIntegrand_time hε P _ _ _ w).symm

/-- **The bubble can be integrated first**, at every `ε > 0` and for all external momenta. -/
theorem separated (hp : Regulated P) (hd : lower P D) (hε : 0 < P.ε) :
    Separated P D i j p' p t := by
  have hF : jointEnergyFirstIntegrable (3 + 1) (raw P D (pieceHost i j .bubble) p' p t) :=
    place_regular hp hd hε p' p t (i, j, 0)
  have h := integrate_last hF fun v => by
    refine (integrable_finsetSum Finset.univ fun z _ =>
      bubble_integrable (D := D) (i := i) (j := j) (p' := p') (p := p) (t := t) hp hε v z).congr
      (ae_of_all _ fun x => ?_)
    exact (raw_bubble_energy i j p' p t hε (joined x.1 v) x.2).symm
  have e : (fun k => energyFirstIntegral fun q => raw P D (pieceHost i j .bubble) p' p t
      (Fin.snoc k q : Fin 4 → Momentum)) = onPhoton P D i j (insertedPhoton P D .bubble) p' p t :=
    funext (raw_bubble_integral i j p' p t hp hε)
  refine ⟨fun a => ?_, h.2.trans (congrArg _ e)⟩
  fin_cases a
  · exact e ▸ h.1
  · exact inserted_tree hp hd hε i j 0 p' p t
  · exact inserted_tree hp hd hε i j 1 p' p t

/-! ### The group -/

/-- At finite regulators, group IV(a) is the group (d) with one renormalized photon. -/
theorem shapeAmplitude_IVa {p' p : Momentum} (h : Physical P) (hd : lower P D) {ε : ℝ}
    (he : 0 < ε) (h1 : ε ≤ 1) :
    shapeAmplitude (fun C g => IsSetIVa C g) P D p' p ε = photonAmplitude P D p' p ε :=
  shapeAmplitude_eq_photon h hd he h1 fun i j t =>
    separated i j p' p t (P := { P with ε }) ⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩ hd he

/-- The insertions act as the renormalized photon, in the limit and near the mass shell. -/
theorem alwaysReplaced : AlwaysReplaced := by
  intro P D h hd
  refine ⟨1, one_pos, fun p' p _ => replaced_of_separated h hd ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε he i j t
  exact separated i j p' p t (P := { P with ε })
    ⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩ hd he

/-- **What group IV(a) needs from group (d)**, without conditions: the coefficient of group IV(a) is
`A` if and only if the light-by-light diagrams of group (d), with the renormalized one-loop vacuum
polarization in one photon and summed over the three photons, have the coefficient `A`. -/
theorem isOrderNineLimit_IVa_iff_photon {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVa C g) A ↔
      ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue photonAmplitude P A :=
  isOrderNineLimit_IVa_iff alwaysReplaced

end QED.FourLoop.Ring

end
