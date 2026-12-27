/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsModel
public import QED.FourLoop.SetFour.RingSeparated
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The electron bubble on a photon of an open-line graph can be integrated first

`exchange`: let the first vertex of the graph `x` be no counterterm of the electron line, and let
the integrand with the electron bubble on the photon `k` be integrable in the energy-first sense.
Then the integral is the one over the photon momenta alone, in which the propagator of the photon
`k` is replaced by `Ring.insertedPhoton P D .bubble`, and this integrand is integrable.

The open line is bounded at fixed spatial momenta (`tame_word`): a counterterm on the electron line
grows linearly in the momentum of the line before it, whose propagator compensates this. The rest is
as for the light-by-light diagrams in `QED.FourLoop.Ring.separated`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.TwoLoop QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends light inner input)
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Ring (dressed insertedPhoton Tame Still joined integrate_last)
open QED.WickModel.VacuumPolarizationLimit (spatialG)
open Complex Filter Topology MeasureTheory

namespace QED.FourLoop.Rows

section Growth

variable {X : Type*} [TopologicalSpace X]

/-- An open line is bounded by its first vertex, if every propagator compensates the growth of the
vertex after it. -/
theorem tame_lineProd (n : ℕ) (G : X → Fin (n + 1) → Matrix Id Id ℂ)
    (E : X → Fin n → Matrix Id Id ℂ) (g : X → ℝ) (w : X → Fin n → ℝ) (hw : ∀ x i, 0 < w x i)
    (h₀ : ∀ a b, Tame (fun x => G x 0 a b) g)
    (h₁ : ∀ i a b, Tame (fun x => G x i.succ a b) fun x => w x i)
    (h₂ : ∀ i a b, Tame (fun x => E x i a b) fun x => (w x i)⁻¹) (a b : Id) :
    Tame (fun x => lineProd n (G x) (E x) a b) g := by
  induction n generalizing g a b with
  | zero => exact h₀ a b
  | succ n ih =>
    have h (c : Id) := ih (fun x i => G x i.succ) (fun x i => E x i.succ) (fun x => w x 0)
      (fun x i => w x i.succ) (fun x i => hw x i.succ) (h₁ 0) (fun i => h₁ i.succ)
      (fun i => h₂ i.succ) a c
    simp only [lineProd, Matrix.mul_apply]
    refine Tame.sum _ fun d _ => ?_
    have hs : Tame (fun x => ∑ c, lineProd n (fun i => G x i.succ) (fun i => E x i.succ) a c *
        E x 0 c d) fun _ => 1 := by
      refine Tame.sum _ fun c _ => ?_
      have := (h c).mul (h₂ 0 c d)
      simpa only [mul_inv_cancel₀ (hw _ 0).ne'] using this
    simpa only [one_mul] using hs.mul (h₀ d b)

/-- The counterterm of the electron line grows linearly. -/
theorem tame_kinetic {q : X → Momentum} (hq : Still q) (u v M : ℝ) (a b : Id) :
    Tame (fun x => fermionCtMatrix u v M (q x) a b) fun x => 1 + ‖q x‖ := by
  have hs : Tame (fun x => Dirac.slash (q x) a b) fun x => 1 + ‖q x‖ := by
    refine ⟨(QED.ChainProof.HCLimit.continuous_slash_comp hq.continuous).matrix_elem a b, ?_⟩
    refine Asymptotics.isBigO_top.mpr ⟨∑ κ, ‖Dirac.gamma κ a b‖, fun x => ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    refine (SelfEnergyLimit.norm_slash_apply_le (q x) a b).trans ?_
    have h1 : 0 ≤ ∑ κ, ‖Dirac.gamma κ a b‖ := by positivity
    nlinarith [norm_nonneg (q x)]
  have hc (c : ℂ) : Tame (fun _ : X => c) fun x => 1 + ‖q x‖ :=
    (Tame.const c).weaken 1 (fun _ => zero_le_one) fun x => by
      rw [one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have h := Tame.sum Finset.univ (f := ![fun x => (u : ℂ) * Dirac.slash (q x) a b,
    fun _ => ((v * M : ℝ) : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) a b]) fun i _ => by
      fin_cases i
      · exact hs.const_mul _
      · exact hc _
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fermionCtMatrix,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h

end Growth

namespace LineGraph

variable (x : LineGraph) {P : Params} {D : Ct} {p' p : Momentum}

theorem still_joined {c : ℕ} (v : Fin c → Fin 3 → ℝ) (e : Fin c) :
    Still fun s : Fin c → ℝ => joined s v e :=
  ⟨Continuous.finCons (A := fun _ : Fin 4 => ℝ) (continuous_apply e) continuous_const,
    v e, fun _ _ => rfl⟩

theorem still_momentum (v : Fin x.c → Fin 3 → ℝ) (j : Fin x.m) :
    Still fun s : Fin x.c → ℝ => x.momentum p' p (joined s v) j := by
  refine (Still.const _).add (Still.sum _ fun k => ?_)
  split
  · exact still_joined v k
  · exact Still.const 0

/-- The open line is bounded at fixed spatial momenta. -/
theorem tame_word (hε : 0 < P.ε) (h₀ : (x.step 0).port ≠ none) (v : Fin x.c → Fin 3 → ℝ) (μ : Id)
    (d : Fin x.c → Duo) (a b : Id) :
    Tame (fun s : Fin x.c → ℝ => x.word P D p' p (joined s v) μ d a b) fun _ => 1 := by
  refine tame_lineProd x.m _ _ _ (fun s j => 1 + ‖x.momentum p' p (joined s v) j‖)
    (fun s j => by positivity) (fun a b => ?_) (fun j a b => ?_) (fun j a b => ?_) a b
  · cases h : x.step 0 with
    | gauge c => exact Tame.const _
    | current l c => exact Tame.const _
    | kinetic l => exact absurd (by rw [h]; rfl) h₀
  · have hc (c : ℂ) : Tame (fun _ : Fin x.c → ℝ => c)
        fun s => 1 + ‖x.momentum p' p (joined s v) j‖ :=
      (Tame.const c).weaken 1 (fun _ => zero_le_one) fun x => by
        rw [one_mul]
        exact le_add_of_nonneg_right (norm_nonneg _)
    cases h : x.step j.succ with
    | gauge c => exact hc _
    | current l c => exact hc _
    | kinetic l => exact (tame_kinetic (x.still_momentum v j) _ _ _ a b).const_mul _
  · exact (Tame.electron (x.still_momentum v j) P.m hε a b).const_mul _

variable (P D p' p) (k : Fin x.c) (t : Ends)

/-- All factors of the graph except the insertion on the photon `k`: the open line, the other
photons, and the two propagators next to the insertion. -/
noncomputable def coupling (z : (Fin x.c → Duo) × Duo) (ℓ : Fin x.c → Momentum) : ℂ :=
  Mixed.norm x.c * x.word P D p' p ℓ t.2.2 z.1 t.1 t.2.1 *
    (∏ e ∈ Finset.univ.erase k, light P (ℓ e) (z.1 e).1 (z.1 e).2) *
    (light P (ℓ k) (z.1 k).1 z.2.1 * light P (ℓ k) z.2.2 (z.1 k).2)

theorem integrand_onPhoton (G : Momentum → Id → Id → ℂ) (μ : Id) (ℓ : Fin x.c → Momentum)
    (i j : Id) : x.integrand P D (x.onPhoton P k G) p' p μ ℓ i j = ∑ d : Fin x.c → Duo,
      Mixed.norm x.c * x.word P D p' p ℓ μ d i j *
        (∏ e ∈ Finset.univ.erase k, light P (ℓ e) (d e).1 (d e).2) * G (ℓ k) (d k).1 (d k).2 := by
  rw [integrand_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold onPhoton
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self,
    Finset.prod_congr rfl fun e he => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]]
  ring

/-- The graph is linear in the photon function. -/
theorem integrand_sum {ι : Type*} (s : Finset ι) (G : ι → Momentum → Id → Id → ℂ) (μ : Id)
    (ℓ : Fin x.c → Momentum) (i j : Id) :
    ∑ a ∈ s, x.integrand P D (x.onPhoton P k (G a)) p' p μ ℓ i j =
      x.integrand P D (x.onPhoton P k fun q a b => ∑ y ∈ s, G y q a b) p' p μ ℓ i j := by
  simp only [integrand_onPhoton]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm

theorem integrand_dressed (Y : Momentum → Duo → ℂ) (ℓ : Fin x.c → Momentum) :
    x.integrand P D (x.onPhoton P k (dressed P Y)) p' p t.2.2 ℓ t.1 t.2.1 =
      ∑ z, x.coupling P D p' p k t z ℓ * Y (ℓ k) z.2 := by
  rw [integrand_onPhoton, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dressed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold coupling
  ring

section Bounds

variable {P D p' p k t}

/-- The factors of the graph at fixed spatial momenta, for large energies. -/
theorem tame_coupling (hε : 0 < P.ε) (h₀ : (x.step 0).port ≠ none) (v : Fin x.c → Fin 3 → ℝ)
    (z : (Fin x.c → Duo) × Duo) :
    Tame (fun s : Fin x.c → ℝ => x.coupling P D p' p k t z (joined s v)) fun s =>
      ((1 + ‖joined s v k‖) ^ 6)⁻¹ * ∏ e, ((1 + |s e|) ^ 2)⁻¹ := by
  have hl (e : Fin x.c) (a b : Id) := Tame.photon (still_joined v e) P hε a b
  have h := (((x.tame_word (D := D) (p' := p') (p := p) hε h₀ v t.2.2 z.1 t.1 t.2.1).const_mul
    (Mixed.norm x.c)).mul (Tame.prod (Finset.univ.erase k)
      fun e _ => hl e (z.1 e).1 (z.1 e).2)).mul ((hl k (z.1 k).1 z.2.1).mul (hl k z.2.2 (z.1 k).2))
  refine h.weaken 1 (fun s => by positivity) fun s => ?_
  have hb (e : Fin x.c) : |s e| ≤ ‖joined s v e‖ := by
    simpa only [joined, Fin.cons_zero, Real.norm_eq_abs] using norm_le_pi_norm (joined s v e) 0
  have h2 (e : Fin x.c) : ((1 + ‖joined s v e‖) ^ 2)⁻¹ ≤ ((1 + |s e|) ^ 2)⁻¹ := by
    have := hb e
    gcongr
  have h4 (e : Fin x.c) : ((1 + ‖joined s v e‖) ^ 4)⁻¹ ≤ ((1 + |s e|) ^ 2)⁻¹ := by
    refine le_trans ?_ (h2 e)
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ ?_ (by norm_num))
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [one_mul, one_mul, ← Finset.mul_prod_erase _ (fun e => ((1 + |s e|) ^ 2)⁻¹)
    (Finset.mem_univ k)]
  have e : ((1 + ‖joined s v k‖) ^ 4)⁻¹ * ((1 + ‖joined s v k‖) ^ 4)⁻¹ =
      ((1 + ‖joined s v k‖) ^ 6)⁻¹ * ((1 + ‖joined s v k‖) ^ 2)⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
  rw [e, mul_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (h2 k) (Finset.prod_le_prod₀ (fun e _ => by positivity) fun e _ => h4 e)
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

/-- **The bubble and the energies of the photons together.** At fixed spatial momenta of the
photons, the graph with the energy integral of the bubble is integrable in the photon energies and
the spatial momentum of the bubble. -/
theorem bubble_integrable (hp : Regulated P) (hε : 0 < P.ε) (h₀ : (x.step 0).port ≠ none)
    (v : Fin x.c → Fin 3 → ℝ) (z : (Fin x.c → Duo) × Duo) :
    Integrable fun s : (Fin x.c → ℝ) × (Fin 3 → ℝ) =>
      x.coupling P D p' p k t z (joined s.1 v) *
        spatialG P P.ε (-joined s.1 v k) z.2.1 z.2.2 s.2 := by
  have h := x.tame_coupling (D := D) (p' := p') (p := p) (k := k) (t := t) hε h₀ v z
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_top.mp h.bound
  obtain ⟨B, hB, hb⟩ := VacuumPolarizationLimit.exists_spatialG_le hp.hm hp.h₁ hp.h₂ hp.ha hp.hb hε
    z.2.1 z.2.2
  have hi : Integrable fun s : (Fin x.c → ℝ) × (Fin 3 → ℝ) =>
      (∏ e, ((1 + |s.1 e|) ^ 2)⁻¹) * ((1 + ‖s.2‖) ^ 4)⁻¹ :=
    (Integrable.fintype_prod (f := fun (_ : Fin x.c) (s : ℝ) => ((1 + |s|) ^ 2)⁻¹)
      fun _ => integrable_energy).mul_prod integrable_spatial
  refine (hi.const_mul (|A| * B)).mono' ?_ (ae_of_all _ fun s => ?_)
  · have hc := (still_joined v k).continuous.neg
    have hm : Measurable fun s : (Fin x.c → ℝ) × (Fin 3 → ℝ) => (-joined s.1 v k, s.2) :=
      ((hc.comp continuous_fst).prodMk continuous_snd).measurable
    exact ((h.continuous.comp continuous_fst).stronglyMeasurable.mul
      ((VacuumPolarizationLimit.stronglyMeasurable_spatialG hε P z.2.1 z.2.2).comp_measurable
        hm)).aestronglyMeasurable
  · set K := joined s.1 v k with hK
    have h₁ := hA s.1
    rw [Real.norm_of_nonneg (by positivity), ← hK] at h₁
    have h₂ := hb (-K) s.2
    rw [norm_neg] at h₂
    have hk : ((1 + ‖K‖) ^ 6)⁻¹ * (1 + ‖K‖) ^ 6 = 1 := inv_mul_cancel₀ (by positivity)
    rw [norm_mul]
    calc _ ≤ (|A| * (((1 + ‖K‖) ^ 6)⁻¹ * ∏ e, ((1 + |s.1 e|) ^ 2)⁻¹)) *
          (B * ((1 + ‖K‖) ^ 6 * ((1 + ‖s.2‖) ^ 4)⁻¹)) := by
          refine mul_le_mul (h₁.trans ?_) h₂ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      _ = |A| * B * ((∏ e, ((1 + |s.1 e|) ^ 2)⁻¹) * ((1 + ‖s.2‖) ^ 4)⁻¹) *
          (((1 + ‖K‖) ^ 6)⁻¹ * (1 + ‖K‖) ^ 6) := by ring
      _ = _ := by rw [hk, mul_one]

end Bounds

/-- The coefficients at the vertices: at the vertex `i` those of its level. -/
noncomputable abbrev levels (P : Params) (D : Ct) (i : Fin (x.m + 1)) : Ct :=
  down P D (x.step i).level

/-- The integrand with the bubble, as a sum over the photon indices. -/
theorem raw_bubble (ℓ : Fin x.c → Momentum) (q : Momentum) :
    rawAt P D (x.host k .bubble) (x.levels P D) p' p t (Fin.snoc ℓ q : Fin (x.c + 1) → Momentum) =
      ∑ z, x.coupling P D p' p k t z ℓ *
        vacuumPolarizationIntegrand P P.ε (-ℓ k) q z.2.1 z.2.2 := by
  have h := x.rawAt_host P D p' p k .bubble t (Fin.snoc ℓ q : Fin (x.c + 1) → Momentum)
  have hk : (Fin.snoc ℓ q : Fin (x.c + 1) → Momentum) ∘ Fin.castAdd 1 = ℓ := by
    funext s
    exact Fin.snoc_castSucc (α := fun _ => Momentum) q ℓ s
  have hq : ((Fin.snoc ℓ q : Fin (x.c + 1) → Momentum) ∘ Fin.natAdd x.c : Fin 1 → Momentum) 0 = q :=
    Fin.snoc_last (α := fun _ => Momentum) q ℓ
  refine h.trans ?_
  change x.integrand P D (x.onPhoton P k (dressed P fun k' c => I * inner P D .bubble k'
    ((Fin.snoc ℓ q : Fin (x.c + 1) → Momentum) ∘ Fin.natAdd x.c) c)) p' p t.2.2
    ((Fin.snoc ℓ q : Fin (x.c + 1) → Momentum) ∘ Fin.castAdd 1) t.1 t.2.1 = _
  rw [hk, integrand_dressed]
  refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
  rw [Mixed.inner_bubble, hq, ← mul_assoc, mul_one_div_cancel I_ne_zero, one_mul]

variable {P D}

/-- The energy integral of the bubble in the graph. -/
theorem raw_bubble_energy (hε : 0 < P.ε) (ℓ : Fin x.c → Momentum) (w : Fin 3 → ℝ) :
    ∫ s : ℝ, rawAt P D (x.host k .bubble) (x.levels P D) p' p t
        (Fin.snoc ℓ (Fin.cons s w : Fin 4 → ℝ) : Fin (x.c + 1) → Momentum) =
      ∑ z, x.coupling P D p' p k t z ℓ * spatialG P P.ε (-ℓ k) z.2.1 z.2.2 w := by
  refine (integral_congr_ae (ae_of_all _ fun s =>
    x.raw_bubble P D p' p k t ℓ (Fin.cons s w))).trans ?_
  rw [integral_finsetSum _ fun z _ =>
    (VacuumPolarizationLimit.integrable_vacuumPolarizationIntegrand_time hε P _ _ _ w).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul,
    VacuumPolarizationLimit.integral_vacuumPolarizationIntegrand_time hε P _ _ _ w]

/-- The integral over the loop momentum of the bubble gives the photon with the integrated
insertion. -/
theorem raw_bubble_integral (hp : Regulated P) (hε : 0 < P.ε) (ℓ : Fin x.c → Momentum) :
    energyFirstIntegral (fun q => rawAt P D (x.host k .bubble) (x.levels P D) p' p t
        (Fin.snoc ℓ q : Fin (x.c + 1) → Momentum)) =
      x.integrand P D (x.onPhoton P k (insertedPhoton P D .bubble)) p' p t.2.2 ℓ t.1 t.2.1 := by
  unfold energyFirstIntegral insertedPhoton
  rw [integrand_dressed]
  simp only [x.raw_bubble_energy p' p k t hε]
  rw [integral_finsetSum _ fun z _ => (VacuumPolarizationLimit.integrable_spatialG hp.hm hp.h₁ hp.h₂
    hp.ha hp.hb hε _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul, Mixed.input_bubble, ← mul_assoc I, mul_one_div_cancel I_ne_zero, one_mul]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun w => ?_))
  exact (VacuumPolarizationLimit.integral_vacuumPolarizationIntegrand_time hε P _ _ _ w).symm

/-- **The bubble can be integrated first**, at every `ε > 0` and for all external momenta. -/
theorem exchange (hp : Regulated P) (hε : 0 < P.ε) (h₀ : (x.step 0).port ≠ none)
    (hF : jointEnergyFirstIntegrable (x.c + 1)
      (rawAt P D (x.host k .bubble) (x.levels P D) p' p t)) :
    jointEnergyFirstIntegrable x.c (fun ℓ => x.integrand P D
        (x.onPhoton P k (insertedPhoton P D .bubble)) p' p t.2.2 ℓ t.1 t.2.1) ∧
      jointEnergyFirstIntegral (x.c + 1)
          (rawAt P D (x.host k .bubble) (x.levels P D) p' p t) =
        x.value P D (x.onPhoton P k (insertedPhoton P D .bubble)) p' p t := by
  have h := integrate_last hF fun v => by
    refine (integrable_finsetSum Finset.univ fun z _ =>
      x.bubble_integrable (D := D) (p' := p') (p := p) (k := k) (t := t) hp hε h₀ v z).congr
      (ae_of_all _ fun s => ?_)
    exact (x.raw_bubble_energy p' p k t hε (joined s.1 v) s.2).symm
  have e := funext (x.raw_bubble_integral (D := D) p' p k t hp hε)
  exact ⟨e ▸ h.1, h.2.trans (congrArg _ e)⟩

end LineGraph

end QED.FourLoop.Rows

end
