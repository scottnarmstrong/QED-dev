/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardLoop
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A majorant for several photons

Each photon function is multiplied by the decay of one propagator, whose momentum is the momentum of
this photon plus a function of the momenta of the earlier photons. This is integrable over the
momenta of all photons (`tri_integrable`): one integrates over the last photon first, and the bound
of `Tame` is uniform in the shift.

`Dom g F` says that all entries of the matrix function `F` are bounded by a constant times `g`.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.SetThree.Ward

/-! ### The integral over the photons, the last one first -/

/-- `a k` is continuous and depends on the photons before `k` only. -/
structure Early {c : ℕ} (a : Fin c → (Fin c → Pt) → Pt) : Prop where
  cont : ∀ k, Continuous (a k)
  dep : ∀ k y y', (∀ j < k, y j = y' j) → a k y = a k y'

/-- The decay of one propagator for each photon of `T`. -/
noncomputable def decay {c : ℕ} (T : Finset (Fin c)) (a : Fin c → (Fin c → Pt) → Pt)
    (y : Fin c → Pt) : ℝ := ∏ k ∈ T, (1 + ‖y k + a k y‖)⁻¹

theorem decay_nonneg {c : ℕ} (T : Finset (Fin c)) (a : Fin c → (Fin c → Pt) → Pt)
    (y : Fin c → Pt) : 0 ≤ decay T a y := Finset.prod_nonneg fun _ _ => by positivity

theorem meas_eval {c : ℕ} {D : Pt → ℂ} (hD : AEStronglyMeasurable D) (k : Fin c) :
    AEStronglyMeasurable fun y : Fin c → Pt => D (y k) :=
  hD.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (fun _ => volume) k)

theorem meas_factor {c : ℕ} {D : Pt → ℂ} (hD : AEStronglyMeasurable D)
    {a : Fin c → (Fin c → Pt) → Pt} (ha : Early a) (k : Fin c) :
    AEStronglyMeasurable fun y : Fin c → Pt => ‖D (y k)‖ * (1 + ‖y k + a k y‖)⁻¹ := by
  refine (meas_eval hD k).norm.mul (Continuous.aestronglyMeasurable ?_)
  have := ha.cont k
  exact Continuous.inv₀ (by fun_prop) fun y => by positivity

/-- **The triangular majorant is integrable.** -/
theorem tri_integrable {D : Pt → ℂ} (hD : Tame D) : ∀ (c : ℕ) (a : Fin c → (Fin c → Pt) → Pt),
    Early a → Integrable fun y : Fin c → Pt => ∏ k, ‖D (y k)‖ * (1 + ‖y k + a k y‖)⁻¹ := by
  intro c
  induction c with
  | zero =>
    intro a _
    have : IsFiniteMeasure (volume : Measure (Fin 0 → Pt)) := by
      rw [volume_pi, Measure.pi_of_empty]; infer_instance
    simp
  | succ c ih =>
    intro a ha
    have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (c + 1) => Pt) (Fin.last c)
    set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (c + 1) => Pt) (Fin.last c)
    have he (p : Pt × (Fin c → Pt)) : E.symm p = Fin.snoc (α := fun _ => Pt) p.2 p.1 := by
      change Fin.insertNth (α := fun _ => Pt) (Fin.last c) p.1 p.2 = _
      exact Fin.insertNth_last' _ _
    rw [← (hp.symm E).integrable_comp_emb E.symm.measurableEmbedding]
    let a' : Fin c → (Fin c → Pt) → Pt := fun k y => a k.castSucc (Fin.snoc (α := fun _ => Pt) y 0)
    let v : (Fin c → Pt) → Pt := fun y => a (Fin.last c) (Fin.snoc (α := fun _ => Pt) y 0)
    have hs : Continuous fun y : Fin c → Pt => (Fin.snoc (α := fun _ => Pt) y 0 : Fin (c+1) → Pt) :=
      continuous_pi fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using continuous_const
        · simpa using continuous_apply j
    have ha' : Early a' := by
      refine ⟨fun k => (ha.cont _).comp hs, fun k y y' h => ha.dep _ _ _ fun j hj => ?_⟩
      revert hj
      refine Fin.lastCases (fun _ => by simp) (fun j hj => ?_) j
      simpa using h j (Fin.castSucc_lt_castSucc_iff.mp hj)
    have key : ((fun y : Fin (c + 1) → Pt => ∏ k, ‖D (y k)‖ * (1 + ‖y k + a k y‖)⁻¹) ∘ E.symm) =
        fun p : Pt × (Fin c → Pt) => ‖D p.1‖ * (1 + ‖p.1 + v p.2‖)⁻¹ *
          ∏ k, ‖D (p.2 k)‖ * (1 + ‖p.2 k + a' k p.2‖)⁻¹ := by
      funext p
      have h1 (k : Fin c) : a k.castSucc (Fin.snoc (α := fun _ => Pt) p.2 p.1) = a' k p.2 :=
        ha.dep _ _ _ fun j hj => by
          revert hj
          refine Fin.lastCases (fun hj => ?_) (fun j _ => by simp) j
          exact absurd hj (not_lt.mpr (Fin.le_last _))
      have h2 : a (Fin.last c) (Fin.snoc (α := fun _ => Pt) p.2 p.1) = v p.2 :=
        ha.dep _ _ _ fun j hj => by
          revert hj
          refine Fin.lastCases (fun hj => ?_) (fun j _ => by simp) j
          exact absurd hj (lt_irrefl _)
      rw [Function.comp_apply, he, Fin.prod_univ_castSucc, h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, h1]
      rw [mul_comm]
    rw [key]
    obtain ⟨K, hK⟩ := hD.shifted
    have hm : AEStronglyMeasurable (fun p : Pt × (Fin c → Pt) => ‖D p.1‖ * (1 + ‖p.1 + v p.2‖)⁻¹ *
        ∏ k, ‖D (p.2 k)‖ * (1 + ‖p.2 k + a' k p.2‖)⁻¹) (volume.prod volume) := by
      have hv : Continuous v := (ha.cont _).comp hs
      refine AEStronglyMeasurable.mul (hD.meas.comp_fst.norm.mul
        (Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun y => by positivity))) ?_
      exact AEStronglyMeasurable.comp_snd (f := fun y : Fin c → Pt =>
        ∏ k, ‖D (y k)‖ * (1 + ‖y k + a' k y‖)⁻¹)
        (Finset.aestronglyMeasurable_fun_prod _ fun k _ => meas_factor hD.meas ha' k)
    have hn (y : Fin c → Pt) : 0 ≤ ∏ k, ‖D (y k)‖ * (1 + ‖y k + a' k y‖)⁻¹ :=
      Finset.prod_nonneg fun k _ => by positivity
    refine (integrable_prod_iff' hm).mpr
      ⟨.of_forall fun y => ?_, ?_⟩
    · exact (hK (v y)).1.mul_const (∏ k, ‖D (y k)‖ * (1 + ‖y k + a' k y‖)⁻¹)
    refine ((ih a' ha').const_mul K).mono' hm.norm.prod_swap.integral_prod_right'
      (.of_forall fun y => ?_)
    have e : ∫ x : Pt, ‖‖D x‖ * (1 + ‖x + v y‖)⁻¹ *
        ∏ k, ‖D (y k)‖ * (1 + ‖y k + a' k y‖)⁻¹‖ =
        (∫ x : Pt, ‖D x‖ * (1 + ‖x + v y‖)⁻¹) * ∏ k, ‖D (y k)‖ * (1 + ‖y k + a' k y‖)⁻¹ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact Real.norm_of_nonneg (mul_nonneg (by positivity) (hn y))
    change ‖∫ x : Pt, ‖‖D x‖ * (1 + ‖x + v y‖)⁻¹ * _‖‖ ≤ _
    rw [e, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun x => by positivity) (hn y))]
    exact mul_le_mul_of_nonneg_right (hK (v y)).2 (hn y)

/-! ### Bounds for matrix functions -/

/-- All entries of `F` are bounded by a constant times `g`. -/
def Dom {Y : Type*} (g : Y → ℝ) (F : Y → Mat) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ y i j, ‖F y i j‖ ≤ C * g y

namespace Dom
variable {Y : Type*} {g g' : Y → ℝ} {F G : Y → Mat}

theorem mul (hF : Dom g F) (hG : Dom g' G) (hg : ∀ y, 0 ≤ g y) :
    Dom (fun y => g y * g' y) fun y => F y * G y := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨C', hC', h'⟩ := hG
  refine ⟨4 * (C * C'), by positivity, fun y i j => ?_⟩
  beta_reduce
  rw [Matrix.mul_apply]
  have e (s : Fin 4) : ‖F y i s * G y s j‖ ≤ C * g y * (C' * g' y) := by
    rw [norm_mul]
    exact mul_le_mul (h y i s) (h' y s j) (norm_nonneg _) (mul_nonneg hC (hg y))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => e s).trans (le_of_eq ?_))
  simp
  ring

theorem add (hF : Dom g F) (hG : Dom g G) : Dom g fun y => F y + G y := by
  obtain ⟨C, hC, h⟩ := hF
  obtain ⟨C', hC', h'⟩ := hG
  exact ⟨C + C', by positivity, fun y i j => by
    rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (h y i j) (h' y i j))⟩

theorem const (A : Mat) : Dom (fun _ : Y => 1) fun _ => A :=
  ⟨∑ i, ∑ j, ‖A i j‖, by positivity, fun _ i j => by
    rw [mul_one]
    exact (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))⟩

theorem zero : Dom g fun _ => (0 : Mat) :=
  ⟨0, le_rfl, fun y i j => by simp⟩

theorem smul (hF : Dom g F) (z : ℂ) : Dom g fun y => z • F y := by
  obtain ⟨C, hC, h⟩ := hF
  refine ⟨‖z‖ * C, by positivity, fun y i j => ?_⟩
  beta_reduce
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y i j) (norm_nonneg _)

theorem mono (hF : Dom g F) (h : ∀ y, g y ≤ g' y) : Dom g' F := by
  obtain ⟨C, hC, hb⟩ := hF
  exact ⟨C, hC, fun y i j => (hb y i j).trans (mul_le_mul_of_nonneg_left (h y) hC)⟩

/-- A bounded factor on the left. -/
theorem left (hG : Dom g' G) (hF : Dom (fun _ => 1) F) : Dom g' fun y => F y * G y := by
  simpa only [one_mul] using hF.mul hG fun _ => zero_le_one

end Dom

/-- **A continuous matrix function with one decaying propagator for each photon is integrable** with
the product of the photon functions. -/
theorem integrable_of_dom {c : ℕ} {D : Pt → ℂ} (hD : Tame D) {a : Fin c → (Fin c → Pt) → Pt}
    (ha : Early a) {F : (Fin c → Pt) → Mat} (hF : Continuous F)
    (h : Dom (decay Finset.univ a) F) (z : ℂ) :
    MatIntegrable volume fun y => ((∏ k, D (y k)) * z) • F y := by
  obtain ⟨C, hC, hb⟩ := h
  intro i j
  refine ((tri_integrable hD c a ha).const_mul (‖z‖ * C)).mono'
    (((Finset.aestronglyMeasurable_fun_prod _ fun k _ => meas_eval hD.meas k).mul_const z).mul
      (hF.matrix_elem i j).aestronglyMeasurable) (.of_forall fun y => ?_)
  change ‖(∏ k, D (y k)) * z * F y i j‖ ≤ _
  rw [norm_mul, norm_mul, norm_prod, Finset.prod_mul_distrib]
  calc _ ≤ (∏ k, ‖D (y k)‖) * ‖z‖ * (C * decay Finset.univ a y) :=
        mul_le_mul_of_nonneg_left (hb y i j) (by positivity)
    _ = _ := by rw [decay]; ring

end QED.FourLoop.SetThree.Ward
end
