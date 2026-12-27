/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopWords
import QED.Integration.LoopWickLineIBP
import QED.TotalProof.LblLoopMoment
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FinCases

/-!
# Integrals of words over the momenta of the closed loop

The vertices of the loop are numbered: `0`, `1`, `2` are the photons to the open line, `3` and `4`
the ends of the inner photon, `5` a vertex at zero momentum, `6` a mass insertion. A word is a list
of these letters, `val U V k₁ k₃ w (L, l)` the trace of the loop with the vertex `U` first and then
the vertices `V s` for the letters `s` of `w`.

* `norm_val_le`: the bound of a word by one power of the momentum for each line;
* `integrable_chord_word`, `integrable_mass_word`: absolute convergence of the integrals over both
  momenta and over the loop momentum alone;
* `shear`: a shift of the loop momentum by a function of the inner momentum preserves the measure.
-/

@[expose] public section

open Filter Topology Matrix MeasureTheory
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### Words -/

/-- The vertices of the loop. -/
abbrev Letter := Fin 7

/-- The coefficient of the inner momentum in the momentum of a vertex. -/
def spin : Letter → ℤ := ![0, 0, 0, -1, 1, 0, 0]

/-- The momentum which a vertex brings to the line. -/
def flow (k₁ k₃ l : E4) : Letter → E4 := ![-k₁, -(k₃ - k₁), k₃, -l, l, 0, 0]

/-- The vertex of a letter. -/
def site (V : Letter → Mat) (k₁ k₃ l : E4) (s : Letter) : Site := (V s, flow k₁ k₃ l s)

/-- The trace of a word, with the vertex `U` in front. -/
noncomputable def val (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4) (w : List Letter)
    (x : E4 × E4) : ℂ := trace (U * run x.1 (w.map (site V k₁ k₃ x.2)))

/-- The coefficients of the inner momentum in the lines of a word. -/
def turns : List Letter → List ℤ
  | [] => [0]
  | s :: w => ((s :: w).map spin).sum :: turns w

theorem length_turns (w : List Letter) : (turns w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [turns, ih]

/-- The decay of one line. -/
noncomputable def lineWeight (x : E4 × E4) (m : ℤ) : ℝ := (1 + ‖x.1 + (m : ℝ) • x.2‖)⁻¹

theorem lineWeight_pos (x : E4 × E4) (m : ℤ) : 0 < lineWeight x m := by
  unfold lineWeight
  positivity

theorem lineWeight_le_one (x : E4 × E4) (m : ℤ) : lineWeight x m ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg (x.1 + (m : ℝ) • x.2)])

private theorem flow_split (k₁ k₃ l : E4) (s : Letter) :
    flow k₁ k₃ l s = ((spin s : ℤ) : ℝ) • l + flow k₁ k₃ 0 s := by
  fin_cases s <;> simp [flow, spin]

private theorem total_split (V : Letter → Mat) (k₁ k₃ l : E4) (w : List Letter) :
    total (w.map (site V k₁ k₃ l)) =
      (((w.map spin).sum : ℤ) : ℝ) • l + total (w.map (site V k₁ k₃ 0)) := by
  induction w with
  | nil => simp [total]
  | cons s w ih =>
    simp only [List.map_cons, total_cons, ih, List.sum_cons, Int.cast_add, add_smul]
    rw [show (site V k₁ k₃ l s).2 = _ from flow_split k₁ k₃ l s]
    simp only [site]
    abel

private theorem shift_weight (p c : E4) : (1 + ‖p + c‖)⁻¹ ≤ (1 + ‖c‖) * (1 + ‖p‖)⁻¹ := by
  have h : ‖p‖ ≤ ‖p + c‖ + ‖c‖ := by simpa using norm_sub_le (p + c) c
  rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
    div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (p + c), norm_nonneg c]

section Norm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem norm_trace (A : Mat) : ‖trace A‖ ≤ 4 * ‖A‖ := by
  have h (i : Fin 4) : ‖A i i‖ ≤ ‖A‖ := by
    have h1 : ‖A i i‖₊ ≤ ∑ j, ‖A i j‖₊ :=
      Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
    have h2 : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
    exact_mod_cast h1.trans h2
  rw [trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

private theorem prop_bound : ∃ G : ℝ, 0 ≤ G ∧ ∀ p : E4, ‖propE p‖ ≤ G * (1 + ‖p‖)⁻¹ := by
  set g : ℝ := ∑ μ, ‖gammaE μ‖
  have hg : 0 ≤ g := by positivity
  refine ⟨2 * (1 + g), by positivity, fun p => ?_⟩
  have h1 : ‖numE 1 (castE p)‖ ≤ 1 + g * ‖p‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (by simp) ((norm_sum_le _ _).trans ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [castE] using norm_le_pi_norm p μ
  have h2 := lblLoop_norm_sq_le p
  have h3 : 0 < sqE p + 1 := by nlinarith [sq_nonneg ‖p‖]
  rw [propE, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h3.le, inv_mul_eq_div,
    ← div_eq_mul_inv, div_le_div_iff₀ h3 (by positivity)]
  have h4 : (1 + ‖p‖) ^ 2 ≤ 2 * (sqE p + 1) := by nlinarith [sq_nonneg (1 - ‖p‖)]
  calc _ ≤ (1 + g * ‖p‖) * (1 + ‖p‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (1 + g) * (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p, mul_nonneg hg (norm_nonneg p)]
    _ ≤ (1 + g) * (2 * (sqE p + 1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

private theorem run_bound (V : Letter → Mat) (k₁ k₃ : E4) (w : List Letter) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4 × E4, ‖run x.1 (w.map (site V k₁ k₃ x.2))‖ ≤
      C * ((turns w).map (lineWeight x)).prod := by
  obtain ⟨G, hG, hp⟩ := prop_bound
  induction w with
  | nil =>
    refine ⟨G, hG, fun x => ?_⟩
    simpa [run, turns, lineWeight] using hp x.1
  | cons s w ih =>
    obtain ⟨C, hC, h⟩ := ih
    set c := total ((s :: w).map (site V k₁ k₃ 0)) with hc
    refine ⟨G * (1 + ‖c‖) * ‖V s‖ * C, by positivity, fun x => ?_⟩
    have h1 : ‖propE (x.1 + total ((s :: w).map (site V k₁ k₃ x.2)))‖ ≤
        G * ((1 + ‖c‖) * lineWeight x ((s :: w).map spin).sum) := by
      refine (hp _).trans (mul_le_mul_of_nonneg_left ?_ hG)
      rw [total_split, ← add_assoc]
      exact shift_weight _ _
    have h2 : 0 ≤ lineWeight x ((s :: w).map spin).sum := (lineWeight_pos _ _).le
    calc _ ≤ ‖propE (x.1 + total ((s :: w).map (site V k₁ k₃ x.2)))‖ * ‖V s‖ *
          ‖run x.1 (w.map (site V k₁ k₃ x.2))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ G * ((1 + ‖c‖) * lineWeight x ((s :: w).map spin).sum) * ‖V s‖ *
          (C * ((turns w).map (lineWeight x)).prod) := by gcongr; exact h x
      _ = _ := by simp only [turns, List.map_cons, List.prod_cons]; ring

/-- **The bound of a word**: one power of the momentum for each line. -/
theorem norm_val_le (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4) (w : List Letter) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖val U V k₁ k₃ w x‖ ≤ C * ((turns w).map (lineWeight x)).prod := by
  obtain ⟨C, hC, h⟩ := run_bound V k₁ k₃ w
  refine ⟨4 * (‖U‖ * C), by positivity, fun x => ?_⟩
  refine (norm_trace _).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))) (by norm_num)

end Norm

/-! ### Continuity -/

/-- A word depends continuously on all momenta. -/
theorem continuous_val {T : Type*} [TopologicalSpace T] {κ₁ κ₃ : T → E4} {x : T → E4 × E4}
    (h₁ : Continuous κ₁) (h₃ : Continuous κ₃) (hx : Continuous x) (U : Mat) (V : Letter → Mat)
    (w : List Letter) : Continuous fun t => val U V (κ₁ t) (κ₃ t) w (x t) := by
  have hf (s : Letter) : Continuous fun t => flow (κ₁ t) (κ₃ t) (x t).2 s := by
    fin_cases s <;> simp [flow] <;> fun_prop
  have ht (w : List Letter) :
      Continuous fun t => total (w.map (site V (κ₁ t) (κ₃ t) (x t).2)) := by
    induction w with
    | nil => simpa [total] using continuous_const
    | cons s w ih =>
      simp only [List.map_cons, total_cons]
      exact (hf s).add ih
  have hr : Continuous fun t => run (x t).1 (w.map (site V (κ₁ t) (κ₃ t) (x t).2)) := by
    induction w with
    | nil => exact continuous_propE.comp (continuous_fst.comp hx)
    | cons s w ih =>
      have h := ht (s :: w)
      simp only [List.map_cons] at h
      simp only [List.map_cons, run]
      exact ((continuous_propE.comp ((continuous_fst.comp hx).add h)).mul continuous_const).mul ih
  unfold val
  fun_prop

/-! ### Convergence -/

/-- The condition for a word of the two-loop integral: six lines, among them lines with and lines
without the inner momentum, which has the same sign in all of them. -/
def IsChord (w : List Letter) : Prop := 5 ≤ w.length ∧ 0 ∈ turns w ∧
  ∃ e ∈ [(1 : ℤ), -1], e ∈ turns w ∧ ∀ m ∈ turns w, m = 0 ∨ m = e

instance : DecidablePred IsChord := fun w => by unfold IsChord; infer_instance

private theorem prod_le_pow {f : ℤ → ℝ} {t : ℝ} (ms : List ℤ) (h0 : ∀ m ∈ ms, 0 ≤ f m)
    (h1 : ∀ m ∈ ms, f m ≤ t) (ht : 0 ≤ t) : (ms.map f).prod ≤ t ^ ms.length ∧
      0 ≤ (ms.map f).prod := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨i1, i2⟩ := ih (fun m hm => h0 m (List.mem_cons_of_mem _ hm))
      fun m hm => h1 m (List.mem_cons_of_mem _ hm)
    have a := h0 m List.mem_cons_self
    have b := h1 m List.mem_cons_self
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact ⟨mul_le_mul b i1 i2 ht, mul_nonneg a i2⟩

private theorem prod_chord {w : List Letter} (hw : IsChord w) : ∃ e : ℤ, ∀ x : E4 × E4,
    ((turns w).map (lineWeight x)).prod ≤ (√(1 + ‖x.2‖))⁻¹ *
      ((1 + ‖x.1‖) ^ (-(5 : ℝ)) + (1 + ‖x.1 + (e : ℝ) • x.2‖) ^ (-(5 : ℝ))) := by
  obtain ⟨hl, h0, e, he, he', hm⟩ := hw
  refine ⟨e, fun x => ?_⟩
  set f := lineWeight x
  have p0 : 0 < f 0 := lineWeight_pos x 0
  have pe : 0 < f e := lineWeight_pos x e
  set t := max (f 0) (f e) with ht
  set s := min (f 0) (f e) with hs
  have t0 : 0 < t := lt_max_of_lt_left p0
  have s0 : 0 < s := lt_min p0 pe
  have t1 : t ≤ 1 := max_le (lineWeight_le_one _ _) (lineWeight_le_one _ _)
  have hle : ∀ m ∈ turns w, f m ≤ t := fun m h => by
    rcases hm m h with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨m, hmem, hfm⟩ : ∃ m ∈ turns w, f m = s := by
    rcases min_choice (f 0) (f e) with h | h
    · exact ⟨0, h0, h.symm⟩
    · exact ⟨e, he', h.symm⟩
  have hperm := List.perm_cons_erase hmem
  have hlen : 5 ≤ ((turns w).erase m).length := by
    rw [List.length_erase_of_mem hmem, length_turns]
    omega
  have h1 : ((turns w).map f).prod ≤ s * t ^ 5 := by
    rw [(hperm.map f).prod_eq, List.map_cons, List.prod_cons, hfm]
    refine mul_le_mul_of_nonneg_left ?_ s0.le
    refine (prod_le_pow _ (fun m _ => (lineWeight_pos x m).le)
      (fun m h => hle m (List.mem_of_mem_erase h)) t0.le).1.trans ?_
    exact pow_le_pow_of_le_one t0.le t1 hlen
  have h2 : s ≤ (√(1 + ‖x.2‖))⁻¹ := by
    have hst : s * t = f 0 * f e := min_mul_max _ _
    have hn : ‖x.2‖ ≤ ‖x.1‖ + ‖x.1 + (e : ℝ) • x.2‖ := by
      have h : ‖(e : ℝ) • x.2‖ = ‖x.2‖ := by
        rw [norm_smul]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp
      rw [← h]
      calc _ = ‖(x.1 + (e : ℝ) • x.2) - x.1‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := (norm_sub_le _ _).trans (add_comm _ _).le
    have h3 : f 0 * f e ≤ (1 + ‖x.2‖)⁻¹ := by
      have e0 : f 0 = (1 + ‖x.1‖)⁻¹ := by simp [f, lineWeight]
      rw [e0, show f e = (1 + ‖x.1 + (e : ℝ) • x.2‖)⁻¹ from rfl, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [norm_nonneg x.1, norm_nonneg (x.1 + (e : ℝ) • x.2),
        mul_nonneg (norm_nonneg x.1) (norm_nonneg (x.1 + (e : ℝ) • x.2))]
    have h4 : s ^ 2 ≤ (1 + ‖x.2‖)⁻¹ := by
      refine le_trans ?_ (hst.trans_le h3)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (min_le_max) s0.le
    rw [← Real.sqrt_inv]
    exact Real.le_sqrt_of_sq_le h4
  have h5 (m : ℤ) : f m ^ 5 = (1 + ‖x.1 + (m : ℝ) • x.2‖) ^ (-(5 : ℝ)) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow]
    rfl
  have h6 : t ^ 5 ≤ f 0 ^ 5 + f e ^ 5 := by
    rcases max_choice (f 0) (f e) with h | h
    · rw [ht, h]
      linarith [pow_pos pe 5]
    · rw [ht, h]
      linarith [pow_pos p0 5]
  have h7 := h5 0
  simp only [Int.cast_zero, zero_smul, add_zero] at h7
  rw [h7, h5 e] at h6
  exact h1.trans (mul_le_mul h2 h6 (by positivity) (by positivity))

/-- A shift of the loop momentum by a function of the inner momentum preserves the measure. -/
theorem shear {ν : Measure E4} [SFinite ν] {h : E4 → E4} (hh : Measurable h) :
    MeasurePreserving (fun x : E4 × E4 => (x.1 + h x.2, x.2)) (volume.prod ν)
      (volume.prod ν) := by
  have h1 : MeasurePreserving (fun y : E4 × E4 => (y.1, y.2 + h y.1)) (ν.prod volume)
      (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product (g := fun l L => L + h l) (by fun_prop)
      (.of_forall fun l => map_add_right_eq_self volume (h l))
  exact (Measure.measurePreserving_swap (μ := ν) (ν := volume)).comp
    (h1.comp (Measure.measurePreserving_swap (μ := volume) (ν := ν)))

private theorem weight_int : Integrable fun L : E4 => (1 + ‖L‖) ^ (-(5 : ℝ)) :=
  integrable_one_add_norm (by simp; norm_num)

/-- **A word of the two-loop integral converges absolutely.** -/
theorem integrable_chord_word {φ : ℝ → ℝ} (hφ : Damped φ) (U : Mat) (V : Letter → Mat)
    (k₁ k₃ : E4) {w : List Letter} (hw : IsChord w) :
    Integrable (fun x : E4 × E4 => (φ (sqE x.2) : ℂ) * val U V k₁ k₃ w x) := by
  obtain ⟨hm, D, hD⟩ := hφ
  obtain ⟨C, hC, hv⟩ := norm_val_le U V k₁ k₃ w
  obtain ⟨e, he⟩ := prod_chord hw
  have hsq (l : E4) : 0 ≤ sqE l := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0 le_rfl)
  have hdamp (l : E4) : |φ (sqE l)| * (√(1 + ‖l‖))⁻¹ ≤
      4 * D * (1 + ‖l‖) ^ (-(9 / 2) : ℝ) := by
    have hp : 0 < 1 + ‖l‖ := by positivity
    have h1 : (1 + ‖l‖) ^ 2 ≤ 2 * (1 + sqE l) := by
      nlinarith [lblLoop_norm_sq_le l, sq_nonneg (1 - ‖l‖)]
    have h2 : (1 + ‖l‖) ^ 4 ≤ 4 * (1 + sqE l) ^ 2 := by
      nlinarith [hsq l, sq_nonneg (1 + ‖l‖)]
    have h3 : |φ (sqE l)| ≤ 4 * D * ((1 + ‖l‖) ^ 4)⁻¹ := by
      refine (hD _ (hsq l)).trans ?_
      have := hsq l
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : (1 + ‖l‖) ^ (-(9 / 2) : ℝ) = ((1 + ‖l‖) ^ 4)⁻¹ * (√(1 + ‖l‖))⁻¹ := by
      rw [show (-(9 / 2) : ℝ) = -((4 : ℕ) : ℝ) + -(1 / 2) by norm_num, Real.rpow_add hp,
        Real.rpow_neg hp.le, Real.rpow_neg hp.le, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hl : Integrable fun l : E4 => (1 + ‖l‖) ^ (-(9 / 2) : ℝ) :=
    integrable_one_add_norm (by simp; norm_num)
  have hA : Integrable fun x : E4 × E4 => (1 + ‖x.1‖) ^ (-(5 : ℝ)) * (1 + ‖x.2‖) ^ (-(9 / 2) : ℝ) :=
    weight_int.mul_prod hl
  have hB : Integrable fun x : E4 × E4 =>
      (1 + ‖x.1 + (e : ℝ) • x.2‖) ^ (-(5 : ℝ)) * (1 + ‖x.2‖) ^ (-(9 / 2) : ℝ) :=
    (shear (ν := volume) (h := fun l => (e : ℝ) • l) (by fun_prop)).integrable_comp_of_integrable hA
  refine ((hA.add hB).const_mul (4 * D * C)).mono' ?_ (.of_forall fun x => ?_)
  · refine (Complex.measurable_ofReal.comp (hm.comp
      (lblLoop_continuous_sqE.measurable.comp measurable_snd))).aestronglyMeasurable.mul ?_
    exact (continuous_val continuous_const continuous_const continuous_id U V
      w).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |φ (sqE x.2)| * (C * ((√(1 + ‖x.2‖))⁻¹ *
          ((1 + ‖x.1‖) ^ (-(5 : ℝ)) + (1 + ‖x.1 + (e : ℝ) • x.2‖) ^ (-(5 : ℝ))))) :=
            mul_le_mul_of_nonneg_left ((hv x).trans (mul_le_mul_of_nonneg_left (he x) hC))
              (abs_nonneg _)
      _ = (|φ (sqE x.2)| * (√(1 + ‖x.2‖))⁻¹) *
          (C * ((1 + ‖x.1‖) ^ (-(5 : ℝ)) + (1 + ‖x.1 + (e : ℝ) • x.2‖) ^ (-(5 : ℝ)))) := by ring
      _ ≤ (4 * D * (1 + ‖x.2‖) ^ (-(9 / 2) : ℝ)) *
          (C * ((1 + ‖x.1‖) ^ (-(5 : ℝ)) + (1 + ‖x.1 + (e : ℝ) • x.2‖) ^ (-(5 : ℝ)))) :=
            mul_le_mul_of_nonneg_right (hdamp x.2) (by positivity)
      _ = _ := by simp only [Pi.add_apply]; ring

/-- The one-loop integral as an integral over both momenta. -/
theorem mass_measure : (volume : Measure E4).prod (Measure.dirac (0 : E4)) =
    Measure.map (fun L : E4 => (L, (0 : E4))) volume := Measure.prod_dirac 0

/-- **A word of the one-loop integral with at least five lines converges absolutely.** -/
theorem integrable_mass_word (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4) {w : List Letter}
    (hw : 4 ≤ w.length) : Integrable fun L : E4 => val U V k₁ k₃ w (L, 0) := by
  obtain ⟨C, hC, hv⟩ := norm_val_le U V k₁ k₃ w
  refine (weight_int.const_mul C).mono' ?_ (.of_forall fun L => (hv (L, 0)).trans ?_)
  · exact (continuous_val continuous_const continuous_const (by fun_prop) U V
      w).aestronglyMeasurable
  · refine mul_le_mul_of_nonneg_left ?_ hC
    have h (m : ℤ) : lineWeight (L, 0) m = (1 + ‖L‖)⁻¹ := by simp [lineWeight]
    rw [show lineWeight (L, 0) = fun _ => (1 + ‖L‖)⁻¹ from funext h, List.map_const',
      List.prod_replicate, length_turns]
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [norm_nonneg L])) (by omega)

end QED.FourLoop.LoopB

end
