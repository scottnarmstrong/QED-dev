/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronForm
public import QED.FourLoop.SetOneD.ShiftLoops
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The electron denominators as an integral over their parameters

`schwingerStatement` proves `SchwingerStatement`. The integral over the loop momenta converges
absolutely for each word by `majorant`; `schwinger_real` is the exchange with the integral over the
parameters. `lineMom_after` identifies the lines of `ElectronForm` with those of `EuclideanForm`.
-/

@[expose] public section

open MeasureTheory Set QED.PowerCounting
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The exchange of the integrals -/

theorem posT_measure (n : ℕ) : (volume.restrict (posT n) : Measure (Fin n → ℝ)) =
    Measure.pi fun _ => volume.restrict (Ioi 0) := by
  have h : posT n = Set.pi univ fun _ => Ioi 0 := by
    ext α
    simp [posT]
  rw [h, volume_pi, Measure.restrict_pi_pi]

theorem exp_line {D : ℝ} (hD : 0 < D) : IntegrableOn (fun a => Real.exp (-(a * D))) (Ioi 0) ∧
    ∫ a in Ioi 0, Real.exp (-(a * D)) = D⁻¹ := by
  have e : (fun a : ℝ => Real.exp (-(a * D))) = fun a => Real.exp (-D * a) := by
    funext a
    congr 1
    ring
  rw [e]
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp

/-- **Positive denominators as an integral over their parameters**, exchanged with an integral. -/
theorem schwinger_real {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {n : ℕ}
    {N : Y → ℝ} {D : Y → Fin n → ℝ} (hN : Measurable N) (hDm : ∀ i, Measurable fun y => D y i)
    (hD : ∀ y i, 0 < D y i) (hint : Integrable (fun y => N y * ∏ i, (D y i)⁻¹) μ) :
    IntegrableOn (fun α : Fin n → ℝ => ∫ y, N y * Real.exp (-∑ i, α i * D y i) ∂μ) (posT n) ∧
      ∫ y, N y * ∏ i, (D y i)⁻¹ ∂μ =
        ∫ α in posT n, ∫ y, N y * Real.exp (-∑ i, α i * D y i) ∂μ := by
  have e (y : Y) (α : Fin n → ℝ) : Real.exp (-∑ i, α i * D y i) =
      ∏ i, Real.exp (-(α i * D y i)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hin (y : Y) : Integrable (fun α : Fin n → ℝ => ∏ i, Real.exp (-(α i * D y i)))
      (volume.restrict (posT n)) := by
    rw [posT_measure]
    exact Integrable.fintype_prod (f := fun i a => Real.exp (-(a * D y i)))
      fun i => (exp_line (hD y i)).1
  have hval (y : Y) : ∫ α in posT n, ∏ i, Real.exp (-(α i * D y i)) = ∏ i, (D y i)⁻¹ := by
    rw [posT_measure, integral_fintype_prod_eq_prod (fun i a => Real.exp (-(a * D y i)))]
    exact Finset.prod_congr rfl fun i _ => (exp_line (hD y i)).2
  have hm : Measurable (Function.uncurry fun (y : Y) (α : Fin n → ℝ) =>
      N y * Real.exp (-∑ i, α i * D y i)) := by
    refine (hN.comp measurable_fst).mul (Real.measurable_exp.comp
      (Finset.measurable_fun_sum _ fun i _ => ?_).neg)
    exact ((measurable_pi_apply i).comp measurable_snd).mul ((hDm i).comp measurable_fst)
  have hG : Integrable (Function.uncurry fun (y : Y) (α : Fin n → ℝ) =>
      N y * Real.exp (-∑ i, α i * D y i)) (μ.prod (volume.restrict (posT n))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_, ?_⟩
    · simp only [Function.uncurry, e]
      exact (hin y).const_mul _
    · refine hint.norm.congr (ae_of_all _ fun y => ?_)
      simp only [Function.uncurry, norm_mul, Real.norm_eq_abs, Real.abs_exp]
      rw [integral_const_mul]
      simp only [e, hval]
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (inv_pos.mpr (hD y i)).le)]
  refine ⟨hG.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hG]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [integral_const_mul]
  simp only [e, hval]

/-! ### The lines -/

/-- The electron lines are those of the word. -/
theorem lineMom_after (l : List (Letter 2)) (κ : ℝ) (z : Vec × (Fin 2 → Vec)) {i : Fin 9}
    (hi : i < 6) : lineMom (lineRow l) (lineExt l) κ (joined z) i =
      lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take i) := by
  have hi' : (i : ℕ) < 6 := hi
  funext μ
  simp only [lineMom, lineRow, lineExt, lineAfter, joined, hi', ite_true, Fin.sum_univ_three,
    Fin.sum_univ_two, openAt, Pi.add_apply]
  simp only [Matrix.cons_val]
  split_ifs <;> simp <;> ring

theorem lineMom_photon (l : List (Letter 2)) (κ : ℝ) (z : Vec × (Fin 2 → Vec)) :
    lineMom (lineRow l) (lineExt l) κ (joined z) 6 = z.2 0 ∧
      lineMom (lineRow l) (lineExt l) κ (joined z) 7 = z.2 1 := by
  constructor <;> funext μ <;>
    simp [lineMom, lineRow, lineExt, joined, Fin.sum_univ_three]

theorem joined_preserving : MeasurePreserving joined := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Vec) 0).symm
  convert h using 1
  funext z
  ext a μ
  fin_cases a <;> rfl

theorem joined_embedding : MeasurableEmbedding joined := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Vec) 0).symm.measurableEmbedding
  convert h using 1
  funext z
  ext a μ
  fin_cases a <;> rfl

theorem prod_electron (F : Fin 9 → ℝ) :
    ∏ i : Fin 9 with i < 6, F i = ∏ j : Fin 6, F (Fin.castLE (by norm_num) j) := by
  have h : (Finset.univ.filter fun i : Fin 9 => i < 6) =
      Finset.univ.map (Fin.castLEEmb (show 6 ≤ 9 by norm_num)) := by
    decide +kernel
  rw [h, Finset.prod_map]
  rfl

/-! ### Bounds -/

theorem dotE_self (v : Vec) : dotE v v = ∑ j, v j ^ 2 := by
  simp only [dotE, sq]

theorem norm_sq_le (v : Vec) : ‖v‖ ^ 2 ≤ dotE v v := by
  rw [dotE_self]
  have s0 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ‖v‖ ≤ √(∑ j, v j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ √(∑ j, v j ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt s0

theorem one_add_sq_le (v : Vec) : (1 + ‖v‖) ^ 2 ≤ 2 * (dotE v v + 1) := by
  nlinarith [norm_sq_le v, sq_nonneg (‖v‖ - 1)]

theorem root_le (v : Vec) : (√(dotE v v + 1))⁻¹ ≤ 2 * decay v := by
  have h := one_add_sq_le v
  have h0 : 0 < 1 + ‖v‖ := by positivity
  have h1 : 0 < dotE v v + 1 := by nlinarith [norm_sq_le v, sq_nonneg ‖v‖]
  rw [decay, ← div_eq_mul_inv, inv_le_comm₀ (Real.sqrt_pos.mpr h1) (by positivity), inv_div]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow]
  linarith

theorem photon_le {t : ℝ} (ht : 0 < t) : ∃ C, 0 ≤ C ∧
    ∀ v : Vec, Real.exp (-(t * ∑ j, v j ^ 2)) ≤ C * decay v ^ 4 := by
  refine ⟨8 * Real.exp t / t ^ 2, by positivity, fun v => ?_⟩
  set s := ∑ j, v j ^ 2 with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := one_add_sq_le v
  rw [dotE_self, ← hs] at h
  have w0 : 0 < 1 + ‖v‖ := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := t * (1 + s)) (by positivity) 2
  have h2 : (1 + ‖v‖) ^ 4 ≤ 4 * (1 + s) ^ 2 := by
    calc (1 + ‖v‖) ^ 4 = ((1 + ‖v‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (s + 1)) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : (t * (1 + s)) ^ 2 ≤ 2 * (Real.exp t * Real.exp (t * s)) := by
    rw [← Real.exp_add]
    rw [div_le_iff₀ (by positivity)] at h1
    calc _ ≤ _ := h1
      _ = _ := by
        rw [show t * (1 + s) = t + t * s by ring]
        norm_num [Nat.factorial]
        ring
  rw [decay, inv_pow, ← div_eq_mul_inv, Real.exp_neg, div_div, inv_le_comm₀ (Real.exp_pos _)
    (by positivity), inv_div, div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos t, Real.exp_pos (t * s), mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

/-- The product of the inverse roots of the electron denominators is bounded by the decays of the
word. -/
theorem roots_le {l : List (Letter 2)} (hl : l.length = 5) (κ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ z : Vec × (Fin 2 → Vec), let v := lineMom (lineRow l) (lineExt l) κ (joined z)
      ∏ i : Fin 9 with i < 6, (√(dotE (v i) (v i) + 1))⁻¹ ≤ C * wordDecay z.1 z.2 l := by
  set k : Vec := ![0, κ, 0, 0]
  set K := 2 * (1 + ‖k‖) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K ^ 6, by positivity, ?_⟩
  intro z v
  have hline (j : ℕ) (hj : j < 6) :
      (√(dotE (lineAfter z.1 k z.2 (l.take j)) (lineAfter z.1 k z.2 (l.take j)) + 1))⁻¹ ≤
        K * decay (z.1 + carried z.2 (l.take j)) := by
    refine (root_le _).trans ?_
    have e : lineAfter z.1 k z.2 (l.take j) =
        z.1 + carried z.2 (l.take j) + if Letter.leg ∈ l.take j then 0 else k := by
      rw [lineAfter, add_right_comm]
      rfl
    have h1 := decay_add_le (z.1 + carried z.2 (l.take j)) (if Letter.leg ∈ l.take j then 0 else k)
    have h2 : ‖(if Letter.leg ∈ l.take j then 0 else k : Vec)‖ ≤ ‖k‖ := by
      split_ifs
      · simp
      · exact le_rfl
    have h3 := decay_pos (z.1 + carried z.2 (l.take j))
    rw [e, hK]
    nlinarith
  rw [prod_electron fun i => (√(dotE (v i) (v i) + 1))⁻¹, wordDecay, hl, Finset.prod_range]
  have hc : K ^ 6 = ∏ _j : Fin 6, K := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) fun j _ => ?_
  have hj : (Fin.castLE (show 6 ≤ 9 by norm_num) j) < 6 := j.isLt
  simp only [v]
  rw [lineMom_after l κ z hj]
  exact hline j j.isLt

theorem length_two : ∀ l ∈ loopWords 2 0, l.length = 5 := by decide +kernel

/-- **The electron denominators as an integral over their parameters.** -/
theorem schwingerStatement : SchwingerStatement := by
  intro l hl t ht κ N hN v hNb f g
  obtain ⟨C, hC⟩ := hNb
  have hv (i : Fin 9) : Continuous fun ℓ => v ℓ i := by
    simp only [v]
    unfold lineMom
    fun_prop
  have hd (i : Fin 9) : Continuous fun ℓ => dotE (v ℓ i) (v ℓ i) := by
    have := hv i
    unfold dotE
    fun_prop
  have hd0 (ℓ : Fin 3 → Vec) (i : Fin 9) : 0 < dotE (v ℓ i) (v ℓ i) + 1 := by
    nlinarith [norm_sq_le (v ℓ i), sq_nonneg ‖v ℓ i‖]
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 0)
    have hp : 0 < ∏ i : Fin 9 with i < 6, √(dotE (v 0 i) (v 0 i) + 1) :=
      Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hd0 0 i)
    exact nonneg_of_mul_nonneg_left h hp
  -- the photons
  let W : (Fin 3 → Vec) → ℝ := fun ℓ =>
    Real.exp (-(t 0 * dotE (ℓ 1) (ℓ 1) + t 1 * dotE (ℓ 2) (ℓ 2)))
  have hW : Continuous W := by
    simp only [W]
    unfold dotE
    fun_prop
  let F : (Fin 3 → Vec) → ℝ := fun ℓ =>
    W ℓ * (N ℓ * ∏ i : Fin 9 with i < 6, (dotE (v ℓ i) (v ℓ i) + 1)⁻¹)
  have hF : Continuous F := hW.mul (hN.mul (continuous_finsetProd _ fun i _ =>
    ((hd i).add continuous_const).inv₀ fun ℓ => (hd0 ℓ i).ne'))
  have hfF : f = F ∘ joined := by
    funext z
    simp only [f, F, W, Function.comp_apply, Fin.sum_univ_two, dotE_self]
    rfl
  -- absolute convergence
  have hf : Integrable f := by
    obtain ⟨A, hA, h1⟩ := roots_le (length_two l hl) κ
    obtain ⟨B₀, hB₀, b0⟩ := photon_le (ht 0)
    obtain ⟨B₁, hB₁, b1⟩ := photon_le (ht 1)
    obtain ⟨m1, m2⟩ := words_two l hl
    refine ((majorant m1 m2 (by norm_num)).const_mul (B₀ * B₁ * (C * A))).mono' ?_
      (ae_of_all _ fun z => ?_)
    · rw [hfF]
      exact (hF.measurable.comp joined_preserving.measurable).aestronglyMeasurable
    · have p0 : 0 ≤ ∏ i : Fin 9 with i < 6, (dotE (v (joined z) i) (v (joined z) i) + 1)⁻¹ :=
        Finset.prod_nonneg fun i _ => (inv_pos.mpr (hd0 _ i)).le
      have h2 : |N (joined z) * ∏ i : Fin 9 with i < 6,
          (dotE (v (joined z) i) (v (joined z) i) + 1)⁻¹| ≤ C * (A * wordDecay z.1 z.2 l) := by
        rw [abs_mul, abs_of_nonneg p0]
        refine (mul_le_mul_of_nonneg_right (hC _) p0).trans ?_
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (h1 z)) hC0
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← div_eq_mul_inv, Real.sqrt_div_self]
      have h5 : Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) ≤
          B₀ * B₁ * ∏ i, decay (z.2 i) ^ 4 := by
        rw [Fin.sum_univ_two, neg_add, Real.exp_add, Fin.prod_univ_two]
        calc _ ≤ (B₀ * decay (z.2 0) ^ 4) * (B₁ * decay (z.2 1) ^ 4) :=
              mul_le_mul (b0 _) (b1 _) (Real.exp_pos _).le
                (mul_nonneg hB₀ (pow_nonneg (decay_pos _).le 4))
          _ = _ := by ring
      simp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul h5 h2 (abs_nonneg _) (mul_nonneg (mul_nonneg hB₀ hB₁)
        (Finset.prod_nonneg fun i _ => pow_nonneg (decay_pos _).le 4))).trans (le_of_eq ?_)
      ring
  have hF' : Integrable F := by
    rw [hfF] at hf
    exact (joined_preserving.integrable_comp_emb joined_embedding).mp hf
  -- the parameters
  let D : (Fin 3 → Vec) → Fin 6 → ℝ := fun ℓ j =>
    dotE (v ℓ (Fin.castLE (by norm_num) j)) (v ℓ (Fin.castLE (by norm_num) j)) + 1
  have hFD : F = fun ℓ => W ℓ * N ℓ * ∏ j, (D ℓ j)⁻¹ := by
    funext ℓ
    simp only [F, D]
    rw [prod_electron fun i => (dotE (v ℓ i) (v ℓ i) + 1)⁻¹, mul_assoc]
  obtain ⟨k1, k2⟩ := schwinger_real (N := fun ℓ => W ℓ * N ℓ) (D := D) (μ := volume)
    (hW.mul hN).measurable (fun j => ((hd _).add continuous_const).measurable)
    (fun ℓ j => hd0 ℓ _) (by rw [← hFD]; exact hF')
  have hg : (fun α : Fin 6 → ℝ => ∫ ℓ, W ℓ * N ℓ * Real.exp (-∑ j, α j * D ℓ j)) = g := by
    funext α
    simp only [g]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    have hj : ℓ = joined (ℓ 0, fun i => ℓ i.succ) := by
      funext a
      fin_cases a <;> rfl
    obtain ⟨h6, h7⟩ := lineMom_photon l κ (ℓ 0, fun i => ℓ i.succ)
    rw [← hj] at h6 h7
    change v ℓ 6 = ℓ 1 at h6
    change v ℓ 7 = ℓ 2 at h7
    have e1 : ∑ i, lineParam t α i * dotE (v ℓ i) (v ℓ i) =
        ∑ j : Fin 6, α j * dotE (v ℓ (Fin.castLE (by norm_num) j))
          (v ℓ (Fin.castLE (by norm_num) j)) +
          (t 0 * dotE (ℓ 1) (ℓ 1) + t 1 * dotE (ℓ 2) (ℓ 2)) := by
      rw [← h6, ← h7]
      simp only [Fin.sum_univ_succ, lineParam]
      simp
      ring_nf
    have e2 : ∑ j, α j * D ℓ j = ∑ j : Fin 6, α j * dotE (v ℓ (Fin.castLE (by norm_num) j))
        (v ℓ (Fin.castLE (by norm_num) j)) + ∑ j, α j := by
      simp only [D, mul_add, mul_one, Finset.sum_add_distrib]
    simp only [W]
    rw [e1, e2]
    simp only [neg_add, Real.exp_add]
    ring
  refine ⟨hf, ?_, ?_⟩
  · rw [← hg]
    exact k1
  · rw [← hg, ← k2, ← hFD, hfF]
    exact joined_preserving.integral_comp joined_embedding F

end

end QED.FourLoop.QuenchedLoop.Electron
end
