/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftWords
public import QED.FourLoop.SetOneD.ShiftJet
public import QED.FourLoop.SetOneD.ValuePhoton
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute convergence of the loops with photons

The product of the decays of all lines of a word with one or two photons is integrable over all
loop momenta against the regulated photons (`majorant`). For every photon there are two neighbouring
lines whose momenta differ by the momentum of the photon (`Opens`); a small power of their decays
makes the integral over the photon momentum converge, and the rest of the lines the integral over
the momentum of the closed loop.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting
open QED.FourLoop.Nested
open Metric

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {n : ℕ}

/-! ### Neighbouring lines -/

/-- The photon `i` starts at one of the vertices of the word: the lines before and after this
vertex differ by its momentum. -/
def Opens (l : List (Letter n)) (i : Fin n) : Prop :=
  ∃ j < l.length, ∀ q : Fin n → Vec, carried q (l.take (j + 1)) = carried q (l.take j) + q i

theorem opens_of_count {l : List (Letter n)} {i : Fin n} (h : ∃ j < l.length,
    ((l.take j).count (.light i) ≠ 1 ∧ (l.take (j + 1)).count (.light i) = 1) ∧
      ∀ i', i' ≠ i → ((l.take (j + 1)).count (.light i') = 1 ↔
        (l.take j).count (.light i') = 1)) : Opens l i := by
  obtain ⟨j, hj, ⟨h0, h1⟩, h2⟩ := h
  refine ⟨j, hj, fun q => ?_⟩
  have e : q i = ∑ i', if i' = i then q i' else 0 := by simp
  rw [carried, carried]
  conv_rhs => rw [e]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases hi : i' = i
  · subst hi
    simp [h0, h1]
  · simp only [h2 i' hi, hi, ite_false, add_zero]

theorem opens_two : ∀ l ∈ loopWords 2 0, ∀ i, Opens l i := by
  have h : ∀ l ∈ loopWords 2 0, ∀ i : Fin 2, ∃ j < l.length,
      ((l.take j).count (.light i) ≠ 1 ∧ (l.take (j + 1)).count (.light i) = 1) ∧
        ∀ i', i' ≠ i → ((l.take (j + 1)).count (.light i') = 1 ↔
          (l.take j).count (.light i') = 1) := by
    decide +kernel
  exact fun l hl i => opens_of_count (h l hl i)

theorem opens_one : ∀ l ∈ loopWords 1 1, ∀ i, Opens l i := by
  have h : ∀ l ∈ loopWords 1 1, ∀ i : Fin 1, ∃ j < l.length,
      ((l.take j).count (.light i) ≠ 1 ∧ (l.take (j + 1)).count (.light i) = 1) ∧
        ∀ i', i' ≠ i → ((l.take (j + 1)).count (.light i') = 1 ↔
          (l.take j).count (.light i') = 1) := by
    decide +kernel
  exact fun l hl i => opens_of_count (h l hl i)

/-! ### The product of the decays -/

theorem wordDecay_pos (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) : 0 < wordDecay x q l :=
  Finset.prod_pos fun _ _ => decay_pos _

theorem wordDecay_le_photon {l : List (Letter n)} {i : Fin n} (h : Opens l i) (x : Vec)
    (q : Fin n → Vec) : wordDecay x q l ≤ decay (q i) := by
  obtain ⟨j, hj, hq⟩ := h
  have hs : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (l.length + 1) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    omega
  rw [wordDecay, ← Finset.prod_sdiff hs, Finset.prod_pair (by omega), hq, ← add_assoc]
  have h1 := decay_mul_add (x + carried q (l.take j)) (q i)
  refine (mul_le_of_le_one_left (mul_nonneg (decay_pos _).le (decay_pos _).le) ?_).trans h1
  exact Finset.prod_le_one₀ (fun _ _ => (decay_pos _).le) fun _ _ => decay_le_one _

theorem wordDecay_split {l : List (Letter n)} (h : ∀ i, Opens l i) (x : Vec) (q : Fin n → Vec) :
    wordDecay x q l ≤
      wordDecay x q l ^ (1 - (n : ℝ) / 8) * ∏ i, decay (q i) ^ (1 / 8 : ℝ) := by
  have h0 := wordDecay_pos x q l
  have e : wordDecay x q l = wordDecay x q l ^ (1 - (n : ℝ) / 8) *
      ∏ _i : Fin n, wordDecay x q l ^ (1 / 8 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    conv_lhs => rw [← Real.rpow_one (wordDecay x q l)]
    congr 1
    ring
  conv_lhs => rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h0.le _)
  exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg h0.le _) fun i _ =>
    Real.rpow_le_rpow h0.le (wordDecay_le_photon (h i) x q) (by norm_num)

theorem wordDecay_rpow {s : ℝ} (hs : 0 ≤ s) (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    wordDecay x q l ^ s ≤ ∑ j ∈ Finset.range (l.length + 1),
      decay (x + carried q (l.take j)) ^ (((l.length : ℝ) + 1) * s) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (l.length + 1))
    (fun j => decay (x + carried q (l.take j))) ⟨0, by simp⟩
  have h1 : wordDecay x q l ≤ decay (x + carried q (l.take m)) ^ (l.length + 1) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => (decay_pos _).le) hmax).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_range]
  have h2 : wordDecay x q l ^ s ≤
      decay (x + carried q (l.take m)) ^ (((l.length : ℝ) + 1) * s) := by
    refine (Real.rpow_le_rpow (wordDecay_nonneg x q l) h1 hs).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (decay_pos _).le]
    push_cast
    rfl
  exact h2.trans (Finset.single_le_sum
    (f := fun j => decay (x + carried q (l.take j)) ^ (((l.length : ℝ) + 1) * s))
    (fun j _ => Real.rpow_nonneg (decay_pos _).le _) hm)

theorem decay_integrable {p : ℝ} (hp : 4 < p) : Integrable fun v : Vec => decay v ^ p := by
  have h := integrable_one_add_norm (E := Vec) (μ := volume) (r := p) (by simpa using hp)
  refine h.congr (ae_of_all _ fun v => ?_)
  simp only [decay]
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- One line, with its momentum shifted by the photons, times the decays of the photons. -/
theorem line_integrable {p r : ℝ} (hp : 4 < p) (hr : 4 < r) {c : (Fin n → Vec) → Vec}
    (hc : Continuous c) : Integrable fun z : Vec × (Fin n → Vec) =>
      decay (z.1 + c z.2) ^ p * ∏ i, decay (z.2 i) ^ r := by
  have h1 : Integrable (fun z : (Fin n → Vec) × Vec => (∏ i, decay (z.1 i) ^ r) * decay z.2 ^ p)
      (volume.prod volume) :=
    (Integrable.fintype_prod fun _ => decay_integrable hr).mul_prod (decay_integrable hp)
  have h2 : MeasurePreserving (fun z : (Fin n → Vec) × Vec => (z.1, z.2 + c z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun q x => x + c q)
      (by fun_prop) (ae_of_all _ fun q => (measurePreserving_add_right volume (c q)).map_eq)
  have h3 := (h2.integrable_comp h1.aestronglyMeasurable).mpr h1
  refine (h3.swap).congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, Prod.swap]
  ring

/-- **The majorant of a word is integrable.** -/
theorem majorant {l : List (Letter n)} (h : ∀ i, Opens l i)
    (hn : 4 < ((l.length : ℝ) + 1) * (1 - (n : ℝ) / 8)) (h1 : (n : ℝ) ≤ 8) :
    Integrable fun z : Vec × (Fin n → Vec) =>
      (∏ i, decay (z.2 i) ^ 4) * wordDecay z.1 z.2 l := by
  have hj (j : ℕ) := line_integrable (n := n) (r := 4 + 1 / 8) hn (by norm_num)
    (carried_cont (l.take j))
  have hs := integrable_finsetSum (Finset.range (l.length + 1)) fun j _ => hj j
  refine hs.mono' ?_ (ae_of_all _ fun z => ?_)
  · refine Continuous.aestronglyMeasurable ((continuous_finsetProd _ fun i _ => ?_).mul
      (wordDecay_cont l))
    exact (continuous_decay.comp ((continuous_apply i).comp continuous_snd)).pow 4
  · have p0 : 0 ≤ ∏ i, decay (z.2 i) ^ 4 :=
      Finset.prod_nonneg fun i _ => pow_nonneg (decay_pos _).le 4
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p0 (wordDecay_nonneg _ _ _)),
      ← Finset.sum_mul]
    have hs0 : 0 ≤ 1 - (n : ℝ) / 8 := by linarith
    have p1 : 0 ≤ ∏ i, decay (z.2 i) ^ (1 / 8 : ℝ) :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (decay_pos _).le _
    have e : ∏ i, decay (z.2 i) ^ (4 + 1 / 8 : ℝ) =
        (∏ i, decay (z.2 i) ^ 4) * ∏ i, decay (z.2 i) ^ (1 / 8 : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.rpow_add (decay_pos _)]
      norm_num
    calc (∏ i, decay (z.2 i) ^ 4) * wordDecay z.1 z.2 l ≤ (∏ i, decay (z.2 i) ^ 4) *
          ((∑ j ∈ Finset.range (l.length + 1), decay (z.1 + carried z.2 (l.take j)) ^
            (((l.length : ℝ) + 1) * (1 - (n : ℝ) / 8))) * ∏ i, decay (z.2 i) ^ (1 / 8 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ((wordDecay_split h _ _).trans ?_) p0
          exact mul_le_mul_of_nonneg_right (wordDecay_rpow hs0 _ _ _) p1
      _ = _ := by rw [e]; ring

/-! ### The photons -/

open Euclid (softPhoton)

/-- A regulated photon decays like the fourth power of its momentum. -/
theorem soft_le {X : Params} (hm : 0 < X.m) (h0 : 0 < X.mγ) (h1 : X.mγ < X.Λ) : ∃ C, 0 ≤ C ∧
    ∀ v : Vec, 0 ≤ softPhoton X (∑ j, v j ^ 2) ∧ softPhoton X (∑ j, v j ^ 2) ≤ C * decay v ^ 4 := by
  set a := X.mγ ^ 2 / X.m ^ 2 with ha
  set b := X.Λ ^ 2 / X.m ^ 2 with hb
  have a0 : 0 < a := by positivity
  have hab : a < b := by
    rw [ha, hb]
    gcongr
  have b0 : 0 < b := a0.trans hab
  let c := min 1 a / 2
  have c0 : 0 < c := by positivity
  refine ⟨(b - a) / c ^ 2, div_nonneg (by linarith) (by positivity), fun v => ?_⟩
  set s := ∑ j, v j ^ 2 with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : ‖v‖ ^ 2 ≤ s := by
    have h2 : ‖v‖ ≤ √s := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    calc ‖v‖ ^ 2 ≤ √s ^ 2 := by gcongr
      _ = s := Real.sq_sqrt s0
  have key : c * (1 + ‖v‖) ^ 2 ≤ s + a := by
    have m1 : min 1 a ≤ 1 := min_le_left _ _
    have m2 : min 1 a ≤ a := min_le_right _ _
    have m0 : 0 < min 1 a := lt_min one_pos a0
    have h3 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + s) := by nlinarith [sq_nonneg (‖v‖ - 1)]
    have : c * (1 + ‖v‖) ^ 2 ≤ min 1 a * (1 + s) := by
      change min 1 a / 2 * _ ≤ _
      nlinarith
    nlinarith
  have w0 : 0 < (1 + ‖v‖) ^ 2 := by positivity
  have p1 : 0 < s + a := by linarith
  have p2 : 0 < s + b := by linarith
  have e : softPhoton X s = (b - a) * ((s + a)⁻¹ * (s + b)⁻¹) := by
    rw [softPhoton, ← ha, ← hb]
    field_simp
    ring
  have d : ∀ t, c * (1 + ‖v‖) ^ 2 ≤ t → t⁻¹ ≤ decay v ^ 2 / c := fun t ht => by
    refine (inv_anti₀ (by positivity) ht).trans (le_of_eq ?_)
    rw [decay, inv_pow, mul_inv]
    field_simp
  rw [e]
  refine ⟨mul_nonneg (by linarith) (by positivity), ?_⟩
  calc (b - a) * ((s + a)⁻¹ * (s + b)⁻¹) ≤ (b - a) * (decay v ^ 2 / c * (decay v ^ 2 / c)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul (d _ key) (d _ (key.trans (by linarith))) (inv_nonneg.mpr p2.le)
          (by positivity)
    _ = (b - a) / c ^ 2 * decay v ^ 4 := by
        field_simp

end

end QED.FourLoop.QuenchedLoop
end
