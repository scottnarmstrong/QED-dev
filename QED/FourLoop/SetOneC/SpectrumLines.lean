/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumFit
public import QED.FourLoop.SetOneC.SpectrumLetters

/-!
# Products of lines with several denominators

`fit_lines`: a product over the lines `i` of a graph of polynomial numerators of degree `d i` and
of inverse denominators with the masses in the list `ms i` is a fitting integrand, under the
conditions of power counting and two conditions on the external flow `c i k`: it cannot be removed
by a shift of the loop momenta, and it can be shifted below one half of `k` on every line.

The lines are replaced by one line for each denominator, and the numerators are expanded in words.
At most four denominators may carry two letters.
-/

@[expose] public section

open Complex MeasureTheory Filter
open QED.WickModel QED.PowerCounting QED.TwoLoop QED.GradedProof.X0
open QED.TwoLoop.Bridge (propDenom)
open QED.ChainProof.SetALinkV (nu nu_pos one_le_nu)
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L : ℕ} {ι : Type} [Fintype ι] {μ₀ : ℝ}

/-- The conditions on the lines of a graph: rows `A`, external flow `c`, masses `ms`, degrees `d`
of the numerators. -/
structure Sound (A : ι → Fin L → ℤ) (c : ι → ℝ) (ms : ι → List ℝ) (d : ι → ℕ) : Prop where
  loops : 0 < L
  span : ∀ u : Fin L → ℝ, (∀ i, ∑ s, (A i s : ℝ) * u s = 0) → u = 0
  some : ∀ i, 1 ≤ (ms i).length
  proper : ∀ i, d i ≤ 2 * (ms i).length
  one : Integrable (factorBound (E := ℝ) A fun i => 2 * (ms i).length - d i)
  four : Integrable (factorBound (E := Fin 4 → ℝ) A fun i => 2 * (ms i).length - d i)
  flow : ∀ u : Fin L → ℝ, ∃ i, c i + ∑ s, (A i s : ℝ) * u s ≠ 0
  cut : ∀ b : ℝ, 1 / 2 < b → ∃ u : Fin L → ℝ, ∀ i, |c i + ∑ s, (A i s : ℝ) * u s| ≤ b
  spare : ∑ i, (d i - (ms i).length) ≤ 4

variable {A : ι → Fin L → ℤ} {c : ι → ℝ} {ms : ι → List ℝ} {d : ι → ℕ}

omit [Fintype ι] in
/-- The two conditions on the flow give the bounds for the coefficient of the square. -/
theorem threshold_of {m : ℕ} (hm : 0 < m) (π : Fin (m + 1) → ι) (hπ : Function.Surjective π)
    (hs : Spanning fun j => A (π j))
    (hf : ∀ u : Fin L → ℝ, ∃ i, c i + ∑ s, (A i s : ℝ) * u s ≠ 0)
    (hc : ∀ b : ℝ, 1 / 2 < b → ∃ u : Fin L → ℝ, ∀ i, |c i + ∑ s, (A i s : ℝ) * u s| ≤ b) :
    Threshold (fun j => A (π j)) fun j => c (π j) := by
  intro x hx
  have hp := point_pos hx
  constructor
  · obtain ⟨i, hi⟩ := hf fun s => -shift (fun j => A (π j)) (fun j => c (π j)) x s
    obtain ⟨j, rfl⟩ := hπ i
    have h1 : resid (fun j => A (π j)) (fun j => c (π j)) x j ≠ 0 := by
      intro h
      apply hi
      rw [← h]
      simp [resid, rows, sub_eq_add_neg]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hp j) (by positivity)⟩
  · have h1 : ∀ b : ℝ, 1 / 2 < b → least (fun j => A (π j)) (fun j => c (π j)) x ≤ b ^ 2 := by
      intro b hb
      obtain ⟨u, hu⟩ := hc b hb
      refine (least_le hs hx u).trans ?_
      calc _ ≤ ∑ j, simplexPoint x j * b ^ 2 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le
            exact sq_le_sq' (abs_le.mp (hu (π j))).1 (abs_le.mp (hu (π j))).2
        _ = b ^ 2 := by
            rw [← Finset.sum_mul, (simplexPoint_mem_stdSimplex (open_mem hm hx)).2, one_mul]
    have h2 : Tendsto (fun b : ℝ => b ^ 2) (nhdsWithin (1 / 2) (Set.Ioi (1 / 2)))
        (nhds ((1 / 2) ^ 2)) :=
      ((continuous_pow 2).tendsto _).mono_left nhdsWithin_le_nhds
    have h3 := ge_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin h1)
    linarith

/-- The word of the denominators from the words of the lines. -/
def flat {m : ℕ} (e : Fin (m + 1) ≃ Σ i, Fin (ms i).length)
    (t : ∀ i, Fin (d i) → Option (Fin 4)) : Word m :=
  fun j => place (ms (e j).1).length (t (e j).1) (e j).2

section Flat

variable {m : ℕ} (e : Fin (m + 1) ≃ Σ i, Fin (ms i).length)
  (t : ∀ i, Fin (d i) → Option (Fin 4))

omit [Fintype ι] in
theorem flat_deg (i : ι) (hd : d i ≤ 2 * (ms i).length) :
    ∑ b : Fin (ms i).length, deg (flat e t) (e.symm ⟨i, b⟩) ≤ d i := by
  have h1 : ∀ b : Fin (ms i).length, deg (flat e t) (e.symm ⟨i, b⟩) =
      ∑ j : Fin 2, size (place (ms i).length (t i) b j) := fun b => by
    unfold deg flat
    rw [e.apply_symm_apply]
  simp only [h1]
  rw [sum_place size rfl hd]
  exact (Finset.sum_le_sum fun j _ => size_le (t i j)).trans (by simp)

theorem flat_bound (hd : ∀ i, d i ≤ 2 * (ms i).length) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (Fin L → E)}
    (h : Integrable (factorBound (E := E) A fun i => 2 * (ms i).length - d i) μ) :
    Integrable (factorBound (E := E) (fun j => A (e j).1) fun j => 2 - deg (flat e t) j) μ := by
  refine h.mono' (continuous_bound _ _).aestronglyMeasurable (Eventually.of_forall fun ℓ => ?_)
  have h0 : ∀ i, 0 < nu (reading (A i) ℓ) := fun i => nu_pos _
  unfold factorBound
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => by have := h0 (e j).1; positivity)]
  have h1 : ∏ j, (nu (reading (A (e j).1) ℓ) ^ (2 - deg (flat e t) j))⁻¹ =
      ∏ i, ∏ b : Fin (ms i).length, (nu (reading (A i) ℓ) ^
        (2 - deg (flat e t) (e.symm ⟨i, b⟩)))⁻¹ := by
    rw [← Fintype.prod_sigma', ← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [e.apply_symm_apply]
  rw [h1]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun b _ => by
    have := h0 i; positivity) fun i _ => ?_
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  refine inv_anti₀ (pow_pos (h0 i) _) (pow_le_pow_right₀ (one_le_nu _) ?_)
  have h2 := flat_deg e t i (hd i)
  have h3 : ∑ b : Fin (ms i).length, (2 - deg (flat e t) (e.symm ⟨i, b⟩)) +
      ∑ b : Fin (ms i).length, deg (flat e t) (e.symm ⟨i, b⟩) = 2 * (ms i).length := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 2) fun b _ =>
      Nat.sub_add_cancel (deg_le _ _)]
    simp [mul_comm]
  have h4 := hd i
  change 2 * (ms i).length - d i ≤ _
  omega

theorem flat_second : (Finset.univ.filter fun j => (flat e t j 1).isSome).card ≤
    ∑ i, (d i - (ms i).length) := by
  classical
  have h1 : (Finset.univ.filter fun j => (flat e t j 1).isSome).card =
      ∑ i, (Finset.univ.filter fun b : Fin (ms i).length =>
        (place (ms i).length (t i) b 1).isSome).card := by
    simp only [Finset.card_filter]
    rw [← Fintype.sum_sigma', ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold flat
    rw [e.apply_symm_apply]
  rw [h1]
  exact Finset.sum_le_sum fun i _ => card_second _ _

theorem flat_prod (hd : ∀ i, d i ≤ 2 * (ms i).length) (ε : ℝ) (K : ι → Fin 4 → ℝ) :
    ∏ j, (letters (flat e t) j (K (e j).1) *
      (propDenom ((ms (e j).1).get (e j).2) ε (K (e j).1))⁻¹) =
    ∏ i, ((∏ j, letter (t i j) (K i)) * dProd ε (ms i) (K i)) := by
  let G : (Σ i, Fin (ms i).length) → ℂ := fun p =>
    (∏ j, letter (place (ms p.1).length (t p.1) p.2 j) (K p.1)) *
      (propDenom ((ms p.1).get p.2) ε (K p.1))⁻¹
  change ∏ j, G (e j) = _
  rw [e.prod_comp G, Fintype.prod_sigma]
  simp only [G]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib, prod_place (fun o => letter o (K i)) rfl (hd i)]
  congr 1
  unfold dProd
  rw [← List.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp

end Flat

/-- **A product of lines is a fitting integrand.** -/
theorem fit_lines (h : Sound A c ms d) {N : ι → (Fin 4 → ℝ) → ℂ}
    (hN : ∀ i, AffPoly (d i) (N i)) (h₀ : 0 ≤ μ₀) (hM : ∀ i, ∀ M ∈ ms i, μ₀ ≤ M) :
    Fit μ₀ A c fun ε K => ∏ i, (N i (K i) * dProd ε (ms i) (K i)) := by
  classical
  choose w hw using fun i => affPoly_worded (hN i)
  have hdeg := degree_of_integrable h.loops A _ h.four
  have hsum : ∑ i, (2 * (ms i).length - d i) + ∑ i, d i = 2 * ∑ i, (ms i).length := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h.proper i)
  have hL := h.loops
  obtain ⟨m, hm⟩ : ∃ m, ∑ i, (ms i).length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hcard : Fintype.card (Σ i, Fin (ms i).length) = m + 1 := by simp [hm]
  let e : Fin (m + 1) ≃ Σ i, Fin (ms i).length := (Fintype.equivFinOfCardEq hcard).symm
  have hsurj : Function.Surjective fun j => (e j).1 := fun i =>
    ⟨e.symm ⟨i, ⟨0, h.some i⟩⟩, congrArg Sigma.fst (e.apply_symm_apply _)⟩
  have hspan : Spanning fun j => A (e j).1 := by
    intro u hu
    refine h.span u fun i => ?_
    obtain ⟨j, rfl⟩ := hsurj i
    exact hu j
  have ht := threshold_of (by omega) (fun j => (e j).1) hsurj hspan h.flow h.cut
  have hconv : ∀ t : ∀ i, Fin (d i) → Option (Fin 4),
      Convergent (fun j => A (e j).1) (flat e t) := by
    intro t
    refine ⟨by omega, hspan, ?_, flat_bound e t h.proper h.one, flat_bound e t h.proper h.four⟩
    have h1 : (marked (flat e t)).card ≤ ∑ i, d i := by
      rw [letters_marked, ← e.symm.sum_comp, Fintype.sum_sigma]
      exact Finset.sum_le_sum fun i _ => flat_deg e t i (h.proper i)
    omega
  refine (Fit.sum Finset.univ (fun (t : ∀ i, Fin (d i) → Option (Fin 4)) ε K =>
    (∏ i, w i (t i)) * ∏ j, (letters (flat e t) j (K (e j).1) *
      (propDenom ((ms (e j).1).get (e j).2) ε (K (e j).1))⁻¹)) fun t _ =>
        (fit_word (fun j => (e j).1) (hconv t) ht h₀ (fun j => hM _ _ (List.get_mem _ _))
          ((flat_second e t).trans h.spare)).times _).congr fun ε _ _ K => ?_
  simp only [flat_prod e _ h.proper, Finset.prod_mul_distrib, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [hw, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end

end QED.FourLoop.DressedLoop.Spectrum

end
