/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.ClosedLoop
public import QED.FourLoop.LoopC.LinkLine

/-!
# Group IV(c): the contraction as an integral over the loop and the inner photon

* `contraction_eq_loopVal`: the closed loop as an integral over `l`. The line is antisymmetric in
  the external index and the index of the derivative, so only this part of the loop occurs;
* `sumAll`: the eight places and the two counterterms as products of two traces;
* `complexAt_eq`: **the integrand at real momenta** as an integral of `sumAll` over `l` and `r`.
-/

@[expose] public section

open Matrix MeasureTheory Complex
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.LoopB (masslessPhotons)
open QED.FourLoop.OpenPhoton
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopC

/-! ### Antisymmetry -/

theorem pauliE_swap (u ρ : Fin 4) : pauliE 1 ρ u = -pauliE 1 u ρ := by
  simp only [pauliE, mul_sub, sub_mul]; abel

theorem lineWord_swap (S : Fin 4 → Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineWord S a ρ u = -lineWord S a u ρ := by
  rw [lineWord, lineWord, pauliE_swap, mul_neg, trace_neg]

theorem radLine_swap (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    radLine s k₁ k₃ a ρ u = -radLine s k₁ k₃ a u ρ := by
  have h1 (c : Fin 4 × Fin 4) : chordLine s c k₁ k₃ a ρ u = -chordLine s c k₁ k₃ a u ρ := by
    simp only [chordLine, lineWord_swap (ρ := ρ), Finset.sum_neg_distrib, mul_neg, integral_neg]
  have h2 : electronLine 1 k₁ k₃ a ρ u = -electronLine 1 k₁ k₃ a u ρ := by
    rw [electronLine_eq, electronLine_eq, pauliE_swap, mul_neg, trace_neg]
  have h3 : massLine k₁ k₃ a ρ u = -massLine k₁ k₃ a u ρ := by
    simp only [massLine, lineWord_swap (ρ := ρ), Finset.sum_neg_distrib]
  simp only [radLine, h1, h2, h3, Finset.sum_neg_distrib]
  ring

/-- **The closed loop as an integral over its momentum.** -/
theorem contraction_eq_loopVal {M : ℝ} (hM : 0 < M) (s : ℝ) (q₁ q₃ : E4) (r : Fin 4 → ℂ) :
    contraction M s (-q₁) (-q₃) = -(2 * M / (Real.pi : ℂ) ^ 2) *
      ∑ a, ∑ u, ∑ ρ, radLine s (-q₁) (-q₃) a u ρ *
        ∫ l : E4, loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [contraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set R := fun u ρ => radLine s (-q₁) (-q₃) a u ρ with hR
  set T := fun u ρ => loopTensor (M⁻¹ • -q₁) (M⁻¹ • -q₃) a u ρ with hT
  set J := fun u ρ => ∫ l : E4, loopVal M (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ)
    with hJ
  have h1 (u ρ : Fin 4) : (Real.pi : ℂ) ^ 2 * (T u ρ - T ρ u) =
      -(2 * (M : ℂ)) * (J u ρ - J ρ u) := by
    rw [hT, hJ, loopTensor_sub_swap q₁ q₃ r hM a u ρ,
      integral_sub (integrable_loopVal q₁ q₃ r hM a u ρ) (integrable_loopVal q₁ q₃ r hM a ρ u)]
  have h2 (F : Fin 4 → Fin 4 → ℂ) :
      ∑ u, ∑ ρ, R u ρ * (F u ρ - F ρ u) = 2 * ∑ u, ∑ ρ, R u ρ * F u ρ := by
    have h3 : ∑ u, ∑ ρ, R u ρ * F ρ u = -∑ u, ∑ ρ, R u ρ * F u ρ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => by
        rw [hR]; simp only [radLine_swap s (-q₁) (-q₃) a u ρ]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h3]
    ring
  have h4 : ∑ u, ∑ ρ, R u ρ * (T u ρ - T ρ u) = -(2 * (M : ℂ) / (Real.pi : ℂ) ^ 2) *
      ∑ u, ∑ ρ, R u ρ * (J u ρ - J ρ u) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
    have : T u ρ - T ρ u = -(2 * (M : ℂ) / (Real.pi : ℂ) ^ 2) * (J u ρ - J ρ u) := by
      have := h1 u ρ
      field_simp
      linear_combination this
    rw [this]; ring
  rw [h2, h2] at h4
  change ∑ u, ∑ ρ, R u ρ * T u ρ = _ * ∑ u, ∑ ρ, R u ρ * J u ρ
  linear_combination h4 / 2

/-! ### The products of two traces -/

theorem inner_chords : ∀ b ∈ List.ofFn (chord rU), HasInner b := by
  have e : List.ofFn (chord rU) = [chord rU 0, chord rU 1, chord rU 2, chord rU 3, chord rU 4,
    chord rU 5, chord rU 6, chord rU 7] := by simp [List.ofFn_succ]
  intro b hb q
  rw [e] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [chord, Matrix.cons_val, ix, el, countF_site, countF_prop, countF_nil, one_idx]
    split_ifs <;> omega

theorem plain_tree (d : List ℕ) : ∀ b ∈ [treeTerm d], HasPlain b := by
  intro b hb q
  rw [List.mem_singleton.1 hb]
  simp only [treeTerm, ix, el, countF_site, countF_prop, countF_nil, one_idx]
  split_ifs <;> omega

theorem plain_mass (d : List ℕ) : ∀ b ∈ massTerms d, HasPlain b := by
  intro b hb q
  simp only [massTerms, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [ix, el, countF_site, countF_prop, countF_nil, one_idx]
    split_ifs <;> omega

/-- **The eight places of the inner photon and the two counterterms**, without the Gaussian
function of the inner photon. -/
noncomputable def sumAll (s : ℝ) (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) : ℂ :=
  lineVal M m 3 * sumV M m (List.ofFn (chord rU)) + 4 * (s : ℂ) ^ 2 *
    (waveOne s * sumV M m [treeTerm []] - massOne s * sumV M m (massTerms []))

theorem sumAll_eq (s : ℝ) (M : ℂ) {m : Fin 5 → Fin 4 → ℂ} (h4 : m 4 = restE 1) :
    sumAll s M m = photV M m * ∑ a, ∑ u, ∑ ρ, loopVal M m (idxAt a u ρ) * lineAll s M m a u ρ := by
  rw [sumAll, sumV_inner h4 inner_chords, sumV_plain h4 (plain_tree []),
    sumV_plain h4 (plain_mass [])]
  simp only [lineAll, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => by ring
  · congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => by ring

/-- The photons at real momenta. -/
theorem photV_cast (M : ℂ) (q₁ q₃ : E4) (l r : Fin 4 → ℂ) :
    photV M (moms (castE q₁) (castE q₃) l r) = (masslessPhotons (-q₁, -q₃) : ℂ) := by
  have e (v : Mom) (k : E4) (h : vecAt (moms (castE q₁) (castE q₃) l r) v = castE k) :
      sqAt (moms (castE q₁) (castE q₃) l r) v = (sqE k : ℂ) := by rw [sqAt, h, dotC_castE]
  have h0 := e k₁ q₁ (by funext μ; simp [vecAt_moms, k₁, castE])
  have h1 := e (k₃ - k₁) (q₃ - q₁) (by funext μ; simp [vecAt_moms, k₁, k₃, castE]; ring)
  have h2 := e k₃ q₃ (by funext μ; simp [vecAt_moms, k₃, castE])
  have n (k : E4) : sqE (-k) = sqE k := by simp [sqE]
  rw [photV, show lineVal M _ 0 = _ from h0, show lineVal M _ 1 = _ from h1,
    show lineVal M _ 2 = _ from h2, masslessPhotons, n, n,
    show -q₃ - -q₁ = -(q₃ - q₁) by abel, n]
  push_cast
  rw [mul_inv, mul_inv]

/-- The closed loop does not contain the inner photon. -/
theorem loopVal_inner (M : ℂ) (q₁ q₃ l r r' : Fin 4 → ℂ) (i : ℕ → Fin 4) :
    loopVal M (moms q₁ q₃ l r) i = loopVal M (moms q₁ q₃ l r') i := by
  have h (v : Mom) (hv : v 3 = 0) : vecAt (moms q₁ q₃ l r) v = vecAt (moms q₁ q₃ l r') v := by
    simp only [vecAt_moms, hv, Int.cast_zero, zero_mul]
  have e0 := h lU rfl
  have e1 := h (lU + k₁) rfl
  have e3 := h (lU + k₃) rfl
  simp only [loopVal, loops, List.map_cons, List.map_nil, wordMat, factorMat, ix, letterMat, e0,
    e1, e3, lineVal, List.getD_cons_succ, List.getD_cons_zero, sqAt]

/-- **The integrand at real momenta** as an integral over the loop and the inner photon. -/
theorem complexAt_eq {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 < s) {q₁ q₃ : E4} (h₁ : q₁ ≠ 0)
    (h₃ : q₃ ≠ 0) : complexAt M s (-q₁, -q₃) = -(M / (2 * (Real.pi : ℂ) ^ 4)) *
      ∫ l : E4, ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) *
        sumAll s M (moms (castE q₁) (castE q₃) (castE l) (castE r)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  let W (l : Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
    loopVal M (moms (castE q₁) (castE q₃) l 0) (idxAt a u ρ)
  have h1 (l : E4) : ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) *
      sumAll s M (moms (castE q₁) (castE q₃) (castE l) (castE r)) =
        (masslessPhotons (-q₁, -q₃) : ℂ) * ∑ a, ∑ u, ∑ ρ, W (castE l) a u ρ *
          (4 * (Real.pi : ℂ) ^ 2 * radLine s (-q₁) (-q₃) a u ρ) := by
    have e (r : E4) : (Real.exp (-(s * sqE r)) : ℂ) *
        sumAll s M (moms (castE q₁) (castE q₃) (castE l) (castE r)) =
          (masslessPhotons (-q₁, -q₃) : ℂ) * ∑ a, ∑ u, ∑ ρ, W (castE l) a u ρ *
            ((Real.exp (-(s * sqE r)) : ℂ) *
              lineAll s M (moms (castE q₁) (castE q₃) (castE l) (castE r)) a u ρ) := by
      rw [sumAll_eq s M rfl, photV_cast, mul_left_comm]
      congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => ?_
      rw [loopVal_inner M _ _ _ (castE r) 0]
      ring
    have i0 (a : Fin 3 → Fin 4) (u ρ : Fin 4) :=
      (radLine_eq hs M h₁ h₃ (castE l) a u ρ).1.const_mul (W (castE l) a u ρ)
    have i1 (a : Fin 3 → Fin 4) (u : Fin 4) := integrable_finsetSum Finset.univ fun ρ _ => i0 a u ρ
    have i2 (a : Fin 3 → Fin 4) := integrable_finsetSum Finset.univ fun u _ => i1 a u
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => i2 a]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun u _ => i1 a u]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun ρ _ => i0 a u ρ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_const_mul, (radLine_eq hs M h₁ h₃ (castE l) a u ρ).2]
    field_simp
  have j0 (a : Fin 3 → Fin 4) (u ρ : Fin 4) := (integrable_loopVal q₁ q₃ 0 hM a u ρ).mul_const
    (4 * (Real.pi : ℂ) ^ 2 * radLine s (-q₁) (-q₃) a u ρ)
  have j1 (a : Fin 3 → Fin 4) (u : Fin 4) := integrable_finsetSum Finset.univ fun ρ _ => j0 a u ρ
  have j2 (a : Fin 3 → Fin 4) := integrable_finsetSum Finset.univ fun u _ => j1 a u
  simp only [h1, complexAt, contraction_eq_loopVal hM s q₁ q₃ 0]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => j2 a]
  have h2 : ∑ a, ∫ l : E4, ∑ u, ∑ ρ, W (castE l) a u ρ *
      (4 * (Real.pi : ℂ) ^ 2 * radLine s (-q₁) (-q₃) a u ρ) = 4 * (Real.pi : ℂ) ^ 2 *
        ∑ a, ∑ u, ∑ ρ, radLine s (-q₁) (-q₃) a u ρ * ∫ l : E4, W (castE l) a u ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun u _ => j1 a u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun ρ _ => j0 a u ρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_mul_const]
    ring
  rw [h2]
  field_simp
  ring

end QED.FourLoop.LoopC

end
