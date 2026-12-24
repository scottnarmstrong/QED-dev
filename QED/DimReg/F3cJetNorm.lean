/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetRules

/-!
# The normalized integral as the functional of the constant symbol

`eventually_jetIline_eq`: for `re λ` large, the combination `jetIline n d` of normalized line
integrals of the face family is `Γ(d/2) / Γ(Lp d/2 - |ν|) · T(n; 1)`. The negative powers in the
variables of the face are removed by repeated integration by parts (`eventually_jetT_sub`), and
the ratios of the normalizations are the Pochhammer symbols in `jetIline`.

`eventually_jetT_euler`: `T(n; Σ_b x_b ∂_b m) = -|ν| T(n; m)`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory MvPolynomial QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane poch inv_Gamma_eq_poch eventually_re_gt)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

namespace JetFamily

open LineFamily (natZ)

variable (A : JetFamily N K)

theorem off_sub {n : Fin K → ℤ} (hn : A.Off n) (k : Fin K → ℕ) : A.Off (n - natZ k) :=
  fun b hb => by
    have := hn b hb
    simp only [Pi.sub_apply, natZ]
    omega

/-- Repeated integration by parts. -/
theorem eventually_jetT_sub {n : Fin K → ℤ} (hn : A.Off n) (d : ℂ) (k : Fin K → ℕ)
    (m : JetSym K) : ∀ᶠ l in atRe,
    A.jetT (n - natZ k) d l m = (-1) ^ (∑ b, k b) * A.jetT n d l (jetPow A.P k m) := by
  induction k using jet_nat_induction generalizing m with
  | h0 => exact Eventually.of_forall fun l => by simp [LineFamily.natZ_zero]
  | h1 k a ih =>
    filter_upwards [ih (jetDer A.P a m), A.eventually_jetT_jetDer (A.off_sub hn k) d a m]
      with l h1 h2
    have hs : n - natZ (k + Pi.single a 1) = n - natZ k - Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [natZ]; ring
      · simp [natZ, hb]
    rw [hs, jetPow_add_single]
    rw [h2] at h1
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, pow_succ]
    linear_combination -h1

/-- The Euler operator acts by `-|ν|`. -/
theorem eventually_jetT_euler {n : Fin K → ℤ} (hn : A.Off n) (d : ℂ) (m : JetSym K) :
    ∀ᶠ l in atRe, A.jetT n d l (∑ b, X (some b) * jetDer A.P b m) =
      -(∑ b, A.nuAll n l b) * A.jetT n d l m := by
  have h (b : Fin K) : ∀ᶠ l in atRe, A.jetT n d l (X (some b) * jetDer A.P b m) =
      -A.nuAll n l b * A.jetT n d l m := by
    by_cases h0 : b ∉ Set.range A.g ∧ n b = 0
    · refine Eventually.of_forall fun l => ?_
      rw [A.jetT_X_mul hn, A.nuAll_off _ _ h0.1, h0.2]
      simp
    · have ho : A.Off (n + Pi.single b 1) := fun c hc => by
        have := hn c hc
        by_cases hcb : c = b
        · subst hcb
          have : n c ≠ 0 := fun h => h0 ⟨hc, h⟩
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simpa [hcb] using this
      filter_upwards [A.eventually_jetT_jetDer ho d b m] with l hl
      rw [A.jetT_X_mul hn, hl, add_sub_cancel_right]
      ring
  filter_upwards [eventually_all.2 h] with l hl
  rw [map_sum, Finset.sum_congr rfl fun b _ => hl b, ← Finset.sum_mul, Finset.sum_neg_distrib]

theorem eventually_lineD_re_pos (d : ℂ) : ∀ᶠ l in atRe, 0 < (lineD A.F.h d l / 2).re := by
  filter_upwards [eventually_re_gt (|d.re| + 1)] with l hl
  have h1 : (1 : ℝ) ≤ A.F.h := by exact_mod_cast A.F.one_le_h
  have h2 : (lineD A.F.h d l / 2).re = d.re / 2 + A.F.h * l.re := by
    rw [show lineD A.F.h d l / 2 = d / 2 + (A.F.h : ℂ) * l by simp only [lineD]; ring]
    simp
  have h3 := neg_abs_le d.re
  have h4 := abs_nonneg d.re
  rw [h2]
  nlinarith

theorem Gamma_add_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    Gamma (z + j) = poch z j * Gamma z := by
  have h := inv_Gamma_eq_poch z j
  have h1 : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz
  have h2 : Gamma (z + j) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; positivity)
  field_simp at h
  linear_combination h

/-- **The normalized integral at the label `n`** is `Γ(d/2) / Γ(Lp d/2 - |ν|) · T(n; 1)`. -/
theorem eventually_jetIline_eq {n : Fin K → ℤ} (hn : A.Off n) (d : ℂ) : ∀ᶠ l in atRe,
    A.jetIline n d l = Gamma (lineD A.F.h d l / 2) *
      (Gamma (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b))⁻¹ * A.jetT n d l 1 := by
  classical
  set p : Fin K → ℤ := fun b => max (n b) 0
  have hp : A.Off p := fun b hb => (max_eq_right (hn b hb)).le
  have hnp : n = p - natZ (negPart n) := by
    funext b
    simp only [p, Pi.sub_apply, natZ, negPart]
    omega
  have hpk : A.offPart p = 0 := by
    funext b
    simp only [offPart, negPart, p, Pi.zero_apply]
    split_ifs <;> omega
  have hpg : p ∘ A.g = A.posFace n := rfl
  filter_upwards [A.eventually_jetT_sub hp d (negPart n) 1, A.eventually_lineD_re_pos d]
    with l h1 hz
  rw [← hnp, A.jetT_apply p, hpk, hpg, jetPow_zero, Module.End.one_apply] at h1
  rw [h1, jetIline, sum_nuAll, jetInt, jetLin_apply, jetLin_apply]
  simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul]
  rw [show ∀ a b c e : ℂ, a * (b * (c * e)) = b * (a * (c * e)) by intros; ring]
  congr 1
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  by_cases hα' : A.OnFace α
  swap
  · simp [hα']
  rw [ite_eq_left hα', ite_eq_left hα']
  have hdeg := jetDeg_jetPow A.deg (negPart n) α hα
  set j := α none
  set z := lineD A.F.h d l / 2 with hzd
  have hsα : ∑ b, α (some b) = ∑ i, A.faceExp α i := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map A.g)) (fun b _ hb =>
      hα' b (by simpa using hb)), Finset.sum_map]
    rfl
  have hsn : ∑ b, (n b : ℂ) = ∑ i, (A.posFace n i : ℂ) - ∑ b, (negPart n b : ℂ) := by
    have h2 : ∑ i, A.posFace n i = ∑ b, p b := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map A.g)) (fun b _ hb =>
        max_eq_right (hn b (by simpa using hb))), Finset.sum_map]
      rfl
    have h3 : ∑ b, n b = ∑ b, p b - ∑ b, (negPart n b : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => congrFun hnp b
    rw [← h2] at h3
    exact_mod_cast h3
  have hG1 : lineD A.F.h (d + 2 * (j : ℂ)) l / 2 = z + j := by
    simp only [hzd, lineD]; ring
  have hν (i : Fin N) : lineNu A.F.w (A.posFace n + natZ (A.faceExp α)) l i =
      lineNu A.F.w (A.posFace n) l i + (A.faceExp α i : ℕ) := by
    simp only [lineNu, natZ, Pi.add_apply]; push_cast; ring
  have hG2 : A.F.Lp * lineD A.F.h (d + 2 * (j : ℂ)) l / 2 -
      ∑ i, lineNu A.F.w (A.posFace n + natZ (A.faceExp α)) l i =
      A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l) +
        ((A.F.Lp * j - (∑ b, α (some b) + ∑ b, negPart n b) : ℕ) : ℂ) := by
    rw [Nat.cast_sub hdeg, hsn, hsα]
    simp only [lineNu, natZ, Pi.add_apply, Int.cast_add, Int.cast_natCast,
      Finset.sum_add_distrib, lineD]
    push_cast
    ring
  have hP : ∏ i, (Gamma (lineNu A.F.w (A.posFace n) l i))⁻¹ =
      (∏ i, poch (lineNu A.F.w (A.posFace n) l i) (A.faceExp α i)) *
        ∏ i, (Gamma (lineNu A.F.w (A.posFace n + natZ (A.faceExp α)) l i))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hν, ← inv_Gamma_eq_poch]
  rw [LineFamily.Iline, LineFamily.normF, hG1, hG2, Gamma_add_nat_of_re_pos hz, hP,
    inv_Gamma_eq_poch (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l))
      (A.F.Lp * j - (∑ b, α (some b) + ∑ b, negPart n b)), fallC_neg]
  ring

end JetFamily

end QED.DimReg.F3cJet
