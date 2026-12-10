/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LPLiftFace
public import QED.DimReg.LPLiftSchwingerJet
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

/-!
# The Schwinger last-coordinate face

The complex last Mellin exponent ranges over a strip of convergent shifted moments.
On its positive-real-part overlap, the scalar radial comparison identifies the two
normalized integrals. Analytic uniqueness then identifies their values at the face.
-/

public section

open Complex Set MeasureTheory Filter MvPolynomial
open QED.DimReg.LPChange

namespace QED.DimReg.LPLift

variable {N : ℕ}

/-- The first N Mellin powers times the jth signed last-coordinate derivative. -/
@[expose] noncomputable def weightedSchwingerJet (P : FeynmanFamily (N + 1))
    (ν : Fin N → ℂ) (d : ℂ) (j : ℕ) (x : Fin (N + 1) → ℝ) : ℂ :=
  (∏ i : Fin N, (x (Fin.castSucc i) : ℂ) ^ (ν i - 1)) *
    schwingerJet P d (Fin.last N) j x

theorem lastMellinWeight_schwingerJet (P : FeynmanFamily (N + 1))
    (ν : Fin N → ℂ) (d s : ℂ) (j : ℕ) (x : Fin (N + 1) → ℝ) :
    lastMellinWeight s x * weightedSchwingerJet P ν d j x =
      (∏ i, (x i : ℂ) ^ ((Fin.snoc ν s : Fin (N + 1) → ℂ) i - 1)) *
        schwingerJet P d (Fin.last N) j x := by
  rw [weightedSchwingerJet, lastMellinWeight, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  ring

private theorem hasDerivAt_weightedSchwingerJet (P : FeynmanFamily (N + 1))
    (ν : Fin N → ℂ) (d : ℂ) (j : ℕ) (w : Fin N → ℝ) (t : ℝ)
    (hu : 0 < eval (Fin.snoc w t) P.U) :
    HasDerivAt (fun v => weightedSchwingerJet P ν d j (Fin.snoc w v))
      (-weightedSchwingerJet P ν d (j + 1) (Fin.snoc w t)) t := by
  have h := (hasDerivAt_schwingerJet P d (Fin.last N) j hu).const_mul
    (∏ i : Fin N, (w i : ℂ) ^ (ν i - 1))
  simpa only [weightedSchwingerJet, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.update_snoc_last, mul_neg] using h

/-- The normalized shifted Schwinger integral is holomorphic on the available strip.
At the face it is the integral of the kth signed Schwinger derivative. -/
theorem schwinger_last_face (P : FeynmanFamily (N + 1)) (ν : Fin N → ℂ) (d : ℂ) (k : ℕ)
    {M : ℝ} (hM : 0 < M)
    (hU : ∀ w ∈ posOrthant N, ∀ t : ℝ, 0 ≤ t → 0 < eval (Fin.snoc w t) P.U)
    (hint : ∀ j ≤ k + 1, ∀ s : ℂ, 0 < s.re → s.re < M + k + 1 →
      IntegrableOn (fun x => lastMellinWeight s x * weightedSchwingerJet P ν d j x)
        (posOrthant (N + 1))) :
    AnalyticOnNhd ℂ
      (fun s => lastMellin (weightedSchwingerJet P ν d (k + 1)) (s + ((k + 1 : ℕ) : ℂ)))
      {s | -(k : ℝ) - 1 < s.re ∧ s.re < M} ∧
    (∀ s : ℂ, 0 < s.re → s.re < M →
      lastMellin (weightedSchwingerJet P ν d 0) s =
        lastMellin (weightedSchwingerJet P ν d (k + 1)) (s + ((k + 1 : ℕ) : ℂ))) ∧
    (lastMellin (weightedSchwingerJet P ν d (k + 1)) (-(k : ℂ) + ((k + 1 : ℕ) : ℂ)) =
      ∫ w in posOrthant N, weightedSchwingerJet P ν d k (Fin.snoc w 0)) := by
  have hm : Measurable (weightedSchwingerJet P ν d (k + 1)) := by
    refine (Finset.measurable_prod _ fun i _ =>
      (measurable_ofReal.comp (measurable_pi_apply (Fin.castSucc i))).pow_const _).mul
      (measurable_schwingerJet _ _ _ _)
  exact lastMellin_shifted_face _ k hM hm (fun j _ w hw t ht =>
    hasDerivAt_weightedSchwingerJet P ν d j w t (hU w hw t ht)) hint

/-- Any analytic continuation of the normalized LP integral on the common strip takes
the Schwinger boundary value. The Gamma factors of the first N powers are constant
in the varying exponent and are included in this identity. -/
theorem schwinger_face_eq_lp_cont (P : FeynmanFamily (N + 1)) (ν : Fin N → ℂ) (d : ℂ) (k : ℕ)
    {M : ℝ} (hM : 0 < M) (hP : P.IsHomogeneous)
    (hU : ∀ w ∈ posOrthant N, ∀ t : ℝ, 0 ≤ t → 0 < eval (Fin.snoc w t) P.U)
    (hF : ∀ x ∈ posOrthant (N + 1), 0 < eval x P.F)
    (hint : ∀ j ≤ k + 1, ∀ s : ℂ, 0 < s.re → s.re < M + k + 1 →
      IntegrableOn (fun x => lastMellinWeight s x * weightedSchwingerJet P ν d j x)
        (posOrthant (N + 1)))
    (ha : ∀ s : ℂ, 0 < s.re → s.re < M → 0 < (P.projA (Fin.snoc ν s) d).re)
    (hb : ∀ s : ℂ, 0 < s.re → s.re < M → 0 < (d / 2 - P.projA (Fin.snoc ν s) d).re)
    {C : ℂ → ℂ} (hC : AnalyticOnNhd ℂ C {s | -(k : ℝ) - 1 / 2 < s.re ∧ s.re < M})
    (hLP : ∀ s : ℂ, 0 < s.re → s.re < M → C s = P.integral (Fin.snoc ν s) d) :
    C (-(k : ℂ)) = (∏ i, (Gamma (ν i))⁻¹) *
      ∫ w in posOrthant N, weightedSchwingerJet P ν d k (Fin.snoc w 0) := by
  obtain ⟨hA, hAgree, hFace⟩ := schwinger_last_face P ν d k hM hU hint
  let V : Set ℂ := {s | -(k : ℝ) - 1 / 2 < s.re ∧ s.re < M}
  let S (s : ℂ) := (∏ i, (Gamma (ν i))⁻¹) *
    lastMellin (weightedSchwingerJet P ν d (k + 1)) (s + ((k + 1 : ℕ) : ℂ))
  have hS : AnalyticOnNhd ℂ S V := by
    intro s hs
    have hs' : -(k : ℝ) - 1 / 2 < s.re ∧ s.re < M := hs
    exact analyticAt_const.mul (hA s ⟨by linarith [hs'.1], hs'.2⟩)
  have hpoint : ∀ s : ℂ, 0 < s.re → s.re < M → C s = S s := by
    intro s hs hsM
    simp only [S]
    rw [hLP s hs hsM, ← hAgree s hs hsM, lastMellin]
    have hu : ∀ x : Fin (N + 1) → ℝ, (∀ i, 0 < x i) → 0 < eval x P.U := by
      intro x hx
      rw [← Fin.snoc_init_self x]
      exact hU _ (mem_posOrthant.mpr fun i => hx (Fin.castSucc i)) _ (hx _).le
    have hrad := (integral_schwinger_eq_normalized_lp P (Fin.snoc ν s) d hP hu
      (fun x hx => hF x (mem_posOrthant.mpr hx)) (ha s hs hsM) (hb s hs hsM)).2
    have he (x : Fin (N + 1) → ℝ) :
        lastMellinWeight s x * weightedSchwingerJet P ν d 0 x =
          P.schwIntegrand (Fin.snoc ν s) d x := by
      rw [lastMellinWeight_schwingerJet, schwingerJet_zero, FeynmanFamily.schwIntegrand, mul_assoc]
    simp_rw [he]
    rw [← hrad, FeynmanFamily.integral, FeynmanFamily.prefactor,
      FeynmanFamily.projA, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_inv_distrib]
    rw [show d / 2 - ((∑ i, (Fin.snoc ν s : Fin (N + 1) → ℂ) i) - P.loops * d / 2) =
      (P.loops + 1 : ℕ) * d / 2 - ∑ i, (Fin.snoc ν s : Fin (N + 1) → ℂ) i by
        push_cast; ring]
    simp only [div_eq_mul_inv, mul_inv, Nat.cast_add, Nat.cast_one]
    ring
  have hconv : IsPreconnected V :=
    ((convex_halfSpace_re_gt (-(k : ℝ) - 1 / 2)).inter (convex_halfSpace_re_lt M)).isPreconnected
  let z : ℂ := ((M / 2 : ℝ) : ℂ)
  have hz : z ∈ V := by
    change -(k : ℝ) - 1 / 2 < z.re ∧ z.re < M
    rw [show z.re = M / 2 from ofReal_re _]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have hev : C =ᶠ[nhds z] S := by
    have ho : IsOpen {s : ℂ | 0 < s.re ∧ s.re < M} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    filter_upwards [ho.mem_nhds (show z ∈ {s : ℂ | 0 < s.re ∧ s.re < M} from
      ⟨by change 0 < ((M / 2 : ℝ) : ℂ).re; rw [ofReal_re]; linarith,
       by change ((M / 2 : ℝ) : ℂ).re < M; rw [ofReal_re]; linarith⟩)] with s hs
    exact hpoint s hs.1 hs.2
  have hk : -(k : ℂ) ∈ V := by
    change -(k : ℝ) - 1 / 2 < (-(k : ℂ)).re ∧ (-(k : ℂ)).re < M
    simp only [neg_re, natCast_re]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hC.eqOn_of_preconnected_of_eventuallyEq hS hconv hz hev hk]
  simp only [S, hFace]

/-- If all positive moments of the needed jets converge, the shifted continuation is
holomorphic on the entire right half-plane through the face. -/
theorem schwinger_last_face_halfPlane (P : FeynmanFamily (N + 1)) (ν : Fin N → ℂ) (d : ℂ)
    (k : ℕ)
    (hU : ∀ w ∈ posOrthant N, ∀ t : ℝ, 0 ≤ t → 0 < eval (Fin.snoc w t) P.U)
    (hint : ∀ j ≤ k + 1, ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun x => lastMellinWeight s x * weightedSchwingerJet P ν d j x)
        (posOrthant (N + 1))) :
    AnalyticOnNhd ℂ
      (fun s => lastMellin (weightedSchwingerJet P ν d (k + 1)) (s + ((k + 1 : ℕ) : ℂ)))
      {s | -(k : ℝ) - 1 < s.re} ∧
    (∀ s : ℂ, 0 < s.re →
      lastMellin (weightedSchwingerJet P ν d 0) s =
        lastMellin (weightedSchwingerJet P ν d (k + 1)) (s + ((k + 1 : ℕ) : ℂ))) ∧
    (lastMellin (weightedSchwingerJet P ν d (k + 1)) (-(k : ℂ) + ((k + 1 : ℕ) : ℂ)) =
      ∫ w in posOrthant N, weightedSchwingerJet P ν d k (Fin.snoc w 0)) := by
  have hs (M : ℝ) (hM : 0 < M) :=
    schwinger_last_face P ν d k hM hU (fun j hj s hp _ => hint j hj s hp)
  have hM (s : ℂ) : 0 < max 1 (s.re + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsM (s : ℂ) : s.re < max 1 (s.re + 1) :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact ⟨fun s hz => (hs _ (hM s)).1 s ⟨hz, hsM s⟩,
    fun s hp => (hs _ (hM s)).2.1 s hp (hsM s), (hs 1 zero_lt_one).2.2⟩

end QED.DimReg.LPLift
