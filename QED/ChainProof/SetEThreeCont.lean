/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeConst
public import QED.ChainProof.SetECtProjValue
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The contour value of a three-loop integrand over its denominators

`contourValue_kern`: a contour value of a function which is `kernThree` (a polynomial in the nine
denominators, over the electron denominators and the regulated photon lines) wherever no denominator
vanishes, is the integral of `kernThree` over the contour. The denominators that occur only in the
numerator have no gap; they are nonzero near almost every point (`ae_massless_ne_zero`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.ThreeLoopE.SetETrace QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetEThree

/-- The nine denominators at three complex loop momenta. -/
noncomputable def denW (f : Fin 10) (w : Fin 3 → Fin 4 → ℂ) : Fin 9 → ℂ :=
  seTraceDen f (w 0) (w 1) (w 2)

/-- The numerator `P` over the electron denominators, with the regulated photon lines. -/
noncomputable def kernThree (f : Fin 10) (ν : Fin 9 → ℕ) (lam Lam : ℝ)
    (P : MvPolynomial (Fin 9) ℂ) (D : Fin 9 → ℂ) : ℂ :=
  MvPolynomial.eval D P * ((∏ c : Fin 3, ((D (c.castLE (by decide)) + (lam : ℂ) ^ 2)⁻¹ -
    (D (c.castLE (by decide)) + (Lam : ℂ) ^ 2)⁻¹)) *
      ∏ i with seTraceMassSq f i = 1, (D i ^ ν i)⁻¹)

theorem denW_eq (f : Fin 10) (w : Fin 3 → Fin 4 → ℂ) (i : Fin 9) :
    denW f w i = dotV (fun μ => ∑ s, (lineCo f i s : ℂ) * w s μ + (extCo f i : ℂ) * restU μ)
      (fun μ => ∑ s, (lineCo f i s : ℂ) * w s μ + (extCo f i : ℂ) * restU μ) +
        (seTraceMassSq f i : ℂ) := by
  have h : seTraceMomentum f (w 0) (w 1) (w 2) i =
      fun μ => ∑ s, (lineCo f i s : ℂ) * w s μ + (extCo f i : ℂ) * restU μ := by
    funext μ
    simp only [seTraceMomentum, Fin.sum_univ_four, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← cx_restU]
    rfl
  simp only [denW, seTraceDen, h]

/-- The lines with a gap: the electron lines, and each photon with its two masses. -/
noncomputable def linesThree (f : Fin 10) (lam Lam : ℝ) :
    ProjLines 3 ({i : Fin 9 // i.val < 3 ∨ seTraceMassSq f i = 1} × Bool) where
  row x := lineCo f x.1
  q x := (extCo f x.1 : ℝ) • restU
  c := 0
  M x := if seTraceMassSq f x.1 = 1 then 1 else if x.2 then Lam else lam

theorem den_linesThree (f : Fin 10) (lam Lam : ℝ) (w : Fin 3 → Fin 4 → ℂ) (x) :
    (linesThree f lam Lam).den 0 0 0 w x = if seTraceMassSq f x.1 = 1 then denW f w x.1 else
      denW f w x.1 + ((if x.2 then Lam else lam : ℝ) : ℂ) ^ 2 := by
  have h0 : ∀ f i, seTraceMassSq f i = 1 ∨ seTraceMassSq f i = 0 := by decide
  have h : (linesThree f lam Lam).qx 0 0 w x =
      fun μ => ∑ s, (lineCo f x.1 s : ℂ) * w s μ + (extCo f x.1 : ℂ) * restU μ := by
    funext μ; simp [ProjLines.qx, linesThree]
  rw [ProjLines.den, h, denW_eq]
  rcases h0 f x.1 with h | h <;> simp [linesThree, h]

theorem massive_rows : ∀ f i, seTraceMassSq f i = 1 → extCo f i = 1 ∧
    (∀ s, lineCo f i s = 0 ∨ lineCo f i s = -1) ∧ ∃ s, lineCo f i s = -1 := by decide

theorem massless_rows : ∀ f i, seTraceMassSq f i ≠ 1 → extCo f i = 0 ∧ seTraceMassSq f i = 0 ∧
    (∀ s, lineCo f i s = 0 ∨ lineCo f i s = 1) ∧ ∃ s, lineCo f i s = 1 := by decide

/-- **The contour has the gap** of every line. -/
theorem gap_linesThree (f : Fin 10) {lam Lam : ℝ} (hLam : lam < Lam) {β : Fin 3 → ℝ}
    (hβ : ShiftThree lam β) : (linesThree f lam Lam).Gap β := by
  obtain ⟨h, h2⟩ := hβ
  rintro ⟨⟨i, hi⟩, b⟩
  have h0 := h 0; have h1 := h 1; have h3 := h 2
  rw [Fin.sum_univ_three] at h2
  by_cases hm : seTraceMassSq f i = 1
  · obtain ⟨he, hr, s, hs⟩ := massive_rows f i hm
    have hoff : 0 < -∑ s, (lineCo f i s : ℝ) * β s ∧ -∑ s, (lineCo f i s : ℝ) * β s < 2 := by
      rw [← Finset.sum_neg_distrib]
      have hn : ∀ s, 0 ≤ -((lineCo f i s : ℝ) * β s) ∧ -((lineCo f i s : ℝ) * β s) ≤ β s :=
        fun s => by rcases hr s with e | e <;> simp [e, (h s).1.le]
      refine ⟨Finset.sum_pos' (fun s _ => (hn s).1) ⟨s, Finset.mem_univ s, by simp [hs, h s]⟩, ?_⟩
      exact (Finset.sum_le_sum fun s _ => (hn s).2).trans_lt (by rwa [Fin.sum_univ_three])
    simp only [ProjLines.off, linesThree, hm, he, ite_true, Pi.smul_apply, smul_eq_mul, restU]
    simp only [Matrix.cons_val_zero, Int.cast_one, one_mul]
    nlinarith
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 3, i = c.castLE (by decide) := ⟨⟨i, hi.resolve_right hm⟩, rfl⟩
    obtain ⟨he, -⟩ := massless_rows f _ hm
    have hc := h c
    simp only [ProjLines.off, linesThree, hm, he, ite_false, lineCo_photon]
    cases b <;> simp <;> nlinarith

theorem analyticAt_denW (f : Fin 10) (i : Fin 9) (w : Fin 3 → Fin 4 → ℂ) :
    AnalyticAt ℂ (fun w => denW f w i) w := by
  have hw : ∀ s μ, AnalyticAt ℂ (fun w : Fin 3 → Fin 4 → ℂ => w s μ) w := fun s μ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => Fin 4 → ℂ) s)).analyticAt w
  have hl : ∀ μ, AnalyticAt ℂ (fun w : Fin 3 → Fin 4 → ℂ =>
      ∑ s, (lineCo f i s : ℂ) * w s μ + (extCo f i : ℂ) * restU μ) w := fun μ =>
    (Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (hw s μ)).add analyticAt_const
  simp only [denW_eq, ProjLines.dotV_self]
  exact (((hl 0).pow 2).neg.add (Finset.analyticAt_fun_sum _ fun j _ => (hl j.succ).pow 2)).add
    analyticAt_const

/-- Near almost every point of the contour the denominators without mass do not vanish. -/
theorem ae_massless_ne_zero (f : Fin 10) {β : Fin 3 → ℝ} (hβ : ∀ s, 0 < β s) :
    ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∀ i, seTraceMassSq f i ≠ 1 →
      ∀ᶠ a : ℝ in 𝓝[≠] 0, denW f (fun s => cx (realPt a β ℓ s)) i ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hm : seTraceMassSq f i = 1
  · exact .of_forall fun _ h => absurd hm h
  obtain ⟨he, h0, hr, s, hs⟩ := massless_rows f i hm
  have hae : ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∑ t, (lineCo f i t : ℝ) * ℓ t 0 ≠ 0 := by
    let g : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      ∑ t, (lineCo f i t : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 4 → ℝ) t)
    have hg : LinearMap.ker g ≠ ⊤ := fun h => by
      have h1 : g (Pi.single s fun _ => 1) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      simp [g, Pi.single_apply, hs, ite_apply] at h1
    exact measure_mono_null (fun ℓ hℓ => by simpa [g] using hℓ)
      (Measure.addHaar_submodule volume _ hg)
  have hb : 0 < ∑ t, (lineCo f i t : ℝ) * β t :=
    Finset.sum_pos' (fun t _ => by rcases hr t with e | e <;> simp [e, (hβ t).le])
      ⟨s, Finset.mem_univ s, by simp [hs, hβ s]⟩
  filter_upwards [hae] with ℓ hℓ _
  have h1 := eventually_dotV_ne_zero (β := fun _ : Fin 1 => ∑ t, (lineCo f i t : ℝ) * β t)
    (ℓ := fun _ μ => ∑ t, (lineCo f i t : ℝ) * ℓ t μ) (fun _ => hb.ne') (fun _ => hℓ)
  filter_upwards [h1] with a ha
  rw [denW_eq, he, h0]
  convert ha 0 using 1
  rw [Int.cast_zero, add_zero]
  congr 1 <;>
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ <;> simp [realPt, cx, Fin.sum_univ_three]
    ring

/-- **The contour value of a function represented by `kernThree`.** -/
theorem contourValue_kern (f : Fin 10) (ν : Fin 9 → ℕ) {lam Lam : ℝ} (hLam : lam < Lam)
    (P : MvPolynomial (Fin 9) ℂ) {β : Fin 3 → ℝ} (hβ : ShiftThree lam β)
    {R : (Fin 3 → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue β R v)
    (hR : ∀ ℓ, (∀ i, denW f (fun s => cx (ℓ s)) i ≠ 0) →
      R ℓ = kernThree f ν lam Lam P (denW f fun s => cx (ℓ s))) :
    Integrable (fun k => kernThree f ν lam Lam P (denW f (shiftPt I β k))) ∧
      v = I ^ 3 * ∫ k, kernThree f ν lam Lam P (denW f (shiftPt I β k)) := by
  obtain ⟨F, hF, hFR, hint, rfl⟩ := h
  have hae : (fun ℓ => F (shiftPt I β ℓ)) =ᵐ[volume]
      fun ℓ => kernThree f ν lam Lam P (denW f (shiftPt I β ℓ)) := by
    filter_upwards [ae_energy_ne_zero, ae_massless_ne_zero f fun s => (hβ.1 s).1] with ℓ hℓ h0
    obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip (gap_linesThree f hLam hβ) ℓ
    have hel : ∀ a : ℂ, |a.re| < δ → ∀ i, seTraceMassSq f i = 1 →
        denW f (shiftPt a β ℓ) i ≠ 0 := fun a ha i hi => by
      simpa [den_linesThree, hi] using hD a ha (⟨i, .inr hi⟩, false)
    have hph : ∀ a : ℂ, |a.re| < δ → ∀ (c : Fin 3) (b : Bool), denW f (shiftPt a β ℓ)
        (c.castLE (by decide)) + ((if b then Lam else lam : ℝ) : ℂ) ^ 2 ≠ 0 := fun a ha c b => by
      have hc : seTraceMassSq f (c.castLE (by decide)) ≠ 1 := by
        rw [(coeffs_photon f c 0).2]; decide
      simpa only [den_linesThree, hc, ite_false] using hD a ha (⟨c.castLE (by decide), .inl c.2⟩, b)
    refine continuation_unique (G := fun w => kernThree f ν lam Lam P (denW f w))
      (hF ℓ) ⟨δ, hδ, fun a ha => ?_⟩ ?_
    · refine .mul ?_ (.mul ?_ ?_)
      · exact AnalyticAt.aeval_mvPolynomial (f := fun w i => denW f w i)
          (fun i => analyticAt_denW f i _) P
      · exact Finset.analyticAt_fun_prod _ fun c _ =>
          (((analyticAt_denW f _ _).add analyticAt_const).inv (hph a ha c false)).sub
            (((analyticAt_denW f _ _).add analyticAt_const).inv (hph a ha c true))
      · exact Finset.analyticAt_fun_prod _ fun i hi => ((analyticAt_denW f i _).pow _).inv
          (pow_ne_zero _ (hel a ha i (Finset.mem_filter.1 hi).2))
    · have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
        ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
      filter_upwards [hFR ℓ hℓ, eventually_all.2 fun i => eventually_imp_distrib_left.2 (h0 i),
        hev] with a h1 h2 h3
      have h4 := hel a (by simpa using h3)
      rw [h1, hR _ fun i => ?_, shiftPt_ofReal]
      · rfl
      · by_cases hi : seTraceMassSq f i = 1
        · have := h4 i hi
          rwa [shiftPt_ofReal] at this
        · exact h2 i hi
  exact ⟨hint.congr hae, by rw [integral_congr_ae hae]⟩

end QED.ChainProof.SetEThree

end
