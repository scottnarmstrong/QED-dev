/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3BananaLine
import QED.DimReg.Tadpole

/-!
# Uniqueness of the continued normalized banana faces

Agreement on the absolute convergence strip determines the normalized
val8 values near the puncture. The connected comparison region joins the
positive strip to a small ball on which the source function is meromorphic.
-/

@[expose] public section

open Complex Filter Metric Set Topology QED.Algebra.IBPCert QED.DimReg
open QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD

/-- The four-line Lee–Pomeransky continuation in the Laurent table normalization. -/
noncomputable def bananaNormalized (vac : Bool) (ε : ℂ) : ℂ :=
  Gamma (2 - ε) / Gamma (4 - 4 * ε) / Gamma (1 + ε) ^ 3 * bananaLP vac ε

theorem bananaNormalized_eq_val8_of_irr (vac : Bool) {ε : ℂ} (hε : ε ∈ bananaStrip)
    (hd : Irr (4 - 2 * ε)) : bananaNormalized vac ε = setDVal8Normalized (bananaLabel vac) ε := by
  unfold bananaNormalized setDVal8Normalized
  change _ = val8 (toVec 9 (bananaLabel vac)) (i3PhysDim ε) / Gamma (1 + ε) ^ 3
  rw [val8_bananaLabel_eq_of_irr vac hε hd,
    show i3PhysDim ε / 2 = 2 - ε by unfold i3PhysDim; ring,
    show 2 * i3PhysDim ε - 4 = 4 - 4 * ε by unfold i3PhysDim; ring]
  ring

theorem bananaNormalized_eq_val8 (vac : Bool) {ε : ℂ} (hε : ε ∈ bananaStrip)
    (him : ε.im ≠ 0) : bananaNormalized vac ε = setDVal8Normalized (bananaLabel vac) ε :=
  bananaNormalized_eq_val8_of_irr vac hε (irr_dim_of_im_ne him)

private theorem bananaNormalized_meromorphic (vac : Bool) :
    MeromorphicOn (bananaNormalized vac) bananaStrip := by
  intro ε hε
  have g₁ : MeromorphicAt (fun z : ℂ => Gamma (2 - z)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have g₂ : MeromorphicAt (fun z : ℂ => Gamma (4 - 4 * z)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have g₃ : MeromorphicAt (fun z : ℂ => Gamma (1 + z)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  exact ((g₁.div g₂).div (g₃.pow 3)).mul (meromorphicOn_bananaLP vac ε hε)

private theorem bananaSmallMeromorphicBall {J : ℂ → ℂ} (h : MeromorphicAt J 0) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ bananaStrip ∧ MeromorphicOn J (ball 0 r) := by
  have hb : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∈ bananaStrip := by
    have hu : IsOpen bananaStrip :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    exact hu.mem_nhds (by norm_num [bananaStrip])
  have hm : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), MeromorphicAt J z := by
    have h' := eventually_nhdsWithin_iff.mp h.eventually_analyticAt
    filter_upwards [h'] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact h
    · exact (hz hz0).meromorphicAt
  have hB := hb.and hm
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hB
  exact ⟨r,hr,fun _ hz => (hR hz).1,fun _ hz => (hR hz).2⟩

/-- A meromorphic source representation agreeing on the convergence strip
gives the irrational-dimension normalized certificate values near zero. -/
theorem bananaNormalized_of_meromorphic_of_irr (vac : Bool) {J : ℂ → ℂ}
    (h₀ : MeromorphicAt J 0)
    (hpos : MeromorphicOn J {z : ℂ | 0 < z.re ∧ z.re < 1})
    (hEq : ∀ ε : ℂ, 3 / 4 < ε.re → ε.re < 19 / 25 → J ε = bananaNormalized vac ε) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      J ε = setDVal8Normalized (bananaLabel vac) ε := by
  let P : Set ℂ := {z | 0 < z.re ∧ z.re < 1}
  obtain ⟨r, hr, hSub, hBall⟩ := bananaSmallMeromorphicBall h₀
  let U := ball (0 : ℂ) r ∪ P
  let V : Set ℂ := {z | 3 / 4 < z.re ∧ z.re < 19 / 25}
  have hVu : V ⊆ U := fun _ hz => Or.inr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hVn : V.Nonempty := ⟨((151 / 200 : ℝ) : ℂ), by norm_num [V]⟩
  have hp : Convex ℝ P :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have hNZ : (ball (0 : ℂ) r ∩ P).Nonempty := by
    let x := min (r / 2) (1 / 2)
    have hx : 0 < x := lt_min (by linarith) (by norm_num)
    refine ⟨(x : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg hx.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact ⟨hx, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hU := hNZ.elim fun ε hε => IsPreconnected.union ε hε.1 hε.2
    (convex_ball (0 : ℂ) r).isPreconnected hp.isPreconnected
  have hJ : MeromorphicOn J U := fun z hz => hz.elim (hBall z) (hpos z)
  have hn : MeromorphicOn (bananaNormalized vac) U :=
    fun z hz => bananaNormalized_meromorphic vac z
      (hz.elim (hSub ·) fun hp' => ⟨by linarith [hp'.1], hp'.2⟩)
  have he := eventuallyEq_nhdsNE_of_meromorphicOn hJ hn hU hVu hVo hVn
    (fun z hz => hEq z hz.1 hz.2) (Or.inl (mem_ball_self hr))
  filter_upwards [he,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)] with z hz hb hd
  exact hz.trans (bananaNormalized_eq_val8_of_irr vac (hSub hb) hd)

/-- A meromorphic source representation agreeing on the convergence strip
gives the nonreal normalized certificate values near zero. -/
theorem bananaNormalized_of_meromorphic (vac : Bool) {J : ℂ → ℂ}
    (h₀ : MeromorphicAt J 0)
    (hpos : MeromorphicOn J {z : ℂ | 0 < z.re ∧ z.re < 1})
    (hEq : ∀ ε : ℂ, 3 / 4 < ε.re → ε.re < 19 / 25 → J ε = bananaNormalized vac ε) :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      J ε = setDVal8Normalized (bananaLabel vac) ε :=
  eventually_nonreal_of_irr (bananaNormalized_of_meromorphic_of_irr vac h₀ hpos hEq)

end QED.ThreeLoopD
