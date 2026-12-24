/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetNorm

/-! # The value at a label from any lift: `JetFamily.jetVal_eq_lift` -/

@[expose] public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.LineCont QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr zero_mem_halfPlane eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.F3cJet.JetFamily

open LineFamily (natZ)

variable {N K : ℕ} (A : JetFamily N K)

theorem meromorphicAt_jetInt (n : Fin N → ℤ) (d : ℂ) (m : JetSym K) {l : ℂ} (hl : l ∈ halfPlane) :
    MeromorphicAt (fun l => A.jetInt n d l m) l := by
  simp only [jetInt, jetLin_apply]
  refine .fun_sum fun α _ => (MeromorphicAt.const _ _).fun_mul ?_
  split_ifs
  · refine .fun_mul (AnalyticAt.meromorphicAt ?_) (A.F.meromorphicOn_Jline _ _ l hl)
    unfold fallC lineD; fun_prop
  · exact .const _ _

theorem continuousAt_jetInt {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d)
    (m : JetSym K) : ContinuousAt (fun l => A.jetInt n d l m) 0 := by
  simp only [jetInt, jetLin_apply]
  refine tendsto_finsetSum _ fun α _ => tendsto_const_nhds.mul ?_
  split_ifs
  · refine ContinuousAt.mul (by unfold fallC lineD; fun_prop)
      (A.F.continuousAt_Jline_pos (fun i => ?_) (irr_add_two_mul hd _))
    exact (hn i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  · exact tendsto_const_nhds

/-- **The value at the label `n`, computed from any powers `p ≥ n`** that are positive on the
face and zero off it. -/
theorem jetVal_eq_lift {n p : Fin K → ℤ} (hoff : ∀ b ∉ Set.range A.g, p b = 0)
    (hp : ∀ i, 1 ≤ p (A.g i)) (hle : ∀ b, n b ≤ p b) {d : ℂ} (hd : Irr d) :
    A.jetVal n d = (-1) ^ (∑ b, (p b - n b).toNat) * Gamma (d / 2) *
      (Gamma (A.F.Lp * d / 2 - ∑ b, (n b : ℂ)))⁻¹ * (∏ i, (Gamma (p (A.g i) : ℂ))⁻¹) *
      A.jetInt (p ∘ A.g) d 0 (jetPow A.P (fun b => (p b - n b).toNat) 1) := by
  set k : Fin K → ℕ := fun b => (p b - n b).toNat
  have hnk : n = p - natZ k := funext fun b => by
    have := hle b; simp only [k, Pi.sub_apply, natZ]; omega
  have ho : A.Off p := fun b hb => (hoff b hb).le
  have h0 : A.offPart p = 0 := funext fun b => by
    by_cases hb : b ∈ Set.range A.g <;> simp [offPart, negPart, hb, hoff]
  let R : ℂ → ℂ := fun l => (-1) ^ (∑ b, k b) * Gamma (lineD A.F.h d l / 2) *
    (Gamma (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l)))⁻¹ *
    (∏ i, (Gamma (lineNu A.F.w (p ∘ A.g) l i))⁻¹) * A.jetInt (p ∘ A.g) d l (jetPow A.P k 1)
  have h1 : ∀ᶠ l in atRe, A.jetIline n d l = R l := by
    filter_upwards [A.eventually_jetIline_eq (hnk ▸ A.off_sub ho k) d,
      A.eventually_jetT_sub ho d k 1] with l h1 h2
    rw [h1, sum_nuAll]
    conv_lhs => rw [hnk, h2, jetT_apply, h0, ← hnk]
    simp [R]; ring
  have hG {f : ℂ → ℂ} {l : ℂ} (hf : AnalyticAt ℂ f l) : AnalyticAt ℂ (fun l => (Gamma (f l))⁻¹) l :=
    by simpa [Function.comp_def] using (differentiable_one_div_Gamma.analyticAt (f l)).comp hf
  have hR : MeromorphicOn R halfPlane := fun l hl => by
    refine .fun_mul (.fun_mul (.fun_mul (.fun_mul (.const _ _) ?_) ?_) ?_)
      (A.meromorphicAt_jetInt _ d _ hl)
    · exact (Meromorphic.Gamma _).comp_analyticAt (by unfold lineD; fun_prop)
    · exact (hG (by unfold lineD; fun_prop)).meromorphicAt
    · exact (Finset.analyticAt_fun_prod _ fun i _ => hG (by unfold lineNu; fun_prop)).meromorphicAt
  have hc : ContinuousAt R 0 := by
    refine .mul (.mul (.mul (.mul continuousAt_const ?_) ?_) ?_) (A.continuousAt_jetInt hp hd _)
    · refine ContinuousAt.comp (f := fun l => lineD A.F.h d l / 2) (differentiableAt_Gamma _
        fun m h => hd (-2 * m) ?_).continuousAt (by unfold lineD; fun_prop)
      simp only [lineD, mul_zero, add_zero] at h; push_cast; linear_combination 2 * h
    · exact (hG (by unfold lineD; fun_prop)).continuousAt
    · exact (Finset.analyticAt_fun_prod _ fun i _ => hG (by unfold lineNu; fun_prop)).continuousAt
  have h2 := tendsto_nhds_unique ((A.tendsto_jetIline n hd).congr' (eventuallyEq_nhdsNE_of_atRe
    (A.meromorphicOn_jetIline n d) hR h1 zero_mem_halfPlane)) (hc.mono_left nhdsWithin_le_nhds)
  rw [h2]
  simp [R, lineD, lineNu]

end QED.DimReg.F3cJet.JetFamily
