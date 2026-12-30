/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Legs

@[expose] public section

open Filter Topology Complex
open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.GradedProof QED.GradedProof.VP2
open QED.PowerCounting.Plane
open QED.Minkowski (dot dot_eq)

namespace QED.Textbook

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {n : ℕ}

/-- The vacuum polarization limit is analytic along the affine momentum curve of square `s`. -/
theorem photon_axis_analytic (hA : Admissible P Φ rep) (hD : BlockedBelow D rep n)
    (i j : Fin 4) :
    AnalyticOnNhd ℝ (fun s => photonLimit P Φ D n (PowerCounting.axis s) i j)
      (Set.Ioi (-(lightRadius P) ^ 2)) := by
  classical
  intro s hs
  change -(lightRadius P)^2 < s at hs
  apply from_zero
  have hv : Curve (fun t => PowerCounting.axis (s + t)) := by
    have he : (fun t => PowerCounting.axis (s + t)) =
        fun t => PowerCounting.axis s + t • ![-1 / 2, 1 / 2, 0, 0] := by
      funext t i
      fin_cases i <;> simp [PowerCounting.axis] <;> ring
    rw [he]
    exact Curve.linear _ _
  have hh (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 0 2 κ)
      (g : Grading κ) (hg : gradedOrder κ g = 2 * n) (hc : IsOnePI C) :
      AnalyticAt ℝ (fun t => limitValue P Φ D C g ![] ![]
        ![PowerCounting.axis (s + t), -PowerCounting.axis (s + t)] ![] ![] ![i, j]) 0 :=
    limitValue_analytic ![] ![] ![i, j] hA.toBlocks (hD.blocked (by omega))
      (.of_one hc (by decide))
      (hA.photon_clear hc (by simpa only [PowerCounting.axis_sq, add_zero] using hs)) hv.photon_path
  have ha {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ)
      (h : ∀ i ∈ S, AnalyticAt ℝ (f i) 0) :
      AnalyticAt ℝ (fun t => ∑ i ∈ S, f i t) 0 := by
    simpa only [Finset.sum_fn] using S.analyticAt_sum h
  unfold photonLimit limitPart
  refine analyticAt_const.mul (ha _ _ fun N _ => analyticAt_const.mul ?_)
  refine ha _ _ fun κ _ => ha _ _ fun g hg => ha _ _ fun C hc => analyticAt_const.mul ?_
  exact hh N κ C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

/-- Any transverse limit has a scalar coefficient analytic near zero. Its vanishing is equivalent
to the order-by-order photon on-shell condition. -/
theorem photon_form_from_transverse (hA : Admissible P Φ rep) (hD : BlockedBelow D rep n)
    (hW : Transv (lightRadius P) (photonLimit P Φ D n)) :
    ∃ Pi : ℝ → ℂ, AnalyticAt ℝ Pi 0 ∧
      (∀ k : Vec, -(lightRadius P) ^ 2 < dot k k → ∀ μ ν : Fin 4,
        Tendsto (fun ε : ℝ => vacuumPolarizationPart {P with ε} Φ D n k μ ν)
          (𝓝[>] 0) (𝓝 (Pi (dot k k) * vpT k μ ν))) ∧
      (IsPhotonOnShellAt P Φ D n ↔ Pi 0 = 0) := by
  obtain ⟨f, hf⟩ := exists_pol_of_cov (photonLimit_covariant hA hD) hW
    (photonLimit_continuous hA hD SE2.nullVec)
  let Pi : ℝ → ℂ := fun s =>
    photonLimit P Φ D n (PowerCounting.axis s) 0 0 / vpT (PowerCounting.axis s) 0 0
  have hr : -(lightRadius P) ^ 2 < 0 := neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have hden (s : ℝ) : vpT (PowerCounting.axis s) 0 0 = -(((1 + s) / 2 : ℝ) : ℂ) ^ 2 := by
    rw [vpT, PowerCounting.axis_sq]
    simp [PowerCounting.axis, Minkowski.metric]
    ring
  have hda : AnalyticAt ℝ (fun s => vpT (PowerCounting.axis s) 0 0) 0 := by
    simp only [hden]
    have ha : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) 0 := ofRealCLM.analyticAt 0
    have hb : AnalyticAt ℝ (fun s : ℝ => (1 + (s : ℂ)) / 2) 0 :=
      (analyticAt_const.add ha).div_const
    refine (hb.pow 2).neg.congr (Eventually.of_forall fun s => ?_)
    simp [ofReal_add, ofReal_div]
  have hn : vpT (PowerCounting.axis 0) 0 0 ≠ 0 := by norm_num [hden]
  have heq (s : ℝ) (hs : -(lightRadius P) ^ 2 < s)
      (hs' : vpT (PowerCounting.axis s) 0 0 ≠ 0) : Pi s = f s := by
    dsimp [Pi]
    rw [hf _ (by rwa [PowerCounting.axis_sq]), PowerCounting.axis_sq, mul_div_cancel_right₀ _ hs']
  -- Extend the local analytic representative by the scalar already obtained from covariance.
  refine ⟨f, ?_, ?_, ?_⟩
  · have ha := (photon_axis_analytic hA hD 0 0 0 hr).div hda hn
    apply ha.congr
    filter_upwards [lt_mem_nhds hr, hda.continuousAt.eventually_ne hn] with s hs hs'
    exact heq s hs hs'
  · intro k hk μ ν
    rw [← hf k hk μ ν]
    exact photonLimit_tendsto hA hD hk μ ν
  · constructor
    · intro h
      have hs : -(lightRadius P) ^ 2 < dot SE2.nullVec SE2.nullVec := by
        rwa [SE2.dot_nullVec]
      have he := tendsto_nhds_unique (photonLimit_tendsto hA hD hs 0 0)
        (h SE2.nullVec SE2.dot_nullVec 0 0)
      rw [hf _ hs 0 0, SE2.dot_nullVec] at he
      have hn : vpT SE2.nullVec 0 0 = -1 := by
        rw [vpT, SE2.dot_nullVec]
        norm_num [SE2.nullVec]
      rwa [hn, mul_neg, mul_one, neg_eq_zero] at he
    · intro h k hk μ ν
      have hs : -(lightRadius P) ^ 2 < dot k k := hk ▸ hr
      have ht := photonLimit_tendsto hA hD hs μ ν
      rw [hf _ hs, hk, h, zero_mul] at ht
      exact ht

end

end QED.Textbook

end
