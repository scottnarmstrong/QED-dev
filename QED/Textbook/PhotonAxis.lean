/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonForm

@[expose] public section

open Filter Topology Complex Matrix
open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.GradedProof QED.GradedProof.VP2
open QED.Dirac QED.PowerCounting.Polarization QED.PowerCounting.Source
open QED.Minkowski (dot dot_eq)

namespace QED.Textbook

noncomputable section

variable {T : ℝ} {W : Vec → Fin 4 → Fin 4 → ℂ}

/-- Contracting the first index of the transverse tensor with the lowered momentum gives zero. -/
theorem transverse_tensor (p : Vec) (ν : Fin 4) :
    ∑ μ, ((Minkowski.lower p μ : ℝ) : ℂ) * vpT p μ ν = 0 := by
  fin_cases ν <;> simp [Minkowski.lower, Minkowski.metric, vpT, dot_eq,
    Fin.sum_univ_four] <;> ring

private theorem spatial_form (hcov : TCov T W) {x : ℝ} (hx : x ≠ 0)
    (hc : -T^2 < dot ![0, x, 0, 0] ![0, x, 0, 0]) (h11 : W ![0, x, 0, 0] 1 1 = 0) :
    ∃ y : ℂ, W ![0, x, 0, 0] = fun μ ν => y * vpT ![0, x, 0, 0] μ ν := by
  set c : Vec := ![0, x, 0, 0] with hcdef
  have hz : ∀ i : Fin 4, i ≠ 1 → c i = 0 := by
    intro i hi
    fin_cases i <;> simp_all [c]
  have off : ∀ μ ν : Fin 4, μ ≠ ν → W c μ ν = 0 := by
    intro μ ν h
    fin_cases μ <;> fin_cases ν <;>
      first
        | exact absurd rfl h
        | exact eq_zero_of_flip hcov 0 (hz 0 (by decide)) hc (by decide)
        | exact eq_zero_of_flip hcov 2 (hz 2 (by decide)) hc (by decide)
        | exact eq_zero_of_flip hcov 3 (hz 3 (by decide)) hc (by decide)
  have h23 : W c 2 2 = W c 3 3 := by
    have h := cov_fix hcov (a := ![0, 0, 1, -1]) (by norm_num [dot_eq])
      (by simp [dot_eq, c]) hc 2 2
    rw [rAct_of_eq rm_23] at h
    simpa [Fin.sum_univ_four] using h
  have h02 : W c 0 0 = -W c 2 2 := by
    have h := cov_fix hcov (a := ![1, 0, 2, 0]) (by norm_num [dot_eq])
      (by simp [dot_eq, c]) hc 0 0
    rw [rAct_of_eq rm_102] at h
    simp [Fin.sum_univ_four, off 0 2 (by decide), off 2 0 (by decide)] at h
    linear_combination (-9 / 16 : ℂ) * h
  refine ⟨W c 2 2 / ((x ^ 2 : ℝ) : ℂ), funext fun μ => funext fun ν => ?_⟩
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [hcdef] at h11 h23 h02 off ⊢
  fin_cases μ <;> fin_cases ν <;>
    simp [vpT, dot_eq, Minkowski.metric, off, h11, h02, ← h23] <;> field_simp

private theorem spatial_form_two (hcov : TCov T W) {x : ℝ} (hx : x ≠ 0)
    (hc : -T^2 < x^2) (h22 : W (x • dir) 2 2 = 0) :
    ∃ y : ℂ, W (x • dir) = fun μ ν => y * vpT (x • dir) μ ν := by
  have hdir : x • dir = ![0, 0, x, 0] := by
    funext i
    fin_cases i <;> simp [dir, Minkowski.metric]
  let a : Vec := ![0, 1, -1, 0]
  have ha : dot a a ≠ 0 := by norm_num [a, dot_eq]
  have hc' : -T^2 < dot (x • dir) (x • dir) := by
    simpa [hdir, dot_eq, pow_two] using hc
  have hr : reflect a (x • dir) = ![0, x, 0, 0] := by
    rw [← reflectMatrix_mulVec, show a = ![0, 1, -1, 0] from rfl, rm_12, hdir]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h := congrFun (congrFun (hcov a ha _ hc') 1) 1
  rw [hr, rAct_of_eq (show reflectMatrix a = _ from rm_12)] at h
  simp [Fin.sum_univ_four, h22] at h
  obtain ⟨y, hy⟩ := spatial_form hcov hx (by simpa [dot_eq, pow_two] using hc) h
  exact ⟨y, form_of_dot_eq hcov (by simp [hdir, dot_eq])
    (by simpa [dot_eq, pow_two] using pow_ne_zero 2 hx) (by simpa [dot_eq, pow_two] using hc) hy⟩

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {n : ℕ}

private theorem tensor_axis_analytic (i j : Fin 4) (s : ℝ) :
    AnalyticAt ℝ (fun u => vpT (PowerCounting.axis u) i j) s := by
  have h : AnalyticAt ℝ (fun u : ℝ => (u : ℂ)) s := ofRealCLM.analyticAt s
  have hentry (i : Fin 4) :
      AnalyticAt ℝ (fun u : ℝ => ((PowerCounting.axis u i : ℝ) : ℂ)) s := by
    fin_cases i
    · have hu : AnalyticAt ℝ (fun u : ℝ => (1 - (u : ℂ)) / 2) s :=
        (analyticAt_const.sub h).div_const
      refine hu.congr (Eventually.of_forall fun u => ?_)
      simp [PowerCounting.axis, ofReal_div, ofReal_sub]
    · have hu : AnalyticAt ℝ (fun u : ℝ => (1 + (u : ℂ)) / 2) s :=
        (analyticAt_const.add h).div_const
      refine hu.congr (Eventually.of_forall fun u => ?_)
      simp [PowerCounting.axis, ofReal_div, ofReal_add]
    · have : AnalyticAt ℝ (fun _ : ℝ => (0 : ℂ)) s := analyticAt_const
      exact this.congr (Eventually.of_forall fun u => by simp [PowerCounting.axis])
    · have : AnalyticAt ℝ (fun _ : ℝ => (0 : ℂ)) s := analyticAt_const
      exact this.congr (Eventually.of_forall fun u => by simp [PowerCounting.axis])
  have hT (u : ℝ) : vpT (PowerCounting.axis u) i j =
      (u : ℂ) * (Minkowski.metric i j : ℂ) -
        (PowerCounting.axis u i : ℂ) * (PowerCounting.axis u j : ℂ) := by
    rw [vpT, PowerCounting.axis_sq]
    push_cast
    rfl
  simp only [hT]
  exact (h.mul analyticAt_const).sub ((hentry i).mul (hentry j))

/-- Transversality throughout the subthreshold region follows from vanishing of the longitudinal
entry for all spatial momenta along one axis. -/
theorem photon_transverse_from_axis (hA : Admissible P Φ rep) (hD : BlockedBelow D rep n)
    (haxis : ∀ x : ℝ, photonLimit P Φ D n (x • dir) 2 2 = 0) :
    Transv (lightRadius P) (photonLimit P Φ D n) := by
  let W := photonLimit P Φ D n
  let V := fun s => vpT (PowerCounting.axis s)
  let U := fun s => W (PowerCounting.axis s)
  have hr : -(lightRadius P)^2 < 0 := neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have hc := photonLimit_covariant hA hD
  have hs (s : ℝ) (hpos : 0 < s) : ∃ y : ℂ, U s = fun μ ν => y * V s μ ν := by
    let x := Real.sqrt s
    have hx : x^2 = s := Real.sq_sqrt hpos.le
    have hsq : dot (x • dir) (x • dir) = s := by
      rw [← hx]
      simp [dot_eq, dir, Minkowski.metric, pow_two]
    obtain ⟨y, hy⟩ := spatial_form_two hc (Real.sqrt_ne_zero'.mpr hpos)
      (by linarith) (haxis x)
    exact ⟨y, form_of_dot_eq hc (by rw [hsq, PowerCounting.axis_sq])
      (by rw [hsq]; exact ne_of_gt hpos)
      (by rw [hsq]; linarith) hy⟩
  let a (s : ℝ) : ℂ := V s 0 0 + V s 1 1
  let b (s : ℝ) : ℂ := U s 0 0 + U s 1 1
  have ha (s : ℝ) : a s = -((1 + s^2 : ℝ) : ℂ) / 2 := by
    dsimp [a, V]
    simp only [vpT, PowerCounting.axis_sq]
    simp [PowerCounting.axis, Minkowski.metric]
    ring
  have han (s : ℝ) : a s ≠ 0 := by
    rw [ha]
    exact div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr (by positivity))) (by norm_num)
  have hU := photon_axis_analytic hA hD
  have hV (i j : Fin 4) : AnalyticOnNhd ℝ (fun s => V s i j)
      (Set.Ioi (-(lightRadius P)^2)) := fun s _ => tensor_axis_analytic i j s
  have hidentity (i j : Fin 4) :
      Set.EqOn (fun s => U s i j * a s) (fun s => b s * V s i j)
        (Set.Ioi (-(lightRadius P)^2)) := by
    have hl : AnalyticOnNhd ℝ (fun s => U s i j * a s) _ :=
      fun s hs => (hU i j s hs).mul ((hV 0 0 s hs).add (hV 1 1 s hs))
    have hh : AnalyticOnNhd ℝ (fun s => b s * V s i j) _ :=
      fun s hs => ((hU 0 0 s hs).add (hU 1 1 s hs)).mul (hV i j s hs)
    refine hl.eqOn_of_preconnected_of_eventuallyEq hh (convex_Ioi _).isPreconnected
      (z₀ := 1) (by change -(lightRadius P)^2 < 1; linarith) ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs'
    obtain ⟨y, hy⟩ := hs s hs'
    simp only [a, b, hy]
    ring
  have hform (s : ℝ) (hs : -(lightRadius P)^2 < s) :
      W (PowerCounting.axis s) = fun i j => (b s / a s) * vpT (PowerCounting.axis s) i j := by
    funext i j
    have he := hidentity i j hs
    change U s i j * a s = b s * V s i j at he
    change U s i j = (b s / a s) * V s i j
    field_simp [han s]
    linear_combination he
  intro k hk ν
  by_cases hs0 : dot k k = 0
  · have hz : W 0 2 2 = 0 := by
      have h := photonLimit_continuous hA hD dir 2 2
      exact tendsto_nhds_unique h (by simpa only [haxis] using tendsto_const_nhds)
    have he (i : Fin 4) := on_null hc hr (photonLimit_continuous hA hD _ 2 2) hz hs0 i ν
    have hsum : ∑ μ, ((Minkowski.lower k μ : ℝ) : ℂ) * (k μ : ℂ) = 0 := by
      have hh : (∑ μ, Minkowski.lower k μ * k μ) = 0 := by
        simp [Minkowski.lower, Minkowski.metric, Fin.sum_univ_four, dot_eq] at hs0 ⊢
        linarith
      exact_mod_cast hh
    calc _ = (W SE2.nullVec 0 0 * (k ν : ℂ)) *
        ∑ μ, ((Minkowski.lower k μ : ℝ) : ℂ) * (k μ : ℂ) := by
          simp only [he, ofReal_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hsum, mul_zero]
  · have he := form_of_dot_eq hc (PowerCounting.axis_sq _) (by rwa [PowerCounting.axis_sq])
      (by rwa [PowerCounting.axis_sq]) (hform _ hk)
    calc _ = (b (dot k k) / a (dot k k)) *
        ∑ μ, ((Minkowski.lower k μ : ℝ) : ℂ) * vpT k μ ν := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
      _ = 0 := by rw [transverse_tensor, mul_zero]

end

end QED.Textbook

end
