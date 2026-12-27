/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `D0`, `D1`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the denominator for the pair `d0`. -/
def qxD0 : Poly3 := [(5, 8, 0, -6111792014007730176), (6, 8, 0, 28194681792548044800), (7, 8, 0,
    -50032660968181334016), (8, 8, 0, 37266945811194839040), (9, 8, 0, 1209379390903812096), (10,
    8, 0, -21273935401300525056), (11, 8, 0, 12701091248197337088), (12, 8, 0,
    -112008348013953024), (13, 8, 0, -2906440896093880320), (14, 8, 0, 1157127077659410432), (15,
    8, 0, -5159859559464960), (16, 8, 0, -118213782925934592), (17, 8, 0, 33522293416329216), (18,
    8, 0, -1895320930738176), (19, 8, 0, -805629445079040), (20, 8, 0, 176368135090176), (21, 8,
    0, -11630189039616), (22, 8, 0, -167289753600), (23, 8, 0, 35882569728)]

theorem certPairD0 : certOk lev 211 76 13 31104 [5, 1, 3, 0, 4, 0, 0, 5, 2, 0, 0, 1] CutD0.box
    (CutD0.q ++ qxD0) 4 1 9 CutD0.masters 1 pairD0 = true := by
  decide +kernel

theorem ne_pairD0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutD0.q.high 4).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 10 / 3) (by simp [badSet])
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h4 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 382205952 * (3 * T₀ - 10) ^ 2 * T₀ ^ 5 * (T₀ + 2) ^ 2 * (T₀ + 4) * (T₀ - 1) ^ 3 * (T₀ -
      2) ^ 3 * (T₀ - 4) ^ 4 * (T₀ - 6) ≠ 0 := by
    have hc : (382205952 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 (fun h => h0 (by linarith)))) (pow_ne_zero 5 (by
      positivity))) (pow_ne_zero 2 (by positivity))) (by positivity)) (pow_ne_zero 3 (fun h => h1
      (by linarith)))) (pow_ne_zero 3 (fun h => h2 (by linarith)))) (pow_ne_zero 4 (fun h => h3
      (by linarith)))) (fun h => h4 (by linarith))
  refine eval_ne_of_complex ?_
  rw [CutD0.q_lead]
  exact_mod_cast h

theorem pole_bareD0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 3 0).re := by
  refine bigO_bare (k := 9) (by decide +kernel)
    (fun T₀ h => CutD0.pole_sound toFour_nhds toFour_irr_real h) CutD0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutD0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutD0.target_ok 1] at h
  rw [← h, show bareVal d T 3 0 = ((tgtD 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topD 0)).sum from rfl]
  simp

/-- The reduction of the bare density `d0`. -/
theorem pairHoldsD0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareD0.val prob d T - colSum pairD0 d T :=
  pair_den certPairD0 hL small_D0 pole_bareD0 CutD0.q_low (fun _ h0 hT => ne_pairD0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `d1`. -/
def qxD1 : Poly3 := [(6, 8, 0, -81540547558244352), (7, 8, 0, 630771329544486912), (8, 8, 0,
    -2176573464977080320), (9, 8, 0, 4456335536000335872), (10, 8, 0, -6064111419308900352), (11,
    8, 0, 5810859891028131840), (12, 8, 0, -4043178390295609344), (13, 8, 0, 2069704735223906304),
    (14, 8, 0, -777903485339713536), (15, 8, 0, 210433348007903232), (16, 8, 0,
    -38933904752971776), (17, 8, 0, 4291994792153088), (18, 8, 0, -126134318776320), (19, 8, 0,
    -33899493371904), (20, 8, 0, 4601304576000), (21, 8, 0, -189856825344)]

theorem certPairD1 : certOk lev 204 73 13 259200 [5, 2, 1, 2, 4, 0, 0, 5, 0, 0, 1] CutD1.box
    (CutD1.q ++ qxD1) 4 1 10 CutD1.masters 1 pairD1 = true := by
  decide +kernel

theorem ne_pairD1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutD1.q.high 4).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 4) (by simp [badSet])
  have h3 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 7166361600 * T₀ ^ 7 * (T₀ + 2) * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 5 * (T₀ - 4) ^ 4 * (T₀ - 6)
      ≠ 0 := by
    have hc : (7166361600 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc
      (pow_ne_zero 7 (by positivity))) (by positivity)) (pow_ne_zero 2 (fun h => h0 (by
      linarith)))) (pow_ne_zero 5 (fun h => h1 (by linarith)))) (pow_ne_zero 4 (fun h => h2 (by
      linarith)))) (fun h => h3 (by linarith))
  refine eval_ne_of_complex ?_
  rw [CutD1.q_lead]
  exact_mod_cast h

theorem pole_bareD1 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 3 1).re := by
  refine bigO_bare (k := 10) (by decide +kernel)
    (fun T₀ h => CutD1.pole_sound toFour_nhds toFour_irr_real h) CutD1.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutD1.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutD1.target_ok 1] at h
  rw [← h, show bareVal d T 3 1 = ((tgtD 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topD 1)).sum from rfl]
  simp

/-- The reduction of the bare density `d1`. -/
theorem pairHoldsD1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareD1.val prob d T - colSum pairD1 d T :=
  pair_den certPairD1 hL small_D1 pole_bareD1 CutD1.q_low (fun _ h0 hT => ne_pairD1 h0 hT)
    (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
