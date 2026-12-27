/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `A0`, `A1`, `B0`, `B1`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the denominator for the pair `a0`. -/
def qxA0 : Poly3 := [(4, 7, 0, -268203636213940224), (4, 8, 0, -572977317735825408), (5, 7, 0,
    600441954798403584), (5, 8, 0, 1185774830641741824), (6, 7, 0, 1005441530971815936), (6, 8, 0,
    2370193042377277440), (7, 7, 0, -4426262924041912320), (7, 8, 0, -9103342907003240448), (8, 7,
    0, 3619143804977676288), (8, 8, 0, 6111255689451012096), (9, 7, 0, 4624807303018708992), (9,
    8, 0, 11270157845879586816), (10, 7, 0, -12737187857583046656), (10, 8, 0,
    -25599963379873480704), (11, 7, 0, 12428228069873418240), (11, 8, 0, 21855679681497661440),
    (12, 7, 0, -5865374245762105344), (12, 8, 0, -7807474528342769664), (13, 7, 0,
    331426308842717184), (13, 8, 0, -1630052216964808704), (14, 7, 0, 1324126060524011520), (14,
    8, 0, 3049832811059232768), (15, 7, 0, -866062950604406784), (15, 8, 0, -1378080953404784640),
    (16, 7, 0, 263135683367387136), (16, 8, 0, 227342998922711040), (17, 7, 0,
    -28940691899658240), (17, 8, 0, 47953838717881344), (18, 7, 0, -7951913844443136), (18, 8, 0,
    -32233670124148224), (19, 7, 0, 3900293293529088), (19, 8, 0, 6165349025743872), (20, 7, 0,
    -732246123313152), (20, 8, 0, -80695470177792), (21, 7, 0, 67175942215680), (21, 8, 0,
    -183668827898880), (22, 7, 0, -1507340427264), (22, 8, 0, 36219128555520), (23, 7, 0,
    -226406375424), (23, 8, 0, -3071769882624), (24, 7, 0, 14209744896), (24, 8, 0, 102815612928)]

theorem certPairA0 : certOk lev 193 69 12 1152 [5, 1, 2, 0, 4, 0, 0, 5] CutA0.box (CutA0.q ++
    qxA0) 3 1 0 CutA0.masters 1 pairA0 = true := by
  decide +kernel

theorem ne_pairA0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutA0.q.high 3).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 10 / 3) (by simp [badSet])
  have h1 := ne_bad hT (c := 7 / 4) (by simp [badSet])
  have h2 := ne_bad hT (c := 1) (by simp [badSet])
  have h3 := ne_bad hT (c := 2) (by simp [badSet])
  have h4 := ne_bad hT (c := 4) (by simp [badSet])
  have h5 := ne_bad hT (c := 6) (by simp [badSet])
  have h : (-39813120) * (2 * T₀ + 1) ^ 2 * (3 * T₀ - 10) * (4 * T₀ - 7) * T₀ ^ 4 * (T₀ + 2) * (T₀
      + 4) * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 6 * (T₀ - 4) ^ 4 * (T₀ - 6) ≠ 0 := by
    have hc : (-39813120 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 (by positivity))) (fun
      h => h0 (by linarith))) (fun h => h1 (by linarith))) (pow_ne_zero 4 (by positivity))) (by
      positivity)) (by positivity)) (pow_ne_zero 2 (fun h => h2 (by linarith)))) (pow_ne_zero 6
      (fun h => h3 (by linarith)))) (pow_ne_zero 4 (fun h => h4 (by linarith)))) (fun h => h5 (by
      linarith))
  refine eval_ne_of_complex ?_
  rw [CutA0.q_lead]
  exact_mod_cast h

theorem pole_bareA0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 0 0).re := by
  refine bigO_bare (k := 0) (by decide +kernel)
    (fun T₀ h => CutA0.pole_sound toFour_nhds toFour_irr_real h) CutA0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutA0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutA0.target_ok 1] at h
  rw [← h, show bareVal d T 0 0 = ((tgtA 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topA 0)).sum from rfl]
  simp

/-- The reduction of the bare density `a0`. -/
theorem pairHoldsA0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareA0.val prob d T - colSum pairA0 d T :=
  pair_den certPairA0 hL small_A0 pole_bareA0 CutA0.q_low (fun _ h0 hT => ne_pairA0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `a1`. -/
def qxA1 : Poly3 := [(4, 8, 0, -315275234770944), (5, 8, 0, 1391963769667584), (6, 8, 0,
    -2625160758165504), (7, 8, 0, 2790956980961280), (8, 8, 0, -1859514971480064), (9, 8, 0,
    814695878928384), (10, 8, 0, -238674545519616), (11, 8, 0, 46338391789056), (12, 8, 0,
    -5724134403840), (13, 8, 0, 407329053696), (14, 8, 0, -12706060032)]

theorem certPairA1 : certOk lev 178 58 13 155520 [5, 1, 2, 0, 4, 0, 0, 5] CutA1.box (CutA1.q ++
    qxA1) 4 1 1 CutA1.masters 1 pairA1 = true := by
  decide +kernel

theorem ne_pairA1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutA1.q.high 4).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 4) (by simp [badSet])
  have h3 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 44789760 * T₀ ^ 4 * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 2 * (T₀ - 4) ^ 5 * (T₀ - 6) ≠ 0 := by
    have hc : (44789760 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 4 (by
      positivity))) (pow_ne_zero 2 (fun h => h0 (by linarith)))) (pow_ne_zero 2 (fun h => h1 (by
      linarith)))) (pow_ne_zero 5 (fun h => h2 (by linarith)))) (fun h => h3 (by linarith))
  refine eval_ne_of_complex ?_
  rw [CutA1.q_lead]
  exact_mod_cast h

theorem pole_bareA1 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 0 1).re := by
  refine bigO_bare (k := 1) (by decide +kernel)
    (fun T₀ h => CutA1.pole_sound toFour_nhds toFour_irr_real h) CutA1.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutA1.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutA1.target_ok 1] at h
  rw [← h, show bareVal d T 0 1 = ((tgtA 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topA 1)).sum from rfl]
  simp

/-- The reduction of the bare density `a1`. -/
theorem pairHoldsA1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareA1.val prob d T - colSum pairA1 d T :=
  pair_den certPairA1 hL small_A1 pole_bareA1 CutA1.q_low (fun _ h0 hT => ne_pairA1 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `b0`. -/
def qxB0 : Poly3 := [(4, 6, 0, -8148914012160), (4, 7, 0, -8553372844032), (5, 6, 0,
    46337035862016), (5, 7, 0, 49422381613056), (6, 6, 0, -111283419611136), (6, 7, 0,
    -121585937940480), (7, 6, 0, 141968876175360), (7, 7, 0, 161999611232256), (8, 6, 0,
    -91301550415872), (8, 7, 0, -116758997680128), (9, 6, 0, 2335042498560), (9, 7, 0,
    24896535871488), (10, 6, 0, 49759495899648), (10, 7, 0, 35169269756928), (11, 6, 0,
    -48206095958784), (11, 7, 0, -41046755321856), (12, 6, 0, 25625377388160), (12, 7, 0,
    22861324013184), (13, 6, 0, -8854429065792), (13, 7, 0, -7992774720960), (14, 6, 0,
    2053970521152), (14, 7, 0, 1837119577632), (15, 6, 0, -312870022656), (15, 7, 0,
    -270354342480), (16, 6, 0, 28665289920), (16, 7, 0, 22591245216), (17, 6, 0, -1165285248),
    (17, 7, 0, -591103104), (18, 6, 0, -22019712), (18, 7, 0, -52768320), (19, 6, 0, 2756544),
    (19, 7, 0, 3411600)]

theorem certPairB0 : certOk lev 171 64 11 10368 [5, 1, 3, 0, 4, 0, 0, 5] CutB0.box (CutB0.q ++
    qxB0) 2 1 3 CutB0.masters 1 pairB0 = true := by
  decide +kernel

theorem ne_pairB0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutB0.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 3) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h4 := ne_bad hT (c := 6) (by simp [badSet])
  have h5 := quad_b0 ht₀ hT
  have h : 110592 * T₀ ^ 4 * (T₀ - 1) ^ 3 * (T₀ - 2) ^ 3 * (T₀ - 3) * (T₀ - 4) ^ 4 * (T₀ - 6) * (2
      * T₀ ^ 2 - 3 * T₀ - 6) ≠ 0 := by
    have hc : (110592 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc (pow_ne_zero 4 (by positivity))) (pow_ne_zero 3 (fun h => h0 (by
      linarith)))) (pow_ne_zero 3 (fun h => h1 (by linarith)))) (fun h => h2 (by linarith)))
      (pow_ne_zero 4 (fun h => h3 (by linarith)))) (fun h => h4 (by linarith))) h5
  refine eval_ne_of_complex ?_
  rw [CutB0.q_lead]
  exact_mod_cast h

theorem pole_bareB0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 1 0).re := by
  refine bigO_bare (k := 3) (by decide +kernel)
    (fun T₀ h => CutB0.pole_sound toFour_nhds toFour_irr_real h) CutB0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutB0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutB0.target_ok 1] at h
  rw [← h, show bareVal d T 1 0 = ((tgtB 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topB 0)).sum from rfl]
  simp

/-- The reduction of the bare density `b0`. -/
theorem pairHoldsB0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareB0.val prob d T - colSum pairB0 d T :=
  pair_den certPairB0 hL small_B0 pole_bareB0 CutB0.q_low (fun _ h0 hT => ne_pairB0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `b1`. -/
def qxB1 : Poly3 := [(3, 7, 0, 623368097759232), (3, 8, 0, 448878937374720), (4, 7, 0,
    -2439822471856128), (4, 8, 0, -1547836369403904), (5, 7, 0, 3903045211127808), (5, 8, 0,
    1850016911523840), (6, 7, 0, -3292930921955328), (6, 8, 0, -522276123525120), (7, 7, 0,
    1556036244891648), (7, 8, 0, -827774203401216), (8, 7, 0, -378088582514688), (8, 8, 0,
    964114442210304), (9, 7, 0, 16483363170048), (9, 8, 0, -479162912383872), (10, 7, 0,
    15788026351872), (10, 8, 0, 133958013994368), (11, 7, 0, -4337196714432), (11, 8, 0,
    -21765977441568), (12, 7, 0, 478338694272), (12, 8, 0, 1918095164352), (13, 7, 0,
    -20108954304), (13, 8, 0, -70814111904)]

theorem certPairB1 : certOk lev 164 55 12 3456 [5, 1, 2, 0, 4, 0, 0, 5] CutB1.box (CutB1.q ++
    qxB1) 3 1 4 CutB1.masters 1 pairB1 = true := by
  decide +kernel

theorem ne_pairB1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutB1.q.high 3).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 4) (by simp [badSet])
  have h3 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 89579520 * T₀ ^ 3 * (T₀ - 1) ^ 2 * (T₀ - 2) * (T₀ - 4) ^ 4 * (T₀ - 6) * (T₀ ^ 2 - 4 *
      T₀ + 8) ≠ 0 := by
    have hc : (89579520 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < T₀ ^ 2 - 4 * T₀ + 8 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc
      (pow_ne_zero 3 (by positivity))) (pow_ne_zero 2 (fun h => h0 (by linarith)))) (fun h => h1
      (by linarith))) (pow_ne_zero 4 (fun h => h2 (by linarith)))) (fun h => h3 (by linarith)))
      p0.ne'
  refine eval_ne_of_complex ?_
  rw [CutB1.q_lead]
  exact_mod_cast h

theorem pole_bareB1 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 1 1).re := by
  refine bigO_bare (k := 4) (by decide +kernel)
    (fun T₀ h => CutB1.pole_sound toFour_nhds toFour_irr_real h) CutB1.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutB1.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutB1.target_ok 1] at h
  rw [← h, show bareVal d T 1 1 = ((tgtB 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topB 1)).sum from rfl]
  simp

/-- The reduction of the bare density `b1`. -/
theorem pairHoldsB1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareB1.val prob d T - colSum pairB1 d T :=
  pair_den certPairB1 hL small_B1 pole_bareB1 CutB1.q_low (fun _ h0 hT => ne_pairB1 h0 hT)
    (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
