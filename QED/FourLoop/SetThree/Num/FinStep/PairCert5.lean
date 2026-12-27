/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `G0`, `H0`, `H1`, `I0`, `J0`, `J1`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the denominator for the pair `g0`. -/
def qxG0 : Poly3 := [(6, 7, 0, 1598555585249280), (6, 8, 0, -5969950760632320), (7, 7, 0,
    -7942515667107840), (7, 8, 0, 31353070900838400), (8, 7, 0, 16494909223403520), (8, 8, 0,
    -69314291947192320), (9, 7, 0, -18594087739637760), (9, 8, 0, 84438169101619200), (10, 7, 0,
    12332073776762880), (10, 8, 0, -62379220918694400), (11, 7, 0, -4820989348062720), (11, 8, 0,
    28979772535405440), (12, 7, 0, 998332024838400), (12, 8, 0, -8462888568570240), (13, 7, 0,
    -47716201249920), (13, 8, 0, 1491124005997920), (14, 7, 0, -22970148505920), (14, 8, 0,
    -140422531465440), (15, 7, 0, 4690422858240), (15, 8, 0, 4511519339040), (16, 7, 0,
    -281928548160), (16, 8, 0, 126663354720)]

theorem certPairG0 : certOk lev 161 46 12 10368 [5, 1, 0, 0, 4] CutG0.box (CutG0.q ++ qxG0) 3 1 12
    CutG0.masters 1 pairG0 = true := by
  decide +kernel

theorem ne_pairG0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutG0.q.high 3).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 4 / 5) (by simp [badSet])
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h : (-2351462400) * (5 * T₀ - 4) * T₀ ^ 6 * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 2 * (T₀ - 4) ^ 4 ≠ 0
      := by
    have hc : (-2351462400 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (fun h => h0 (by
      linarith))) (pow_ne_zero 6 (by positivity))) (pow_ne_zero 2 (fun h => h1 (by linarith))))
      (pow_ne_zero 2 (fun h => h2 (by linarith)))) (pow_ne_zero 4 (fun h => h3 (by linarith)))
  refine eval_ne_of_complex ?_
  rw [CutG0.q_lead]
  exact_mod_cast h

theorem pole_bareG0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 6 0).re := by
  refine bigO_bare (k := 12) (by decide +kernel)
    (fun T₀ h => CutG0.pole_sound toFour_nhds toFour_irr_real h) CutG0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutG0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutG0.target_ok 1] at h
  rw [← h, show bareVal d T 6 0 = ((tgtG 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topG 0)).sum from rfl]
  simp

/-- The reduction of the bare density `g0`. -/
theorem pairHoldsG0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareG0.val prob d T - colSum pairG0 d T :=
  pair_den certPairG0 hL small_G0 pole_bareG0 CutG0.q_low (fun _ h0 hT => ne_pairG0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `h0`. -/
def qxH0 : Poly3 := [(3, 6, 0, 244518912), (4, 6, 0, -727041024), (5, 6, 0, 807333120), (6, 6, 0,
    -425679552), (7, 6, 0, 115782624), (8, 6, 0, -15767424), (9, 6, 0, 853344)]

theorem certPairH0 : certOk lev 131 42 10 384 [4, 1, 2, 0, 2, 0, 0, 5] CutH0.box (CutH0.q ++ qxH0)
    2 1 15 CutH0.masters 1 pairH0 = true := by
  decide +kernel

theorem ne_pairH0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutH0.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 4) (by simp [badSet])
  have h2 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 186624 * T₀ ^ 3 * (T₀ - 1) ^ 2 * (T₀ - 4) ^ 3 * (T₀ - 6) ≠ 0 := by
    have hc : (186624 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 3 (by positivity)))
      (pow_ne_zero 2 (fun h => h0 (by linarith)))) (pow_ne_zero 3 (fun h => h1 (by linarith))))
      (fun h => h2 (by linarith))
  refine eval_ne_of_complex ?_
  rw [CutH0.q_lead]
  exact_mod_cast h

theorem pole_bareH0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 7 0).re := by
  refine bigO_bare (k := 15) (by decide +kernel)
    (fun T₀ h => CutH0.pole_sound toFour_nhds toFour_irr_real h) CutH0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutH0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutH0.target_ok 1] at h
  rw [← h, show bareVal d T 7 0 = ((tgtH 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topH 0)).sum from rfl]
  simp

/-- The reduction of the bare density `h0`. -/
theorem pairHoldsH0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareH0.val prob d T - colSum pairH0 d T :=
  pair_den certPairH0 hL small_H0 pole_bareH0 CutH0.q_low (fun _ h0 hT => ne_pairH0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `h1`. -/
def qxH1 : Poly3 := [(4, 6, 0, 8468299776), (5, 6, 0, -10207887360), (6, 6, 0, -50135040000), (7,
    6, 0, 100047126528), (8, 6, 0, 28320448512), (9, 6, 0, -220294361088), (10, 6, 0,
    200926593024), (11, 6, 0, -17279560704), (12, 6, 0, -87479119872), (13, 6, 0, 60950609664),
    (14, 6, 0, -7720737792), (15, 6, 0, -10871148096), (16, 6, 0, 6536867904), (17, 6, 0,
    -1076865024), (18, 6, 0, -368028288), (19, 6, 0, 229766592), (20, 6, 0, -52912320), (21, 6, 0,
    6311808), (22, 6, 0, -370944), (23, 6, 0, 7680)]

theorem certPairH1 : certOk lev 163 67 10 1152 [4, 1, 3, 0, 3, 0, 0, 5] CutH1.box (CutH1.q ++
    qxH1) 2 1 16 CutH1.masters 1 pairH1 = true := by
  decide +kernel

theorem ne_pairH1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutH1.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 4) (by simp [badSet])
  have h3 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 6912 * (2 * T₀ + 1) ^ 2 * T₀ ^ 4 * (T₀ + 2) ^ 3 * (T₀ - 1) ^ 4 * (T₀ - 2) ^ 2 * (T₀ -
      4) ^ 5 * (T₀ - 6) ≠ 0 := by
    have hc : (6912 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc (pow_ne_zero 2 (by positivity))) (pow_ne_zero 4 (by positivity)))
      (pow_ne_zero 3 (by positivity))) (pow_ne_zero 4 (fun h => h0 (by linarith)))) (pow_ne_zero 2
      (fun h => h1 (by linarith)))) (pow_ne_zero 5 (fun h => h2 (by linarith)))) (fun h => h3 (by
      linarith))
  refine eval_ne_of_complex ?_
  rw [CutH1.q_lead]
  exact_mod_cast h

theorem pole_bareH1 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 7 1).re := by
  refine bigO_bare (k := 16) (by decide +kernel)
    (fun T₀ h => CutH1.pole_sound toFour_nhds toFour_irr_real h) CutH1.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutH1.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutH1.target_ok 1] at h
  rw [← h, show bareVal d T 7 1 = ((tgtH 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topH 1)).sum from rfl]
  simp

/-- The reduction of the bare density `h1`. -/
theorem pairHoldsH1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareH1.val prob d T - colSum pairH1 d T :=
  pair_den certPairH1 hL small_H1 pole_bareH1 CutH1.q_low (fun _ h0 hT => ne_pairH1 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `i0`. -/
def qxI0 : Poly3 := [(2, 6, 0, 2609687563547443200), (2, 7, 0, -1175242534402129920), (3, 6, 0,
    -9069949607545405440), (3, 7, 0, 4237012557869875200), (4, 6, 0, 12001598074257408000), (4, 7,
    0, -5913000265062481920), (5, 6, 0, -7021555713978531840), (5, 7, 0, 3790998119321763840), (6,
    6, 0, 818005364605255680), (6, 7, 0, -689192937608509440), (7, 6, 0, 1289336015657963520), (7,
    7, 0, -578453767880279040), (8, 6, 0, -835618730572615680), (8, 7, 0, 451948596131934720), (9,
    6, 0, 244688873283210240), (9, 7, 0, -148259646025194240), (10, 6, 0, -39456653320903680),
    (10, 7, 0, 26652765479996160), (11, 6, 0, 3385579385963520), (11, 7, 0, -2566903919765760),
    (12, 6, 0, -120765319787520), (12, 7, 0, 104016094790400)]

theorem certPairI0 : certOk lev 174 47 11 31104 [5, 1, 1, 0, 3, 0, 0, 5] CutI0.box (CutI0.q ++
    qxI0) 2 1 18 CutI0.masters 1 pairI0 = true := by
  decide +kernel

theorem ne_pairI0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutI0.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 3) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h4 := ne_bad hT (c := 6) (by simp [badSet])
  have h : 451480780800 * T₀ ^ 2 * (T₀ + 2) * (T₀ - 1) ^ 2 * (T₀ - 2) * (T₀ - 3) * (T₀ - 4) ^ 4 *
      (T₀ - 6) ≠ 0 := by
    have hc : (451480780800 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc (pow_ne_zero 2 (by positivity))) (by positivity)) (pow_ne_zero 2 (fun h =>
      h0 (by linarith)))) (fun h => h1 (by linarith))) (fun h => h2 (by linarith))) (pow_ne_zero 4
      (fun h => h3 (by linarith)))) (fun h => h4 (by linarith))
  refine eval_ne_of_complex ?_
  rw [CutI0.q_lead]
  exact_mod_cast h

theorem pole_bareI0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 8 0).re := by
  refine bigO_bare (k := 18) (by decide +kernel)
    (fun T₀ h => CutI0.pole_sound toFour_nhds toFour_irr_real h) CutI0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutI0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutI0.target_ok 1] at h
  rw [← h, show bareVal d T 8 0 = ((tgtI 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topI 0)).sum from rfl]
  simp

/-- The reduction of the bare density `i0`. -/
theorem pairHoldsI0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareI0.val prob d T - colSum pairI0 d T :=
  pair_den certPairI0 hL small_I0 pole_bareI0 CutI0.q_low (fun _ h0 hT => ne_pairI0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `j0`. -/
def qxJ0 : Poly3 := [(3, 6, 0, 15076491264), (3, 7, 0, 39774621696), (4, 6, 0, -14267731968), (4,
    7, 0, -42063562752), (5, 6, 0, -3299890176), (5, 7, 0, -966180864), (6, 6, 0, 8498647296), (6,
    7, 0, 17169193344), (7, 6, 0, -3790581696), (7, 7, 0, -8272689744), (8, 6, 0, 698365440), (8,
    7, 0, 1566006960), (9, 6, 0, -47328624), (9, 7, 0, -107586036)]

theorem certPairJ0 : certOk lev 125 28 9 1152 [3, 1, 0, 0, 3] CutJ0.box (CutJ0.q ++ qxJ0) 2 1 21
    CutJ0.masters 1 pairJ0 = true := by
  decide +kernel

theorem ne_pairJ0 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutJ0.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 2) (by simp [badSet])
  have h1 := ne_bad hT (c := 4) (by simp [badSet])
  have h : 933120 * (3 * T₀ + 4) * T₀ ^ 3 * (T₀ - 2) ^ 2 * (T₀ - 4) ^ 3 ≠ 0 := by
    have hc : (933120 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (by positivity)) (pow_ne_zero 3
      (by positivity))) (pow_ne_zero 2 (fun h => h0 (by linarith)))) (pow_ne_zero 3 (fun h => h1
      (by linarith)))
  refine eval_ne_of_complex ?_
  rw [CutJ0.q_lead]
  exact_mod_cast h

theorem pole_bareJ0 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 9 0).re := by
  refine bigO_bare (k := 21) (by decide +kernel)
    (fun T₀ h => CutJ0.pole_sound toFour_nhds toFour_irr_real h) CutJ0.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutJ0.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutJ0.target_ok 1] at h
  rw [← h, show bareVal d T 9 0 = ((tgtJ 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topJ 0)).sum from rfl]
  simp

/-- The reduction of the bare density `j0`. -/
theorem pairHoldsJ0 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareJ0.val prob d T - colSum pairJ0 d T :=
  pair_den certPairJ0 hL small_J0 pole_bareJ0 CutJ0.q_low (fun _ h0 hT => ne_pairJ0 h0 hT)
    (by decide +kernel)

/-- Terms of higher order in `d - 4` of the denominator for the pair `j1`. -/
def qxJ1 : Poly3 := [(4, 6, 0, 12497977344), (4, 7, 0, 26071793664), (5, 6, 0, -57280561152), (5,
    7, 0, -107647598592), (6, 6, 0, 115902971904), (6, 7, 0, 191460212736), (7, 6, 0,
    -136889008128), (7, 7, 0, -192461783040), (8, 6, 0, 104634593280), (8, 7, 0, 119096586240),
    (9, 6, 0, -53896716288), (9, 7, 0, -44980872192), (10, 6, 0, 18710746368), (10, 7, 0,
    8612338944), (11, 6, 0, -4167714432), (11, 7, 0, 324354240), (12, 6, 0, 493549152), (12, 7, 0,
    -598529904), (13, 6, 0, 2773440), (13, 7, 0, 134904384), (14, 6, 0, -9831672), (14, 7, 0,
    -11347980), (15, 6, 0, 1276560), (15, 7, 0, -109800), (16, 6, 0, -56376), (16, 7, 0, 51300)]

theorem certPairJ1 : certOk lev 132 41 10 1152 [4, 1, 0, 0, 3] CutJ1.box (CutJ1.q ++ qxJ1) 2 1 22
    CutJ1.masters 1 pairJ1 = true := by
  decide +kernel

theorem ne_pairJ1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutJ1.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 4 / 3) (by simp [badSet])
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h : (-124416) * (3 * T₀ - 4) * T₀ ^ 4 * (T₀ - 1) * (T₀ - 2) ^ 2 * (T₀ - 4) ^ 4 * (T₀ ^ 2 -
      3 * T₀ + 4) ≠ 0 := by
    have hc : (-124416 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < T₀ ^ 2 - 3 * T₀ + 4 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (fun h
      => h0 (by linarith))) (pow_ne_zero 4 (by positivity))) (fun h => h1 (by linarith)))
      (pow_ne_zero 2 (fun h => h2 (by linarith)))) (pow_ne_zero 4 (fun h => h3 (by linarith))))
      p0.ne'
  refine eval_ne_of_complex ?_
  rw [CutJ1.q_lead]
  exact_mod_cast h

theorem pole_bareJ1 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 9 1).re := by
  refine bigO_bare (k := 22) (by decide +kernel)
    (fun T₀ h => CutJ1.pole_sound toFour_nhds toFour_irr_real h) CutJ1.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutJ1.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutJ1.target_ok 1] at h
  rw [← h, show bareVal d T 9 1 = ((tgtJ 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topJ 1)).sum from rfl]
  simp

/-- The reduction of the bare density `j1`. -/
theorem pairHoldsJ1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareJ1.val prob d T - colSum pairJ1 d T :=
  pair_den certPairJ1 hL small_J1 pole_bareJ1 CutJ1.q_low (fun _ h0 hT => ne_pairJ1 h0 hT)
    (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
