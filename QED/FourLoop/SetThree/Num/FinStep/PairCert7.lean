/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `G2`, `I1`, `J2`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the coefficients of some masters for the pair `g2`. -/
def exG2 : List (ℕ × Poly3) := [(989561517958, [(20, 6, 0, 5543309819013120), (19, 6, 0,
    -59727841088670720), (18, 6, 0, -1142386412943928320), (17, 6, 0, 15036641591896673280), (16,
    6, 0, -45423785257166453760), (15, 6, 0, -99455538855976611840), (14, 6, 0,
    884295265043886796800), (13, 6, 0, -1885314778977223802880), (12, 6, 0,
    842931923139197337600), (11, 6, 0, 3212311393496955617280), (10, 6, 0,
    -8745621703592845639680), (9, 6, 0, 16665879726053513625600), (8, 6, 0,
    -23836892439201038991360), (7, 6, 0, 16704251326003567656960), (6, 6, 0,
    3766956800421711052800), (5, 6, 0, -14709786401148449587200), (4, 6, 0,
    9142714177625574604800), (3, 6, 0, -1910686035399388692480)])]

/-- Terms of higher order in `d - 4` of the denominator for the pair `g2`. -/
def qxG2 : Poly3 := [(3, 6, 0, 668593513939599360), (3, 7, 0, -593301020595978240), (4, 6, 0,
    -3065851511329259520), (4, 7, 0, 3284039302329139200), (5, 6, 0, 4287614059720212480), (5, 7,
    0, -7463104372266762240), (6, 6, 0, 1638083922267340800), (6, 7, 0, 8604534851689512960), (7,
    6, 0, -11753488740910694400), (7, 7, 0, -4505610417202298880), (8, 6, 0,
    14396837420335104000), (8, 7, 0, -490924341525381120), (9, 6, 0, -7186234903224975360), (9, 7,
    0, 2042456591965224960), (10, 6, 0, -299874075757240320), (10, 7, 0, -1027398374814228480),
    (11, 6, 0, 2179450450133913600), (11, 7, 0, 56769758512588800), (12, 6, 0,
    -1024452990492180480), (12, 7, 0, 144990576089210880), (13, 6, 0, 132416984102860800), (13, 7,
    0, -59011135975249920), (14, 6, 0, 41439401085358080), (14, 7, 0, 4045150153175040), (15, 6,
    0, -15984164320911360), (15, 7, 0, 3614195322501120), (16, 6, 0, 1342161786470400), (16, 7, 0,
    -1268722492047360), (17, 6, 0, 127724243834880), (17, 7, 0, 177542988134400), (18, 6, 0,
    -19251579432960), (18, 7, 0, -9584177541120)]

theorem certPairG2 : certOkX lev 160 45 11 1152 [5, 1, 0, 0, 3] CutG2.box (CutG2.q ++ qxG2) 2 1 14
    CutG2.masters exG2 1 pairG2 = true := by
  decide +kernel

theorem ne_pairG2 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutG2.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 2) (by simp [badSet])
  have h2 := ne_bad hT (c := 4) (by simp [badSet])
  have h3 := quad_g2 ht₀ hT
  have h : (-1053455155200) * T₀ ^ 3 * (T₀ + 1) * (T₀ + 2) * (T₀ - 1) ^ 4 * (T₀ - 2) ^ 3 * (T₀ -
      4) ^ 3 * (T₀ ^ 2 + 2 * T₀ - 6) ≠ 0 := by
    have hc : (-1053455155200 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc (pow_ne_zero 3 (by positivity))) (by positivity)) (by positivity))
      (pow_ne_zero 4 (fun h => h0 (by linarith)))) (pow_ne_zero 3 (fun h => h1 (by linarith))))
      (pow_ne_zero 3 (fun h => h2 (by linarith)))) h3
  refine eval_ne_of_complex ?_
  rw [CutG2.q_lead]
  exact_mod_cast h

theorem pole_bareG2 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 6 2).re := by
  refine bigO_bare (k := 14) (by decide +kernel)
    (fun T₀ h => CutG2.pole_sound toFour_nhds toFour_irr_real h) CutG2.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutG2.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutG2.target_ok 1] at h
  rw [← h, show bareVal d T 6 2 = ((tgtG 2).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topG 2)).sum from rfl]
  simp

/-- The reduction of the bare density `g2`. -/
theorem pairHoldsG2 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareG2.val prob d T - colSum pairG2 d T :=
  pair_extra certPairG2 hL small_G2 pole_bareG2 CutG2.q_low (fun _ h0 hT => ne_pairG2 h0 hT)
    (by decide +kernel)
    (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel))

/-- Terms of higher order in `d - 4` of the coefficients of some masters for the pair `i1`. -/
def exI1 : List (ℕ × Poly3) := [(1333175740024, [(26, 7, 0, 185580099993600), (25, 7, 0,
    -2284396243845120), (24, 7, 0, 170729832669511680), (23, 7, 0, -207815471966453760), (22, 7,
    0, -48350175989526429696), (21, 7, 0, 550240170599366000640), (20, 7, 0,
    -892788362479873032192), (19, 7, 0, -28393238782055609008128), (18, 7, 0,
    313802862314519228055552), (17, 7, 0, -1825705033795259719483392), (16, 7, 0,
    7193649924172091300511744), (15, 7, 0, -20731296896798279407239168), (14, 7, 0,
    45095747336598069197144064), (13, 7, 0, -74928531459571961309429760), (12, 7, 0,
    95142347958458605734199296), (11, 7, 0, -91544341060653967931867136), (10, 7, 0,
    65542506620304671555715072), (9, 7, 0, -33819052814423875248979968), (8, 7, 0,
    11887720486147548745039872), (7, 7, 0, -2550524439151304201207808), (6, 7, 0,
    252460692733523140804608)])]

/-- Terms of higher order in `d - 4` of the denominator for the pair `i1`. -/
def qxI1 : Poly3 := [(6, 7, 0, -584959702894488059904), (6, 8, 0, -1915952461553640407040), (7, 7,
    0, 4673300282413544374272), (7, 8, 0, 15160178445347777937408), (8, 7, 0,
    -17006196097884100755456), (8, 8, 0, -54527387374043522924544), (9, 7, 0,
    37393776691461325062144), (9, 8, 0, 118200044832126073307136), (10, 7, 0,
    -55587427194734320287744), (10, 8, 0, -172662327604964965220352), (11, 7, 0,
    59231292556225638039552), (11, 8, 0, 180035536092393739124736), (12, 7, 0,
    -46797914023601261248512), (12, 8, 0, -138414175353112675221504), (13, 7, 0,
    27956022943761721589760), (13, 8, 0, 79815871657093230821376), (14, 7, 0,
    -12739710428085633417216), (14, 8, 0, -34673059250024762179584), (15, 7, 0,
    4422234461432243060736), (15, 8, 0, 11225984270110251614208), (16, 7, 0,
    -1152251910077221453824), (16, 8, 0, -2611823739486784339968), (17, 7, 0,
    217369314049918427136), (17, 8, 0, 394642791278231261184), (18, 7, 0, -27334165423785467904),
    (18, 8, 0, -24961133929904529408), (19, 7, 0, 1777153567281463296), (19, 8, 0,
    -3430915410522009600), (20, 7, 0, 34359848007892992), (20, 8, 0, 937796713129967616), (21, 7,
    0, -15088805167472640), (21, 8, 0, -79638582582890496), (22, 7, 0, 855697621229568), (22, 8,
    0, 1487258391158784), (23, 7, 0, -6951322976256), (23, 8, 0, 98788534530048)]

theorem certPairI1 : certOkX lev 204 70 12 10368 [5, 1, 3, 0, 4, 0, 0, 5] CutI1.box (CutI1.q ++
    qxI1) 3 1 19 CutI1.masters exI1 1 pairI1 = true := by
  decide +kernel

theorem ne_pairI1 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutI1.q.high 3).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 4 / 3) (by simp [badSet])
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h3 := ne_bad hT (c := 4) (by simp [badSet])
  have h4 := ne_bad hT (c := 6) (by simp [badSet])
  have h : (-2407897497600) * (3 * T₀ - 4) * T₀ ^ 6 * (T₀ - 1) ^ 4 * (T₀ - 2) ^ 4 * (T₀ - 4) ^ 3 *
      (T₀ - 6) * (T₀ ^ 2 - 3 * T₀ + 8) ≠ 0 := by
    have hc : (-2407897497600 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < T₀ ^ 2 - 3 * T₀ + 8 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc (fun h => h0 (by linarith))) (pow_ne_zero 6 (by positivity))) (pow_ne_zero 4
      (fun h => h1 (by linarith)))) (pow_ne_zero 4 (fun h => h2 (by linarith)))) (pow_ne_zero 3
      (fun h => h3 (by linarith)))) (fun h => h4 (by linarith))) p0.ne'
  refine eval_ne_of_complex ?_
  rw [CutI1.q_lead]
  exact_mod_cast h

theorem pole_bareI1 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 8 1).re := by
  refine bigO_bare (k := 19) (by decide +kernel)
    (fun T₀ h => CutI1.pole_sound toFour_nhds toFour_irr_real h) CutI1.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutI1.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutI1.target_ok 1] at h
  rw [← h, show bareVal d T 8 1 = ((tgtI 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topI 1)).sum from rfl]
  simp

/-- The reduction of the bare density `i1`. -/
theorem pairHoldsI1 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareI1.val prob d T - colSum pairI1 d T :=
  pair_extra certPairI1 hL small_I1 pole_bareI1 CutI1.q_low (fun _ h0 hT => ne_pairI1 h0 hT)
    (by decide +kernel)
    (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel))

/-- Terms of higher order in `d - 4` of the coefficients of some masters for the pair `j2`. -/
def exJ2 : List (ℕ × Poly3) := [(1608036808582, [(14, 6, 0, -26528974848), (13, 6, 0,
    860003702784), (12, 6, 0, 23358359992320), (11, 6, 0, -160167460976640), (10, 6, 0,
    -520059241193472), (9, 6, 0, 6127092856553472), (8, 6, 0, -19032520427274240), (7, 6, 0,
    32605491751944192), (6, 6, 0, -33083963370897408), (5, 6, 0, 17769317853560832), (4, 6, 0,
    -4397497552207872)])]

/-- Terms of higher order in `d - 4` of the denominator for the pair `j2`. -/
def qxJ2 : Poly3 := [(4, 6, 0, -5966129528832), (4, 7, 0, -2813383704576), (5, 6, 0,
    12591415541760), (5, 7, 0, 5503496577024), (6, 6, 0, -11055383924736), (6, 7, 0,
    -4289710577664), (7, 6, 0, 5527850271744), (7, 7, 0, 1572427645440), (8, 6, 0, -980454089472),
    (8, 7, 0, 340421784576), (9, 6, 0, -190574396160), (9, 7, 0, -387992060160), (10, 6, 0,
    77212577088), (10, 7, 0, 75361724736), (11, 6, 0, -3388777344), (11, 7, 0, 183165696), (12, 6,
    0, -547674048), (12, 7, 0, -804555072)]

theorem certPairJ2 : certOkX lev 131 38 10 48 [4, 1, 0, 0, 3] CutJ2.box (CutJ2.q ++ qxJ2) 2 1 23
    CutJ2.masters exJ2 1 pairJ2 = true := by
  decide +kernel

theorem ne_pairJ2 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutJ2.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 1) (by simp [badSet])
  have h1 := ne_bad hT (c := 4) (by simp [badSet])
  have h : (-139345920) * T₀ ^ 4 * (T₀ - 1) * (T₀ - 4) ^ 3 * (3 * T₀ ^ 2 - 5 * T₀ + 8) ≠ 0 := by
    have hc : (-139345920 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < 3 * T₀ ^ 2 - 5 * T₀ + 8 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 4 (by positivity)))
      (fun h => h0 (by linarith))) (pow_ne_zero 3 (fun h => h1 (by linarith)))) p0.ne'
  refine eval_ne_of_complex ?_
  rw [CutJ2.q_lead]
  exact_mod_cast h

theorem pole_bareJ2 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 9 2).re := by
  refine bigO_bare (k := 23) (by decide +kernel)
    (fun T₀ h => CutJ2.pole_sound toFour_nhds toFour_irr_real h) CutJ2.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutJ2.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutJ2.target_ok 1] at h
  rw [← h, show bareVal d T 9 2 = ((tgtJ 2).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topJ 2)).sum from rfl]
  simp

/-- The reduction of the bare density `j2`. -/
theorem pairHoldsJ2 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareJ2.val prob d T - colSum pairJ2 d T :=
  pair_extra certPairJ2 hL small_J2 pole_bareJ2 CutJ2.q_low (fun _ h0 hT => ne_pairJ2 h0 hT)
    (by decide +kernel)
    (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel))

end QED.FourLoop.SetThree.Num.FinStep

end
