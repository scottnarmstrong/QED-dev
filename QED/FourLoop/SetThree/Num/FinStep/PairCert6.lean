/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.PairBase

/-!
# Reductions of the bare densities from their certificates: `B2`

Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the coefficients of some masters for the pair `b2`. -/
def exB2 : List (ℕ × Poly3) := [(371102025591, [(18, 6, 0, -182882762883072), (17, 6, 0,
    5261571201171456), (16, 6, 0, -65028522427121664), (15, 6, 0, 447067119178579968), (14, 6, 0,
    -1826976084012564480), (13, 6, 0, 4183861447395311616), (12, 6, 0, -2930388498325536768), (11,
    6, 0, -11647613074979192832), (10, 6, 0, 39139667724373917696), (9, 6, 0,
    -53108322182639124480), (8, 6, 0, 29022447599933718528), (7, 6, 0, 9714512366201733120), (6,
    6, 0, -20374120015246393344), (5, 6, 0, 6245886498290270208), (4, 6, 0, 2554728750885371904),
    (3, 6, 0, -1360801817067257856)]), (371102017384, [(19, 6, 0, -5134664231424), (18, 6, 0,
    325576672146432), (17, 6, 0, -6566756433432192), (16, 6, 0, 66741275044554624), (15, 6, 0,
    -397353220700595840), (14, 6, 0, 1442327399350752384), (13, 6, 0, -2947838633192901888), (12,
    6, 0, 1477661011327079424), (11, 6, 0, 9333365404389912576), (10, 6, 0,
    -28681398303443269632), (9, 6, 0, 38709409533679005696), (8, 6, 0, -22275404664300306432), (7,
    6, 0, -5799783708776005632), (6, 6, 0, 14940373017519194112), (5, 6, 0, -5239732692515291136),
    (4, 6, 0, -1668072604598009856), (3, 6, 0, 1083511570799001600), (2, 6, 0,
    -33760120601051136)]), (371102017400, [(18, 6, 0, 150013325279232), (17, 6, 0,
    -4290257872945152), (16, 6, 0, 52111691008819200), (15, 6, 0, -350489021358440448), (14, 6, 0,
    1399052292536696832), (13, 6, 0, -3116754568134033408), (12, 6, 0, 1982758856540700672), (11,
    6, 0, 9154413075880083456), (10, 6, 0, -29577082180323999744), (9, 6, 0,
    39220893828671864832), (8, 6, 0, -20187010553376669696), (7, 6, 0, -8837220482501050368), (6,
    6, 0, 15537515900834414592), (5, 6, 0, -3944226770493898752), (4, 6, 0, -2368140175365636096),
    (3, 6, 0, 956776585447342080), (2, 6, 0, 81541765181472768)])]

/-- Terms of higher order in `d - 4` of the denominator for the pair `b2`. -/
def qxB2 : Poly3 := [(3, 6, 0, -165289592881152), (3, 7, 0, -188792279138304), (4, 6, 0,
    171841059422208), (4, 7, 0, 199108264919040), (5, 6, 0, 915592686501888), (5, 7, 0,
    1044932413833216), (6, 6, 0, -1716974909743104), (6, 7, 0, -1978166425006080), (7, 6, 0,
    -333400740728832), (7, 7, 0, -363569176332288), (8, 6, 0, 3356301524889600), (8, 7, 0,
    3856291498321920), (9, 6, 0, -3576409506533376), (9, 7, 0, -4131303320567808), (10, 6, 0,
    1514308489763328), (10, 7, 0, 1752353900847360), (11, 6, 0, 54597982728960), (11, 7, 0,
    66413219234688), (12, 6, 0, -362142844614144), (12, 7, 0, -421188369903360), (13, 6, 0,
    182599349787648), (13, 7, 0, 210861663763968), (14, 6, 0, -47633992833024), (14, 7, 0,
    -54360531809280), (15, 6, 0, 7183963655424), (15, 7, 0, 8043877067904), (16, 6, 0,
    -594417060864), (16, 7, 0, -646569561600), (17, 6, 0, 20947645440), (17, 7, 0, 21834330624)]

theorem certPairB2 : certOkX lev 167 58 11 3456 [5, 1, 2, 0, 3, 0, 0, 5] CutB2.box (CutB2.q ++
    qxB2) 2 1 5 CutB2.masters exB2 1 pairB2 = true := by
  decide +kernel

theorem ne_pairB2 {T₀ : ℝ} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :
    (CutB2.q.high 2).eval T₀ 0 1 ≠ 0 := by
  have h0 := ne_bad hT (c := 10 / 3) (by simp [badSet])
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h3 := ne_bad hT (c := 3) (by simp [badSet])
  have h4 := ne_bad hT (c := 4) (by simp [badSet])
  have h5 := ne_bad hT (c := 6) (by simp [badSet])
  have h : (-47775744) * (2 * T₀ + 1) ^ 2 * (3 * T₀ - 10) * T₀ ^ 3 * (T₀ + 2) * (T₀ - 1) ^ 3 * (T₀
      - 2) ^ 2 * (T₀ - 3) * (T₀ - 4) ^ 3 * (T₀ - 6) ≠ 0 := by
    have hc : (-47775744 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 (by positivity))) (fun h => h0 (by
      linarith))) (pow_ne_zero 3 (by positivity))) (by positivity)) (pow_ne_zero 3 (fun h => h1
      (by linarith)))) (pow_ne_zero 2 (fun h => h2 (by linarith)))) (fun h => h3 (by linarith)))
      (pow_ne_zero 3 (fun h => h4 (by linarith)))) (fun h => h5 (by linarith))
  refine eval_ne_of_complex ?_
  rw [CutB2.q_lead]
  exact_mod_cast h

theorem pole_bareB2 : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T 1 2).re := by
  refine bigO_bare (k := 5) (by decide +kernel)
    (fun T₀ h => CutB2.pole_sound toFour_nhds toFour_irr_real h) CutB2.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) CutB2.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) CutB2.target_ok 1] at h
  rw [← h, show bareVal d T 1 2 = ((tgtB 2).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topB 2)).sum from rfl]
  simp

/-- The reduction of the bare density `b2`. -/
theorem pairHoldsB2 (hL : LevHolds) : BigO badSet 1 fun d T =>
    bareB2.val prob d T - colSum pairB2 d T :=
  pair_extra certPairB2 hL small_B2 pole_bareB2 CutB2.q_low (fun _ h0 hT => ne_pairB2 h0 hT)
    (by decide +kernel)
    (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel))

end QED.FourLoop.SetThree.Num.FinStep

end
