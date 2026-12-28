/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PowerBound
public import QED.FourLoop.LoopB.Relations
import Mathlib.Tactic.FinCases

/-!
# Bounds for convergent labels of the eight families at a large mass

`t` is the square of the mass in the closed loop. A label without numerators whose integral
converges in four dimensions is at most `C t ^ (-θ)` for `t ≥ 1`, for irrational `d` near `4`.

* `exists_le_of_certs`: **the bound for each list of certificates** that passes the check;
* `exists_sub_le_of_certs`: the same bound, times `|d - d'|`, for the difference of the values in
  two dimensions `d` and `d'`;
* `exponents`: labels packed into one number, as in `relation_pack`, with the number `4 θ`;
* `exists_le_exponents`, `exists_sub_le_exponents`: **both bounds for these labels**, with one
  constant for all of them.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopB.Families

/-- The check of a certificate for a label of one of the eight families. -/
def certOk (e : PowerCert) : Bool :=
  Nat.blt (e.key / 16 ^ 14) 8 && powerOk prob 14 (e.key / 16 ^ 14) e

/-- The sum of the numerators of the reductions of the powers. -/
def redSum (e : PowerCert) : ℕ := ((List.range 11).map fun i => e.q.getD i 0).sum

theorem theta_eq (e : PowerCert) : e.theta 11 = redSum e / e.den := by
  rw [PowerCert.theta, redSum, ← Nat.cast_sum]
  congr 2

theorem exists_decayOn_of_certs {T : List PowerCert} (h : T.all certOk = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ T, ∃ I : ℝ → ℝ → ℝ,
      DecayOn (Set.Icc (4 - δ) (4 + δ)) 1 C (e.theta 11) I ∧ ∀ d ∈ Set.Icc (4 - δ) (4 + δ),
        Irr d → ∀ t : ℝ, 1 ≤ t → prob.packVal 14 d t e.key = I d t := by
  have hN (k : Fin 8) : (prob.sec k).N = 11 := by fin_cases k <;> rfl
  obtain ⟨δ, hδ, C, hC, h1⟩ := exists_packVal_decayOn (P := prob) (c := 0) (D := 1) (K := 14)
    (N := 11) (t₀ := 1 / 2) (by norm_num) (by norm_num) (T := T.map fun e => (e.key / 16 ^ 14, e))
    fun e he => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      have h2 := List.all_eq_true.1 h a ha
      rw [certOk, Bool.and_eq_true] at h2
      have h3 : a.key / 16 ^ 14 < 8 := Nat.le_of_ble_eq_true h2.1
      exact ⟨shell ⟨_, h3⟩, card_eq ⟨_, h3⟩, hN ⟨_, h3⟩, h2.2⟩
  refine ⟨δ, hδ, C, hC, fun e he => ?_⟩
  obtain ⟨I, hI, h2⟩ := h1 _ (List.mem_map_of_mem he)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hI
  exact ⟨I, hI, fun d hd hd' t ht => h2 d hd hd' t (by linarith)⟩

theorem mem_Icc_of_abs {d δ : ℝ} (h : |d - 4| ≤ δ) : d ∈ Set.Icc (4 - δ) (4 + δ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨by linarith, by linarith⟩

/-- **The bound for a list of certificates.** -/
theorem exists_le_of_certs {T : List PowerCert} (h : T.all certOk = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ T, ∀ d : ℝ, Irr d → |d - 4| ≤ δ → ∀ t : ℝ, 1 ≤ t →
      ∃ v : ℝ, prob.packVal 14 d t e.key = v ∧ 0 ≤ v ∧ v ≤ C * t ^ (-e.theta 11) := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := exists_decayOn_of_certs h
  refine ⟨δ, hδ, C, hC, fun e he d hd hdδ t ht => ?_⟩
  obtain ⟨I, hI, h2⟩ := h1 e he
  have h3 := mem_Icc_of_abs hdδ
  exact ⟨I d t, h2 d h3 hd t ht, hI.nonneg d h3 t ht, hI.le d h3 t ht⟩

/-- **The bound for the differences in `d`**, for a list of certificates. -/
theorem exists_sub_le_of_certs {T : List PowerCert} (h : T.all certOk = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ T, ∀ d d' : ℝ, Irr d → Irr d' → |d - 4| ≤ δ →
      |d' - 4| ≤ δ → ∀ t : ℝ, 1 ≤ t →
        ‖prob.packVal 14 d t e.key - prob.packVal 14 d' t e.key‖ ≤
          C * |d - d'| * t ^ (-e.theta 11) := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := exists_decayOn_of_certs h
  refine ⟨δ / 3, by positivity, 4 * C / δ, by positivity, fun e he d d' hd hd' hdδ hdδ' t ht => ?_⟩
  obtain ⟨I, hI, h2⟩ := h1 e he
  rw [h2 d (mem_Icc_of_abs (by linarith)) hd t ht, h2 d' (mem_Icc_of_abs (by linarith)) hd' t ht,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hI.sub_le hδ (by linarith) (by linarith) ht

/-! ### The labels -/

/-- The labels with four times the exponent `θ` of their bound. -/
def exponents : List (ℕ × ℕ) := [
  (0x366667878777767, 11), (0x366669777777767, 11), (0x366667877777776, 7),
  (0x366668777777776, 7), (0x366668778777776, 11), (0x366679778776767, 15),
  (0x466676778777677, 7), (0x466677798776776, 15), (0x466678788776776, 15),
  (0x266677776866777, 3), (0x266677876766777, 3), (0x266677876866777, 7), (0x366667868777767, 7),
  (0x366667778677776, 3), (0x366667787677776, 3), (0x366667787777766, 3), (0x366667779777766, 7),
  (0x366687876776767, 7), (0x466676787777676, 3), (0x466676777797676, 3), (0x466676787877676, 7),
  (0x466676877877676, 7), (0x466677787676776, 3), (0x466677877686776, 7), (0x466677788676776, 7),
  (0x66666987767776, 7), (0x66669867677767, 7), (0x66686776796776, 3), (0x66688766777667, 3),
  (0x266687776786766, 3), (0x266677876876766, 3), (0x366667878776766, 3), (0x366678877676766, 3),
  (0x366678778686766, 7), (0x366687877776666, 3), (0x366678778786666, 7), (0x366677887876666, 7),
  (0x466677787886666, 7), (0x366677886686766, 3)]

/-- The certificates. -/
def certs : List PowerCert := [
  ⟨0x366667878777767, 12, [0, 0, 0, 0, 0, 0, 23, 0, 10, 0, 0],
    [(2, 0x9620), (29, 0x9720), (2, 0x8750), (2, 0x9870), (2, 0x9832), (2, 0x8742), (33, 0x8543)],
    [(1, 0x6320), (1, 0x8650), (1, 0x6432)]⟩,
  ⟨0x366669777777767, 36, [0, 0, 0, 0, 0, 0, 29, 0, 33, 37, 0],
    [(2, 0x6320), (31, 0x9750), (2, 0x9870), (27, 0x9432), (2, 0x9732), (4, 0x9642), (4, 0x9543)],
    [(1, 0x6320), (1, 0x8650), (1, 0x6432)]⟩,
  ⟨0x366667877777776, 12, [0, 0, 0, 0, 0, 0, 11, 0, 10, 0, 0],
    [(29, 0x9721), (2, 0x9641), (4, 0x8751), (4, 0x9832), (2, 0x8742), (31, 0x8543)],
    [(3, 0x6321), (1, 0x8651), (1, 0x8642), (1, 0x6543)]⟩,
  ⟨0x366668777777776, 12, [0, 0, 0, 0, 0, 0, 11, 0, 10, 0, 0],
    [(2, 0x9741), (33, 0x9751), (29, 0x9432), (4, 0x9832), (2, 0x9642), (1, 0x8543), (1, 0x9543)],
    [(3, 0x6321), (1, 0x8651), (1, 0x8642), (1, 0x6543)]⟩,
  ⟨0x366668778777776, 12, [0, 0, 0, 0, 0, 0, 23, 0, 10, 0, 0],
    [(2, 0x9741), (33, 0x9751), (29, 0x9432), (4, 0x9832), (2, 0x9642), (1, 0x8543), (1, 0x9543)],
    [(3, 0x6321), (1, 0x8651), (1, 0x8642), (1, 0x6543)]⟩,
  ⟨0x366679778776767, 36, [0, 0, 0, 0, 0, 0, 69, 0, 31, 35, 0],
    [(33, 0xa950), (2, 0xa980), (33, 0x9742), (2, 0x9872), (2, 0x9654)],
    [(1, 0x8620), (1, 0x8650), (1, 0x8642)]⟩,
  ⟨0x466676778777677, 4, [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
    [(4, 0xa830), (31, 0xa850), (27, 0x7431), (2, 0x7531), (6, 0x7641), (2, 0x6543)],
    [(1, 0x6310), (1, 0x7610), (1, 0x6543)]⟩,
  ⟨0x466677798776776, 12, [0, 0, 0, 0, 0, 0, 23, 22, 0, 0, 0],
    [(29, 0xa821), (2, 0x8641), (4, 0xa751), (2, 0xa742), (4, 0x9872), (31, 0x9754)],
    [(2, 0x7621), (1, 0x7654)]⟩,
  ⟨0x466678788776776, 36, [0, 0, 0, 0, 0, 0, 71, 34, 0, 30, 0],
    [(31, 0xa821), (2, 0x9841), (2, 0x9851), (4, 0xa972), (33, 0x9754)],
    [(2, 0x7621), (1, 0x7654)]⟩,
  ⟨0x266677776866777, 4, [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
    [(2, 0xa520), (1, 0xa920), (28, 0xa850), (1, 0x8521), (25, 0x9521), (5, 0x9751), (2, 0x8752)],
    [(1, 0x7210), (3, 0x9710), (3, 0x7520), (3, 0x7521)]⟩,
  ⟨0x266677876766777, 4, [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
    [(2, 0xa810), (29, 0xa980), (25, 0x8521), (2, 0x8721), (1, 0x9751), (1, 0x9851), (4, 0x8752)],
    [(2, 0x7210), (1, 0x9710), (1, 0x7520), (1, 0x7521)]⟩,
  ⟨0x266677876866777, 32, [0, 0, 0, 0, 0, 0, 0, 31, 25, 0, 0],
    [(1, 0xa210), (3, 0x9520), (22, 0xa520), (5, 0xa850), (2, 0x8521), (28, 0x9851), (3, 0xa852)],
    [(1, 0x7210), (3, 0x9710), (3, 0x7520), (3, 0x7521)]⟩,
  ⟨0x366667868777767, 16, [0, 0, 0, 0, 0, 0, 15, 0, 13, 0, 0],
    [(25, 0x9620), (2, 0x9830), (2, 0x8650), (2, 0x9650), (2, 0x9832), (4, 0x8642), (27, 0x8543)],
    [(1, 0x6320), (1, 0x8650), (1, 0x6432)]⟩,
  ⟨0x366667778677776, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(2, 0x9621), (25, 0x8721), (4, 0x8761), (2, 0x7632), (2, 0x8642), (29, 0x9643)],
    [(2, 0x6321), (1, 0x8621), (1, 0x6431), (1, 0x6432)]⟩,
  ⟨0x366667787677776, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(23, 0x8741), (2, 0x9741), (6, 0x8761), (2, 0x7432), (27, 0x9732), (2, 0x8742), (1, 0x9643),
      (1, 0x9743)],
    [(2, 0x6321), (1, 0x8621), (1, 0x6431), (1, 0x6432)]⟩,
  ⟨0x366667787777766, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(2, 0x8742), (2, 0x9742), (27, 0x9872), (23, 0x7543), (2, 0x9743), (6, 0x7653), (1, 0x8654),
      (1, 0x8754)],
    [(1, 0x6432), (1, 0x8762), (1, 0x7653)]⟩,
  ⟨0x366667779777766, 4, [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
    [(23, 0x9732), (2, 0x9832), (2, 0x9642), (2, 0x8762), (2, 0x9762), (2, 0x9643), (4, 0x7653),
      (27, 0x8654)],
    [(1, 0x6432), (1, 0x8762), (1, 0x7653)]⟩,
  ⟨0x366687876776767, 16, [0, 0, 0, 0, 0, 0, 0, 15, 13, 0, 0],
    [(1, 0x8720), (1, 0xa850), (27, 0xa950), (2, 0xa980), (28, 0xa842), (2, 0xa982), (3, 0xa854)],
    [(1, 0x8720), (1, 0x8750), (1, 0x8742)]⟩,
  ⟨0x466676787777676, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(2, 0x8731), (2, 0xa731), (27, 0xa871), (23, 0x7543), (2, 0xa743), (1, 0x8653), (1, 0x8753),
      (6, 0x7654)],
    [(1, 0x6431), (1, 0x6531)]⟩,
  ⟨0x466676777797676, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(2, 0x8431), (25, 0xa841), (23, 0x7543), (2, 0xa643), (4, 0x7654)],
    [(5, 0x6431), (1, 0x6531), (2, 0x7654)]⟩,
  ⟨0x466676787877676, 32, [0, 0, 0, 0, 0, 0, 29, 27, 0, 0, 0],
    [(28, 0x8531), (1, 0x7641), (1, 0x7651), (1, 0xa751), (3, 0x8753), (30, 0xa754)],
    [(3, 0x6431), (9, 0x6531), (2, 0x7641), (2, 0x6543)]⟩,
  ⟨0x466676877877676, 32, [0, 0, 0, 0, 0, 0, 29, 27, 0, 0, 0],
    [(1, 0x8641), (30, 0xa851), (28, 0x8543), (3, 0x8753), (1, 0x8654), (1, 0xa754)],
    [(3, 0x6431), (9, 0x6531), (2, 0x7641), (2, 0x6543)]⟩,
  ⟨0x466677787676776, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(2, 0xa721), (1, 0xa821), (5, 0x9871), (23, 0xa871), (26, 0x9742), (2, 0x8762), (5, 0xa764)],
    [(3, 0x7621), (1, 0x7641), (1, 0x7642)]⟩,
  ⟨0x466677877686776, 32, [0, 0, 0, 0, 0, 0, 27, 29, 0, 0, 0],
    [(1, 0x8641), (29, 0xa841), (1, 0x8761), (1, 0x8642), (30, 0x9842), (1, 0xa864), (1, 0xa974)],
    [(4, 0x7621), (3, 0x7641), (3, 0x7642)]⟩,
  ⟨0x466677788676776, 4, [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
    [(2, 0xa721), (1, 0xa821), (5, 0x9871), (23, 0xa871), (26, 0x9742), (2, 0x8762), (5, 0xa764)],
    [(3, 0x7621), (1, 0x7641), (1, 0x7642)]⟩,
  ⟨0x66666987767776, 28, [0, 0, 0, 0, 0, 0, 0, 18, 31, 0, 0],
    [(2, 0x7521), (19, 0x8621), (4, 0x8731), (2, 0x7651), (6, 0x8762), (23, 0x8753)],
    [(1, 0x7321), (1, 0x7621), (1, 0x8753)]⟩,
  ⟨0x66669867677767, 28, [0, 0, 0, 0, 0, 0, 0, 0, 22, 27, 0],
    [(21, 0x9620), (2, 0x9820), (4, 0x9860), (2, 0x9832), (2, 0x9642), (25, 0x9843)],
    [(1, 0x8320), (1, 0x8620), (1, 0x9843)]⟩,
  ⟨0x66686776796776, 4, [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
    [(1, 0xa421), (22, 0xa841), (1, 0x8542), (19, 0xa542), (2, 0xa742), (3, 0xa754)],
    [(5, 0x7421), (1, 0x7521), (2, 0xa754)]⟩,
  ⟨0x66688766777667, 4, [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
    [(24, 0xa950), (3, 0xa980), (25, 0xa943), (1, 0x9853), (1, 0xa983), (1, 0xa854), (1, 0xa954)],
    [(1, 0x8530), (1, 0xa980), (1, 0x9843)]⟩,
  ⟨0x266687776786766, 4, [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
    [(3, 0xa542), (3, 0xa842), (20, 0xa942), (1, 0xa852), (1, 0x9854), (22, 0xa854), (6, 0xa974)],
    [(2, 0x7542), (1, 0xa742), (1, 0xa872)]⟩,
  ⟨0x266677876876766, 4, [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
    [(2, 0x8542), (1, 0xa842), (24, 0xa852), (1, 0xa754), (22, 0x9854), (1, 0xa854), (5, 0x9875)],
    [(2, 0x7542), (1, 0x8752), (1, 0xa872)]⟩,
  ⟨0x366667878776766, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(2, 0x8742), (1, 0x9742), (5, 0x9862), (19, 0x9872), (22, 0x8654), (2, 0x9864), (5, 0x8765)],
    [(1, 0x8642), (1, 0x8762), (1, 0x8765)]⟩,
  ⟨0x366678877676766, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(1, 0xa842), (1, 0xa942), (25, 0xa982), (2, 0x9864), (23, 0x9874), (4, 0x9876)],
    [(1, 0x8642), (1, 0x8762)]⟩,
  ⟨0x366678778686766, 4, [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
    [(1, 0x8642), (1, 0x9642), (1, 0x9742), (23, 0xa942), (1, 0x9872), (4, 0xa964), (25, 0x9874)],
    [(3, 0x8642), (1, 0x8762)]⟩,
  ⟨0x366687877776666, 4, [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [(3, 0xa864), (1, 0xa964), (23, 0xa984), (25, 0xa875), (2, 0xa985), (1, 0x9876), (1, 0xa876)],
    [(1, 0x8654)]⟩,
  ⟨0x366678778786666, 4, [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
    [(2, 0x9654), (24, 0xa954), (3, 0xa964), (26, 0x9874), (1, 0x8765)],
    [(3, 0x8654), (1, 0x9864)]⟩,
  ⟨0x366677887876666, 28, [0, 0, 0, 0, 0, 0, 23, 26, 0, 0, 0],
    [(25, 0xa854), (1, 0xa954), (1, 0xa864), (3, 0x8765), (26, 0x9875)],
    [(3, 0x8654), (1, 0x8765)]⟩,
  ⟨0x466677787886666, 28, [0, 0, 0, 0, 0, 0, 24, 25, 0, 0, 0],
    [(2, 0x7654), (1, 0x8654), (26, 0xa754), (25, 0x9854), (1, 0xa974), (1, 0x9875)],
    [(1, 0x7654)]⟩,
  ⟨0x366677886686766, 4, [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
    [(2, 0x8742), (1, 0x9742), (19, 0xa842), (1, 0xa872), (22, 0x9874), (3, 0xa874)],
    [(3, 0x8742), (1, 0x9872)]⟩]

theorem certs_ok : certs.all certOk = true := by decide +kernel

theorem exponents_ok : (exponents.all fun x => certs.any fun e =>
    Nat.beq e.key x.1 && (Nat.blt 0 e.den && Nat.beq (4 * redSum e) (x.2 * e.den))) = true := by
  decide +kernel

theorem exists_cert {x : ℕ × ℕ} (hx : x ∈ exponents) :
    ∃ e ∈ certs, e.key = x.1 ∧ e.theta 11 = (x.2 : ℝ) / 4 := by
  obtain ⟨e, he, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 exponents_ok x hx)
  simp only [Bool.and_eq_true, Nat.beq_eq] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have h4 : (0 : ℝ) < e.den := by exact_mod_cast (Nat.le_of_ble_eq_true h2 : 0 < e.den)
  have h5 : (4 : ℝ) * redSum e = x.2 * e.den := by exact_mod_cast h3
  refine ⟨e, he, h1, ?_⟩
  rw [theta_eq, div_eq_div_iff h4.ne' (by norm_num)]
  linarith

/-- **The bound for the labels of the list.** There are `δ` and `C` such that for irrational `d`
with `|d - 4| ≤ δ` and all `t ≥ 1` the value of each label `x.1` is a real number between `0` and
`C t ^ (-θ)`, where `θ = x.2 / 4`. -/
theorem exists_le_exponents : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ exponents, ∀ d : ℝ, Irr d →
    |d - 4| ≤ δ → ∀ t : ℝ, 1 ≤ t → ∃ v : ℝ, prob.packVal 14 d t x.1 = v ∧ 0 ≤ v ∧
      v ≤ C * t ^ (-((x.2 : ℝ) / 4)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_le_of_certs certs_ok
  refine ⟨δ, hδ, C, hC, fun x hx d hd hdδ t ht => ?_⟩
  obtain ⟨e, he, h1, h2⟩ := exists_cert hx
  rw [← h1, ← h2]
  exact h e he d hd hdδ t ht

/-- **The bound for the differences in `d`** of the labels of the list, with the same exponents. -/
theorem exists_sub_le_exponents : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ exponents,
    ∀ d d' : ℝ, Irr d → Irr d' → |d - 4| ≤ δ → |d' - 4| ≤ δ → ∀ t : ℝ, 1 ≤ t →
      ‖prob.packVal 14 d t x.1 - prob.packVal 14 d' t x.1‖ ≤
        C * |d - d'| * t ^ (-((x.2 : ℝ) / 4)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_sub_le_of_certs certs_ok
  refine ⟨δ, hδ, C, hC, fun x hx d d' hd hd' hdδ hdδ' t ht => ?_⟩
  obtain ⟨e, he, h1, h2⟩ := exists_cert hx
  rw [← h1, ← h2]
  exact h e he d d' hd hd' hdδ hdδ' t ht

end QED.FourLoop.LoopB.Families

end
