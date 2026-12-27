/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutH0.Value
public import QED.FourLoop.SetThree.Num.PoleH0.Sector15
public import QED.FourLoop.SetThree.Num.Bare
public import QED.DimReg.GaussCert.CutPole

/-!
# The bare density of `f3h` with the massive photon 0 in master integrals, for `d → 4`

All values in the remainder of the certificate have poles of order at most 3 at `d = 4`
(`pole_sound`, `cols_pole`, `target_pole`). The remainder has the factor `(d - 4) ^ 6`, and `q` has
a zero of order 2. So the value of the bare density is the combination of the masters up to a term
which tends to zero, for `d → 4` and `T → T₀`, if the coefficient of `(d - 4) ^ 2` in `q` does not
vanish at `T₀` (`tendsto_bare`).
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.PoleH0
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.CutH0

/-- The check that a label is in one of the tables of poles, with an order at most 3. -/
noncomputable def pole (κ : ℕ) : Bool :=
  labelK (nat_lit 3) (nat_lit 15) [(nat_lit 0), (nat_lit 4), (nat_lit 5)] [(nat_lit 1), (nat_lit
    2), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL0 κ 3 ||
  labelK (nat_lit 3) (nat_lit 15) [(nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit
    1), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL0 κ 3 ||
  labelK (nat_lit 4) (nat_lit 15) [(nat_lit 1), (nat_lit 0), (nat_lit 4), (nat_lit 5)] [(nat_lit
    2), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 κ 3 ||
  labelK (nat_lit 4) (nat_lit 15) [(nat_lit 2), (nat_lit 0), (nat_lit 5), (nat_lit 4)] [(nat_lit
    1), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 κ 3 ||
  labelK (nat_lit 4) (nat_lit 15) [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit
    1), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL1 κ 3 ||
  labelK (nat_lit 4) (nat_lit 15) [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 5)] [(nat_lit
    0), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL3 κ 3 ||
  labelK (nat_lit 4) (nat_lit 15) [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit
    0), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 κ 3 ||
  labelK (nat_lit 4) (nat_lit 15) [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 4)] [(nat_lit
    0), (nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 κ 3 ||
  labelK (nat_lit 5) (nat_lit 15) [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit
    4)] [(nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL5 κ 3 ||
  labelK (nat_lit 5) (nat_lit 15) [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit
    5)] [(nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL4 κ 3 ||
  labelK (nat_lit 5) (nat_lit 15) [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 5), (nat_lit
    4)] [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL4 κ 3 ||
  labelK (nat_lit 5) (nat_lit 15) [(nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit
    4)] [(nat_lit 0), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL5 κ 3 ||
  labelK (nat_lit 6) (nat_lit 15) [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit
    5), (nat_lit 4)] [(nat_lit 6), (nat_lit 7), (nat_lit 8)] tL6 κ 3

variable {l : Filter ℝ} {T₀ : ℝ}

/-- Labels which pass the check have a pole of order at most 3. -/
theorem pole_sound (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀) (κ : ℕ)
    (h : pole κ = true) : prob.PoleAt (l ×ˢ 𝓝 T₀) 3 κ := by
  simp only [pole, Bool.or_eq_true] at h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact Prob.isBigO_value_of_codes class0 labs0 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes0 sec15 mem15_0) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class0 labs0 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes0 sec15 mem15_1) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes2 sec15 mem15_2) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes2 sec15 mem15_3) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class1 labs1 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes1 sec15 mem15_4) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class3 labs3 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes3 sec15 mem15_5) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes2 sec15 mem15_6) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes2 sec15 mem15_7) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class5 labs5 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes5 sec15 mem15_8) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class4 labs4 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes4 sec15 mem15_9) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class4 labs4 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes4 sec15 mem15_10) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class5 labs5 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes5 sec15 mem15_11) (by decide +kernel) h hl hi ht₀
  · exact Prob.isBigO_value_of_codes class6 labs6 (fun _ _ hd ht => fine15 hd ht) full15
      (Tab.member_of_codes full15 codes6 sec15 mem15_12) (by decide +kernel) h hl hi ht₀

theorem cols_pole : poleCols codes pole 15 (colsOf layers rest) = true := by
  decide +kernel

theorem target_pole : poleTgt pole 15 target (target.map fun u => packLab 15 u.1) = true := by
  decide +kernel

theorem q_low : q.low 2 = [] := by
  decide +kernel

/-- **The identity with the remainder**, for the value of the bare density. -/
theorem bare_eq : ∃ v : ℕ → ℕ, ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
    q.eval (T : ℂ) (d - 4) 1 * bareVal d T 7 0 -
      (masters.map fun u => box.val u.2 (T : ℂ) (d - 4) 1 * secVal prob d T 15 (vec 9 u.1)).sum =
      ((d : ℂ) - 4) ^ 6 * cutRem box 9 codes (colsOf layers rest).toList q target v
        (secVal prob d T 15) (T : ℂ) (d - 4) 1 := by
  obtain ⟨v, hv⟩ := reduction
  refine ⟨v, fun d T hd hd' hT => ?_⟩
  have h := checkT_sound (good hd hd' hT) density_ok
  rw [evL_cons, evL_nil, tgLabels_cut rfl target_ok 1] at h
  rw [← hv d T hd hd' hT, ← h, show bareVal d T 7 0 = ((tgtH 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topH 0)).sum from rfl]
  simp

/-- **The bare density in master integrals for `d → 4`.** The remainder tends to zero, for
irrational `d → 4` and `T → T₀`, for every `T₀ > 0` at which the lowest
coefficient of `q` does not vanish. -/
theorem tendsto_bare (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : (q.high 2).eval (T₀ : ℂ) 0 1 ≠ 0) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 7 0 -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 15 (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  obtain ⟨v, hv⟩ := bare_eq
  have h1 : Tendsto (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) (l ×ˢ 𝓝 T₀) (𝓝 (4 - 4)) :=
    Tendsto.sub_const (((Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 T₀) l).mono_right hl)).trans
        (by rw [Complex.ofReal_ofNat])) 4
  have h2 : Tendsto (fun x : ℝ × ℝ => (x.2 : ℂ)) (l ×ˢ 𝓝 T₀) (𝓝 (T₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto T₀).comp tendsto_snd
  have h3 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.1 :=
    tendsto_fst.eventually (hl (lt_mem_nhds zero_lt_four))
  have h4 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.2 := tendsto_snd.eventually (lt_mem_nhds ht₀)
  refine tendsto_sub_div (p := 3) (E := 6) q_low h0 (by norm_num) hl
    (hi.mono fun d hd h => hd 4 (by rw [h]; norm_num))
    (cutRem_isBigO_sector (Bx := box) (q := q) rfl (pole_sound hl hi ht₀) cols_pole target_pole
      (h1.isBigO_one ℂ) (h2.isBigO_one ℂ) v) ?_
  filter_upwards [h3, h4, tendsto_fst.eventually hi] with x h5 h6 h7
  exact hv x.1 x.2 h5 h7 h6

/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℂ) : (q.high 2).eval T 0 1 =
    186624 * T ^ 3 * (T - 1) ^ 2 * (T - 4) ^ 3 * (T - 6) := by
  have h : ((q.high 2).filter fun u => u.2.1 = 0) =
      [(3, 0, 0, 71663616), (4, 0, 0, -209018880), (5, 0, 0, 225441792), (6, 0, 0, -113840640),
        (7, 0, 0, 29299968), (8, 0, 0, -3732480), (9, 0, 0, 186624)] := by
    decide +kernel
  rw [eval_zero, h]
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- **The bare density in master integrals for `d → 4`**, with the excluded points of `T₀`. -/
theorem tendsto_bare_of_ne (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : T₀ ≠ 1) (h1 : T₀ ≠ 4) (h2 : T₀ ≠ 6) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 7 0 -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 15 (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  refine tendsto_bare hl hi ht₀ ?_
  have h : 186624 * T₀ ^ 3 * (T₀ - 1) ^ 2 * (T₀ - 4) ^ 3 * (T₀ - 6) ≠ 0 := by
    have hc : (186624 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 3 (by positivity)))
      (pow_ne_zero 2 (fun h => h0 (by linarith)))) (pow_ne_zero 3 (fun h => h1 (by linarith))))
      (fun h => h2 (by linarith))
  rw [q_lead]
  exact_mod_cast h

end QED.FourLoop.SetThree.Num.CutH0
