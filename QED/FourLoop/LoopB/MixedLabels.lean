/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MapText
public meta import QED.DimReg.GaussCert.MapText
public import QED.FourLoop.LoopB.MixedTadpole
public meta import QED.FourLoop.LoopB.Relations

/-!
# One electron line and three lines of the closed loop in the families 5, 6 and 7

The families 5, 6 and 7 have three lines with the mass of the closed loop. The list `mixedLabs`
contains the labels of these families with the power `3` for the three lines and for one electron
line that is independent of them, and no other powers. A change of the loop momenta gives

* `packVal_mixedLabs`: **each of them has the value of `mixedLab`**, a label of the family 0;
* `packVal_mixedLabs_eq`: the value is `(Γ (3 - d / 2) / 2) ^ 4 * x ^ (3 * d / 2 - 9)`, for
  irrational `d > 0` and every mass; `packVal_mixedLabs_dims` is the case of `d` in `Dims`;
* `tendsto_mixedLabs`: **the limit for `d → 4`** is `1 / (16 x ^ 3)`, uniformly near each mass;
  `tendsto_mixedLabs_dim` is the limit at a fixed mass, in the form `c / x ^ 3` with `c = 1 / 16`;
* `tendsto_mixedLabs_slope`: **the next order in `d - 4`** is
  `(2 γ + 3 / 2 * log x) / (16 x ^ 3)`, with the constant `γ` of Euler and Mascheroni.

In the family 7 the electron line `4` depends on the three lines, so its labels have the electron
line `5` or `6`.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopB.Families

/-- The labels of the families 5, 6 and 7 with the power `3` for the lines `8, 9, 10` of the closed
loop and for one independent electron line: `4`, `5` or `6` in the family 5, `4` or `5` in the
family 6, and `5` or `6` in the family 7. -/
def mixedLabs : List ℕ := [
  0x566699966696666, 0x566699966966666, 0x566699969666666, 0x666699966696666, 0x666699966966666,
  0x766699966966666, 0x766699969666666]

/-- The tables of the families. -/
def mixedTab : ℕ → List (List ℤ)
  | 5 => rows% prob.tab 5
  | 6 => rows% prob.tab 6
  | 7 => rows% prob.tab 7
  | _ => []

theorem mixedTab_eq : ∀ k ∈ [5, 6, 7], mixedTab k = prob.tab k := by
  decide +kernel

/-- The changes of the momenta from the family 0, one for each label of `mixedLabs`. -/
def mixedChgs : List Chg := chgs% chgs prob (scal <| Fin.ofNat 8 ·) "
0:5 34444434444454444454 34444434445454444454 34444434444554444454
0:6 34444434444454444454 34444434445454444454
0:7 34444434445454444454 34444434444554444454"

theorem mixedChgs_ok : (mixedChgs.all fun m => [5, 6, 7].contains m.k' &&
    prob.chOk (mixedTab m.k') m) = true := by
  decide +kernel

theorem mixedChgs_good : ∀ m ∈ mixedChgs, prob.ChgOk m := fun m hm => by
  have h1 := List.all_eq_true.1 mixedChgs_ok m hm
  rw [Bool.and_eq_true] at h1
  exact Prob.good (mixedTab_eq _ (List.contains_iff_mem.1 h1.1)) h1.2

/-- The labels of the list are the images of `mixedLab`. -/
theorem mixedChgs_base : mixedChgs.map (fun m => m.base 14 mixedLab) = mixedLabs := by
  decide +kernel

/-- The changes begin in the family 0, and no numerator occurs. -/
theorem mixedChgs_num : ∀ m ∈ mixedChgs, m.k = 0 ∧ m.k' < 8 ∧ digSum 14 (m.num 14 mixedLab) = 0 ∧
    expn m.fs (m.num 14 mixedLab) = [(0, 1)] ∧
      ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt mixedLab a ≤ 6 := by
  decide +kernel

variable {d x x₀ : ℝ} {L : ℕ}

/-- **The labels of the families 5, 6 and 7 have the value of `mixedLab`**, for every mass. -/
theorem packVal_mixedLabs (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) (hL : L ∈ mixedLabs) :
    prob.packVal 14 d x L = prob.packVal 14 d x mixedLab := by
  rw [← mixedChgs_base] at hL
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hL
  obtain ⟨h1, h2, h3, h4, h5⟩ := mixedChgs_num m hm
  have h := move_pack (k := 0) (k' := ⟨m.k', h2⟩) hd h0 hx h1 rfl (mixedChgs_good m hm)
    mixedLab_sec (fun a _ _ => h3 ▸ Nat.zero_le _) h5 (h3 ▸ Nat.zero_le _)
  rw [h3, h4] at h
  simpa using h.symm

/-- **The value of the labels.** -/
theorem packVal_mixedLabs_eq (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) (hL : L ∈ mixedLabs) :
    prob.packVal 14 d x L =
      (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (3 * d / 2 - 9) : ℝ) : ℂ) :=
  (packVal_mixedLabs hd h0 hx hL).trans (packVal_mixed hd h0 hx)

/-- The value for the dimensions of the limit. -/
theorem packVal_mixedLabs_dims (hd : d ∈ SetThree.Num.Dims) (hx : 0 < x) (hL : L ∈ mixedLabs) :
    prob.packVal 14 d x L =
      (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (3 * d / 2 - 9) : ℝ) : ℂ) :=
  packVal_mixedLabs_eq (fun z h => hd.2.2 ⟨z, by exact_mod_cast h.symm⟩) (zero_lt_four.trans hd.1)
    hx hL

/-! ### The limit in four dimensions -/

/-- The value near `d = 4` through the dimensions, and near a mass. -/
theorem mixedLabs_eventually (h : 0 < x₀) (hL : L ∈ mixedLabs) :
    ∀ᶠ p : ℝ × ℝ in SetThree.Num.toFour ×ˢ 𝓝 x₀, p.1 ≠ 4 ∧ 0 < p.2 ∧
      prob.packVal 14 p.1 p.2 L = prob.packVal 14 p.1 p.2 mixedLab ∧
      (prob.packVal 14 p.1 p.2 L).re = vacFac p.1 * p.2 ^ (3 * p.1 / 2 - 9) := by
  filter_upwards [SetThree.Num.toFour_dims.prod_mk (lt_mem_nhds h)] with p hp
  refine ⟨hp.1.1.ne', hp.2, packVal_mixedLabs (fun z h => hp.1.2.2 ⟨z, by exact_mod_cast h.symm⟩)
    (zero_lt_four.trans hp.1.1) hp.2 hL, ?_⟩
  rw [packVal_mixedLabs_dims hp.1 hp.2 hL, Complex.ofReal_re, vacFac]

/-- **The limit for `d → 4`**, uniformly near each mass. -/
theorem tendsto_mixedLabs (h : 0 < x₀) (hL : L ∈ mixedLabs) :
    Tendsto (fun p : ℝ × ℝ => (prob.packVal 14 p.1 p.2 L).re)
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (1 / (16 * x₀ ^ 3))) :=
  (tendsto_mixed h).congr' ((mixedLabs_eventually h hL).mono fun _ hp => by simp only [hp.2.2.1])

/-- **The limit for `d → 4` at a fixed mass**, as a constant times a power of the mass. -/
theorem tendsto_mixedLabs_dim (hL : L ∈ mixedLabs) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun d : ℝ => (prob.packVal 14 d x L).re) SetThree.Num.toFour
      (𝓝 (1 / 16 / x ^ 3)) := by
  have h1 : Tendsto (fun d : ℝ => (d, x)) SetThree.Num.toFour (SetThree.Num.toFour ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h2 := (tendsto_mixedLabs hx hL).comp h1
  rwa [← div_div] at h2

/-- **The next order in `d - 4`** of a power of the mass with the factor `vacFac`. -/
theorem tendsto_vacFac_slope (h : 0 < x₀) (c : ℝ) (n : ℕ) :
    Tendsto (fun p : ℝ × ℝ => (vacFac p.1 * p.2 ^ (c * (p.1 - 4) - n) - 1 / (16 * p.2 ^ n)) /
        (p.1 - 4)) (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 ((2 * Real.eulerMascheroniConstant + c * Real.log x₀) / (16 * x₀ ^ n))) := by
  -- `f p` is the exponent, and both factors are continuous as difference quotients
  let f : ℝ × ℝ → ℝ := fun p => Real.log p.2 * (c * (p.1 - 4))
  have hlog : Tendsto (fun p : ℝ × ℝ => Real.log p.2) (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 (Real.log x₀)) := (Real.continuousAt_log h.ne').tendsto.comp tendsto_snd
  have hf : Tendsto f (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    simpa using hlog.mul ((tendsto_fst_four.sub_const 4).const_mul c)
  have h1 : Tendsto (fun p : ℝ × ℝ => dslope vacFac 4 p.1) (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 (Real.eulerMascheroniConstant / 8)) := by
    have := (continuousAt_dslope_same.2 hasDerivAt_vacFac.differentiableAt).tendsto.comp
      (tendsto_fst_four (x₀ := x₀))
    rwa [dslope_same, hasDerivAt_vacFac.deriv] at this
  have h2 : Tendsto (fun p => dslope Real.exp 0 (f p)) (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 1) := by
    have := (continuousAt_dslope_same.2 (Real.differentiableAt_exp (x := 0))).tendsto.comp hf
    rwa [dslope_same, Real.deriv_exp, Real.exp_zero] at this
  have h3 : Tendsto (fun p => Real.exp (f p)) (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hf
    rwa [Real.exp_zero] at this
  have h4 : Tendsto (fun p : ℝ × ℝ => (p.2 ^ n)⁻¹ * (dslope vacFac 4 p.1 * Real.exp (f p) +
      1 / 16 * (Real.log p.2 * c * dslope Real.exp 0 (f p)))) (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 ((x₀ ^ n)⁻¹ * (Real.eulerMascheroniConstant / 8 * 1 +
        1 / 16 * (Real.log x₀ * c * 1)))) :=
    ((tendsto_snd.pow n).inv₀ (pow_ne_zero n h.ne')).mul ((h1.mul h3).add
      (((hlog.mul_const c).mul h2).const_mul _))
  have h5 : (2 * Real.eulerMascheroniConstant + c * Real.log x₀) / (16 * x₀ ^ n) =
      (x₀ ^ n)⁻¹ * (Real.eulerMascheroniConstant / 8 * 1 + 1 / 16 * (Real.log x₀ * c * 1)) := by
    field_simp
    ring
  rw [h5]
  refine h4.congr' ?_
  filter_upwards [SetThree.Num.toFour_dims.prod_mk (lt_mem_nhds h)] with p hp
  have h6 : p.1 - 4 ≠ 0 := sub_ne_zero.2 hp.1.1.ne'
  have h7 : p.2 ^ (c * (p.1 - 4) - n) = (p.2 ^ n)⁻¹ * Real.exp (f p) := by
    rw [sub_eq_neg_add, Real.rpow_add hp.2, Real.rpow_neg hp.2.le, Real.rpow_natCast,
      Real.rpow_def_of_pos hp.2]
  have h8 : (p.1 - 4) * dslope vacFac 4 p.1 = vacFac p.1 - 1 / 16 := by
    have := sub_smul_dslope vacFac 4 p.1
    rwa [smul_eq_mul, vacFac_four] at this
  have h9 : f p * dslope Real.exp 0 (f p) = Real.exp (f p) - 1 := by
    simpa using sub_smul_dslope Real.exp 0 (f p)
  have h10 : f p = Real.log p.2 * (c * (p.1 - 4)) := rfl
  have h11 : (1 : ℝ) / (16 * p.2 ^ n) = (p.2 ^ n)⁻¹ * (1 / 16) := by
    rw [one_div, mul_inv, mul_comm, one_div]
  rw [h7, eq_div_iff h6, h11]
  linear_combination (p.2 ^ n)⁻¹ * Real.exp (f p) * h8 + (p.2 ^ n)⁻¹ * (1 / 16) * h9 -
    (p.2 ^ n)⁻¹ * (1 / 16) * dslope Real.exp 0 (f p) * h10

/-- **The next order in `d - 4`**, uniformly near each mass. -/
theorem tendsto_mixedLabs_slope (h : 0 < x₀) (hL : L ∈ mixedLabs) :
    Tendsto (fun p : ℝ × ℝ =>
        ((prob.packVal 14 p.1 p.2 L).re - 1 / (16 * p.2 ^ 3)) / (p.1 - 4))
      (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 ((2 * Real.eulerMascheroniConstant + 3 / 2 * Real.log x₀) / (16 * x₀ ^ 3))) := by
  refine (tendsto_vacFac_slope h (3 / 2) 3).congr' ((mixedLabs_eventually h hL).mono fun p hp => ?_)
  beta_reduce
  rw [hp.2.2.2, show 3 * p.1 / 2 - 9 = 3 / 2 * (p.1 - 4) - ((3 : ℕ) : ℝ) by push_cast; ring]

end QED.FourLoop.LoopB.Families

end
