/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MapText
public meta import QED.DimReg.GaussCert.MapText
public import QED.FourLoop.LoopB.Tadpoles
public meta import QED.FourLoop.LoopB.Relations

/-!
# The vacuum integral in the families 3 and 4

The label `vacLab` of the family 0 has the power `3` for the four lines of the closed loop. The
families 3 and 4 have five lines with the mass of the closed loop. The list `vacLabs` contains all
labels of these two families with the power `3` for four independent ones among the five lines, and
no other powers. A change of the loop momenta gives

* `packVal_vacLabs`: **each of them has the value of `vacLab`**, for irrational `d > 0` and every
  mass;
* `packVal_vacNew`: the value of the label `vacNew` of the family 3, with the lines `6, 7, 8, 9`;
* `vacNew_eventually`: near `d = 4` and each mass the two labels have the same value, so all limits
  for `vacLab` hold for `vacNew`; `tendsto_vacNew` and `tendsto_vacNew_slope` are the first two.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopB.Families

/-- The labels of the families 3 and 4 with the power `3` for four independent lines of the closed
loop: the line `10`, `9`, `8` or `7` is left out in the family 3, and `9`, `8`, `7` or `6` in the
family 4. -/
def vacLabs : List ℕ := [
  0x366669999666666, 0x366696999666666, 0x366699699666666, 0x366699969666666,
  0x466696999666666, 0x466699699666666, 0x466699969666666, 0x466699996666666]

/-- The tables of the families. -/
def vacTab : ℕ → List (List ℤ)
  | 3 => rows% prob.tab 3
  | 4 => rows% prob.tab 4
  | _ => []

theorem vacTab_eq : ∀ k ∈ [3, 4], vacTab k = prob.tab k := by
  decide +kernel

/-- The changes of the momenta from the family 0, one for each label of `vacLabs`. -/
def vacChgs : List Chg := chgs% chgs prob (scal <| Fin.ofNat 8 ·) "
0:3 34464343644336444454 34464343644346444454 34464433644346444454
34364433644346444454
0:4 44364343644346444454 44364344644346444454 34364344644346444454
34444345444354444534"

theorem vacChgs_ok : (vacChgs.all fun m => [3, 4].contains m.k' &&
    prob.chOk (vacTab m.k') m) = true := by
  decide +kernel

theorem vacChgs_good : ∀ m ∈ vacChgs, prob.ChgOk m := fun m hm => by
  have h1 := List.all_eq_true.1 vacChgs_ok m hm
  rw [Bool.and_eq_true] at h1
  exact Prob.good (vacTab_eq _ (List.contains_iff_mem.1 h1.1)) h1.2

/-- The labels of the list are the images of `vacLab`. -/
theorem vacChgs_base : vacChgs.map (fun m => m.base 14 vacLab) = vacLabs := by
  decide +kernel

/-- The changes begin in the family 0, and no numerator occurs. -/
theorem vacChgs_num : ∀ m ∈ vacChgs, m.k = 0 ∧ m.k' < 8 ∧ digSum 14 (m.num 14 vacLab) = 0 ∧
    expn m.fs (m.num 14 vacLab) = [(0, 1)] ∧
      ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt vacLab a ≤ 6 := by
  decide +kernel

/-- **The labels of the families 3 and 4 have the value of `vacLab`**, for every mass. -/
theorem packVal_vacLabs {d x : ℝ} (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) :
    ∀ L ∈ vacLabs, prob.packVal 14 d x L = prob.packVal 14 d x vacLab := by
  intro L hL
  rw [← vacChgs_base] at hL
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hL
  obtain ⟨h1, h2, h3, h4, h5⟩ := vacChgs_num m hm
  have h := move_pack (k := 0) (k' := ⟨m.k', h2⟩) hd h0 hx h1 rfl (vacChgs_good m hm) vacLab_sec
    (fun a _ _ => h3 ▸ Nat.zero_le _) h5 (h3 ▸ Nat.zero_le _)
  rw [h3, h4] at h
  simpa using h.symm

/-- **The value of the labels**: the fourth power of the integral over one momentum. -/
theorem packVal_vacLabs_eq {d x : ℝ} (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) {L : ℕ}
    (hL : L ∈ vacLabs) : prob.packVal 14 d x L =
      (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (2 * d - 12) : ℝ) : ℂ) :=
  (packVal_vacLabs hd h0 hx L hL).trans (packVal_vac hd h0 hx)

/-! ### The label of the family 3 with the lines 6, 7, 8, 9 -/

/-- The label of the family 3 with the power `3` for the lines `6, 7, 8, 9`. -/
def vacNew : ℕ := 0x366669999666666

theorem vacNew_mem : vacNew ∈ vacLabs := by decide +kernel

/-- **The value of the label `vacNew`**, for every mass. -/
theorem packVal_vacNew {d x : ℝ} (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) :
    prob.packVal 14 d x vacNew =
      (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (2 * d - 12) : ℝ) : ℂ) :=
  packVal_vacLabs_eq hd h0 hx vacNew_mem

variable {x₀ : ℝ}

/-- The labels `vacNew` and `vacLab` have the same value near `d = 4` and near a mass. -/
theorem vacNew_eventually (h : 0 < x₀) : ∀ᶠ p : ℝ × ℝ in SetThree.Num.toFour ×ˢ 𝓝 x₀,
    prob.packVal 14 p.1 p.2 vacNew = prob.packVal 14 p.1 p.2 vacLab := by
  filter_upwards [SetThree.Num.toFour_dims.prod_mk (lt_mem_nhds h)] with p hp
  exact packVal_vacLabs (fun z h => hp.1.2.2 ⟨z, by exact_mod_cast h.symm⟩)
    (zero_lt_four.trans hp.1.1) hp.2 _ vacNew_mem

/-- **The limit for `d → 4`**, uniformly near each mass. -/
theorem tendsto_vacNew (h : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => (prob.packVal 14 p.1 p.2 vacNew).re)
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (1 / (16 * x₀ ^ 4))) :=
  (tendsto_vac h).congr' ((vacNew_eventually h).mono fun _ hp => by simp only [hp])

/-- **The next order in `d - 4`**, uniformly near each mass. -/
theorem tendsto_vacNew_slope (h : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ =>
        ((prob.packVal 14 p.1 p.2 vacNew).re - 1 / (16 * p.2 ^ 4)) / (p.1 - 4))
      (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 ((2 * Real.eulerMascheroniConstant + 2 * Real.log x₀) / (16 * x₀ ^ 4))) :=
  (tendsto_vac_slope h).congr' ((vacNew_eventually h).mono fun _ hp => by simp only [hp])

end QED.FourLoop.LoopB.Families
