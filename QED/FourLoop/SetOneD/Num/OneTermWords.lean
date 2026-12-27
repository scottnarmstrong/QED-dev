/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerWeight
public import QED.FourLoop.SetOneD.ElectronTableBound
public import QED.FourLoop.SetOneD.Num.OneTerm
import QED.FourLoop.SetOneD.ElectronMassSets
import Mathlib.Tactic.IntervalCases

/-!
# The single terms of all tables below four dimensions

`termsIntegrable`: every term of the eight tables with two photons, and of the twelve tables with
one photon and one mass insertion, is integrable for each `d` between `4 - 1 / 6` and `4`. The
condition `Alone` on the rays is a computation on the few rays where the terms cancel at `d = 4`;
on the other rays it is part of the checks of the tables.
-/

public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ChainProof.SetEThree (posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

theorem triv_eight (S : Data) (b : ℕ) : Check.triv S b = Fan.Check.triv 8 1 6 1 34 S b := rfl

theorem free_eight (S : Data) (b : ℕ) : Check.free S b = Fan.Check.free 8 S b := rfl

theorem rayOf_eight (S : Data) (rays : List Ray) (crit : List (ℕ × List (List ℕ))) :
    Check.rayOf S rays crit = Fan.Check.rayOf 8 S rays crit := by
  funext b
  rw [Check.rayOf, Fan.Check.rayOf]
  rfl

/-- The condition `Alone` for a table with eight parameters, from its checks. -/
theorem alone_eight {S : Data} {rays : List Ray} {crit : List (ℕ × List (List ℕ))}
    (hwf : S.wfOK 9 = true) (hlen : crit.length = rays.length)
    (hcrit : rays.all (aloneRay S) = true)
    (hall : ∀ i < 16, ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * i + k) ||
      64 * i + k == 0 || 64 * i + k == 1023 || Check.triv S (64 * i + k)) = true) :
    Alone 8 S (Check.rayOf S rays crit) := by
  rw [rayOf_eight]
  refine alone_of_checks 64 16 rfl (by norm_num) hwf hlen hcrit fun i hi => ?_
  have h := hall i hi
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, triv_eight] at h ⊢
  intro k hk
  have := h k hk
  rcases this with (h1 | h1) | h1
  · exact .inl (.inl h1)
  · exact .inl (.inr (by norm_num; omega))
  · exact .inr h1

theorem alone_001122 : Alone 8 W001122.data
    (Check.rayOf W001122.data W001122.rays W001122.crit) := by
  refine alone_eight W001122.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W001122.free0, W001122.free1, W001122.free2, W001122.free3, W001122.free4, W001122.free5,
    W001122.free6, W001122.free7, W001122.free8, W001122.free9, W001122.free10, W001122.free11,
    W001122.free12, W001122.free13, W001122.free14, W001122.free15]

theorem alone_001212 : Alone 8 W001212.data
    (Check.rayOf W001212.data W001212.rays W001212.crit) := by
  refine alone_eight W001212.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W001212.free0, W001212.free1, W001212.free2, W001212.free3, W001212.free4, W001212.free5,
    W001212.free6, W001212.free7, W001212.free8, W001212.free9, W001212.free10, W001212.free11,
    W001212.free12, W001212.free13, W001212.free14, W001212.free15]

theorem alone_001221 : Alone 8 W001221.data
    (Check.rayOf W001221.data W001221.rays W001221.crit) := by
  refine alone_eight W001221.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W001221.free0, W001221.free1, W001221.free2, W001221.free3, W001221.free4, W001221.free5,
    W001221.free6, W001221.free7, W001221.free8, W001221.free9, W001221.free10, W001221.free11,
    W001221.free12, W001221.free13, W001221.free14, W001221.free15]

theorem alone_010122 : Alone 8 W010122.data
    (Check.rayOf W010122.data W010122.rays W010122.crit) := by
  refine alone_eight W010122.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W010122.free0, W010122.free1, W010122.free2, W010122.free3, W010122.free4, W010122.free5,
    W010122.free6, W010122.free7, W010122.free8, W010122.free9, W010122.free10, W010122.free11,
    W010122.free12, W010122.free13, W010122.free14, W010122.free15]

theorem alone_010212 : Alone 8 W010212.data
    (Check.rayOf W010212.data W010212.rays W010212.crit) := by
  refine alone_eight W010212.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W010212.free0, W010212.free1, W010212.free2, W010212.free3, W010212.free4, W010212.free5,
    W010212.free6, W010212.free7, W010212.free8, W010212.free9, W010212.free10, W010212.free11,
    W010212.free12, W010212.free13, W010212.free14, W010212.free15]

theorem alone_011022 : Alone 8 W011022.data
    (Check.rayOf W011022.data W011022.rays W011022.crit) := by
  refine alone_eight W011022.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W011022.free0, W011022.free1, W011022.free2, W011022.free3, W011022.free4, W011022.free5,
    W011022.free6, W011022.free7, W011022.free8, W011022.free9, W011022.free10, W011022.free11,
    W011022.free12, W011022.free13, W011022.free14, W011022.free15]

theorem alone_012012 : Alone 8 W012012.data
    (Check.rayOf W012012.data W012012.rays W012012.crit) := by
  refine alone_eight W012012.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W012012.free0, W012012.free1, W012012.free2, W012012.free3, W012012.free4, W012012.free5,
    W012012.free6, W012012.free7, W012012.free8, W012012.free9, W012012.free10, W012012.free11,
    W012012.free12, W012012.free13, W012012.free14, W012012.free15]

theorem alone_012021 : Alone 8 W012021.data
    (Check.rayOf W012021.data W012021.rays W012021.crit) := by
  refine alone_eight W012021.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [W012021.free0, W012021.free1, W012021.free2, W012021.free3, W012021.free4, W012021.free5,
    W012021.free6, W012021.free7, W012021.free8, W012021.free9, W012021.free10, W012021.free11,
    W012021.free12, W012021.free13, W012021.free14, W012021.free15]

theorem alone_00113 : Alone 6 InD.D00113.data
    (Fan.Check.rayOf 6 InD.D00113.data M00113.rays M00113.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D00113.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D00113.free0, InD.D00113.free1, InD.D00113.free2, InD.D00113.free3]

theorem alone_00131 : Alone 6 InD.D00131.data
    (Fan.Check.rayOf 6 InD.D00131.data M00131.rays M00131.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D00131.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D00131.free0, InD.D00131.free1, InD.D00131.free2, InD.D00131.free3]

theorem alone_00311 : Alone 6 InD.D00311.data
    (Fan.Check.rayOf 6 InD.D00311.data M00311.rays M00311.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D00311.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D00311.free0, InD.D00311.free1, InD.D00311.free2, InD.D00311.free3]

theorem alone_01013 : Alone 6 InD.D01013.data
    (Fan.Check.rayOf 6 InD.D01013.data M01013.rays M01013.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D01013.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D01013.free0, InD.D01013.free1, InD.D01013.free2, InD.D01013.free3]

theorem alone_01031 : Alone 6 InD.D01031.data
    (Fan.Check.rayOf 6 InD.D01031.data M01031.rays M01031.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D01031.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D01031.free0, InD.D01031.free1, InD.D01031.free2, InD.D01031.free3]

theorem alone_01103 : Alone 6 InD.D01103.data
    (Fan.Check.rayOf 6 InD.D01103.data M01103.rays M01103.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D01103.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D01103.free0, InD.D01103.free1, InD.D01103.free2, InD.D01103.free3]

theorem alone_01130 : Alone 6 InD.D01130.data
    (Fan.Check.rayOf 6 InD.D01130.data M01130.rays M01130.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D01130.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D01130.free0, InD.D01130.free1, InD.D01130.free2, InD.D01130.free3]

theorem alone_01301 : Alone 6 InD.D01301.data
    (Fan.Check.rayOf 6 InD.D01301.data M01301.rays M01301.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D01301.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D01301.free0, InD.D01301.free1, InD.D01301.free2, InD.D01301.free3]

theorem alone_01310 : Alone 6 InD.D01310.data
    (Fan.Check.rayOf 6 InD.D01310.data M01310.rays M01310.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D01310.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D01310.free0, InD.D01310.free1, InD.D01310.free2, InD.D01310.free3]

theorem alone_03011 : Alone 6 InD.D03011.data
    (Fan.Check.rayOf 6 InD.D03011.data M03011.rays M03011.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D03011.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D03011.free0, InD.D03011.free1, InD.D03011.free2, InD.D03011.free3]

theorem alone_03101 : Alone 6 InD.D03101.data
    (Fan.Check.rayOf 6 InD.D03101.data M03101.rays M03101.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D03101.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D03101.free0, InD.D03101.free1, InD.D03101.free2, InD.D03101.free3]

theorem alone_03110 : Alone 6 InD.D03110.data
    (Fan.Check.rayOf 6 InD.D03110.data M03110.rays M03110.crit) := by
  refine alone_of_checks 64 4 rfl (by norm_num) InD.D03110.wf rfl (by decide +kernel) fun i hi => ?_
  interval_cases i
  exacts [InD.D03110.free0, InD.D03110.free1, InD.D03110.free2, InD.D03110.free3]

/-- The eight tables satisfy the conditions for single terms. -/
theorem classTable_alone (i : Fin 8) :
    ∃ R, Fan.SetsOK 8 1 6 1 34 (classTable i) R ∧ Alone 8 (classTable i) R := by
  fin_cases i
  · exact ⟨_, W001122.braidOK.sets, alone_001122⟩
  · exact ⟨_, W001212.braidOK.sets, alone_001212⟩
  · exact ⟨_, W001221.braidOK.sets, alone_001221⟩
  · exact ⟨_, W010122.braidOK.sets, alone_010122⟩
  · exact ⟨_, W010212.braidOK.sets, alone_010212⟩
  · exact ⟨_, W011022.braidOK.sets, alone_011022⟩
  · exact ⟨_, W012012.braidOK.sets, alone_012012⟩
  · exact ⟨_, W012021.braidOK.sets, alone_012021⟩

/-- The twelve tables with one photon satisfy the conditions for single terms. -/
theorem oneTableD_alone : ∀ l ∈ loopWords 1 1,
    ∃ R, Fan.SetsOK 6 1 6 1 34 (oneTableD l) R ∧ Alone 6 (oneTableD l) R := by
  intro l hl
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, InD.D00113.setsOK, alone_00113⟩
  · exact ⟨_, InD.D00131.setsOK, alone_00131⟩
  · exact ⟨_, InD.D00311.setsOK, alone_00311⟩
  · exact ⟨_, InD.D01013.setsOK, alone_01013⟩
  · exact ⟨_, InD.D01031.setsOK, alone_01031⟩
  · exact ⟨_, InD.D01103.setsOK, alone_01103⟩
  · exact ⟨_, InD.D01130.setsOK, alone_01130⟩
  · exact ⟨_, InD.D01301.setsOK, alone_01301⟩
  · exact ⟨_, InD.D01310.setsOK, alone_01310⟩
  · exact ⟨_, InD.D03011.setsOK, alone_03011⟩
  · exact ⟨_, InD.D03101.setsOK, alone_03101⟩
  · exact ⟨_, InD.D03110.setsOK, alone_03110⟩

/-- **The single terms of all tables are integrable below four dimensions.** -/
theorem termsIntegrable : Inner.TermsIntegrable oneTableD := by
  intro d hd s hs
  refine ⟨fun i k => ?_, fun l hl k => ?_⟩
  · obtain ⟨R, h, hA⟩ := classTable_alone i
    exact alone_integrable h hA k hd.1 hd.2.1 hs
  · obtain ⟨R, h, hA⟩ := oneTableD_alone l hl
    exact alone_integrable h hA k hd.1 hd.2.1 hs

end QED.FourLoop.QuenchedLoop.Num
end
