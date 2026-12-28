/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.Entries0
public import QED.FourLoop.LoopC.NumC.Solved.Entries1
public import QED.FourLoop.LoopC.NumC.Solved.Entries2
public import QED.FourLoop.LoopC.NumC.Solved.Entries3
public import QED.FourLoop.LoopC.NumC.Solved.Solve0
public import QED.FourLoop.LoopC.NumC.Solved.Solve1
public import QED.FourLoop.LoopC.NumC.Solved.Solve2
public import QED.FourLoop.LoopC.NumC.Solved.Solve3
public import QED.FourLoop.LoopC.NumC.Solved.Solve4
public import QED.FourLoop.LoopC.NumC.Solved.Solve5
public import QED.FourLoop.LoopC.NumC.Solved.Solve6
public import QED.FourLoop.LoopC.NumC.Solved.Solve7
public import QED.FourLoop.LoopC.NumC.Solved.Solve8
public import QED.FourLoop.LoopC.NumC.Solved.Solve9
public import QED.FourLoop.LoopC.NumC.Solved.Solve10
public import QED.FourLoop.LoopC.NumC.Solved.Solve11
public import QED.FourLoop.LoopC.NumC.Solved.Solve12
public import QED.FourLoop.LoopC.NumC.Solved.Solve13
public import QED.FourLoop.LoopC.NumC.Solved.Solve14
public import QED.FourLoop.LoopC.NumC.Solved.MatrixOk
public import QED.FourLoop.LoopC.NumC.Solved.Unit

/-!
# The expressions solve all relations
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

/-- The digits of all numbers fit. -/
theorem fits : sumFits S.B S.h S.k = true := by decide +kernel

/-- **All expressions pass their test.** -/
theorem entries : ∀ j < S.m, S.entryOk j = true := by
  refine Range.all ?_
  refine Range.append (b := 100) (GroupData.rangeAll_spec S.entries_ok0) ?_
  refine Range.append (b := 200) (GroupData.rangeAll_spec S.entries_ok1) ?_
  refine Range.append (b := 300) (GroupData.rangeAll_spec S.entries_ok2) ?_
  refine Range.append (b := 400) (GroupData.rangeAll_spec S.entries_ok3) ?_
  refine Range.append (b := 500) (GroupData.rangeAll_spec S.entries_ok4) ?_
  refine Range.append (b := 600) (GroupData.rangeAll_spec S.entries_ok5) ?_
  refine Range.append (b := 700) (GroupData.rangeAll_spec S.entries_ok6) ?_
  refine Range.append (b := 800) (GroupData.rangeAll_spec S.entries_ok7) ?_
  refine Range.append (b := 900) (GroupData.rangeAll_spec S.entries_ok8) ?_
  refine Range.append (b := 1000) (GroupData.rangeAll_spec S.entries_ok9) ?_
  refine Range.append (b := 1100) (GroupData.rangeAll_spec S.entries_ok10) ?_
  refine Range.append (b := 1200) (GroupData.rangeAll_spec S.entries_ok11) ?_
  refine Range.append (b := 1300) (GroupData.rangeAll_spec S.entries_ok12) ?_
  refine Range.append (b := 1400) (GroupData.rangeAll_spec S.entries_ok13) ?_
  refine Range.append (b := 1500) (GroupData.rangeAll_spec S.entries_ok14) ?_
  refine Range.append (b := 1600) (GroupData.rangeAll_spec S.entries_ok15) ?_
  refine Range.append (b := 1700) (GroupData.rangeAll_spec S.entries_ok16) ?_
  refine Range.append (b := 1800) (GroupData.rangeAll_spec S.entries_ok17) ?_
  refine Range.append (b := 1900) (GroupData.rangeAll_spec S.entries_ok18) ?_
  refine Range.append (b := 2000) (GroupData.rangeAll_spec S.entries_ok19) ?_
  refine Range.append (b := 2100) (GroupData.rangeAll_spec S.entries_ok20) ?_
  refine Range.append (b := 2200) (GroupData.rangeAll_spec S.entries_ok21) ?_
  refine Range.append (b := 2300) (GroupData.rangeAll_spec S.entries_ok22) ?_
  refine Range.append (b := 2400) (GroupData.rangeAll_spec S.entries_ok23) ?_
  refine Range.append (b := 2500) (GroupData.rangeAll_spec S.entries_ok24) ?_
  refine Range.append (b := 2600) (GroupData.rangeAll_spec S.entries_ok25) ?_
  refine Range.append (b := 2700) (GroupData.rangeAll_spec S.entries_ok26) ?_
  refine Range.append (b := 2800) (GroupData.rangeAll_spec S.entries_ok27) ?_
  refine Range.append (b := 2900) (GroupData.rangeAll_spec S.entries_ok28) ?_
  refine Range.append (b := 3000) (GroupData.rangeAll_spec S.entries_ok29) ?_
  refine Range.append (b := 3100) (GroupData.rangeAll_spec S.entries_ok30) ?_
  refine Range.append (b := 3200) (GroupData.rangeAll_spec S.entries_ok31) ?_
  refine Range.append (b := 3300) (GroupData.rangeAll_spec S.entries_ok32) ?_
  refine Range.append (b := 3400) (GroupData.rangeAll_spec S.entries_ok33) ?_
  refine Range.append (b := 3500) (GroupData.rangeAll_spec S.entries_ok34) ?_
  refine Range.append (b := 3503) (GroupData.rangeAll_spec S.entries_ok35) ?_
  exact GroupData.range_nil 3503

/-- **The expressions solve all relations.** -/
theorem relations_solved : ∀ i < S.m, (S.sysOf F.sel F.rel).Solves ((F.rel i).form (F.sel i)) := by
  refine Range.all ?_
  refine Range.append (b := 1863) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel0 ?_) ?_
  · refine Range.append (b := 258)
      (GroupData.range_solvesK fits entries G0.lam_ok G0.sums0) ?_
    refine Range.append (b := 375)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums0) ?_
    refine Range.append (b := 440)
      (GroupData.range_solvesK fits entries G2.lam_ok G2.sums0) ?_
    refine Range.append (b := 539)
      (GroupData.range_solvesK fits entries G3.lam_ok G3.sums0) ?_
    refine Range.append (b := 625)
      (GroupData.range_solvesK fits entries G4.lam_ok G4.sums0) ?_
    refine Range.append (b := 736)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums0) ?_
    refine Range.append (b := 828)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums0) ?_
    refine Range.append (b := 911)
      (GroupData.range_solvesK fits entries G7.lam_ok G7.sums0) ?_
    refine Range.append (b := 1004)
      (GroupData.range_solvesK fits entries G8.lam_ok G8.sums0) ?_
    refine Range.append (b := 1092)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums0) ?_
    refine Range.append (b := 1152)
      (GroupData.range_solvesK fits entries G10.lam_ok G10.sums0) ?_
    refine Range.append (b := 1208)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums0) ?_
    refine Range.append (b := 1216)
      (GroupData.range_solvesK fits entries G12.lam_ok G12.sums0) ?_
    refine Range.append (b := 1250)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums0) ?_
    refine Range.append (b := 1289)
      (GroupData.range_solvesK fits entries G14.lam_ok G14.sums0) ?_
    refine Range.append (b := 1343)
      (GroupData.range_solvesK fits entries G15.lam_ok G15.sums0) ?_
    refine Range.append (b := 1367)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums0) ?_
    refine Range.append (b := 1382)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums0) ?_
    refine Range.append (b := 1414)
      (GroupData.range_solvesK fits entries G18.lam_ok G18.sums0) ?_
    refine Range.append (b := 1468)
      (GroupData.range_solvesK fits entries G19.lam_ok G19.sums0) ?_
    refine Range.append (b := 1499)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums0) ?_
    refine Range.append (b := 1521)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums0) ?_
    refine Range.append (b := 1551)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums0) ?_
    refine Range.append (b := 1579)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums0) ?_
    refine Range.append (b := 1622)
      (GroupData.range_solvesK fits entries G24.lam_ok G24.sums0) ?_
    refine Range.append (b := 1658)
      (GroupData.range_solvesK fits entries G25.lam_ok G25.sums0) ?_
    refine Range.append (b := 1668)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums0) ?_
    refine Range.append (b := 1684)
      (GroupData.range_solvesK fits entries G27.lam_ok G27.sums0) ?_
    refine Range.append (b := 1694)
      (GroupData.range_solvesK fits entries G28.lam_ok G28.sums0) ?_
    refine Range.append (b := 1710)
      (GroupData.range_solvesK fits entries G29.lam_ok G29.sums0) ?_
    refine Range.append (b := 1717)
      (GroupData.range_solvesK fits entries G30.lam_ok G30.sums0) ?_
    refine Range.append (b := 1729)
      (GroupData.range_solvesK fits entries G31.lam_ok G31.sums0) ?_
    refine Range.append (b := 1739)
      (GroupData.range_solvesK fits entries G32.lam_ok G32.sums0) ?_
    refine Range.append (b := 1741)
      (GroupData.range_solvesK fits entries G33.lam_ok G33.sums0) ?_
    refine Range.append (b := 1752)
      (GroupData.range_solvesK fits entries G34.lam_ok G34.sums0) ?_
    refine Range.append (b := 1756)
      (GroupData.range_solvesK fits entries G35.lam_ok G35.sums0) ?_
    refine Range.append (b := 1761)
      (GroupData.range_solvesK fits entries G36.lam_ok G36.sums0) ?_
    refine Range.append (b := 1789)
      (GroupData.range_solvesK fits entries G37.lam_ok G37.sums0) ?_
    refine Range.append (b := 1794)
      (GroupData.range_solvesK fits entries G38.lam_ok G38.sums0) ?_
    refine Range.append (b := 1801)
      (GroupData.range_solvesK fits entries G39.lam_ok G39.sums0) ?_
    refine Range.append (b := 1803)
      (GroupData.range_solvesK fits entries G40.lam_ok G40.sums0) ?_
    refine Range.append (b := 1819)
      (GroupData.range_solvesK fits entries G41.lam_ok G41.sums0) ?_
    refine Range.append (b := 1835)
      (GroupData.range_solvesK fits entries G42.lam_ok G42.sums0) ?_
    refine Range.append (b := 1837)
      (GroupData.range_solvesK fits entries G43.lam_ok G43.sums0) ?_
    refine Range.append (b := 1852)
      (GroupData.range_solvesK fits entries G44.lam_ok G44.sums0) ?_
    refine Range.append (b := 1853)
      (GroupData.range_solvesK fits entries G45.lam_ok G45.sums0) ?_
    refine Range.append (b := 1857)
      (GroupData.range_solvesK fits entries G48.lam_ok G48.sums0) ?_
    refine Range.append (b := 1858)
      (GroupData.range_solvesK fits entries G56.lam_ok G56.sums0) ?_
    refine Range.append (b := 1859)
      (GroupData.range_solvesK fits entries G58.lam_ok G58.sums0) ?_
    refine Range.append (b := 1860)
      (GroupData.range_solvesK fits entries G61.lam_ok G61.sums0) ?_
    refine Range.append (b := 1861)
      (GroupData.range_solvesK fits entries G62.lam_ok G62.sums0) ?_
    refine Range.append (b := 1862)
      (GroupData.range_solvesK fits entries G63.lam_ok G63.sums0) ?_
    refine Range.append (b := 1863)
      (GroupData.range_solvesK fits entries G66.lam_ok G66.sums0) ?_
    exact GroupData.range_nil 1863
  refine Range.append (b := 1864) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel1 ?_) ?_
  · refine Range.append (b := 1864)
      (GroupData.range_solvesK fits entries G77.lam_ok G77.sums0) ?_
    exact GroupData.range_nil 1864
  refine Range.append (b := 1865) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel2 ?_) ?_
  · refine Range.append (b := 1865)
      (GroupData.range_solvesK fits entries G77.lam_ok G77.sums1) ?_
    exact GroupData.range_nil 1865
  refine Range.append (b := 2237) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel3 ?_) ?_
  · refine Range.append (b := 1875)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums1) ?_
    refine Range.append (b := 1895)
      (GroupData.range_solvesK fits entries G2.lam_ok G2.sums1) ?_
    refine Range.append (b := 1911)
      (GroupData.range_solvesK fits entries G3.lam_ok G3.sums1) ?_
    refine Range.append (b := 1943)
      (GroupData.range_solvesK fits entries G4.lam_ok G4.sums1) ?_
    refine Range.append (b := 1949)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums1) ?_
    refine Range.append (b := 1962)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums1) ?_
    refine Range.append (b := 1985)
      (GroupData.range_solvesK fits entries G7.lam_ok G7.sums1) ?_
    refine Range.append (b := 2013)
      (GroupData.range_solvesK fits entries G8.lam_ok G8.sums1) ?_
    refine Range.append (b := 2037)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums1) ?_
    refine Range.append (b := 2042)
      (GroupData.range_solvesK fits entries G10.lam_ok G10.sums1) ?_
    refine Range.append (b := 2060)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums1) ?_
    refine Range.append (b := 2101)
      (GroupData.range_solvesK fits entries G12.lam_ok G12.sums1) ?_
    refine Range.append (b := 2118)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums1) ?_
    refine Range.append (b := 2123)
      (GroupData.range_solvesK fits entries G14.lam_ok G14.sums1) ?_
    refine Range.append (b := 2131)
      (GroupData.range_solvesK fits entries G15.lam_ok G15.sums1) ?_
    refine Range.append (b := 2143)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums1) ?_
    refine Range.append (b := 2151)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums1) ?_
    refine Range.append (b := 2152)
      (GroupData.range_solvesK fits entries G18.lam_ok G18.sums1) ?_
    refine Range.append (b := 2161)
      (GroupData.range_solvesK fits entries G19.lam_ok G19.sums1) ?_
    refine Range.append (b := 2164)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums1) ?_
    refine Range.append (b := 2169)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums1) ?_
    refine Range.append (b := 2173)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums1) ?_
    refine Range.append (b := 2182)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums1) ?_
    refine Range.append (b := 2185)
      (GroupData.range_solvesK fits entries G25.lam_ok G25.sums1) ?_
    refine Range.append (b := 2186)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums1) ?_
    refine Range.append (b := 2189)
      (GroupData.range_solvesK fits entries G28.lam_ok G28.sums1) ?_
    refine Range.append (b := 2195)
      (GroupData.range_solvesK fits entries G29.lam_ok G29.sums1) ?_
    refine Range.append (b := 2199)
      (GroupData.range_solvesK fits entries G30.lam_ok G30.sums1) ?_
    refine Range.append (b := 2201)
      (GroupData.range_solvesK fits entries G31.lam_ok G31.sums1) ?_
    refine Range.append (b := 2205)
      (GroupData.range_solvesK fits entries G32.lam_ok G32.sums1) ?_
    refine Range.append (b := 2206)
      (GroupData.range_solvesK fits entries G33.lam_ok G33.sums1) ?_
    refine Range.append (b := 2210)
      (GroupData.range_solvesK fits entries G34.lam_ok G34.sums1) ?_
    refine Range.append (b := 2215)
      (GroupData.range_solvesK fits entries G35.lam_ok G35.sums1) ?_
    refine Range.append (b := 2217)
      (GroupData.range_solvesK fits entries G36.lam_ok G36.sums1) ?_
    refine Range.append (b := 2218)
      (GroupData.range_solvesK fits entries G39.lam_ok G39.sums1) ?_
    refine Range.append (b := 2220)
      (GroupData.range_solvesK fits entries G40.lam_ok G40.sums1) ?_
    refine Range.append (b := 2223)
      (GroupData.range_solvesK fits entries G43.lam_ok G43.sums1) ?_
    refine Range.append (b := 2224)
      (GroupData.range_solvesK fits entries G44.lam_ok G44.sums1) ?_
    refine Range.append (b := 2227)
      (GroupData.range_solvesK fits entries G45.lam_ok G45.sums1) ?_
    refine Range.append (b := 2228)
      (GroupData.range_solvesK fits entries G48.lam_ok G48.sums1) ?_
    refine Range.append (b := 2229)
      (GroupData.range_solvesK fits entries G50.lam_ok G50.sums0) ?_
    refine Range.append (b := 2230)
      (GroupData.range_solvesK fits entries G51.lam_ok G51.sums0) ?_
    refine Range.append (b := 2232)
      (GroupData.range_solvesK fits entries G52.lam_ok G52.sums0) ?_
    refine Range.append (b := 2234)
      (GroupData.range_solvesK fits entries G55.lam_ok G55.sums0) ?_
    refine Range.append (b := 2235)
      (GroupData.range_solvesK fits entries G60.lam_ok G60.sums0) ?_
    refine Range.append (b := 2236)
      (GroupData.range_solvesK fits entries G64.lam_ok G64.sums0) ?_
    refine Range.append (b := 2237)
      (GroupData.range_solvesK fits entries G67.lam_ok G67.sums0) ?_
    exact GroupData.range_nil 2237
  refine Range.append (b := 2245) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel4 ?_) ?_
  · refine Range.append (b := 2238)
      (GroupData.range_solvesK fits entries G77.lam_ok G77.sums2) ?_
    refine Range.append (b := 2240)
      (GroupData.range_solvesK fits entries G82.lam_ok G82.sums0) ?_
    refine Range.append (b := 2243)
      (GroupData.range_solvesK fits entries G83.lam_ok G83.sums0) ?_
    refine Range.append (b := 2244)
      (GroupData.range_solvesK fits entries G92.lam_ok G92.sums0) ?_
    refine Range.append (b := 2245)
      (GroupData.range_solvesK fits entries G99.lam_ok G99.sums0) ?_
    exact GroupData.range_nil 2245
  refine Range.append (b := 3091) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel5 ?_) ?_
  · refine Range.append (b := 2273)
      (GroupData.range_solvesK fits entries G0.lam_ok G0.sums1) ?_
    refine Range.append (b := 2328)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums2) ?_
    refine Range.append (b := 2367)
      (GroupData.range_solvesK fits entries G2.lam_ok G2.sums2) ?_
    refine Range.append (b := 2394)
      (GroupData.range_solvesK fits entries G3.lam_ok G3.sums2) ?_
    refine Range.append (b := 2432)
      (GroupData.range_solvesK fits entries G4.lam_ok G4.sums2) ?_
    refine Range.append (b := 2459)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums2) ?_
    refine Range.append (b := 2523)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums2) ?_
    refine Range.append (b := 2547)
      (GroupData.range_solvesK fits entries G7.lam_ok G7.sums2) ?_
    refine Range.append (b := 2606)
      (GroupData.range_solvesK fits entries G8.lam_ok G8.sums2) ?_
    refine Range.append (b := 2640)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums2) ?_
    refine Range.append (b := 2712)
      (GroupData.range_solvesK fits entries G10.lam_ok G10.sums2) ?_
    refine Range.append (b := 2749)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums2) ?_
    refine Range.append (b := 2765)
      (GroupData.range_solvesK fits entries G12.lam_ok G12.sums2) ?_
    refine Range.append (b := 2806)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums2) ?_
    refine Range.append (b := 2828)
      (GroupData.range_solvesK fits entries G14.lam_ok G14.sums2) ?_
    refine Range.append (b := 2849)
      (GroupData.range_solvesK fits entries G15.lam_ok G15.sums2) ?_
    refine Range.append (b := 2867)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums2) ?_
    refine Range.append (b := 2885)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums2) ?_
    refine Range.append (b := 2901)
      (GroupData.range_solvesK fits entries G18.lam_ok G18.sums2) ?_
    refine Range.append (b := 2919)
      (GroupData.range_solvesK fits entries G19.lam_ok G19.sums2) ?_
    refine Range.append (b := 2929)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums2) ?_
    refine Range.append (b := 2945)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums2) ?_
    refine Range.append (b := 2950)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums2) ?_
    refine Range.append (b := 2953)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums2) ?_
    refine Range.append (b := 2964)
      (GroupData.range_solvesK fits entries G24.lam_ok G24.sums1) ?_
    refine Range.append (b := 2972)
      (GroupData.range_solvesK fits entries G25.lam_ok G25.sums2) ?_
    refine Range.append (b := 2973)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums2) ?_
    refine Range.append (b := 2976)
      (GroupData.range_solvesK fits entries G27.lam_ok G27.sums1) ?_
    refine Range.append (b := 2986)
      (GroupData.range_solvesK fits entries G28.lam_ok G28.sums2) ?_
    refine Range.append (b := 2991)
      (GroupData.range_solvesK fits entries G29.lam_ok G29.sums2) ?_
    refine Range.append (b := 2997)
      (GroupData.range_solvesK fits entries G30.lam_ok G30.sums2) ?_
    refine Range.append (b := 3000)
      (GroupData.range_solvesK fits entries G31.lam_ok G31.sums2) ?_
    refine Range.append (b := 3016)
      (GroupData.range_solvesK fits entries G32.lam_ok G32.sums2) ?_
    refine Range.append (b := 3019)
      (GroupData.range_solvesK fits entries G33.lam_ok G33.sums2) ?_
    refine Range.append (b := 3020)
      (GroupData.range_solvesK fits entries G34.lam_ok G34.sums2) ?_
    refine Range.append (b := 3026)
      (GroupData.range_solvesK fits entries G35.lam_ok G35.sums2) ?_
    refine Range.append (b := 3029)
      (GroupData.range_solvesK fits entries G36.lam_ok G36.sums2) ?_
    refine Range.append (b := 3034)
      (GroupData.range_solvesK fits entries G37.lam_ok G37.sums1) ?_
    refine Range.append (b := 3043)
      (GroupData.range_solvesK fits entries G38.lam_ok G38.sums1) ?_
    refine Range.append (b := 3045)
      (GroupData.range_solvesK fits entries G39.lam_ok G39.sums2) ?_
    refine Range.append (b := 3050)
      (GroupData.range_solvesK fits entries G40.lam_ok G40.sums2) ?_
    refine Range.append (b := 3051)
      (GroupData.range_solvesK fits entries G42.lam_ok G42.sums1) ?_
    refine Range.append (b := 3059)
      (GroupData.range_solvesK fits entries G43.lam_ok G43.sums2) ?_
    refine Range.append (b := 3061)
      (GroupData.range_solvesK fits entries G44.lam_ok G44.sums2) ?_
    refine Range.append (b := 3067)
      (GroupData.range_solvesK fits entries G45.lam_ok G45.sums2) ?_
    refine Range.append (b := 3074)
      (GroupData.range_solvesK fits entries G46.lam_ok G46.sums0) ?_
    refine Range.append (b := 3075)
      (GroupData.range_solvesK fits entries G48.lam_ok G48.sums2) ?_
    refine Range.append (b := 3079)
      (GroupData.range_solvesK fits entries G50.lam_ok G50.sums1) ?_
    refine Range.append (b := 3084)
      (GroupData.range_solvesK fits entries G51.lam_ok G51.sums1) ?_
    refine Range.append (b := 3086)
      (GroupData.range_solvesK fits entries G53.lam_ok G53.sums0) ?_
    refine Range.append (b := 3087)
      (GroupData.range_solvesK fits entries G54.lam_ok G54.sums0) ?_
    refine Range.append (b := 3089)
      (GroupData.range_solvesK fits entries G57.lam_ok G57.sums0) ?_
    refine Range.append (b := 3090)
      (GroupData.range_solvesK fits entries G59.lam_ok G59.sums0) ?_
    refine Range.append (b := 3091)
      (GroupData.range_solvesK fits entries G68.lam_ok G68.sums0) ?_
    exact GroupData.range_nil 3091
  refine Range.append (b := 3130) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel6 ?_) ?_
  · refine Range.append (b := 3112)
      (GroupData.range_solvesK fits entries G77.lam_ok G77.sums3) ?_
    refine Range.append (b := 3117)
      (GroupData.range_solvesK fits entries G82.lam_ok G82.sums1) ?_
    refine Range.append (b := 3118)
      (GroupData.range_solvesK fits entries G85.lam_ok G85.sums0) ?_
    refine Range.append (b := 3124)
      (GroupData.range_solvesK fits entries G86.lam_ok G86.sums0) ?_
    refine Range.append (b := 3125)
      (GroupData.range_solvesK fits entries G89.lam_ok G89.sums0) ?_
    refine Range.append (b := 3127)
      (GroupData.range_solvesK fits entries G91.lam_ok G91.sums0) ?_
    refine Range.append (b := 3130)
      (GroupData.range_solvesK fits entries G93.lam_ok G93.sums0) ?_
    exact GroupData.range_nil 3130
  refine Range.append (b := 3148) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel7 ?_) ?_
  · refine Range.append (b := 3132)
      (GroupData.range_solvesK fits entries G77.lam_ok G77.sums4) ?_
    refine Range.append (b := 3135)
      (GroupData.range_solvesK fits entries G83.lam_ok G83.sums1) ?_
    refine Range.append (b := 3136)
      (GroupData.range_solvesK fits entries G85.lam_ok G85.sums1) ?_
    refine Range.append (b := 3137)
      (GroupData.range_solvesK fits entries G86.lam_ok G86.sums1) ?_
    refine Range.append (b := 3138)
      (GroupData.range_solvesK fits entries G87.lam_ok G87.sums0) ?_
    refine Range.append (b := 3139)
      (GroupData.range_solvesK fits entries G89.lam_ok G89.sums1) ?_
    refine Range.append (b := 3141)
      (GroupData.range_solvesK fits entries G91.lam_ok G91.sums1) ?_
    refine Range.append (b := 3143)
      (GroupData.range_solvesK fits entries G94.lam_ok G94.sums0) ?_
    refine Range.append (b := 3144)
      (GroupData.range_solvesK fits entries G97.lam_ok G97.sums0) ?_
    refine Range.append (b := 3145)
      (GroupData.range_solvesK fits entries G99.lam_ok G99.sums1) ?_
    refine Range.append (b := 3146)
      (GroupData.range_solvesK fits entries G100.lam_ok G100.sums0) ?_
    refine Range.append (b := 3147)
      (GroupData.range_solvesK fits entries G101.lam_ok G101.sums0) ?_
    refine Range.append (b := 3148)
      (GroupData.range_solvesK fits entries G102.lam_ok G102.sums0) ?_
    exact GroupData.range_nil 3148
  refine Range.append (b := 3151) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel8 ?_) ?_
  · refine Range.append (b := 3151)
      (GroupData.range_solvesK fits entries G96.lam_ok G96.sums0) ?_
    exact GroupData.range_nil 3151
  refine Range.append (b := 3224) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel9 ?_) ?_
  · refine Range.append (b := 3154)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums3) ?_
    refine Range.append (b := 3158)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums3) ?_
    refine Range.append (b := 3160)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums3) ?_
    refine Range.append (b := 3165)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums3) ?_
    refine Range.append (b := 3168)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums3) ?_
    refine Range.append (b := 3169)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums3) ?_
    refine Range.append (b := 3171)
      (GroupData.range_solvesK fits entries G14.lam_ok G14.sums3) ?_
    refine Range.append (b := 3173)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums3) ?_
    refine Range.append (b := 3178)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums3) ?_
    refine Range.append (b := 3179)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums3) ?_
    refine Range.append (b := 3186)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums3) ?_
    refine Range.append (b := 3192)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums3) ?_
    refine Range.append (b := 3194)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums3) ?_
    refine Range.append (b := 3195)
      (GroupData.range_solvesK fits entries G31.lam_ok G31.sums3) ?_
    refine Range.append (b := 3201)
      (GroupData.range_solvesK fits entries G32.lam_ok G32.sums3) ?_
    refine Range.append (b := 3215)
      (GroupData.range_solvesK fits entries G33.lam_ok G33.sums3) ?_
    refine Range.append (b := 3217)
      (GroupData.range_solvesK fits entries G39.lam_ok G39.sums3) ?_
    refine Range.append (b := 3221)
      (GroupData.range_solvesK fits entries G47.lam_ok G47.sums0) ?_
    refine Range.append (b := 3222)
      (GroupData.range_solvesK fits entries G49.lam_ok G49.sums0) ?_
    refine Range.append (b := 3223)
      (GroupData.range_solvesK fits entries G69.lam_ok G69.sums0) ?_
    refine Range.append (b := 3224)
      (GroupData.range_solvesK fits entries G70.lam_ok G70.sums0) ?_
    exact GroupData.range_nil 3224
  refine Range.append (b := 3232) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel10 ?_) ?_
  · refine Range.append (b := 3226)
      (GroupData.range_solvesK fits entries G82.lam_ok G82.sums2) ?_
    refine Range.append (b := 3227)
      (GroupData.range_solvesK fits entries G85.lam_ok G85.sums2) ?_
    refine Range.append (b := 3228)
      (GroupData.range_solvesK fits entries G90.lam_ok G90.sums0) ?_
    refine Range.append (b := 3232)
      (GroupData.range_solvesK fits entries G92.lam_ok G92.sums1) ?_
    exact GroupData.range_nil 3232
  refine Range.append (b := 3236) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel11 ?_) ?_
  · refine Range.append (b := 3233)
      (GroupData.range_solvesK fits entries G76.lam_ok G76.sums0) ?_
    refine Range.append (b := 3234)
      (GroupData.range_solvesK fits entries G84.lam_ok G84.sums0) ?_
    refine Range.append (b := 3235)
      (GroupData.range_solvesK fits entries G88.lam_ok G88.sums0) ?_
    refine Range.append (b := 3236)
      (GroupData.range_solvesK fits entries G96.lam_ok G96.sums1) ?_
    exact GroupData.range_nil 3236
  refine Range.append (b := 3238) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel12 ?_) ?_
  · refine Range.append (b := 3237)
      (GroupData.range_solvesK fits entries G78.lam_ok G78.sums0) ?_
    refine Range.append (b := 3238)
      (GroupData.range_solvesK fits entries G101.lam_ok G101.sums1) ?_
    exact GroupData.range_nil 3238
  refine Range.append (b := 3243) (GroupData.range_sel (δ := A5.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel13 ?_) ?_
  · refine Range.append (b := 3239)
      (GroupData.range_solvesK fits entries G79.lam_ok G79.sums0) ?_
    refine Range.append (b := 3240)
      (GroupData.range_solvesK fits entries G80.lam_ok G80.sums0) ?_
    refine Range.append (b := 3242)
      (GroupData.range_solvesK fits entries G84.lam_ok G84.sums1) ?_
    refine Range.append (b := 3243)
      (GroupData.range_solvesK fits entries G85.lam_ok G85.sums3) ?_
    exact GroupData.range_nil 3243
  refine Range.append (b := 3377) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel14 ?_) ?_
  · refine Range.append (b := 3245)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums4) ?_
    refine Range.append (b := 3246)
      (GroupData.range_solvesK fits entries G2.lam_ok G2.sums3) ?_
    refine Range.append (b := 3249)
      (GroupData.range_solvesK fits entries G3.lam_ok G3.sums3) ?_
    refine Range.append (b := 3250)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums4) ?_
    refine Range.append (b := 3256)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums4) ?_
    refine Range.append (b := 3258)
      (GroupData.range_solvesK fits entries G7.lam_ok G7.sums3) ?_
    refine Range.append (b := 3263)
      (GroupData.range_solvesK fits entries G8.lam_ok G8.sums3) ?_
    refine Range.append (b := 3272)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums4) ?_
    refine Range.append (b := 3274)
      (GroupData.range_solvesK fits entries G10.lam_ok G10.sums3) ?_
    refine Range.append (b := 3284)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums4) ?_
    refine Range.append (b := 3286)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums4) ?_
    refine Range.append (b := 3289)
      (GroupData.range_solvesK fits entries G15.lam_ok G15.sums3) ?_
    refine Range.append (b := 3293)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums4) ?_
    refine Range.append (b := 3296)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums4) ?_
    refine Range.append (b := 3298)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums4) ?_
    refine Range.append (b := 3301)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums4) ?_
    refine Range.append (b := 3304)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums3) ?_
    refine Range.append (b := 3312)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums4) ?_
    refine Range.append (b := 3318)
      (GroupData.range_solvesK fits entries G24.lam_ok G24.sums2) ?_
    refine Range.append (b := 3335)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums4) ?_
    refine Range.append (b := 3338)
      (GroupData.range_solvesK fits entries G27.lam_ok G27.sums2) ?_
    refine Range.append (b := 3339)
      (GroupData.range_solvesK fits entries G29.lam_ok G29.sums3) ?_
    refine Range.append (b := 3340)
      (GroupData.range_solvesK fits entries G31.lam_ok G31.sums4) ?_
    refine Range.append (b := 3342)
      (GroupData.range_solvesK fits entries G32.lam_ok G32.sums4) ?_
    refine Range.append (b := 3347)
      (GroupData.range_solvesK fits entries G34.lam_ok G34.sums3) ?_
    refine Range.append (b := 3350)
      (GroupData.range_solvesK fits entries G36.lam_ok G36.sums3) ?_
    refine Range.append (b := 3352)
      (GroupData.range_solvesK fits entries G38.lam_ok G38.sums2) ?_
    refine Range.append (b := 3361)
      (GroupData.range_solvesK fits entries G39.lam_ok G39.sums4) ?_
    refine Range.append (b := 3362)
      (GroupData.range_solvesK fits entries G41.lam_ok G41.sums1) ?_
    refine Range.append (b := 3367)
      (GroupData.range_solvesK fits entries G47.lam_ok G47.sums1) ?_
    refine Range.append (b := 3373)
      (GroupData.range_solvesK fits entries G49.lam_ok G49.sums1) ?_
    refine Range.append (b := 3375)
      (GroupData.range_solvesK fits entries G65.lam_ok G65.sums0) ?_
    refine Range.append (b := 3376)
      (GroupData.range_solvesK fits entries G71.lam_ok G71.sums0) ?_
    refine Range.append (b := 3377)
      (GroupData.range_solvesK fits entries G72.lam_ok G72.sums0) ?_
    exact GroupData.range_nil 3377
  refine Range.append (b := 3388) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel15 ?_) ?_
  · refine Range.append (b := 3379)
      (GroupData.range_solvesK fits entries G82.lam_ok G82.sums3) ?_
    refine Range.append (b := 3381)
      (GroupData.range_solvesK fits entries G83.lam_ok G83.sums2) ?_
    refine Range.append (b := 3382)
      (GroupData.range_solvesK fits entries G90.lam_ok G90.sums1) ?_
    refine Range.append (b := 3383)
      (GroupData.range_solvesK fits entries G91.lam_ok G91.sums2) ?_
    refine Range.append (b := 3384)
      (GroupData.range_solvesK fits entries G93.lam_ok G93.sums1) ?_
    refine Range.append (b := 3386)
      (GroupData.range_solvesK fits entries G94.lam_ok G94.sums1) ?_
    refine Range.append (b := 3388)
      (GroupData.range_solvesK fits entries G98.lam_ok G98.sums0) ?_
    exact GroupData.range_nil 3388
  refine Range.append (b := 3389) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel16 ?_) ?_
  · refine Range.append (b := 3389)
      (GroupData.range_solvesK fits entries G95.lam_ok G95.sums0) ?_
    exact GroupData.range_nil 3389
  refine Range.append (b := 3390) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel17 ?_) ?_
  · refine Range.append (b := 3390)
      (GroupData.range_solvesK fits entries G97.lam_ok G97.sums1) ?_
    exact GroupData.range_nil 3390
  refine Range.append (b := 3391) (GroupData.range_sel (δ := A7.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel18 ?_) ?_
  · refine Range.append (b := 3391)
      (GroupData.range_solvesK fits entries G90.lam_ok G90.sums2) ?_
    exact GroupData.range_nil 3391
  refine Range.append (b := 3448) (GroupData.range_sel (δ := A8.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel19 ?_) ?_
  · refine Range.append (b := 3392)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums5) ?_
    refine Range.append (b := 3395)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums5) ?_
    refine Range.append (b := 3402)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums5) ?_
    refine Range.append (b := 3403)
      (GroupData.range_solvesK fits entries G7.lam_ok G7.sums4) ?_
    refine Range.append (b := 3409)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums5) ?_
    refine Range.append (b := 3410)
      (GroupData.range_solvesK fits entries G10.lam_ok G10.sums4) ?_
    refine Range.append (b := 3411)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums5) ?_
    refine Range.append (b := 3412)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums5) ?_
    refine Range.append (b := 3413)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums5) ?_
    refine Range.append (b := 3415)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums4) ?_
    refine Range.append (b := 3419)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums5) ?_
    refine Range.append (b := 3420)
      (GroupData.range_solvesK fits entries G24.lam_ok G24.sums3) ?_
    refine Range.append (b := 3429)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums5) ?_
    refine Range.append (b := 3430)
      (GroupData.range_solvesK fits entries G27.lam_ok G27.sums3) ?_
    refine Range.append (b := 3433)
      (GroupData.range_solvesK fits entries G34.lam_ok G34.sums4) ?_
    refine Range.append (b := 3434)
      (GroupData.range_solvesK fits entries G39.lam_ok G39.sums5) ?_
    refine Range.append (b := 3436)
      (GroupData.range_solvesK fits entries G40.lam_ok G40.sums3) ?_
    refine Range.append (b := 3439)
      (GroupData.range_solvesK fits entries G46.lam_ok G46.sums1) ?_
    refine Range.append (b := 3441)
      (GroupData.range_solvesK fits entries G47.lam_ok G47.sums2) ?_
    refine Range.append (b := 3446)
      (GroupData.range_solvesK fits entries G49.lam_ok G49.sums2) ?_
    refine Range.append (b := 3447)
      (GroupData.range_solvesK fits entries G73.lam_ok G73.sums0) ?_
    refine Range.append (b := 3448)
      (GroupData.range_solvesK fits entries G74.lam_ok G74.sums0) ?_
    exact GroupData.range_nil 3448
  refine Range.append (b := 3451) (GroupData.range_sel (δ := A8.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel20 ?_) ?_
  · refine Range.append (b := 3450)
      (GroupData.range_solvesK fits entries G92.lam_ok G92.sums2) ?_
    refine Range.append (b := 3451)
      (GroupData.range_solvesK fits entries G93.lam_ok G93.sums2) ?_
    exact GroupData.range_nil 3451
  refine Range.append (b := 3502) (GroupData.range_sel (δ := C.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel21 ?_) ?_
  · refine Range.append (b := 3453)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums6) ?_
    refine Range.append (b := 3455)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums6) ?_
    refine Range.append (b := 3457)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums6) ?_
    refine Range.append (b := 3460)
      (GroupData.range_solvesK fits entries G8.lam_ok G8.sums4) ?_
    refine Range.append (b := 3463)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums6) ?_
    refine Range.append (b := 3473)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums5) ?_
    refine Range.append (b := 3474)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums6) ?_
    refine Range.append (b := 3475)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums6) ?_
    refine Range.append (b := 3477)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums5) ?_
    refine Range.append (b := 3478)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums5) ?_
    refine Range.append (b := 3480)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums6) ?_
    refine Range.append (b := 3483)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums5) ?_
    refine Range.append (b := 3485)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums6) ?_
    refine Range.append (b := 3493)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums6) ?_
    refine Range.append (b := 3495)
      (GroupData.range_solvesK fits entries G33.lam_ok G33.sums4) ?_
    refine Range.append (b := 3497)
      (GroupData.range_solvesK fits entries G36.lam_ok G36.sums4) ?_
    refine Range.append (b := 3501)
      (GroupData.range_solvesK fits entries G49.lam_ok G49.sums3) ?_
    refine Range.append (b := 3502)
      (GroupData.range_solvesK fits entries G75.lam_ok G75.sums0) ?_
    exact GroupData.range_nil 3502
  refine Range.append (b := 3503) (GroupData.range_sel (δ := CB.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel22 ?_) ?_
  · refine Range.append (b := 3503)
      (GroupData.range_solvesK fits entries G81.lam_ok G81.sums0) ?_
    exact GroupData.range_nil 3503
  exact GroupData.range_nil 3503

/-- The rows of the matrix are those of the relations. -/
theorem matrix_rows : ∀ i < S.m, ∃ c n,
    S.rowOkK 13 31 c n (F.sel i) i (F.rel i) (F.r i) = true := by
  refine Range.all ?_
  refine Range.append (b := 1863) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel0 ?_) ?_
  · refine Range.append (b := 200)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok0 i h1 h2⟩) ?_
    refine Range.append (b := 400)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok1 i h1 h2⟩) ?_
    refine Range.append (b := 600)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok2 i h1 h2⟩) ?_
    refine Range.append (b := 800)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok3 i h1 h2⟩) ?_
    refine Range.append (b := 1000)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok4 i h1 h2⟩) ?_
    refine Range.append (b := 1200)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok5 i h1 h2⟩) ?_
    refine Range.append (b := 1400)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok6 i h1 h2⟩) ?_
    refine Range.append (b := 1600)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok7 i h1 h2⟩) ?_
    refine Range.append (b := 1800)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok8 i h1 h2⟩) ?_
    refine Range.append (b := 1863)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok9 i h1 h2⟩) ?_
    exact GroupData.range_nil 1863
  refine Range.append (b := 1864) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel1 ?_) ?_
  · refine Range.append (b := 1864)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok10 i h1 h2⟩) ?_
    exact GroupData.range_nil 1864
  refine Range.append (b := 1865) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel2 ?_) ?_
  · refine Range.append (b := 1865)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok11 i h1 h2⟩) ?_
    exact GroupData.range_nil 1865
  refine Range.append (b := 2237) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel3 ?_) ?_
  · refine Range.append (b := 2065)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok12 i h1 h2⟩) ?_
    refine Range.append (b := 2237)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok13 i h1 h2⟩) ?_
    exact GroupData.range_nil 2237
  refine Range.append (b := 2245) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel4 ?_) ?_
  · refine Range.append (b := 2245)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok14 i h1 h2⟩) ?_
    exact GroupData.range_nil 2245
  refine Range.append (b := 3091) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel5 ?_) ?_
  · refine Range.append (b := 2445)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok15 i h1 h2⟩) ?_
    refine Range.append (b := 2645)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok16 i h1 h2⟩) ?_
    refine Range.append (b := 2845)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok17 i h1 h2⟩) ?_
    refine Range.append (b := 3045)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok18 i h1 h2⟩) ?_
    refine Range.append (b := 3091)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok19 i h1 h2⟩) ?_
    exact GroupData.range_nil 3091
  refine Range.append (b := 3130) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel6 ?_) ?_
  · refine Range.append (b := 3130)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok20 i h1 h2⟩) ?_
    exact GroupData.range_nil 3130
  refine Range.append (b := 3148) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel7 ?_) ?_
  · refine Range.append (b := 3148)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok21 i h1 h2⟩) ?_
    exact GroupData.range_nil 3148
  refine Range.append (b := 3151) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel8 ?_) ?_
  · refine Range.append (b := 3151)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok22 i h1 h2⟩) ?_
    exact GroupData.range_nil 3151
  refine Range.append (b := 3224) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel9 ?_) ?_
  · refine Range.append (b := 3224)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok23 i h1 h2⟩) ?_
    exact GroupData.range_nil 3224
  refine Range.append (b := 3232) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel10 ?_) ?_
  · refine Range.append (b := 3232)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok24 i h1 h2⟩) ?_
    exact GroupData.range_nil 3232
  refine Range.append (b := 3236) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel11 ?_) ?_
  · refine Range.append (b := 3236)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok25 i h1 h2⟩) ?_
    exact GroupData.range_nil 3236
  refine Range.append (b := 3238) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel12 ?_) ?_
  · refine Range.append (b := 3238)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok26 i h1 h2⟩) ?_
    exact GroupData.range_nil 3238
  refine Range.append (b := 3243) (GroupData.range_sel (δ := A5.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel13 ?_) ?_
  · refine Range.append (b := 3243)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok27 i h1 h2⟩) ?_
    exact GroupData.range_nil 3243
  refine Range.append (b := 3377) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel14 ?_) ?_
  · refine Range.append (b := 3377)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok28 i h1 h2⟩) ?_
    exact GroupData.range_nil 3377
  refine Range.append (b := 3388) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel15 ?_) ?_
  · refine Range.append (b := 3388)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok29 i h1 h2⟩) ?_
    exact GroupData.range_nil 3388
  refine Range.append (b := 3389) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel16 ?_) ?_
  · refine Range.append (b := 3389)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok30 i h1 h2⟩) ?_
    exact GroupData.range_nil 3389
  refine Range.append (b := 3390) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel17 ?_) ?_
  · refine Range.append (b := 3390)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok31 i h1 h2⟩) ?_
    exact GroupData.range_nil 3390
  refine Range.append (b := 3391) (GroupData.range_sel (δ := A7.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel18 ?_) ?_
  · refine Range.append (b := 3391)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok32 i h1 h2⟩) ?_
    exact GroupData.range_nil 3391
  refine Range.append (b := 3448) (GroupData.range_sel (δ := A8.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel19 ?_) ?_
  · refine Range.append (b := 3448)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok33 i h1 h2⟩) ?_
    exact GroupData.range_nil 3448
  refine Range.append (b := 3451) (GroupData.range_sel (δ := A8.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel20 ?_) ?_
  · refine Range.append (b := 3451)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok34 i h1 h2⟩) ?_
    exact GroupData.range_nil 3451
  refine Range.append (b := 3502) (GroupData.range_sel (δ := C.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel21 ?_) ?_
  · refine Range.append (b := 3502)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok35 i h1 h2⟩) ?_
    exact GroupData.range_nil 3502
  refine Range.append (b := 3503) (GroupData.range_sel (δ := CB.col)
    (p := fun δ i => ∃ c n, S.rowOkK 13 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel22 ?_) ?_
  · refine Range.append (b := 3503)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok36 i h1 h2⟩) ?_
    exact GroupData.range_nil 3503
  exact GroupData.range_nil 3503

/-- **All conditions of the solution are true.** -/
theorem solution_ok : (S.sysOf F.sel F.rel).Ok :=
  GroupData.sysOf_ok fits entries relations_solved matrix_rows F.unit

end QED.FourLoop.LoopC.NumC.Solved
