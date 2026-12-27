/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Passage
public import QED.FourLoop.SetOneD.Num.Panel0
public import QED.FourLoop.SetOneD.Num.Panel1
public import QED.FourLoop.SetOneD.Num.Panel2
public import QED.FourLoop.SetOneD.Num.Panel3
public import QED.FourLoop.SetOneD.Num.Panel4
public import QED.FourLoop.SetOneD.Num.Panel5
public import QED.FourLoop.SetOneD.Num.Panel6
public import QED.FourLoop.SetOneD.Num.Panel7
public import QED.FourLoop.SetOneD.Num.Panel8
public import QED.FourLoop.SetOneD.Num.Panel9
public import QED.FourLoop.SetOneD.Num.Panel10

/-!
# The thirty functions from `y = 1/32` to `y = 255/256`

`passage`: values at `y = 1/32` with errors at most `2 ^ (-340)`, relative to the weights, give
the values at `y = 255/256` with errors at most `2 ^ (-249)`, relative to the weights. Each step
is one of the eleven panels, and between two panels the approximate functions are compared at the
common point. The numbers are written by a script and checked here by the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num
noncomputable section
open QED.Quadrature.Residual

variable {G : ℝ → Fin 30 → ℝ}

/-- **The panel** `[1/32, 1/16]`. -/
theorem step0 (hG : IsSol G) (h : Close G (1/32) Panel0.sol (-1) Panel0.wt
    1048576) :
    Close G (1/16) Panel0.sol 1 Panel0.wt 84993696 :=
  panel_step (c := 4) hG rfl rfl (by norm_num) (by norm_num) Panel0.size_test
    Panel0.side_test Panel0.residual_test Panel0.match_test Panel0.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next0 (h : Close G (1/16) Panel0.sol 1 Panel0.wt
    84993696) :
    Close G (1/16) Panel1.sol (-1) Panel1.wt 84993704 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[1/16, 1/8]`. -/
theorem step1 (hG : IsSol G) (h : Close G (1/16) Panel1.sol (-1) Panel1.wt
    84993704) :
    Close G (1/8) Panel1.sol 1 Panel1.wt 6884518400 :=
  panel_step (c := 4) hG rfl rfl (by norm_num) (by norm_num) Panel1.size_test
    Panel1.side_test Panel1.residual_test Panel1.match_test Panel1.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next1 (h : Close G (1/8) Panel1.sol 1 Panel1.wt
    6884518400) :
    Close G (1/8) Panel2.sol (-1) Panel2.wt 6884518912 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[1/8, 1/4]`. -/
theorem step2 (hG : IsSol G) (h : Close G (1/8) Panel2.sol (-1) Panel2.wt
    6884518912) :
    Close G (1/4) Panel2.sol 1 Panel2.wt 1672938258432 :=
  panel_step (c := 5) hG rfl rfl (by norm_num) (by norm_num) Panel2.size_test
    Panel2.side_test Panel2.residual_test Panel2.match_test Panel2.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next2 (h : Close G (1/4) Panel2.sol 1 Panel2.wt
    1672938258432) :
    Close G (1/4) Panel3.sol (-1) Panel3.wt 1672938389504 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[1/4, 1/2]`. -/
theorem step3 (hG : IsSol G) (h : Close G (1/4) Panel3.sol (-1) Panel3.wt
    1672938389504) :
    Close G (1/2) Panel3.sol 1 Panel3.wt 1219572204044288 :=
  panel_step (c := 6) hG rfl rfl (by norm_num) (by norm_num) Panel3.size_test
    Panel3.side_test Panel3.residual_test Panel3.match_test Panel3.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next3 (h : Close G (1/2) Panel3.sol 1 Panel3.wt
    1219572204044288) :
    Close G (1/2) Panel4.sol (-1) Panel4.wt 1219572338262016 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[1/2, 3/4]`. -/
theorem step4 (hG : IsSol G) (h : Close G (1/2) Panel4.sol (-1) Panel4.wt
    1219572338262016) :
    Close G (3/4) Panel4.sol 1 Panel4.wt 2667204927385763840 :=
  panel_step (c := 7) hG rfl rfl (by norm_num) (by norm_num) Panel4.size_test
    Panel4.side_test Panel4.residual_test Panel4.match_test Panel4.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next4 (h : Close G (3/4) Panel4.sol 1 Panel4.wt
    2667204927385763840) :
    Close G (3/4) Panel5.sol (-1) Panel5.wt 2667205202263670784 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[3/4, 7/8]`. -/
theorem step5 (hG : IsSol G) (h : Close G (3/4) Panel5.sol (-1) Panel5.wt
    2667205202263670784) :
    Close G (7/8) Panel5.sol 1 Panel5.wt 1944392688107727618048 :=
  panel_step (c := 6) hG rfl rfl (by norm_num) (by norm_num) Panel5.size_test
    Panel5.side_test Panel5.residual_test Panel5.match_test Panel5.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next5 (h : Close G (7/8) Panel5.sol 1 Panel5.wt
    1944392688107727618048) :
    Close G (7/8) Panel6.sol (-1) Panel6.wt 1944392828845215973376 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[7/8, 15/16]`. -/
theorem step6 (hG : IsSol G) (h : Close G (7/8) Panel6.sol (-1) Panel6.wt
    1944392828845215973376) :
    Close G (15/16) Panel6.sol 1 Panel6.wt 472487480771810548514816 :=
  panel_step (c := 5) hG rfl rfl (by norm_num) (by norm_num) Panel6.size_test
    Panel6.side_test Panel6.residual_test Panel6.match_test Panel6.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next6 (h : Close G (15/16) Panel6.sol 1 Panel6.wt
    472487480771810548514816) :
    Close G (15/16) Panel7.sol (-1) Panel7.wt 472487516800607567478784 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[15/16, 31/32]`. -/
theorem step7 (hG : IsSol G) (h : Close G (15/16) Panel7.sol (-1) Panel7.wt
    472487516800607567478784) :
    Close G (31/32) Panel7.sol 1 Panel7.wt 114814472022895988760903680 :=
  panel_step (c := 5) hG rfl rfl (by norm_num) (by norm_num) Panel7.size_test
    Panel7.side_test Panel7.residual_test Panel7.match_test Panel7.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next7 (h : Close G (31/32) Panel7.sol 1 Panel7.wt
    114814472022895988760903680) :
    Close G (31/32) Panel8.sol (-1) Panel8.wt 114814481246268025615679488 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[31/32, 63/64]`. -/
theorem step8 (hG : IsSol G) (h : Close G (31/32) Panel8.sol (-1) Panel8.wt
    114814481246268025615679488) :
    Close G (63/64) Panel8.sol 1 Panel8.wt 27899920630720212969034088448 :=
  panel_step (c := 5) hG rfl rfl (by norm_num) (by norm_num) Panel8.size_test
    Panel8.side_test Panel8.residual_test Panel8.match_test Panel8.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next8 (h : Close G (63/64) Panel8.sol 1 Panel8.wt
    27899920630720212969034088448) :
    Close G (63/64) Panel9.sol (-1) Panel9.wt 27899922991903454403856695296 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[63/64, 127/128]`. -/
theorem step9 (hG : IsSol G) (h : Close G (63/64) Panel9.sol (-1) Panel9.wt
    27899922991903454403856695296) :
    Close G (127/128) Panel9.sol 1 Panel9.wt 6779681383841052318964903837696 :=
  panel_step (c := 5) hG rfl rfl (by norm_num) (by norm_num) Panel9.size_test
    Panel9.side_test Panel9.residual_test Panel9.match_test Panel9.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

theorem next9 (h : Close G (127/128) Panel9.sol 1 Panel9.wt
    6779681383841052318964903837696) :
    Close G (127/128) Panel10.sol (-1) Panel10.wt 6779681988303962126279491190784 :=
  panel_next (η := 1) (x := 1) (y := 1) rfl (by decide +kernel) (by decide +kernel) h

/-- **The panel** `[127/128, 255/256]`. -/
theorem step10 (hG : IsSol G) (h : Close G (127/128) Panel10.sol (-1) Panel10.wt
    6779681988303962126279491190784) :
    Close G (255/256) Panel10.sol 1 Panel10.wt 1647462828938872012965969146150912 :=
  panel_step (c := 5) hG rfl rfl (by norm_num) (by norm_num) Panel10.size_test
    Panel10.side_test Panel10.residual_test Panel10.match_test Panel10.rate_test
    (by decide +kernel) (by norm_num) (by norm_num) h

/-- **The passage through the eleven panels.** -/
theorem passage (hG : IsSol G) (h : Close G (1 / 32) Panel0.sol (-1) Panel0.wt (2 ^ 20)) :
    Close G (255 / 256) Panel10.sol 1 Panel10.wt 1647462828938872012965969146150912 :=
  step10 hG (next9 (step9 hG (next8 (step8 hG (next7 (step7 hG (next6 (step6 hG (next5 (step5
    hG (next4 (step4 hG (next3 (step3 hG (next2 (step2 hG (next1 (step1 hG (next0 (step0 hG
    h))))))))))))))))))))

end
end QED.FourLoop.QuenchedLoop.Num
end
