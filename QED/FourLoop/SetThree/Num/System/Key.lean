/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Statement

/-!
# The closed system of group III: the masters

There are 91 masters. Most of them are values of single labels of `prob`, up to a sign or a power
of `2`. Seven are combinations of labels of the sector 25 whose poles at `d = 4` cancel (`special`).

A label of the sector 25 is a one-loop integral with a massive photon and an electron times a
two-loop integral with massless photons. In the one-loop part, `J(a,b)` has the photon to the power
`a` and the electron to the power `b`. In the two-loop part, `S₀` is the integral with two photons
and one electron, `S₃` the one with the three electrons to the powers 2, 2, 1, and the product of
two tadpoles of the electron takes the place of the constant. `R₀` is the rational function
`-16 (1 + 2 t) / (t ^ 2 (1 + t) (4 + 3 t) (2 + 3 t))` of `t = d - 4`.
-/

@[expose] public section


namespace QED.FourLoop.SetThree.Num.System

noncomputable section

/-- **The masters that are no single labels.** -/
def special : Fin 7 → Comb := ![
  -- `L = (T J(3,0) - J(0,3)) / (2 (d - 4))`, with the tadpole of a line of squared mass `T`.
  [(fun d T => 2 * T / (d - 4), 1745525237353),
    (fun d _ => -2 / (d - 4), 1745525249638)],
  -- `w = (S₀ / R₀ - 1) / (d - 4) ^ 2`.
  [(fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (8 * (1 + 2 * (d - 4))),
      1745475770230),
    (fun d _ => -8 / (d - 4) ^ 2, 1745525249638)],
  -- The product of `w` and `L`.
  [(fun d T => -(T * (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (32 * (1 +
      2 * (d - 4)) * (d - 4)), 1745475757945),
    (fun d _ => (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4)) / (32 * (1 +
      2 * (d - 4)) * (d - 4)), 1745475770230),
    (fun d T => -2 * T / (d - 4) ^ 3, 1745525237353),
    (fun d _ => 2 / (d - 4) ^ 3, 1745525249638)],
  -- The product of `w` and `J(1,2) / 2`.
  [(fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (32 * (1 + 2 * (d - 4))),
      1745475766135),
    (fun d _ => -2 / (d - 4) ^ 2, 1745525245543)],
  -- `s = -S₃ / (d - 4) + w / (2 (d - 4))`.
  [(fun d _ => -2 / (d - 4), 1745493726822),
    (fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (16 * (1 +
      2 * (d - 4)) * (d - 4)), 1745475770230),
    (fun d _ => -4 / (d - 4) ^ 3, 1745525249638)],
  -- The product of `s` and `L`.
  [(fun d T => -T / (2 * (d - 4) ^ 2), 1745493714537),
    (fun d _ => 1 / (2 * (d - 4) ^ 2), 1745493726822),
    (fun d T => -(T * (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (64 * (1 +
      2 * (d - 4)) * (d - 4) ^ 2), 1745475757945),
    (fun d _ => (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4)) / (64 * (1 +
      2 * (d - 4)) * (d - 4) ^ 2), 1745475770230),
    (fun d T => -T / (d - 4) ^ 4, 1745525237353),
    (fun d _ => 1 / (d - 4) ^ 4, 1745525249638)],
  -- The product of `s` and `J(1,2) / 2`.
  [(fun d _ => -1 / (2 * (d - 4)), 1745493722727),
    (fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (64 * (1 +
      2 * (d - 4)) * (d - 4)), 1745475766135),
    (fun d _ => -1 / (d - 4) ^ 3, 1745525245543)]]

/-- **The masters**, in the order of the matrices. -/
def keyList : List Comb := [
  [(fun _ _ => 8, 1745525249638)],
  special 0,
  [(fun _ _ => 2, 1745525245543)],
  special 1,
  special 2,
  special 4,
  special 5,
  special 3,
  special 6,
  [(fun _ _ => -2, 1814213072518)],
  [(fun _ _ => -2, 1814213138038)],
  [(fun _ _ => -2, 1814196295558)],
  [(fun _ _ => -1, 28058351206)],
  [(fun _ _ => -1, 96240961382)],
  [(fun _ _ => -1, 28058347111)],
  [(fun _ _ => -1, 28058281576)],
  [(fun _ _ => 1, 28326782567)],
  [(fun _ _ => -1, 28042622566)],
  [(fun _ _ => -1, 96761050742)],
  [(fun _ _ => -1, 96240957302)],
  [(fun _ _ => -1, 28058285671)],
  [(fun _ _ => -1, 27521480551)],
  [(fun _ _ => -1, 96240953207)],
  [(fun _ _ => -1, 27521476471)],
  [(fun _ _ => -1, 440342636152)],
  [(fun _ _ => -1, 27521410936)],
  [(fun _ _ => 1, 96257734518)],
  [(fun _ _ => 1, 28326721127)],
  [(fun _ _ => 1, 96257730423)],
  [(fun _ _ => 1, 27521542007)],
  [(fun _ _ => 1, 96240953223)],
  [(fun _ _ => 1, 440611071608)],
  [(fun _ _ => -1, 28042557031)],
  [(fun _ _ => -1, 27789850471)],
  [(fun _ _ => -1, 96509327207)],
  [(fun _ _ => -1, 27773134711)],
  [(fun _ _ => -1, 27521415031)],
  [(fun _ _ => -1, 96240891767)],
  [(fun _ _ => -1, 27773069176)],
  [(fun _ _ => 1, 96762099318)],
  [(fun _ _ => 1, 28310992487)],
  [(fun _ _ => 1, 28059334247)],
  [(fun _ _ => 1, 28043605607)],
  [(fun _ _ => 1, 27806627687)],
  [(fun _ _ => 1, 27789911927)],
  [(fun _ _ => 1, 27538192247)],
  [(fun _ _ => 1, 27521480567)],
  [(fun _ _ => 1, 27521419127)],
  [(fun _ _ => -1, 96492550007)],
  [(fun _ _ => -1, 440091965302)],
  [(fun _ _ => -1, 439839324022)],
  [(fun _ _ => -1, 439823595382)],
  [(fun _ _ => -1, 440359413367)],
  [(fun _ _ => -1, 440107755127)],
  [(fun _ _ => -1, 440091043447)],
  [(fun _ _ => -1, 440342640247)],
  [(fun _ _ => -1, 439839319927)],
  [(fun _ _ => -1, 439823591287)],
  [(fun _ _ => -1, 439822608247)],
  [(fun _ _ => -1, 440075188087)],
  [(fun _ _ => 1, 440108742518)],
  [(fun _ _ => 1, 440093013878)],
  [(fun _ _ => -1, 440090916727)],
  [(fun _ _ => -1, 439822546807)],
  [(fun _ _ => 1, 440107693943)],
  [(fun _ _ => 1, 440091965303)],
  [(fun _ _ => 1, 439839324023)],
  [(fun _ _ => 1, 439823595383)],
  [(fun _ _ => 1, 439822612343)],
  [(fun _ _ => 1, 439822550903)],
  [(fun _ _ => 1, 439822546808)],
  [(fun _ _ => 1, 440090982263)],
  [(fun _ _ => -1, 440107759479)],
  [(fun _ _ => -1, 440092030839)],
  [(fun _ _ => -1, 509078894198)],
  [(fun _ _ => -1, 508811507318)],
  [(fun _ _ => -1, 509062116983)],
  [(fun _ _ => -1, 508558796663)],
  [(fun _ _ => -1, 508543068023)],
  [(fun _ _ => -1, 508794664823)],
  [(fun _ _ => -1, 508542019463)],
  [(fun _ _ => -1, 508793616263)],
  [(fun _ _ => 1, 508559845239)],
  [(fun _ _ => 1, 508810458999)],
  [(fun _ _ => -1, 508827236215)],
  [(fun _ _ => -1, 440107693944)],
  [(fun _ _ => -1, 96492550023)],
  [(fun _ _ => -1, 440090916728)],
  [(fun _ _ => 1, 440090982264)],
  [(fun _ _ => -1, 509062116999)],
  [(fun _ _ => 1, 508810459015)]]

/-- The master with the number `a`. -/
def key (a : Fin 91) : Comb := keyList.getD a []

theorem length_keyList : keyList.length = 91 := rfl

end

end QED.FourLoop.SetThree.Num.System

end
