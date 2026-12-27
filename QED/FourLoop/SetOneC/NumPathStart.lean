/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPathFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the two integrands in the functions of the first form

The text is written by a script.
-/

public section

open Real QED.Polylog QED.TwoLoop.UnitVPLink QED.Quadrature.ListPoly

namespace QED.FourLoop.DressedLoop.Num.Path

theorem startDen_eq (x : ℝ) : ev startDen x =
    -15552 * x ^ 4 * (x - 2) ^ 4 * (x - 1) := by
  simp only [startDen, ev_cons, ev_nil]
  push_cast
  ring

theorem start_0_0 {x k d : ℝ} (h : At startDen x k d) : (383 * k ^ 2 + 1096 * k - 1888) / (324 *
    k) * (1 - x) = (0 + x * (0 + x * (-1449984 + x * (7249920 + x * (-14383104 + x * (14032896 + x
    * (-5925120 + x * (-890112 + x * (2189568 + x * (-1023744 + x * (218064 + x * (-18384 + x *
    0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_1 {x k d : ℝ} (h : At startDen x k d) : -(1667 * k ^ 5 + 50876 * k ^ 4 + 367008 *
    k ^ 3 + 928736 * k ^ 2 + 405632 * k - 789504) / (1944 * k ^ 2 * (k + 4) ^ 2) * (1 - x) = (0 +
    x * (0 + x * (6316032 + x * (-31580160 + x * (59915264 + x * (-50180096 + x * (4679936 + x *
    (28953856 + x * (-28470784 + x * (13302016 + x * (-3343072 + x * (407008 + x * (-13336 + x *
    0))))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_2 {x k d : ℝ} (h : At startDen x k d) : (k + 16) * (1829 * k ^ 2 + 4472 * k -
    12336) / (3888 * k ^ 2) * (1 - x) = (0 + x * (0 + x * (-12632064 + x * (63160320 + x *
    (-128846848 + x * (136425472 + x * (-75053056 + x * (12943360 + x * (8700800 + x * (-6131456 +
    x * (1626944 + x * (-193472 + x * (7316 + x * 0))))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_3 {x k d : ℝ} (h : At startDen x k d) : (43 * k ^ 4 + 4008 * k ^ 3 + 33224 * k ^ 2
    + 94928 * k + 82112) / (648 * k ^ 2 * (k + 4) ^ 2) * (1 - x) = (0 + x * (0 + x * (1970688 + x
    * (-9853440 + x * (21985152 + x * (-28819968 + x * (24320448 + x * (-13475904 + x * (4766592 +
    x * (-989760 + x * (97224 + x * (-1032 + x * 0)))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_4 {x k d : ℝ} (h : At startDen x k d) : -(k - 20) * (97 * k ^ 2 + 636 * k + 896) /
    (648 * k ^ 2 * (k + 4)) * (1 - x) = (0 + x * (0 + x * (1720320 + x * (-8601600 + x * (18768384
    + x * (-23463936 + x * (18401664 + x * (-9207936 + x * (2814048 + x * (-452928 + x * (19656 +
    x * (2328 + x * 0)))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_5 {x k d : ℝ} (h : At startDen x k d) : -(99 * k ^ 5 - 1147 * k ^ 4 - 11923 * k ^
    3 - 16000 * k ^ 2 + 28400 * k - 6144) / (324 * k ^ 2 * (k + 4) ^ 2) * (1 - x) = (294912 + x *
    (-1769472 + x * (3060480 + x * (917760 + x * (-8440320 + x * (8790528 + x * (-1340784 + x *
    (-3425712 + x * (2539968 + x * (-682416 + x * (50304 + x * (4752 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_6 {x k d : ℝ} (h : At startDen x k d) : (27 * k ^ 4 - 9563 * k ^ 3 - 75012 * k ^ 2
    - 140832 * k + 29440) / (324 * k * (k + 4) ^ 2) * (1 - x) = (0 + x * (0 + x * (1413120 + x *
    (-7065600 + x * (7371264 + x * (12908544 + x * (-37094592 + x * (36428352 + x * (-18020688 + x
    * (4518624 + x * (-457728 + x * (-1296 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_7 {x k d : ℝ} (h : At startDen x k d) : (396 * k ^ 3 + 511 * k ^ 2 - 224 * k +
    17232) / (1296 * k ^ 2 * (k + 4)) * (1 - x) = (0 + x * (0 + x * (827136 + x * (-4135680 + x *
    (8467392 + x * (-9055488 + x * (5333712 + x * (-1676784 + x * (286692 + x * (-72120 + x *
    (29892 + x * (-4752 + x * 0)))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_8 {x k d : ℝ} (h : At startDen x k d) : -(1743 * k ^ 4 + 114 * k ^ 3 - 84472 * k ^
    2 - 250304 * k - 65536) / (1296 * k ^ 2 * (k + 4) ^ 2) * (1 - x) = (0 + x * (0 + x * (786432 +
    x * (-3932160 + x * (10867968 + x * (-19878912 + x * (22967712 + x * (-15842016 + x * (6043272
    + x * (-1010928 + x * (-22284 + x * (20916 + x * 0)))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_9 {x k d : ℝ} (h : At startDen x k d) : -(1829 * k ^ 2 + 4472 * k - 12336) / (1296
    * k ^ 2 * (k + 4)) * (1 - x) = (0 + x * (0 + x * (592128 + x * (-2960640 + x * (5854656 + x *
    (-5654784 + x * (2419440 + x * (98736 + x * (-512940 + x * (185352 + x * (-21948 + x *
    0))))))))))) / d * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_10 {x k d : ℝ} (h : At startDen x k d) : -2 * (20 * k ^ 2 + 99 * k + 172) / (27 *
    k) * (1 - x) = (0 + x * (0 + x * (-3170304 + x * (15851520 + x * (-35112960 + x * (45342720 +
    x * (-37790208 + x * (21247488 + x * (-8145792 + x * (2075904 + x * (-321408 + x * (23040 + x
    * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_11 {x k d : ℝ} (h : At startDen x k d) : -(11 * k ^ 2 + 34 * k + 32) / (36 * k) *
    (1 - x) = (0 + x * (0 + x * (-221184 + x * (1105920 + x * (-2557440 + x * (3594240 + x *
    (-3386880 + x * (2225664 + x * (-1020384 + x * (312768 + x * (-57456 + x * (4752 + x *
    0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_12 {x k d : ℝ} (h : At startDen x k d) : -2 * (k + 2) * (7 * k ^ 2 + 76 * k + 216)
    / (27 * k) * (1 - x) = (0 + x * (0 + x * (-7962624 + x * (39813120 + x * (-90390528 + x *
    (122683392 + x * (-109946880 + x * (67663872 + x * (-28790784 + x * (8312832 + x * (-1550592 +
    x * (168192 + x * (-8064 + x * 0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_13 {x k d : ℝ} (h : At startDen x k d) : (k ^ 2 - 10) / (18 * k ^ 2) * (1 - x) =
    (0 + x * (0 + x * (-138240 + x * (691200 + x * (-1451520 + x * (1658880 + x * (-1100736 + x *
    (399168 + x * (-46656 + x * (-19008 + x * (7776 + x * (-864 + x * 0)))))))))))) / d * (1 / k)
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_14 {x k d : ℝ} (h : At startDen x k d) : (7 * k ^ 2 + 48 * k - 16) / (27 * k ^ 2)
    * (1 - x) = (0 + x * (0 + x * (-147456 + x * (737280 + x * (-1105920 + x * (0 + x * (1751040 +
    x * (-2156544 + x * (1257984 + x * (-396288 + x * (63936 + x * (-4032 + x * 0)))))))))))) / d
    * (1 / k) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_one {x k d : ℝ} (h : At startDen x k d) : (307 * k - 2768) / (864 * k) * (1 - x) =
    (0 + x * (0 + x * (-797184 + x * (3985920 + x * (-8282016 + x * (9212544 + x * (-5852592 + x *
    (2054736 + x * (-321498 + x * (-5436 + x * (5526 + x * 0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_log {x k d : ℝ} (h : At startDen x k d) : -(k - 8) * (1829 * k ^ 2 + 4472 * k -
    12336) / (1944 * k ^ 2 * (k + 4)) * (1 - x) = (0 + x * (0 + x * (6316032 + x * (-31580160 + x
    * (59915264 + x * (-50180096 + x * (4679936 + x * (28953856 + x * (-28470784 + x * (13302016 +
    x * (-3343072 + x * (407008 + x * (-13336 + x * 0))))))))))))) / d * (-(1 / (2 * k))) + (0 + x
    * (0 + x * (-872448 + x * (4362240 + x * (-11729408 + x * (20744192 + x * (-23837088 + x *
    (17228000 + x * (-7558904 + x * (1881552 + x * (-224804 + x * (6668 + x * 0)))))))))))) / d :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_0_zeta {x k d : ℝ} (h : At startDen x k d) : (475 * k ^ 2 + 3072 * k - 1024) / (1728
    * k ^ 2) * (1 - x) = (-147456 + x * (884736 + x * (-1843200 + x * (1105920 + x * (1754928 + x
    * (-3923136 + x * (3439800 + x * (-1675656 + x * (470187 + x * (-70398 + x * (4275 + x *
    0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_1_0 {x k d : ℝ} (h : At startDen x k d) : 2 / (3 * k) * (1 - x) = (0 + x * (0 + x *
    (165888 + x * (-829440 + x * (1741824 + x * (-1990656 + x * (1337472 + x * (-528768 + x *
    (114048 + x * (-10368 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_1_one {x k d : ℝ} (h : At startDen x k d) : (1 / 9 - 2 / 3 / k) * (1 - x) = (0 + x *
    (0 + x * (-165888 + x * (829440 + x * (-1714176 + x * (1880064 + x * (-1157760 + x * (376704 +
    x * (-43200 + x * (-6912 + x * (1728 + x * 0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [startDen_eq] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem start_row_0 {x k d : ℝ} (h : At startDen x k d) (y : Fin 15 → ℝ) : polRow k y * (1 - x) =
    dot (startNum.getD 0 []) (firstVals k y) x / ev startDen x := by
  rw [h.den,
    show startNum.getD 0 [] = [[0, 0, -1449984, 7249920, -14383104, 14032896, -5925120, -890112,
    2189568, -1023744, 218064, -18384], [0, 0, 6316032, -31580160, 59915264, -50180096, 4679936,
    28953856, -28470784, 13302016, -3343072, 407008, -13336], [0, 0, -12632064, 63160320,
    -128846848, 136425472, -75053056, 12943360, 8700800, -6131456, 1626944, -193472, 7316], [0, 0,
    1970688, -9853440, 21985152, -28819968, 24320448, -13475904, 4766592, -989760, 97224, -1032],
    [0, 0, 1720320, -8601600, 18768384, -23463936, 18401664, -9207936, 2814048, -452928, 19656,
    2328], [294912, -1769472, 3060480, 917760, -8440320, 8790528, -1340784, -3425712, 2539968,
    -682416, 50304, 4752], [0, 0, 1413120, -7065600, 7371264, 12908544, -37094592, 36428352,
    -18020688, 4518624, -457728, -1296], [0, 0, 827136, -4135680, 8467392, -9055488, 5333712,
    -1676784, 286692, -72120, 29892, -4752], [0, 0, 786432, -3932160, 10867968, -19878912,
    22967712, -15842016, 6043272, -1010928, -22284, 20916], [0, 0, 592128, -2960640, 5854656,
    -5654784, 2419440, 98736, -512940, 185352, -21948], [0, 0, -3170304, 15851520, -35112960,
    45342720, -37790208, 21247488, -8145792, 2075904, -321408, 23040], [0, 0, -221184, 1105920,
    -2557440, 3594240, -3386880, 2225664, -1020384, 312768, -57456, 4752], [0, 0, -7962624,
    39813120, -90390528, 122683392, -109946880, 67663872, -28790784, 8312832, -1550592, 168192,
    -8064], [0, 0, -138240, 691200, -1451520, 1658880, -1100736, 399168, -46656, -19008, 7776,
    -864], [0, 0, -147456, 737280, -1105920, 0, 1751040, -2156544, 1257984, -396288, 63936,
    -4032], [0, 0, -797184, 3985920, -8282016, 9212544, -5852592, 2054736, -321498, -5436, 5526],
    [0, 0, -872448, 4362240, -11729408, 20744192, -23837088, 17228000, -7558904, 1881552, -224804,
    6668], [-147456, 884736, -1843200, 1105920, 1754928, -3923136, 3439800, -1675656, 470187,
    -70398, 4275]] from rfl]
  simp only [polRow, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 0 * start_0_0 h + y 1 * start_0_1 h + y 2 * start_0_2 h + y 3 * start_0_3 h
    + y 4 * start_0_4 h + y 5 * start_0_5 h + y 6 * start_0_6 h + y 7 * start_0_7 h + y 8 *
    start_0_8 h + y 9 * start_0_9 h + y 10 * start_0_10 h + y 11 * start_0_11 h + y 12 *
    start_0_12 h + y 13 * start_0_13 h + y 14 * start_0_14 h + 1 * start_0_one h + (2 * log 2) *
    start_0_log h + (7 * zeta3) * start_0_zeta h

theorem start_row_1 {x k d : ℝ} (h : At startDen x k d) (y : Fin 15 → ℝ) : polPi k y * (1 - x) =
    dot (startNum.getD 1 []) (firstVals k y) x / ev startDen x := by
  rw [h.den,
    show startNum.getD 1 [] = [[0, 0, 165888, -829440, 1741824, -1990656, 1337472, -528768,
    114048, -10368], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, -165888,
    829440, -1714176, 1880064, -1157760, 376704, -43200, -6912, 1728], [], []] from rfl]
  simp only [polPi, firstVals, dot, ev_cons, ev_nil]
  push_cast
  linear_combination y 0 * start_1_0 h + 1 * start_1_one h


end QED.FourLoop.DressedLoop.Num.Path

end
