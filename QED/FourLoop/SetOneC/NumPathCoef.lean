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
# Group I(c), decimals: the coefficients of the second form

The text is written by a script.
-/

public section

open Real QED.Polylog QED.TwoLoop.UnitVPLink QED.Quadrature.ListPoly

namespace QED.FourLoop.DressedLoop.Num.Path

theorem secondDen_eq (x : ℝ) : ev secondDen x =
    15552 * x ^ 4 * (x - 2) ^ 5 * (x - 1) * (x ^ 2 - 16 * x + 16) := by
  simp only [secondDen, ev_cons, ev_nil]
  push_cast
  ring

theorem second_0_0 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(k + 2) / (k * (k + 4)) * (x * (2
    - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x * (-56236032 +
    x * (57231360 + x * (-36329472 + x * (14432256 + x * (-3390336 + x * (404352 + x * (-15552 + x
    * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_0_one {x k d : ℝ} (h : At secondDen x k d) : 1 * (2 / (k * (k + 4)) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (7962624 + x * (-31850496 + x * (52254720 + x *
    (-45287424 + x * (22146048 + x * (-5971968 + x * (777600 + x * (-31104 + x * 0))))))))))) / d
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_1_1 {x k d : ℝ} (h : At secondDen x k d) : 0 = (0 + x * (0 + x * (0 + x *
    (-15925248 + x * (63700992 + x * (-108490752 + x * (102518784 + x * (-58475520 + x * (20404224
    + x * (-4167936 + x * (435456 + x * (-15552 + x * 0)))))))))))) / d + (0 + x * (0 + x * (0 + x
    * (-7962624 + x * (31850496 + x * (-54245376 + x * (51259392 + x * (-29237760 + x * (10202112
    + x * (-2083968 + x * (217728 + x * (-7776 + x * 0)))))))))))) / d * (-2) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_1_2 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-1 / (2 * k) * (x * (2 - x) / (1 -
    x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x * (-54245376 + x *
    (51259392 + x * (-29237760 + x * (10202112 + x * (-2083968 + x * (217728 + x * (-7776 + x *
    0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_2_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (2 * (k ^ 2 + 6 * k - 4) / (k * (k +
    4) * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (29859840 + x *
    (-119439360 + x * (197074944 + x * (-173187072 + x * (86966784 + x * (-24634368 + x * (3545856
    + x * (-186624 + x * 0))))))))))) / d + (0 + x * (0 + x * (0 + x * (15925248 + x * (-63700992
    + x * (103514112 + x * (-87588864 + x * (40559616 + x * (-9455616 + x * (622080 + x * (124416
    + x * (-15552 + x * 0)))))))))))) / d * (-2) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_2_2 {x k d : ℝ} (h : At secondDen x k d) : (-2) * (-1 / (2 * k) * (x * (2 - x) / (1
    - x) ^ 2)) + 1 * (-2 * (k + 10) / ((k + 4) * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x
    * (0 + x * (0 + x * (15925248 + x * (-63700992 + x * (103514112 + x * (-87588864 + x *
    (40559616 + x * (-9455616 + x * (622080 + x * (124416 + x * (-15552 + x * 0)))))))))))) / d :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_2_one {x k d : ℝ} (h : At secondDen x k d) : 1 * (-6 / ((k + 4) * (k + 16)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (-1492992 + x *
    (4478976 + x * (-5225472 + x * (2985984 + x * (-839808 + x * (93312 + x * 0))))))))))) / d :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_2_log {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 / (k * (k + 4) * (k + 16)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (995328 + x * (-3981312 + x * (6469632
    + x * (-5474304 + x * (2550528 + x * (-622080 + x * (62208 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_3_1 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (2 * (k - 2) / (3 * k) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (63700992 + x * (-318504960 + x *
    (688766976 + x * (-844038144 + x * (643977216 + x * (-315518976 + x * (98288640 + x *
    (-18413568 + x * (1804032 + x * (-62208 + x * 0))))))))))))) / d + (0 + x * (0 + x * (0 + x *
    (42467328 + x * (-212336640 + x * (453869568 + x * (-541458432 + x * (393154560 + x *
    (-176173056 + x * (46033920 + x * (-5474304 + x * (-186624 + x * (103680 + x * (-5184 + x *
    0)))))))))))))) / d * (-2) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_3_2 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (-(k - 8) / (3 * k) * (x * (2
    - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (42467328 + x * (-212336640 + x * (453869568
    + x * (-541458432 + x * (393154560 + x * (-176173056 + x * (46033920 + x * (-5474304 + x *
    (-186624 + x * (103680 + x * (-5184 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_3_3 {x k d : ℝ} (h : At secondDen x k d) : (-1) = (0 + x * (0 + x * (0 + x * (0 + x
    * (-7962624 + x * (27869184 + x * (-40310784 + x * (31104000 + x * (-13685760 + x * (3359232 +
    x * (-404352 + x * (15552 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_3_log {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (2 / (3 * k) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (10616832 + x * (-53084160 + x * (114794496 + x *
    (-140673024 + x * (107329536 + x * (-52586496 + x * (16381440 + x * (-3068928 + x * (300672 +
    x * (-10368 + x * 0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_4_0 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (1 * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (15925248 + x * (-63700992 + x * (108490752
    + x * (-102518784 + x * (58475520 + x * (-20404224 + x * (4167936 + x * (-435456 + x * (15552
    + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_4_4 {x k d : ℝ} (h : At secondDen x k d) : (-1) = (0 + x * (0 + x * (0 + x * (0 + x
    * (-7962624 + x * (27869184 + x * (-40310784 + x * (31104000 + x * (-13685760 + x * (3359232 +
    x * (-404352 + x * (15552 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_5_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (6 / (k + 4) * (x * (2 - x) / (1 -
    x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (23887872 + x * (-71663616 + x *
    (85100544 + x * (-50761728 + x * (15676416 + x * (-2239488 + x * (93312 + x * 0)))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_5_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-3 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-11943936 + x * (35831808 + x * (-42550272 + x *
    (25380864 + x * (-7838208 + x * (1119744 + x * (-46656 + x * 0)))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_5_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-1 / (k + 4) * (x * (2 - x) / (1 -
    x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (-3981312 + x * (11943936 + x *
    (-14183424 + x * (8460288 + x * (-2612736 + x * (373248 + x * (-15552 + x * 0)))))))))))) / d
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_5_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * (6 / (k + 4) * (x * (2 - x) / (1 -
    x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (23887872 + x * (-71663616 + x *
    (85100544 + x * (-50761728 + x * (15676416 + x * (-2239488 + x * (93312 + x * 0)))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_5_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-3 / (k * (k + 4)) * (x * (2 - x) /
    (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-11943936 + x * (47775744 + x * (-78382080 + x *
    (67931136 + x * (-33219072 + x * (8957952 + x * (-1166400 + x * (46656 + x * 0))))))))))) / d
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 * (5 * k - 4) / (k * (k + 4) * (k
    + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-3981312 + x * (15925248 +
    x * (-20901888 + x * (6967296 + x * (7216128 + x * (-7464960 + x * (2550528 + x * (-311040 + x
    * 0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-15 / (k * (k + 4) * (k + 16)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-3732480 + x * (11197440 + x *
    (-13063680 + x * (7464960 + x * (-2099520 + x * (233280 + x * 0))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(7 * k - 8) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (1990656 + x * (-7962624 + x
    * (11197440 + x * (-5723136 + x * (-995328 + x * (2239488 + x * (-855360 + x * (108864 + x *
    0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(k ^ 2 - 30 * k + 32) / (k * (k +
    4) * (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x *
    (31850496 + x * (-44292096 + x * (21399552 + x * (5474304 + x * (-9455616 + x * (3328128 + x *
    (-342144 + x * (-15552 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_7 {x k d : ℝ} (h : At secondDen x k d) : 1 * (3 / (2 * k * (k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (373248 + x * (-1119744 + x *
    (1306368 + x * (-746496 + x * (209952 + x * (-23328 + x * 0))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * (3 * (k - 12) / (2 * k * (k + 4) *
    (k + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-4852224 + x *
    (19035648 + x * (-30046464 + x * (24261120 + x * (-10380960 + x * (2076192 + x * (-69984 + x *
    (-23328 + x * 0))))))))))) / d + (0 + x * (0 + x * (0 + x * (373248 + x * (-1119744 + x *
    (1306368 + x * (-746496 + x * (209952 + x * (-23328 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_9 {x k d : ℝ} (h : At secondDen x k d) : 1 * (3 / (2 * k * (k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (373248 + x * (-1119744 + x *
    (1306368 + x * (-746496 + x * (209952 + x * (-23328 + x * 0))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_6_log {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k - 8) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-1990656 + x * (7962624 + x
    * (-12690432 + x * (10202112 + x * (-4230144 + x * (746496 + x * (15552 + x * (-15552 + x *
    0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_7_1 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (4 * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (63700992 + x * (-254803968 + x *
    (433963008 + x * (-410075136 + x * (233902080 + x * (-81616896 + x * (16671744 + x * (-1741824
    + x * (62208 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_7_6 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (4 * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (63700992 + x * (-254803968 + x *
    (433963008 + x * (-410075136 + x * (233902080 + x * (-81616896 + x * (16671744 + x * (-1741824
    + x * (62208 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_7_7 {x k d : ℝ} (h : At secondDen x k d) : (-1) = (0 + x * (0 + x * (0 + x * (0 + x
    * (-7962624 + x * (27869184 + x * (-40310784 + x * (31104000 + x * (-13685760 + x * (3359232 +
    x * (-404352 + x * (15552 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_8_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (24 * (k + 2) / ((k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (11943936 + x *
    (-35831808 + x * (47775744 + x * (-35831808 + x * (15676416 + x * (-3732480 + x * (373248 + x
    * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-16 * (k + 1) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-3981312 + x * (11943936 + x
    * (-17915904 + x * (15925248 + x * (-8211456 + x * (2239488 + x * (-248832 + x * 0)))))))))) /
    d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-6 * (k - 4) / ((k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (5971968 + x *
    (-17915904 + x * (19408896 + x * (-8957952 + x * (1119744 + x * (373248 + x * (-93312 + x *
    0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * (48 * k / ((k + 4) * (k + 16)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (0 + x *
    (11943936 + x * (-23887872 + x * (17915904 + x * (-5971968 + x * (746496 + x * 0)))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_7 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k - 8) / (k * (k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-1990656 + x * (5971968 + x *
    (-6718464 + x * (3483648 + x * (-746496 + x * (0 + x * (15552 + x * 0)))))))))) / d * (1 - x)
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k - 26) / ((k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (1990656 + x * (-5971968 + x *
    (248832 + x * (15925248 + x * (-21648384 + x * (12441600 + x * (-3281472 + x * (279936 + x *
    (15552 + x * 0)))))))))))) / d + (0 + x * (0 + x * (0 + x * (-1990656 + x * (5971968 + x *
    (-6718464 + x * (3483648 + x * (-746496 + x * (0 + x * (15552 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_9 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k - 8) / (k * (k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-1990656 + x * (5971968 + x *
    (-6718464 + x * (3483648 + x * (-746496 + x * (0 + x * (15552 + x * 0)))))))))) / d * (1 - x)
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_8_log {x k d : ℝ} (h : At secondDen x k d) : 1 * (-24 / ((k + 4) * (k + 16)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (-5971968 + x *
    (17915904 + x * (-20901888 + x * (11943936 + x * (-3359232 + x * (373248 + x * 0))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_9_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (24 * (k + 2) / ((k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (11943936 + x *
    (-35831808 + x * (47775744 + x * (-35831808 + x * (15676416 + x * (-3732480 + x * (373248 + x
    * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-16 * (k + 1) / (k * (k + 4) * (k +
    16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-3981312 + x * (11943936 + x
    * (-17915904 + x * (15925248 + x * (-8211456 + x * (2239488 + x * (-248832 + x * 0)))))))))) /
    d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-6 * (k - 4) / ((k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) + (1 - x) * (2 * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x
    * (0 + x * (0 + x * (0 + x * (37822464 + x * (-145317888 + x * (236390400 + x * (-213995520 +
    x * (118070784 + x * (-40435200 + x * (8242560 + x * (-870912 + x * (31104 + x *
    0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * (48 * k / ((k + 4) * (k + 16)) * (x
    * (2 - x) / (1 - x) ^ 2)) + (1 - x) * (-8 * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x *
    (0 + x * (0 + x * (0 + x * (-127401984 + x * (509607936 + x * (-855982080 + x * (796262400 + x
    * (-449888256 + x * (157261824 + x * (-32596992 + x * (3483648 + x * (-124416 + x *
    0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_7 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k - 8) / (k * (k + 4) * (k + 16))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-1990656 + x * (5971968 + x *
    (-6718464 + x * (3483648 + x * (-746496 + x * (0 + x * (15552 + x * 0)))))))))) / d * (1 - x)
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k - 26) / ((k + 4) * (k + 16)) *
    (x * (2 - x) / (1 - x) ^ 2)) + (1 - x) * (-1 * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x
    * (0 + x * (1990656 + x * (1990656 + x * (-43545600 + x * (119937024 + x * (-161243136 + x *
    (128646144 + x * (-65116224 + x * (21088512 + x * (-4167936 + x * (435456 + x * (-15552 + x *
    0)))))))))))))) / d + (0 + x * (0 + x * (0 + x * (-1990656 + x * (-1990656 + x * (21150720 + x
    * (-36827136 + x * (30357504 + x * (-13685760 + x * (3374784 + x * (-404352 + x * (15552 + x *
    0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_9 {x k d : ℝ} (h : At secondDen x k d) : (-1) + 1 * ((k - 8) / (k * (k + 4) * (k
    + 16)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-1990656 + x * (-1990656 +
    x * (21150720 + x * (-36827136 + x * (30357504 + x * (-13685760 + x * (3374784 + x * (-404352
    + x * (15552 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_9_log {x k d : ℝ} (h : At secondDen x k d) : 1 * (-24 / ((k + 4) * (k + 16)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (-5971968 + x *
    (17915904 + x * (-20901888 + x * (11943936 + x * (-3359232 + x * (373248 + x * 0))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_10_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 * (k - 2) / (k * (k + 4) ^ 2) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x *
    (-46282752 + x * (27371520 + x * (-2363904 + x * (-3732480 + x * (1181952 + x * (-62208 + x *
    0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_10_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (k - 2) / (k ^ 2 * (k + 4) ^
    2) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (3981312 + x * (-15925248 + x * (23141376 + x *
    (-13685760 + x * (1181952 + x * (1866240 + x * (-590976 + x * (31104 + x * 0))))))))) / d * (1
    - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_10_4 {x k d : ℝ} (h : At secondDen x k d) : 1 * (1 / (k ^ 2 * (k + 4)) * (x * (2 -
    x) / (1 - x) ^ 2)) = (0 + x * (3981312 + x * (-15925248 + x * (26127360 + x * (-22643712 + x *
    (11073024 + x * (-2985984 + x * (388800 + x * (-15552 + x * 0))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_10_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 / (k * (k + 4) ^ 2) * (x * (2 -
    x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (3981312 + x * (-15925248 + x * (25132032 + x
    * (-19657728 + x * (7776000 + x * (-1368576 + x * (62208 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_10_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 * (k - 2) / (k * (k + 4) ^ 2) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x *
    (-46282752 + x * (27371520 + x * (-2363904 + x * (-3732480 + x * (1181952 + x * (-62208 + x *
    0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_10_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (k - 2) / (k ^ 2 * (k + 4) ^
    2) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (3981312 + x * (-19906560 + x * (39066624 + x *
    (-36827136 + x * (14867712 + x * (684288 + x * (-2457216 + x * (622080 + x * (-31104 + x *
    0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_10_10 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (k + 3) / (k * (k + 4)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-23887872 + x * (95551488 + x *
    (-164726784 + x * (159750144 + x * (-94804992 + x * (34836480 + x * (-7558272 + x * (839808 +
    x * (-31104 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (k - 12) / (k * (k + 4)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (95551488 + x * (-382205952 + x *
    (619094016 + x * (-519561216 + x * (237385728 + x * (-54743040 + x * (4105728 + x * (373248 +
    x * (-31104 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 * (k - 1) / (k ^ 2 * (k + 4)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-15925248 + x * (63700992 + x * (-88584192 + x *
    (42799104 + x * (12441600 + x * (-21897216 + x * (8895744 + x * (-1430784 + x * (62208 + x *
    0)))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_4 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-1 / k ^ 2 * (x * (2 - x) / (1 -
    x) ^ 2)) = (0 + x * (-15925248 + x * (63700992 + x * (-108490752 + x * (102518784 + x *
    (-58475520 + x * (20404224 + x * (-4167936 + x * (435456 + x * (-15552 + x * 0)))))))))) / d *
    (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-6 / (k * (k + 4)) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-23887872 + x * (95551488 + x * (-156764160 + x
    * (135862272 + x * (-66438144 + x * (17915904 + x * (-2332800 + x * (93312 + x * 0)))))))))))
    / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (k - 12) / (k * (k + 4)) * (x
    * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (95551488 + x * (-382205952 + x *
    (619094016 + x * (-519561216 + x * (237385728 + x * (-54743040 + x * (4105728 + x * (373248 +
    x * (-31104 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_7 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-1 / (k ^ 2 * (k + 4)) * (x * (2 -
    x) / (1 - x) ^ 2)) = (0 + x * (-3981312 + x * (15925248 + x * (-26127360 + x * (22643712 + x *
    (-11073024 + x * (2985984 + x * (-388800 + x * (15552 + x * 0))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 * (k - 1) / (k ^ 2 * (k + 4)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-15925248 + x * (79626240 + x * (-152285184 + x *
    (131383296 + x * (-30357504 + x * (-34338816 + x * (30792960 + x * (-10326528 + x * (1492992 +
    x * (-62208 + x * 0))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_10 {x k d : ℝ} (h : At secondDen x k d) : 1 * (4 / k * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (0 + x * (63700992 + x * (-254803968 + x * (433963008 + x *
    (-410075136 + x * (233902080 + x * (-81616896 + x * (16671744 + x * (-1741824 + x * (62208 + x
    * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_11_11 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(k + 2) / (k * (k + 4)) * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x *
    (-56236032 + x * (57231360 + x * (-36329472 + x * (14432256 + x * (-3390336 + x * (404352 + x
    * (-15552 + x * 0)))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_0 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (1 / (2 * k * (k + 4))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (1990656 + x * (-5971968 + x *
    (7091712 + x * (-4230144 + x * (1306368 + x * (-186624 + x * (7776 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_1 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-(k ^ 3 - 24 * k ^ 2 -
    24 * k + 64) / (3 * k ^ 2 * (k + 4) ^ 3) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (15925248 +
    x * (-63700992 + x * (110481408 + x * (-108490752 + x * (65567232 + x * (-24634368 + x *
    (5101056 + x * (-248832 + x * 0))))))))) / d + (0 + x * (10616832 + x * (-42467328 + x *
    (70336512 + x * (-62373888 + x * (31891968 + x * (-9372672 + x * (1472256 + x * (-103680 + x *
    (2592 + x * 0)))))))))) / d * (-2) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_2 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * ((k + 16) / (6 * k ^ 2
    * (k + 4)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (10616832 + x * (-42467328 + x *
    (70336512 + x * (-62373888 + x * (31891968 + x * (-9372672 + x * (1472256 + x * (-103680 + x *
    (2592 + x * 0)))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four, h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_3 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-(7 * k + 16) / (k ^ 2
    * (k + 4) ^ 3) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-3981312 + x * (11943936 + x *
    (-13934592 + x * (7962624 + x * (-2099520 + x * (108864 + x * 0))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_4 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-2 / (k ^ 2 * (k + 4)
    ^ 2) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-1990656 + x * (5971968 + x * (-6594048 + x *
    (3234816 + x * (-653184 + x * (31104 + x * 0))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_5 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (4 / (k * (k + 4) ^ 3)
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (995328 + x * (-2985984 + x *
    (3048192 + x * (-1119744 + x * (62208 + x * 0)))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_6 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (6 / (k + 4) ^ 3 * (x *
    (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (1492992 + x *
    (-2985984 + x * (1586304 + x * (-93312 + x * 0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_12_7 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-1 / (2 * k ^ 2 * (k +
    4) ^ 2) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-497664 + x * (1492992 + x * (-1648512 + x
    * (808704 + x * (-163296 + x * (7776 + x * 0))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_8 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-(k ^ 2 + 16 * k + 24)
    / (2 * k ^ 2 * (k + 4) ^ 3) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-2488320 + x *
    (10450944 + x * (-18444672 + x * (17667072 + x * (-9603360 + x * (2667168 + x * (-256608 + x *
    (7776 + x * 0))))))))) / d + (0 + x * (-497664 + x * (1492992 + x * (-1648512 + x * (808704 +
    x * (-163296 + x * (7776 + x * 0))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_9 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-1 / (2 * k ^ 2 * (k +
    4) ^ 2) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (-497664 + x * (1492992 + x * (-1648512 + x
    * (808704 + x * (-163296 + x * (7776 + x * 0))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_10 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (1 / (k * (k + 4)) *
    (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (3981312 + x * (-11943936 + x *
    (14183424 + x * (-8460288 + x * (2612736 + x * (-373248 + x * (15552 + x * 0)))))))))) / d :=
    by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_12 {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x) ^ 2) + (1 / (1 - x)) *
    (-2 * (k + 1) / (k * (k + 4)) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x *
    (-7962624 + x * (39813120 + x * (-88086528 + x * (109486080 + x * (-81616896 + x * (36578304 +
    x * (-9362304 + x * (1181952 + x * (-46656 + x * 0)))))))))))) / d * (1 / (1 - x)) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_12_log {x k d : ℝ} (h : At secondDen x k d) : (1 / (1 - x)) * (-(k - 8) / (3 * k ^
    2 * (k + 4) ^ 2) * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (2654208 + x * (-10616832 + x *
    (16422912 + x * (-12109824 + x * (4084992 + x * (-373248 + x * (-67392 + x * (5184 + x *
    0))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_13_5 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (1 * (x * (2 - x) / (1 - x) ^
    2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (15925248 + x * (-63700992 + x * (108490752
    + x * (-102518784 + x * (58475520 + x * (-20404224 + x * (4167936 + x * (-435456 + x * (15552
    + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_13_7 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (-1 / k * (x * (2 - x) / (1 -
    x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-15925248 + x * (63700992 + x * (-108490752 + x *
    (102518784 + x * (-58475520 + x * (20404224 + x * (-4167936 + x * (435456 + x * (-15552 + x *
    0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_13_10 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (4 * (x * (2 - x) / (1 - x)
    ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (63700992 + x * (-254803968 + x *
    (433963008 + x * (-410075136 + x * (233902080 + x * (-81616896 + x * (16671744 + x * (-1741824
    + x * (62208 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_13_11 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (1 * (x * (2 - x) / (1 - x)
    ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (15925248 + x * (-63700992 + x *
    (108490752 + x * (-102518784 + x * (58475520 + x * (-20404224 + x * (4167936 + x * (-435456 +
    x * (15552 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_13_13 {x k d : ℝ} (h : At secondDen x k d) : (-1) = (0 + x * (0 + x * (0 + x * (0 +
    x * (-7962624 + x * (27869184 + x * (-40310784 + x * (31104000 + x * (-13685760 + x * (3359232
    + x * (-404352 + x * (15552 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_14_1 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (12 / (k + 4) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (47775744 + x * (-191102976 + x
    * (313528320 + x * (-271724544 + x * (132876288 + x * (-35831808 + x * (4665600 + x * (-186624
    + x * 0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_14_3 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * ((k - 8) / (2 * k * (k + 4))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-15925248 + x * (63700992 + x *
    (-102518784 + x * (84602880 + x * (-37200384 + x * (7713792 + x * (-248832 + x * (-124416 + x
    * (7776 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_14_4 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (-1 / (2 * k) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x * (-54245376 + x *
    (51259392 + x * (-29237760 + x * (10202112 + x * (-2083968 + x * (217728 + x * (-7776 + x *
    0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_14_5 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (-2 / (k + 4) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (-7962624 + x * (31850496 + x *
    (-52254720 + x * (45287424 + x * (-22146048 + x * (5971968 + x * (-777600 + x * (31104 + x *
    0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_14_6 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (12 / (k + 4) * (x * (2 - x)
    / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (47775744 + x * (-191102976 + x
    * (313528320 + x * (-271724544 + x * (132876288 + x * (-35831808 + x * (4665600 + x * (-186624
    + x * 0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_14_8 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * ((k - 8) / (2 * k * (k + 4))
    * (x * (2 - x) / (1 - x) ^ 2)) = (0 + x * (0 + x * (0 + x * (-15925248 + x * (79626240 + x *
    (-166219776 + x * (187121664 + x * (-121803264 + x * (44914176 + x * (-7962624 + x * (124416 +
    x * (132192 + x * (-7776 + x * 0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_14_10 {x k d : ℝ} (h : At secondDen x k d) : (1 - x) * (1 * (x * (2 - x) / (1 - x)
    ^ 2)) = (0 + x * (0 + x * (0 + x * (0 + x * (0 + x * (15925248 + x * (-63700992 + x *
    (108490752 + x * (-102518784 + x * (58475520 + x * (-20404224 + x * (4167936 + x * (-435456 +
    x * (15552 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_14_14 {x k d : ℝ} (h : At secondDen x k d) : (-1) = (0 + x * (0 + x * (0 + x * (0 +
    x * (-7962624 + x * (27869184 + x * (-40310784 + x * (31104000 + x * (-13685760 + x * (3359232
    + x * (-404352 + x * (15552 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [← hd]
  field_simp
  subst hs
  ring

theorem second_15_0 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((383 * k ^ 2 + 1096 * k - 1888) /
    (324 * k) * (1 - x)) = (0 + x * (0 + x * (-46399488 + x * (301596672 + x * (-834355200 + x *
    (1271390208 + x * (-1129328640 + x * (522897408 + x * (-7893504 + x * (-147955968 + x *
    (96420096 + x * (-31672320 + x * (5831328 + x * (-548976 + x * (18384 + x * 0))))))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_1 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(1667 * k ^ 5 + 50876 * k ^ 4 +
    367008 * k ^ 3 + 928736 * k ^ 2 + 405632 * k - 789504) / (1944 * k ^ 2 * (k + 4) ^ 2) * (1 -
    x)) = (-606339072 + x * (4547543040 + x * (-15158722560 + x * (29560627200 + x * (-37339699200
    + x * (31937799168 + x * (-18768112128 + x * (7524032256 + x * (-2003945472 + x * (341512704 +
    x * (-38261952 + x * (3954144 + x * (-384864 + x * (-4560 + x * (1296 + x * 0))))))))))))))) /
    d + (-404226048 + x * (3031695360 + x * (-10009640960 + x * (19081953280 + x * (-23032305664 +
    x * (17933763584 + x * (-8431475712 + x * (1524424704 + x * (795854592 + x * (-693394560 + x *
    (248288640 + x * (-50397824 + x * (5785768 + x * (-332476 + x * (7316 + x * 0))))))))))))))) /
    d * (-2) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_2 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k + 16) * (1829 * k ^ 2 + 4472 *
    k - 12336) / (3888 * k ^ 2) * (1 - x)) = (-404226048 + x * (3031695360 + x * (-10009640960 + x
    * (19081953280 + x * (-23032305664 + x * (17933763584 + x * (-8431475712 + x * (1524424704 + x
    * (795854592 + x * (-693394560 + x * (248288640 + x * (-50397824 + x * (5785768 + x * (-332476
    + x * (7316 + x * 0))))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.sixteen, ← hs]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_3 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((43 * k ^ 4 + 4008 * k ^ 3 + 33224
    * k ^ 2 + 94928 * k + 82112) / (648 * k ^ 2 * (k + 4) ^ 2) * (1 - x)) = (63062016 + x *
    (-409903104 + x * (1211962368 + x * (-2156858880 + x * (2567198976 + x * (-2139355008 + x *
    (1265962368 + x * (-527355456 + x * (149894208 + x * (-27282048 + x * (2789328 + x * (-115800
    + x * (1032 + x * 0))))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_4 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(k - 20) * (97 * k ^ 2 + 636 * k
    + 896) / (648 * k ^ 2 * (k + 4)) * (1 - x)) = (55050240 + x * (-357826560 + x * (1044430848 +
    x * (-1808277504 + x * (2061554688 + x * (-1619053056 + x * (886724352 + x * (-333712512 + x *
    (82230336 + x * (-11835744 + x * (694992 + x * (22248 + x * (-2328 + x * 0))))))))))))) / d *
    (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_5 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(99 * k ^ 5 - 1147 * k ^ 4 -
    11923 * k ^ 3 - 16000 * k ^ 2 + 28400 * k - 6144) / (324 * k ^ 2 * (k + 4) ^ 2) * (1 - x)) =
    (9437184 + x * (-70778880 + x * (188178432 + x * (-149680128 + x * (-257284608 + x *
    (699891456 + x * (-617693952 + x * (121404672 + x * (212788512 + x * (-204077808 + x *
    (83510832 + x * (-17085984 + x * (1359792 + x * (35232 + x * (-4752 + x * 0))))))))))))))) / d
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_6 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((27 * k ^ 4 - 9563 * k ^ 3 - 75012
    * k ^ 2 - 140832 * k + 29440) / (324 * k * (k + 4) ^ 2) * (1 - x)) = (0 + x * (0 + x *
    (45219840 + x * (-293928960 + x * (600465408 + x * (-69341184 + x * (-1666888704 + x *
    (3171230208 + x * (-3005834112 + x * (1702393920 + x * (-592341984 + x * (121285392 + x *
    (-12695520 + x * (434400 + x * (1296 + x * 0))))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_7 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((396 * k ^ 3 + 511 * k ^ 2 - 224 *
    k + 17232) / (1296 * k ^ 2 * (k + 4)) * (1 - x)) = (26468352 + x * (-172044288 + x *
    (484357632 + x * (-771479808 + x * (761890944 + x * (-481141440 + x * (194722080 + x *
    (-51584880 + x * (11255544 + x * (-3171732 + x * (838272 + x * (-115428 + x * (4752 + x *
    0))))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_8 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(1743 * k ^ 4 + 114 * k ^ 3 -
    84472 * k ^ 2 - 250304 * k - 65536) / (1296 * k ^ 2 * (k + 4) ^ 2) * (1 - x)) = (6217728 + x *
    (-65581056 + x * (374134272 + x * (-1264167168 + x * (2660866944 + x * (-3646178880 + x *
    (3337130976 + x * (-2047560144 + x * (821914008 + x * (-199836180 + x * (22687296 + x *
    (770976 + x * (-419688 + x * (20916 + x * 0)))))))))))))) / d + (18948096 + x * (-123162624 +
    x * (340118016 + x * (-515860224 + x * (457196160 + x * (-220614336 + x * (28051296 + x *
    (29910192 + x * (-18930888 + x * (4902780 + x * (-580416 + x * (21948 + x * 0)))))))))))) / d
    := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_9 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(1829 * k ^ 2 + 4472 * k - 12336)
    / (1296 * k ^ 2 * (k + 4)) * (1 - x)) = (18948096 + x * (-123162624 + x * (340118016 + x *
    (-515860224 + x * (457196160 + x * (-220614336 + x * (28051296 + x * (29910192 + x *
    (-18930888 + x * (4902780 + x * (-580416 + x * (21948 + x * 0)))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_10 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (20 * k ^ 2 + 99 * k + 172)
    / (27 * k) * (1 - x)) = (0 + x * (0 + x * (-101449728 + x * (659423232 + x * (-1941553152 + x
    * (3424886784 + x * (-4033622016 + x * (3345131520 + x * (-2006111232 + x * (877671936 + x *
    (-277800192 + x * (61676928 + x * (-8967168 + x * (736128 + x * (-23040 + x * 0)))))))))))))))
    / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_11 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(11 * k ^ 2 + 34 * k + 32) / (36
    * k) * (1 - x)) = (0 + x * (0 + x * (-7077888 + x * (46006272 + x * (-138903552 + x *
    (257900544 + x * (-328043520 + x * (301045248 + x * (-204042240 + x * (102435840 + x *
    (-37444032 + x * (9560160 + x * (-1575072 + x * (142992 + x * (-4752 + x * 0))))))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_12 {x k d : ℝ} (h : At secondDen x k d) : 1 * (-2 * (k + 2) * (7 * k ^ 2 + 76 *
    k + 216) / (27 * k) * (1 - x)) = (0 + x * (0 + x * (-254803968 + x * (1911029760 + x *
    (-6603079680 + x * (13936066560 + x * (-20063158272 + x * (20815331328 + x * (-16012283904 + x
    * (9246763008 + x * (-4010397696 + x * (1292765184 + x * (-302787072 + x * (49519872 + x *
    (-5278464 + x * (321408 + x * (-8064 + x * 0))))))))))))))))) / d * (1 / (1 - x)) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_13 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((k ^ 2 - 10) / (18 * k ^ 2) * (1
    - x)) = (-4423680 + x * (28753920 + x * (-82114560 + x * (135336960 + x * (-141668352 + x *
    (96920064 + x * (-42125184 + x * (9916992 + x * (-77760 + x * (-696384 + x * (200448 + x *
    (-23328 + x * (864 + x * 0))))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_14 {x k d : ℝ} (h : At secondDen x k d) : 1 * ((7 * k ^ 2 + 48 * k - 16) / (27 *
    k ^ 2) * (1 - x)) = (-4718592 + x * (30670848 + x * (-73433088 + x * (66502656 + x * (35389440
    + x * (-151953408 + x * (175288320 + x * (-113633280 + x * (45868032 + x * (-11589120 + x *
    (1740672 + x * (-136512 + x * (4032 + x * 0))))))))))))) / d * (1 - x) := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_one {x k d : ℝ} (h : At secondDen x k d) : 1 * ((307 * k - 2768) / (864 * k) *
    (1 - x)) = (0 + x * (0 + x * (-25509888 + x * (165814272 + x * (-470697984 + x * (764881920 +
    x * (-782547264 + x * (520783776 + x * (-223474464 + x * (58095792 + x * (-7403940 + x *
    (-41598 + x * (104904 + x * (-5526 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_log {x k d : ℝ} (h : At secondDen x k d) : 1 * (-(k - 8) * (1829 * k ^ 2 + 4472
    * k - 12336) / (1944 * k ^ 2 * (k + 4)) * (1 - x)) = (-101056512 + x * (757923840 + x *
    (-2458198016 + x * (4483108864 + x * (-4962888704 + x * (3271082496 + x * (-1021419264 + x *
    (-156990336 + x * (279186624 + x * (-107172768 + x * (16623120 + x * (55912 + x * (-269888 + x
    * (14632 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  simp only [h.four]
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_15_zeta {x k d : ℝ} (h : At secondDen x k d) : 1 * ((475 * k ^ 2 + 3072 * k - 1024)
    / (1728 * k ^ 2) * (1 - x)) = (-4718592 + x * (35389440 + x * (-104103936 + x * (139935744 + x
    * (-30988800 + x * (-188027136 + x * (328866912 + x * (-291102768 + x * (161317008 + x *
    (-58423320 + x * (13654926 + x * (-1942551 + x * (147348 + x * (-4275 + x * 0)))))))))))))) /
    d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_16_0 {x k d : ℝ} (h : At secondDen x k d) : 1 * (2 / (3 * k) * (1 - x)) = (0 + x *
    (0 + x * (5308416 + x * (-34504704 + x * (98537472 + x * (-162404352 + x * (170532864 + x *
    (-118692864 + x * (55095552 + x * (-16661376 + x * (3079296 + x * (-300672 + x * (10368 + x *
    0))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring

theorem second_16_one {x k d : ℝ} (h : At secondDen x k d) : 1 * ((1 / 9 - 2 / 3 / k) * (1 - x)) =
    (0 + x * (0 + x * (-5308416 + x * (34504704 + x * (-97652736 + x * (157538304 + x *
    (-158976000 + x * (103182336 + x * (-42183936 + x * (9790848 + x * (-767232 + x * (-164160 + x
    * (38016 + x * (-1728 + x * 0)))))))))))))) / d := by
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [secondDen_eq, ← hs] at hd
  rw [h.arg, ← hd]
  field_simp
  subst hs
  ring


end QED.FourLoop.DressedLoop.Num.Path

end
