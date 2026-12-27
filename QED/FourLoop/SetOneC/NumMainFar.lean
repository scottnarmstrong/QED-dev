/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumMainOrder
public import QED.FourLoop.SetOneC.NumRelMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the primitive of the main relation for large `L`

`FarTable K` contains the expansions of the inner functions and of `loopJ` in `1 / L`, up to the
orders that the main relation needs. From these expansions the primitive `RelMain.cert K` of the
main relation has the limit `limitCert K` at infinity: the terms that grow cancel.
-/

@[expose] public section

open Filter Topology Real

namespace QED.FourLoop.DressedLoop.Num
namespace Main
open RelMain

/-- The expansions of the inner functions for large `L`. The remainders tend to zero, also after
multiplication by the power of `L` in the statement and by any power of the logarithm. -/
structure FarTable (K : ℝ) : Prop where
  E : Small fun L => (funE K L - (log L / L + ((K - 2) * log L + (2 - 2 * K)) / L ^ 2 +
    ((K ^ 2 - 8 * K + 6) * log L + (-3 * K ^ 2 + 16 * K - 7)) / L ^ 3)) * L ^ 3
  J : Small fun L => (loopJ L - (2 * log L / L + (-4 * log L + 4) / L ^ 2 +
    (12 * log L - 14) / L ^ 3)) * L ^ 3
  Q : Small fun L => (funQ K L - (loopJ K / 2 / L ^ 2 +
    (2 * log L - 2 - (K / 2 + 3) * loopJ K) / L ^ 3 +
    (-18 * log L + (21 - 3 * K) + (K ^ 2 / 2 + 5 * K + 15) * loopJ K) / L ^ 4)) * L ^ 4
  N : Small fun L => (funN K L - ((2 * K * log L - 2 * K) / L +
    (2 * K * (K - 4) * log L - K * (5 * K - 12)) / L ^ 2)) * L ^ 2
  A : Small fun L => (funA K L - ((K * log L + K - K * (K + 4) / 2 * loopJ K) / L +
    (-(K * (K + 8) / 2) * log L - K ^ 2 / 4 + K * (K + 4) * (K + 6) / 4 * loopJ K) / L ^ 2)) * L ^ 2
  F : Small fun L => (funF K L - (2 * K * log L + (-(4 * K) * log L - K * (K - 4)) / L)) * L

/-- The common limit of the primitive of the main relation at `L = 0` and at infinity. -/
noncomputable def limitCert (K : ℝ) : ℝ :=
  -2 / (9 * K) * ((122 * K ^ 2 + 272 * K - 78) * loopJ K + 277 * K - 1334)

theorem twoE (K : ℝ) (h : Small fun L => (funE K L - (log L / L + ((K - 2) * log L + (2 - 2 * K)) /
    L ^ 2 +
    ((K ^ 2 - 8 * K + 6) * log L + (-3 * K ^ 2 + 16 * K - 7)) / L ^ 3)) * L ^ 3) :
    Two (fun L => L * funE K L)
      (fun L => 1 * log L + 0)
      (fun L => (K - 2) * log L + (2 - 2 * K))
      (fun L => (K ^ 2 - 8 * K + 6) * log L + (-3 * K ^ 2 + 16 * K - 7)) :=
  ⟨moderate_line _ _, moderate_line _ _, moderate_line _ _, h.congr fun L hL => by field_simp; ring⟩

theorem twoJ (h : Small fun L => (loopJ L - (2 * log L / L + (-4 * log L + 4) / L ^ 2 +
    (12 * log L - 14) / L ^ 3)) * L ^ 3) :
    Two (fun L => L * loopJ L)
      (fun L => 2 * log L + 0)
      (fun L => -4 * log L + 4)
      (fun L => 12 * log L + -14) :=
  ⟨moderate_line _ _, moderate_line _ _, moderate_line _ _, h.congr fun L hL => by field_simp; ring⟩

theorem twoQ (K : ℝ) (h : Small fun L => (funQ K L - (loopJ K / 2 / L ^ 2 +
    (2 * log L - 2 - (K / 2 + 3) * loopJ K) / L ^ 3 +
    (-18 * log L + (21 - 3 * K) + (K ^ 2 / 2 + 5 * K + 15) * loopJ K) / L ^ 4)) * L ^ 4) :
    Two (fun L => L ^ 2 * funQ K L)
      (fun L => 0 * log L + loopJ K / 2)
      (fun L => 2 * log L + (-2 - (K / 2 + 3) * loopJ K))
      (fun L => -18 * log L + (21 - 3 * K + (K ^ 2 / 2 + 5 * K + 15) * loopJ K)) :=
  ⟨moderate_line _ _, moderate_line _ _, moderate_line _ _, h.congr fun L hL => by field_simp; ring⟩

theorem oneN (K : ℝ) (h : Small fun L => (funN K L - ((2 * K * log L - 2 * K) / L +
    (2 * K * (K - 4) * log L - K * (5 * K - 12)) / L ^ 2)) * L ^ 2) :
    One (fun L => L * funN K L)
      (fun L => 2 * K * log L + -(2 * K))
      (fun L => 2 * K * (K - 4) * log L + -(K * (5 * K - 12))) :=
  ⟨moderate_line _ _, moderate_line _ _, h.congr fun L hL => by field_simp; ring⟩

theorem oneA (K : ℝ) (h : Small fun L => (funA K L - ((K * log L + K - K * (K + 4) / 2 * loopJ K) /
    L +
    (-(K * (K + 8) / 2) * log L - K ^ 2 / 4 + K * (K + 4) * (K + 6) / 4 * loopJ K) / L ^ 2)) * L ^
      2) :
    One (fun L => L * funA K L)
      (fun L => K * log L + (K - K * (K + 4) / 2 * loopJ K))
      (fun L => -(K * (K + 8) / 2) * log L + (-(K ^ 2 / 4) + K * (K + 4) * (K + 6) / 4 * loopJ K))
        :=
  ⟨moderate_line _ _, moderate_line _ _, h.congr fun L hL => by field_simp; ring⟩

theorem oneF (K : ℝ) (h : Small fun L => (funF K L - (2 * K * log L + (-(4 * K) * log L - K * (K -
    4)) / L)) * L) :
    One (fun L => funF K L)
      (fun L => 2 * K * log L + 0)
      (fun L => -(4 * K) * log L + -(K * (K - 4))) :=
  ⟨moderate_line _ _, moderate_line _ _, h.congr fun L hL => by field_simp; ring⟩

theorem two_one : Two (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) :=
  ⟨moderate_const _, moderate_const _, moderate_const _,
    (small_inv.const 0).congr fun L _ => by ring⟩

/-- The part of the term `bE0` of the primitive that does not tend to zero. -/
noncomputable def growE0 (K L : ℝ) : ℝ := ((39*K^2 + 52*K - 84)/(9*K^2)) * (L ^ 2 * (1 * log L +
    0) + L * ((K - 2) * log L + (2 - 2 * K)) + ((K ^ 2 - 8 * K + 6) * log L + (-3 * K ^ 2 + 16 * K
    - 7))) + ((39*K^3 + 156*K^2 - 814*K + 488)/(9*K^2)) * (L * (1 * log L + 0) + ((K - 2) * log L
    + (2 - 2 * K))) + (-2*(234*K^4 + 12751*K^3 + 36908*K^2 - 79184*K - 162624)/(81*K^2*(K + 4))) *
    (1 * log L + 0)

theorem farE0 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * funE K L) * (bE0 K L / L ^ 1) - growE0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (twoE K h.E).poly (b := fun L => bE0 K L / L ^ 1) ((39*K^2 + 52*K - 84)/(9*K^2)) ((39*K^3
      + 156*K^2 - 814*K + 488)/(9*K^2)) (-2*(234*K^4 + 12751*K^3 + 36908*K^2 - 79184*K -
      162624)/(81*K^2*(K + 4))) (small_tail (64*(25*K^3 + 25*K^2 + 78*K + 48)/(27*K^2)) (-128*(K -
      2)*(K + 4)/(9*K)) (0) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bE0]
      field_simp
      ring

/-- The part of the term `bE1` of the primitive that does not tend to zero. -/
noncomputable def growE1 (K L : ℝ) : ℝ := (-(3*K^2 + 4*K - 6)/(3*K^2)) * (L ^ 2 * ((1 * log L + 0)
    * (2 * log L + 0)) + L * ((1 * log L + 0) * (-4 * log L + 4) + ((K - 2) * log L + (2 - 2 * K))
    * (2 * log L + 0)) + ((1 * log L + 0) * (12 * log L + -14) + ((K - 2) * log L + (2 - 2 * K)) *
    (-4 * log L + 4) + ((K ^ 2 - 8 * K + 6) * log L + (-3 * K ^ 2 + 16 * K - 7)) * (2 * log L +
    0))) + (-(3*K^3 + 30*K^2 - 26*K - 16)/(3*K^2)) * (L * ((1 * log L + 0) * (2 * log L + 0)) +
    ((1 * log L + 0) * (-4 * log L + 4) + ((K - 2) * log L + (2 - 2 * K)) * (2 * log L + 0))) +
    (-2*(63*K^5 + 591*K^4 + 4929*K^3 + 28476*K^2 + 65056*K + 29440)/(27*K^2*(K + 4)^2)) * ((1 *
    log L + 0) * (2 * log L + 0))

theorem farE1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * funE K L) * (L * loopJ L) * (bE1 K L / L ^ 2) - growE1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact ((twoE K h.E).mul (twoJ h.J)).poly (b := fun L => bE1 K L / L ^ 2) (-(3*K^2 + 4*K -
      6)/(3*K^2)) (-(3*K^3 + 30*K^2 - 26*K - 16)/(3*K^2)) (-2*(63*K^5 + 591*K^4 + 4929*K^3 +
      28476*K^2 + 65056*K + 29440)/(27*K^2*(K + 4)^2)) (small_tail (-2*(213*K^5 + 10743*K^4 +
      89448*K^3 + 266064*K^2 + 287104*K + 114688)/(27*K^2*(K + 4)^2)) (-64*(24*K^3 + 23*K^2 + 86*K
      + 48)/(27*K^2)) (128*(K - 2)*(K + 4)/(9*K)) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bE1]
      field_simp
      ring

/-- The part of the term `bF0` of the primitive that does not tend to zero. -/
noncomputable def growF0 (K L : ℝ) : ℝ := (-(13*K - 35)/(3*K^2)) * (L * (2 * K * log L + 0) + (-(4
    * K) * log L + -(K * (K - 4)))) + ((509*K - 1270)/(9*K^2)) * (2 * K * log L + 0)

theorem farF0 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => funF K L * (bF0 K L / L ^ 0) - growF0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (oneF K h.F).poly (b := fun L => bF0 K L / L ^ 0) (-(13*K - 35)/(3*K^2)) ((509*K -
      1270)/(9*K^2)) (small_tail (16*(41*K - 118)/(27*K^2)) (0) (0) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bF0]
      field_simp
      ring

/-- The part of the term `bF1` of the primitive that does not tend to zero. -/
noncomputable def growF1 (K L : ℝ) : ℝ := ((2*K - 5)/(2*K^2)) * (L * ((2 * K * log L + 0) * (2 *
    log L + 0)) + ((2 * K * log L + 0) * (-4 * log L + 4) + (-(4 * K) * log L + -(K * (K - 4))) *
    (2 * log L + 0))) + (-(19*K - 44)/(6*K^2)) * ((2 * K * log L + 0) * (2 * log L + 0))

theorem farF1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => funF K L * (L * loopJ L) * (bF1 K L / L ^ 1) - growF1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact ((oneF K h.F).mul (twoJ h.J).one).poly (b := fun L => bF1 K L / L ^ 1) ((2*K - 5)/(2*K^2))
      (-(19*K - 44)/(6*K^2)) (small_tail (16*(170*K^2 + 471*K - 956)/(27*K^2*(K + 4))) (-16*(41*K
      - 118)/(27*K^2)) (0) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bF1]
      field_simp
      ring

/-- The part of the term `bN0` of the primitive that does not tend to zero. -/
noncomputable def growN0 (K L : ℝ) : ℝ := (-2*(39*K^2 + 91*K - 75)/(9*K^2)) * (L * (2 * K * log L
    + -(2 * K)) + (2 * K * (K - 4) * log L + -(K * (5 * K - 12)))) + (2*(13*K^2 + 389*K -
    910)/(9*K^2)) * (2 * K * log L + -(2 * K))

theorem farN0 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * funN K L) * (bN0 K L / L ^ 1) - growN0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (oneN K h.N).poly (b := fun L => bN0 K L / L ^ 1) (-2*(39*K^2 + 91*K - 75)/(9*K^2))
      (2*(13*K^2 + 389*K - 910)/(9*K^2)) (small_tail ((2803*K^3 + 20880*K^2 + 12944*K -
      110592)/(27*K^2*(K + 4))) (16*(7*K^2 - 56*K + 48)/(9*K^2)) (0) (0) (-(K + 16)*(1829*K^2 +
      4472*K - 12336)/(81*K^2))) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bN0]
      field_simp
      ring

/-- The part of the term `bN1` of the primitive that does not tend to zero. -/
noncomputable def growN1 (K L : ℝ) : ℝ := ((12*K^2 + 28*K - 21)/(6*K^2)) * (L * ((2 * K * log L +
    -(2 * K)) * (2 * log L + 0)) + ((2 * K * log L + -(2 * K)) * (-4 * log L + 4) + (2 * K * (K -
    4) * log L + -(K * (5 * K - 12))) * (2 * log L + 0))) + ((34*K^2 + 45*K + 29)/(3*K^2)) * ((2 *
    K * log L + -(2 * K)) * (2 * log L + 0))

theorem farN1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * funN K L) * (L * loopJ L) * (bN1 K L / L ^ 2) - growN1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact ((oneN K h.N).mul (twoJ h.J).one).poly (b := fun L => bN1 K L / L ^ 2) ((12*K^2 + 28*K -
      21)/(6*K^2)) ((34*K^2 + 45*K + 29)/(3*K^2)) (small_tail ((2091*K^4 + 37758*K^3 + 211832*K^2
      + 434752*K + 207872)/(54*K^2*(K + 4)^2)) (16*(384*K^3 + 2577*K^2 + 4541*K + 1748)/(27*K^2*(K
      + 4))) (-16*(7*K^2 - 56*K + 48)/(9*K^2)) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bN1]
      field_simp
      ring

/-- The part of the term `bQ0` of the primitive that does not tend to zero. -/
noncomputable def growQ0 (K L : ℝ) : ℝ := (13*(3*K^2 + 10*K + 4)/(9*K)) * (L ^ 2 * (0 * log L +
    loopJ K / 2) + L * (2 * log L + (-2 - (K / 2 + 3) * loopJ K)) + (-18 * log L + (21 - 3 * K +
    (K ^ 2 / 2 + 5 * K + 15) * loopJ K))) + ((39*K^3 + 312*K^2 + 796*K + 280)/(9*K)) * (L * (0 *
    log L + loopJ K / 2) + (2 * log L + (-2 - (K / 2 + 3) * loopJ K))) + (2*(13*K^3 - 56*K^2 +
    36*K - 576)/(9*K)) * (0 * log L + loopJ K / 2)

theorem farQ0 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L ^ 2 * funQ K L) * (bQ0 K L / L ^ 2) - growQ0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (twoQ K h.Q).poly (b := fun L => bQ0 K L / L ^ 2) (13*(3*K^2 + 10*K + 4)/(9*K)) ((39*K^3 +
      312*K^2 + 796*K + 280)/(9*K)) (2*(13*K^3 - 56*K^2 + 36*K - 576)/(9*K)) (small_tail
      (-8*(55*K^3 + 292*K^2 + 484*K + 1168)/(9*K)) (64*(K - 2)*(K + 4)*(5*K + 28)/(9*K)) (0) (0)
      (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bQ0]
      field_simp
      ring

/-- The part of the term `bQ1` of the primitive that does not tend to zero. -/
noncomputable def growQ1 (K L : ℝ) : ℝ := (-(3*K^2 + 10*K + 4)/(3*K)) * (L ^ 2 * ((0 * log L +
    loopJ K / 2) * (2 * log L + 0)) + L * ((0 * log L + loopJ K / 2) * (-4 * log L + 4) + (2 * log
    L + (-2 - (K / 2 + 3) * loopJ K)) * (2 * log L + 0)) + ((0 * log L + loopJ K / 2) * (12 * log
    L + -14) + (2 * log L + (-2 - (K / 2 + 3) * loopJ K)) * (-4 * log L + 4) + (-18 * log L + (21
    - 3 * K + (K ^ 2 / 2 + 5 * K + 15) * loopJ K)) * (2 * log L + 0))) + (-(K^3 + 14*K^2 + 40*K +
    16)/K) * (L * ((0 * log L + loopJ K / 2) * (2 * log L + 0)) + ((0 * log L + loopJ K / 2) * (-4
    * log L + 4) + (2 * log L + (-2 - (K / 2 + 3) * loopJ K)) * (2 * log L + 0))) + (-4*(15*K^3 +
    184*K^2 + 512*K + 190)/(9*K)) * ((0 * log L + loopJ K / 2) * (2 * log L + 0))

theorem farQ1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L ^ 2 * funQ K L) * (L * loopJ L) * (bQ1 K L / L ^ 3) - growQ1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact ((twoQ K h.Q).mul (twoJ h.J)).poly (b := fun L => bQ1 K L / L ^ 3) (-(3*K^2 + 10*K +
      4)/(3*K)) (-(K^3 + 14*K^2 + 40*K + 16)/K) (-4*(15*K^3 + 184*K^2 + 512*K + 190)/(9*K))
      (small_tail (-4*(67*K^3 + 720*K^2 + 1814*K + 336)/(9*K)) (-32*(24*K^3 + 191*K^2 + 371*K -
      132)/(9*K)) (-64*(K - 2)*(K + 4)*(5*K + 28)/(9*K)) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bQ1]
      field_simp
      ring

/-- The part of the term `bA0` of the primitive that does not tend to zero. -/
noncomputable def growA0 (K L : ℝ) : ℝ := (52/(9*K^2)) * (L * (K * log L + (K - K * (K + 4) / 2 *
    loopJ K)) + (-(K * (K + 8) / 2) * log L + (-(K ^ 2 / 4) + K * (K + 4) * (K + 6) / 4 * loopJ
    K))) + (16*(16*K - 15)/(9*K^2)) * (K * log L + (K - K * (K + 4) / 2 * loopJ K))

theorem farA0 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * funA K L) * (bA0 K L / L ^ 1) - growA0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (oneA K h.A).poly (b := fun L => bA0 K L / L ^ 1) (52/(9*K^2)) (16*(16*K - 15)/(9*K^2))
      (small_tail (4*(51*K^3 + 328*K^2 - 80*K - 1920)/(9*K^2*(K + 4))) (128*(K - 2)*(K +
      2)/(9*K^2)) (0) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bA0]
      field_simp
      ring

/-- The part of the term `bA1` of the primitive that does not tend to zero. -/
noncomputable def growA1 (K L : ℝ) : ℝ := (-4/(3*K^2)) * (L * ((K * log L + (K - K * (K + 4) / 2 *
    loopJ K)) * (2 * log L + 0)) + ((K * log L + (K - K * (K + 4) / 2 * loopJ K)) * (-4 * log L +
    4) + (-(K * (K + 8) / 2) * log L + (-(K ^ 2 / 4) + K * (K + 4) * (K + 6) / 4 * loopJ K)) * (2
    * log L + 0))) + (-8*(2*K + 1)/(3*K^2)) * ((K * log L + (K - K * (K + 4) / 2 * loopJ K)) * (2
    * log L + 0))

theorem farA1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * funA K L) * (L * loopJ L) * (bA1 K L / L ^ 2) - growA1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact ((oneA K h.A).mul (twoJ h.J).one).poly (b := fun L => bA1 K L / L ^ 2) (-4/(3*K^2))
      (-8*(2*K + 1)/(3*K^2)) (small_tail (32*(K^2 - 2)/(3*K^2)) (128*(K^2 - 6*K - 4)/(9*K^2))
      (-128*(K - 2)*(K + 2)/(9*K^2)) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bA1]
      field_simp
      ring

/-- The part of the term `bOne0` of the primitive that does not tend to zero. -/
noncomputable def growOne0 (K L : ℝ) : ℝ := (0) * (L ^ 2 * 1 + L * 0 + 0) + (184/(9*K)) * (L * 1 +
    0) + (0) * 1

theorem farOne0 {K : ℝ} (hK : 0 < K) :
    Small fun L => 1 * (bOne0 K L / L ^ 0) - growOne0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (two_one).poly (b := fun L => bOne0 K L / L ^ 0) (0) (184/(9*K)) (0) (small_tail (-6) (0)
      (0) (-2*(703*K - 4568)/(9*K)) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bOne0]
      field_simp
      ring

/-- The part of the term `bOne1` of the primitive that does not tend to zero. -/
noncomputable def growOne1 (K L : ℝ) : ℝ := (-(39*K^2 + 52*K - 84)/(18*K^2)) * (L ^ 2 * (2 * log L
    + 0) + L * (-4 * log L + 4) + (12 * log L + -14)) + (-(13*K^2 - 77*K + 244)/(9*K^2)) * (L * (2
    * log L + 0) + (-4 * log L + 4)) + ((421*K^3 + 21356*K^2 + 40912*K - 162624)/(81*K^2*(K + 4)))
    * (2 * log L + 0)

theorem farOne1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * loopJ L) * (bOne1 K L / L ^ 1) - growOne1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact (twoJ h.J).poly (b := fun L => bOne1 K L / L ^ 1) (-(39*K^2 + 52*K - 84)/(18*K^2))
      (-(13*K^2 - 77*K + 244)/(9*K^2)) ((421*K^3 + 21356*K^2 + 40912*K - 162624)/(81*K^2*(K + 4)))
      (small_tail (-(355*K^2 - 384*K + 512)/(9*K^2)) (12) (0) (0) (-64/3)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bOne1]
      field_simp
      ring

/-- The part of the term `bOne2` of the primitive that does not tend to zero. -/
noncomputable def growOne2 (K L : ℝ) : ℝ := ((3*K^2 + 4*K - 6)/(6*K^2)) * (L ^ 2 * ((2 * log L +
    0) * (2 * log L + 0)) + L * ((2 * log L + 0) * (-4 * log L + 4) + (-4 * log L + 4) * (2 * log
    L + 0)) + ((2 * log L + 0) * (12 * log L + -14) + (-4 * log L + 4) * (-4 * log L + 4) + (12 *
    log L + -14) * (2 * log L + 0))) + (2*(5*K^2 + 4*K - 4)/(3*K^2)) * (L * ((2 * log L + 0) * (2
    * log L + 0)) + ((2 * log L + 0) * (-4 * log L + 4) + (-4 * log L + 4) * (2 * log L + 0))) +
    ((375*K^4 + 5847*K^3 + 30060*K^2 + 59008*K + 29440)/(27*K^2*(K + 4)^2)) * ((2 * log L + 0) *
    (2 * log L + 0))

theorem farOne2 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => (L * loopJ L) * (L * loopJ L) * (bOne2 K L / L ^ 2) - growOne2 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  exact ((twoJ h.J).mul (twoJ h.J)).poly (b := fun L => bOne2 K L / L ^ 2) ((3*K^2 + 4*K -
      6)/(6*K^2)) (2*(5*K^2 + 4*K - 4)/(3*K^2)) ((375*K^4 + 5847*K^3 + 30060*K^2 + 59008*K +
      29440)/(27*K^2*(K + 4)^2)) (small_tail ((4095*K^4 + 78312*K^3 + 449712*K^2 + 937984*K +
      458752)/(108*K^2*(K + 4)^2)) ((401*K^2 + 1024)/(18*K^2)) (-6) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bOne2]
      field_simp
      ring

/-- The part of the term `bJK0` of the primitive that does not tend to zero. -/
noncomputable def growJK0 (K L : ℝ) : ℝ :=
    loopJ K * ((-13*(3*K^2 + 10*K + 4)/(18*K)) * (L ^ 2 * 1 + L * 0 +
    0) + (2*(13*K^2 + 22*K + 60)/(9*K)) * (L * 1 + 0) + (0) * 1)

theorem farJK0 {K : ℝ} (hK : 0 < K) :
    Small fun L => loopJ K * 1 * (bJK0 K L / L ^ 0) - growJK0 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  have h := (two_one).poly (b := fun L => bJK0 K L / L ^ 0) (-13*(3*K^2 + 10*K + 4)/(18*K))
    (2*(13*K^2
      + 22*K + 60)/(9*K)) (0) (small_tail (64*(K - 2)*(K + 4)/(9*K)) (0) (0) (-16*(383*K^2 +
      1096*K - 1213)/(27*K)) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bJK0]
      field_simp
      ring
  refine (h.const (loopJ K)).congr fun L _ => ?_
  rw [growJK0]
  ring

/-- The part of the term `bJK1` of the primitive that does not tend to zero. -/
noncomputable def growJK1 (K L : ℝ) : ℝ :=
    loopJ K * (((3*K^2 + 10*K + 4)/(6*K)) * (L ^ 2 * (2 * log L + 0) +
    L * (-4 * log L + 4) + (12 * log L + -14)) + ((7*K^2 + 26*K + 4)/(3*K)) * (L * (2 * log L + 0)
    + (-4 * log L + 4)) + (8*(10*K^2 + 38*K + 19)/(9*K)) * (2 * log L + 0))

theorem farJK1 {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Small fun L => loopJ K * (L * loopJ L) * (bJK1 K L / L ^ 1) - growJK1 K L := by
  have hK4 : K + 4 ≠ 0 := by positivity
  have h := (twoJ h.J).poly (b := fun L => bJK1 K L / L ^ 1) ((3*K^2 + 10*K + 4)/(6*K)) ((7*K^2 +
    26*K
      + 4)/(3*K)) (8*(10*K^2 + 38*K + 19)/(9*K)) (small_tail (32*(8*K^2 + 28*K - 43)/(9*K))
      (-64*(K - 2)*(K + 4)/(9*K)) (0) (0) (0)) fun L hL => by
      have hL4 : L + 4 ≠ 0 := by positivity
      simp only [bJK1]
      field_simp
      ring
  refine (h.const (loopJ K)).congr fun L _ => ?_
  rw [growJK1]
  ring

/-- The growing parts cancel, and the constant that remains is `limitCert K`. -/
theorem grow_sum {K L : ℝ} (hK : 0 < K) (_hL : 0 < L) :
    growE0 K L + growE1 K L + growF0 K L + growF1 K L + growN0 K L + growN1 K L + growQ0 K L +
      growQ1 K L + growA0 K L + growA1 K L + growOne0 K L + growOne1 K L + growOne2 K L +
      growJK0 K L + growJK1 K L =
      limitCert K := by
  have hK4 : K + 4 ≠ 0 := by positivity
  simp only [growE0, growE1, growF0, growF1, growN0, growN1, growQ0, growQ1, growA0, growA1,
    growOne0, growOne1, growOne2, growJK0, growJK1, limitCert]
  field_simp
  ring

/-- **The limit at infinity.** The primitive of the main relation tends to `limitCert K`. -/
theorem tendsto_cert_far {K : ℝ} (hK : 0 < K) (h : FarTable K) :
    Tendsto (cert K) atTop (𝓝 (limitCert K)) := by
  have hs : Small fun L => cert K L - limitCert K := by
    refine (((((((((((((((farE0 hK h).add (farE1 hK h)).add (farF0 hK h)).add (farF1 hK h)).add
      (farN0
      hK h)).add (farN1 hK h)).add (farQ0 hK h)).add (farQ1 hK h)).add (farA0 hK h)).add
      (farA1 hK h)).add (farOne0 hK)).add (farOne1 hK h)).add (farOne2 hK h)).add (farJK0
      hK)).add (farJK1 hK h)).congr fun L hL => ?_
    have key := grow_sum hK hL
    have e0 : (L * funE K L) * (bE0 K L / L ^ 1) = funE K L * bE0 K L := by
      field_simp
    have e1 : (L * funE K L) * (L * loopJ L) * (bE1 K L / L ^ 2) = funE K L * loopJ L * bE1 K L :=
      by
      field_simp
    have e2 : funF K L * (bF0 K L / L ^ 0) = funF K L * bF0 K L := by
      field_simp
    have e3 : funF K L * (L * loopJ L) * (bF1 K L / L ^ 1) = funF K L * loopJ L * bF1 K L := by
      field_simp
    have e4 : (L * funN K L) * (bN0 K L / L ^ 1) = funN K L * bN0 K L := by
      field_simp
    have e5 : (L * funN K L) * (L * loopJ L) * (bN1 K L / L ^ 2) = funN K L * loopJ L * bN1 K L :=
      by
      field_simp
    have e6 : (L ^ 2 * funQ K L) * (bQ0 K L / L ^ 2) = funQ K L * bQ0 K L := by
      field_simp
    have e7 : (L ^ 2 * funQ K L) * (L * loopJ L) * (bQ1 K L / L ^ 3) = funQ K L * loopJ L * bQ1 K L
      := by
      field_simp
    have e8 : (L * funA K L) * (bA0 K L / L ^ 1) = funA K L * bA0 K L := by
      field_simp
    have e9 : (L * funA K L) * (L * loopJ L) * (bA1 K L / L ^ 2) = funA K L * loopJ L * bA1 K L :=
      by
      field_simp
    have e10 : 1 * (bOne0 K L / L ^ 0) = 1 * bOne0 K L := by
      field_simp
    have e11 : (L * loopJ L) * (bOne1 K L / L ^ 1) = 1 * loopJ L * bOne1 K L := by
      field_simp
    have e12 : (L * loopJ L) * (L * loopJ L) * (bOne2 K L / L ^ 2) = 1 * loopJ L ^ 2 * bOne2 K L :=
      by
      field_simp
    have e13 : loopJ K * 1 * (bJK0 K L / L ^ 0) = loopJ K * bJK0 K L := by
      field_simp
    have e14 : loopJ K * (L * loopJ L) * (bJK1 K L / L ^ 1) = loopJ K * loopJ L * bJK1 K L := by
      field_simp
    rw [cert]
    linear_combination e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10 + e11 + e12 +
      e13 + e14 - key
  simpa using hs.tendsto.add_const (limitCert K)

end Main
end QED.FourLoop.DressedLoop.Num
end
