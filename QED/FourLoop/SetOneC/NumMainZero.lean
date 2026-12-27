/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumEndZero
public import QED.FourLoop.SetOneC.NumMainFar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the primitive of the main relation at `L = 0`

The coefficients of the primitive `RelMain.cert K` have at most a simple pole at `L = 0`. The poles
occur only with the factors `loopJ L - 1` and `(loopJ L - 1) ^ 2`, so the limit follows from the
values of the inner functions at `L = 0` and from the slope `-1 / 6` of `loopJ`. It is
`limitCert K`, the same as the limit at infinity.
-/

@[expose] public section

open Filter Topology Real Set

namespace QED.FourLoop.DressedLoop.Num
namespace Main
open RelMain Ends

variable {K : ℝ}

/-- The limit at zero of a polynomial plus a multiple of `1 / (L + 4)`. -/
theorem regular (c₀ c₁ c₂ c₃ c₄ c₅ d : ℝ) :
    Tendsto (fun L : ℝ => c₀ + c₁ * L + c₂ * L ^ 2 + c₃ * L ^ 3 + c₄ * L ^ 4 + c₅ * L ^ 5 +
      d * (1 / (L + 4))) (𝓝[>] 0) (𝓝 (c₀ + d * (1 / 4))) := by
  have h : ContinuousAt (fun L : ℝ => c₀ + c₁ * L + c₂ * L ^ 2 + c₃ * L ^ 3 + c₄ * L ^ 4 +
      c₅ * L ^ 5 + d * (1 / (L + 4))) 0 := by
    fun_prop (disch := norm_num)
  simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem nearE0 (hK : 0 < K) : Tendsto (fun L => bE0 K L - (-128*(K - 2)*(K + 4)/(9*K)) * (1 / L))
    (𝓝[>] 0) (𝓝 (64*(25*K^3 + 25*K^2 + 78*K + 48)/(27*K^2) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (64*(25*K^3 + 25*K^2 + 78*K + 48)/(27*K^2)) (-2*(234*K^4 + 12751*K^3 + 36908*K^2
    - 79184*K - 162624)/(81*K^2*(K + 4))) ((39*K^3 + 156*K^2 - 814*K + 488)/(9*K^2)) ((39*K^2 +
    52*K - 84)/(9*K^2)) (0) (0) (0)).congr fun L => ?_
  simp only [bE0]
  ring

theorem nearE1 (hK : 0 < K) : Tendsto (fun L => bE1 K L - (128*(K - 2)*(K + 4)/(9*K)) * (1 / L))
    (𝓝[>] 0) (𝓝 (-64*(24*K^3 + 23*K^2 + 86*K + 48)/(27*K^2) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (-64*(24*K^3 + 23*K^2 + 86*K + 48)/(27*K^2)) (-2*(213*K^5 + 10743*K^4 +
    89448*K^3 + 266064*K^2 + 287104*K + 114688)/(27*K^2*(K + 4)^2)) (-2*(63*K^5 + 591*K^4 +
    4929*K^3 + 28476*K^2 + 65056*K + 29440)/(27*K^2*(K + 4)^2)) (-(3*K^3 + 30*K^2 - 26*K -
    16)/(3*K^2)) (-(3*K^2 + 4*K - 6)/(3*K^2)) (0) (0)).congr fun L => ?_
  simp only [bE1]
  ring

theorem nearF0 (hK : 0 < K) : Tendsto (fun L => bF0 K L - (16*(41*K - 118)/(27*K^2)) * (1 / L))
    (𝓝[>] 0) (𝓝 ((509*K - 1270)/(9*K^2) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular ((509*K - 1270)/(9*K^2)) (-(13*K - 35)/(3*K^2)) (0) (0) (0) (0) (0)).congr fun L
    => ?_
  simp only [bF0]
  ring

theorem nearF1 (hK : 0 < K) : Tendsto (fun L => bF1 K L - (-16*(41*K - 118)/(27*K^2)) * (1 / L))
    (𝓝[>] 0) (𝓝 (16*(170*K^2 + 471*K - 956)/(27*K^2*(K + 4)) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (16*(170*K^2 + 471*K - 956)/(27*K^2*(K + 4))) (-(19*K - 44)/(6*K^2)) ((2*K -
    5)/(2*K^2)) (0) (0) (0) (0)).congr fun L => ?_
  simp only [bF1]
  ring

theorem nearN0 (hK : 0 < K) : Tendsto (fun L => bN0 K L - (16*(7*K^2 - 56*K + 48)/(9*K^2)) * (1 /
    L)) (𝓝[>] 0) (𝓝 ((2803*K^3 + 20880*K^2 + 12944*K - 110592)/(27*K^2*(K + 4)) + -(K +
    16)*(1829*K^2 + 4472*K - 12336)/(81*K^2) * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular ((2803*K^3 + 20880*K^2 + 12944*K - 110592)/(27*K^2*(K + 4))) (2*(13*K^2 + 389*K
    - 910)/(9*K^2)) (-2*(39*K^2 + 91*K - 75)/(9*K^2)) (0) (0) (0) (-(K + 16)*(1829*K^2 + 4472*K -
    12336)/(81*K^2))).congr fun L => ?_
  simp only [bN0]
  ring

theorem nearN1 (hK : 0 < K) : Tendsto (fun L => bN1 K L - (-16*(7*K^2 - 56*K + 48)/(9*K^2)) * (1 /
    L)) (𝓝[>] 0) (𝓝 (16*(384*K^3 + 2577*K^2 + 4541*K + 1748)/(27*K^2*(K + 4)) + 0 * (1 / 4))) :=
    by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (16*(384*K^3 + 2577*K^2 + 4541*K + 1748)/(27*K^2*(K + 4))) ((2091*K^4 +
    37758*K^3 + 211832*K^2 + 434752*K + 207872)/(54*K^2*(K + 4)^2)) ((34*K^2 + 45*K + 29)/(3*K^2))
    ((12*K^2 + 28*K - 21)/(6*K^2)) (0) (0) (0)).congr fun L => ?_
  simp only [bN1]
  ring

theorem nearQ0 (hK : 0 < K) : Tendsto (fun L => bQ0 K L - (0) * (1 / L)) (𝓝[>] 0) (𝓝 (64*(K -
    2)*(K + 4)*(5*K + 28)/(9*K) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (64*(K - 2)*(K + 4)*(5*K + 28)/(9*K)) (-8*(55*K^3 + 292*K^2 + 484*K +
    1168)/(9*K)) (2*(13*K^3 - 56*K^2 + 36*K - 576)/(9*K)) ((39*K^3 + 312*K^2 + 796*K + 280)/(9*K))
    (13*(3*K^2 + 10*K + 4)/(9*K)) (0) (0)).congr fun L => ?_
  simp only [bQ0]
  ring

theorem nearQ1 (hK : 0 < K) : Tendsto (fun L => bQ1 K L - (0) * (1 / L)) (𝓝[>] 0) (𝓝 (-64*(K -
    2)*(K + 4)*(5*K + 28)/(9*K) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (-64*(K - 2)*(K + 4)*(5*K + 28)/(9*K)) (-32*(24*K^3 + 191*K^2 + 371*K -
    132)/(9*K)) (-4*(67*K^3 + 720*K^2 + 1814*K + 336)/(9*K)) (-4*(15*K^3 + 184*K^2 + 512*K +
    190)/(9*K)) (-(K^3 + 14*K^2 + 40*K + 16)/K) (-(3*K^2 + 10*K + 4)/(3*K)) (0)).congr fun L => ?_
  simp only [bQ1]
  ring

theorem nearA0 (hK : 0 < K) : Tendsto (fun L => bA0 K L - (128*(K - 2)*(K + 2)/(9*K^2)) * (1 / L))
    (𝓝[>] 0) (𝓝 (4*(51*K^3 + 328*K^2 - 80*K - 1920)/(9*K^2*(K + 4)) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (4*(51*K^3 + 328*K^2 - 80*K - 1920)/(9*K^2*(K + 4))) (16*(16*K - 15)/(9*K^2))
    (52/(9*K^2)) (0) (0) (0) (0)).congr fun L => ?_
  simp only [bA0]
  ring

theorem nearA1 (hK : 0 < K) : Tendsto (fun L => bA1 K L - (-128*(K - 2)*(K + 2)/(9*K^2)) * (1 /
    L)) (𝓝[>] 0) (𝓝 (128*(K^2 - 6*K - 4)/(9*K^2) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (128*(K^2 - 6*K - 4)/(9*K^2)) (32*(K^2 - 2)/(3*K^2)) (-8*(2*K + 1)/(3*K^2))
    (-4/(3*K^2)) (0) (0) (0)).congr fun L => ?_
  simp only [bA1]
  ring

theorem nearOne0 (hK : 0 < K) : Tendsto (fun L => bOne0 K L - (-6) * (1 / L)) (𝓝[>] 0) (𝓝 (0 +
    -2*(703*K - 4568)/(9*K) * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (0) (184/(9*K)) (0) (0) (0) (0) (-2*(703*K - 4568)/(9*K))).congr fun L => ?_
  simp only [bOne0]
  ring

theorem nearOne1 (hK : 0 < K) : Tendsto (fun L => bOne1 K L - (12) * (1 / L)) (𝓝[>] 0) (𝓝
    (-(355*K^2 - 384*K + 512)/(9*K^2) + -64/3 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (-(355*K^2 - 384*K + 512)/(9*K^2)) ((421*K^3 + 21356*K^2 + 40912*K -
    162624)/(81*K^2*(K + 4))) (-(13*K^2 - 77*K + 244)/(9*K^2)) (-(39*K^2 + 52*K - 84)/(18*K^2))
    (0) (0) (-64/3)).congr fun L => ?_
  simp only [bOne1]
  ring

theorem nearOne2 (hK : 0 < K) : Tendsto (fun L => bOne2 K L - (-6) * (1 / L)) (𝓝[>] 0) (𝓝
    ((401*K^2 + 1024)/(18*K^2) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular ((401*K^2 + 1024)/(18*K^2)) ((4095*K^4 + 78312*K^3 + 449712*K^2 + 937984*K +
    458752)/(108*K^2*(K + 4)^2)) ((375*K^4 + 5847*K^3 + 30060*K^2 + 59008*K + 29440)/(27*K^2*(K +
    4)^2)) (2*(5*K^2 + 4*K - 4)/(3*K^2)) ((3*K^2 + 4*K - 6)/(6*K^2)) (0) (0)).congr fun L => ?_
  simp only [bOne2]
  ring

theorem nearJK0 (hK : 0 < K) : Tendsto (fun L => bJK0 K L - (64*(K - 2)*(K + 4)/(9*K)) * (1 / L))
    (𝓝[>] 0) (𝓝 (0 + -16*(383*K^2 + 1096*K - 1213)/(27*K) * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (0) (2*(13*K^2 + 22*K + 60)/(9*K)) (-13*(3*K^2 + 10*K + 4)/(18*K)) (0) (0) (0)
    (-16*(383*K^2 + 1096*K - 1213)/(27*K))).congr fun L => ?_
  simp only [bJK0]
  ring

theorem nearJK1 (hK : 0 < K) : Tendsto (fun L => bJK1 K L - (-64*(K - 2)*(K + 4)/(9*K)) * (1 / L))
    (𝓝[>] 0) (𝓝 (32*(8*K^2 + 28*K - 43)/(9*K) + 0 * (1 / 4))) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  refine (regular (32*(8*K^2 + 28*K - 43)/(9*K)) (8*(10*K^2 + 38*K + 19)/(9*K)) ((7*K^2 + 26*K +
    4)/(3*K)) ((3*K^2 + 10*K + 4)/(6*K)) (0) (0) (0)).congr fun L => ?_
  simp only [bJK1]
  ring

theorem pairE (hK : 0 < K) : Tendsto (fun L => bE0 K L + loopJ L * bE1 K L) (𝓝[>] 0) (𝓝
    (64*(25*K^3 + 25*K^2 + 78*K + 48)/(27*K^2) + 0 * (1 / 4) + 1 * (-64*(24*K^3 + 23*K^2 + 86*K +
    48)/(27*K^2) + 0 * (1 / 4)) + (128*(K - 2)*(K + 4)/(9*K)) * (-1 / 6))) := by
  refine (((nearE0 hK).add (near_J.mul (nearE1 hK))).add (near_J_slope.const_mul (128*(K - 2)*(K +
    4)/(9*K)))).congr'  ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

theorem pairF (hK : 0 < K) : Tendsto (fun L => bF0 K L + loopJ L * bF1 K L) (𝓝[>] 0) (𝓝 ((509*K -
    1270)/(9*K^2) + 0 * (1 / 4) + 1 * (16*(170*K^2 + 471*K - 956)/(27*K^2*(K + 4)) + 0 * (1 / 4))
    + (-16*(41*K - 118)/(27*K^2)) * (-1 / 6))) := by
  refine (((nearF0 hK).add (near_J.mul (nearF1 hK))).add (near_J_slope.const_mul (-16*(41*K -
    118)/(27*K^2)))).congr'  ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

theorem pairN (hK : 0 < K) : Tendsto (fun L => bN0 K L + loopJ L * bN1 K L) (𝓝[>] 0) (𝓝 ((2803*K^3
    + 20880*K^2 + 12944*K - 110592)/(27*K^2*(K + 4)) + -(K + 16)*(1829*K^2 + 4472*K -
    12336)/(81*K^2) * (1 / 4) + 1 * (16*(384*K^3 + 2577*K^2 + 4541*K + 1748)/(27*K^2*(K + 4)) + 0
    * (1 / 4)) + (-16*(7*K^2 - 56*K + 48)/(9*K^2)) * (-1 / 6))) := by
  refine (((nearN0 hK).add (near_J.mul (nearN1 hK))).add (near_J_slope.const_mul (-16*(7*K^2 -
    56*K + 48)/(9*K^2)))).congr'  ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

theorem pairQ (hK : 0 < K) : Tendsto (fun L => bQ0 K L + loopJ L * bQ1 K L) (𝓝[>] 0) (𝓝 (64*(K -
    2)*(K + 4)*(5*K + 28)/(9*K) + 0 * (1 / 4) + 1 * (-64*(K - 2)*(K + 4)*(5*K + 28)/(9*K) + 0 * (1
    / 4)) + (0) * (-1 / 6))) := by
  refine (((nearQ0 hK).add (near_J.mul (nearQ1 hK))).add (near_J_slope.const_mul (0))).congr'  ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

theorem pairA (hK : 0 < K) : Tendsto (fun L => bA0 K L + loopJ L * bA1 K L) (𝓝[>] 0) (𝓝 (4*(51*K^3
    + 328*K^2 - 80*K - 1920)/(9*K^2*(K + 4)) + 0 * (1 / 4) + 1 * (128*(K^2 - 6*K - 4)/(9*K^2) + 0
    * (1 / 4)) + (-128*(K - 2)*(K + 2)/(9*K^2)) * (-1 / 6))) := by
  refine (((nearA0 hK).add (near_J.mul (nearA1 hK))).add (near_J_slope.const_mul (-128*(K - 2)*(K
    + 2)/(9*K^2)))).congr'  ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

theorem pairJK (hK : 0 < K) : Tendsto (fun L => bJK0 K L + loopJ L * bJK1 K L) (𝓝[>] 0) (𝓝 (0 +
    -16*(383*K^2 + 1096*K - 1213)/(27*K) * (1 / 4) + 1 * (32*(8*K^2 + 28*K - 43)/(9*K) + 0 * (1 /
    4)) + (-64*(K - 2)*(K + 4)/(9*K)) * (-1 / 6))) := by
  refine (((nearJK0 hK).add (near_J.mul (nearJK1 hK))).add (near_J_slope.const_mul (-64*(K - 2)*(K
    + 4)/(9*K)))).congr'  ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

theorem pairOne (hK : 0 < K) : Tendsto (fun L => bOne0 K L + loopJ L * bOne1 K L + loopJ L ^ 2 *
    bOne2 K L) (𝓝[>] 0) (𝓝 (0 + -2*(703*K - 4568)/(9*K) * (1 / 4) + 1 * (-(355*K^2 - 384*K +
    512)/(9*K^2) + -64/3 * (1 / 4)) + 1 ^ 2 * ((401*K^2 + 1024)/(18*K^2) + 0 * (1 / 4)) + -6 * ((1
    - 1) * (-1 / 6)))) := by
  refine ((((nearOne0 hK).add (near_J.mul (nearOne1 hK))).add ((near_J.pow 2).mul (nearOne2
    hK))).add (((near_J.sub_const 1).mul near_J_slope).const_mul (-6))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h0 : L ≠ 0 := ne_of_gt hL
  field_simp
  ring

/-- **The limit at zero.** The primitive of the main relation tends to `limitCert K`. -/
theorem tendsto_cert_zero (hK : 0 < K) : Tendsto (cert K) (𝓝[>] 0) (𝓝 (limitCert K)) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  have h := ((((((near_E hK).mul (pairE hK)).add ((near_F hK).mul (pairF hK))).add
    ((near_N hK.le).mul (pairN hK))).add ((near_Q hK.le).mul (pairQ hK))).add
    ((near_A hK.le).mul (pairA hK))).add
    ((pairOne hK).add ((pairJK hK).const_mul (loopJ K)))
  refine (h.congr fun L => ?_).trans_eq ?_
  · rw [cert]
    ring
  · rw [funQ_zero_eq hK, limitCert]
    congr 1
    field_simp
    ring

end Main
end QED.FourLoop.DressedLoop.Num
end
