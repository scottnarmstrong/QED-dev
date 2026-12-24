/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The merged `f3h` numerator at `d = 4` in block variables (generated data)

For a self-energy block of `f3h` (photon parameter `a`, electron parameter `e`) the block variables
are `w = 1 / (a + e)`, `x = e / (a + e)` and `δ = a * x`, so that `w * δ = x * (1 - x)`. Block `1`
has the lines `1, 4` and block `2` the lines `2, 5` of `SetETraceKinematics.lean`. The outer loop
keeps `D₀ = k²` and `D₃ = (k - p)² + 1`.

Lift every label of `f3hTarget` at `d = 4` and of `f3hScalelessRemainder` to the parent powers
`(1, 1, 1 | 4, 2, 2)` and integrate the loops `k₂`, `k₃` at fixed `k` against their Gaussian
weights, with the sign `(-1) ^ (sum of the label)` of the Euclidean denominators. The result is
`f3hNum D₀ D₃ w₁ x₁ w₂ x₂` times `(w₁ * w₂) ^ 2` and the weight
`exp (-(e₁² w₁) - e₂² w₂ - a₀ D₀ - b D₃)`, with `b = a₃ + δ₁ + δ₂`, up to one constant.
`f3hNum` is a polynomial with 496 terms, given here by its coefficients `f3hCij` of 
`D₀ ^ i * D₃ ^ j`.

**What this file does not prove.** The coefficients come from an offline computation. Their equality
with the lift of `f3hTarget` is not proved in Lean, and (HE₆) does not assume it. No statement here
is about integrals.

`f3hShell p w x` is the leading ultraviolet term of `p` at `w → ∞` completed by the on-shell mass
term (`docs/campaign/SETE-E6P0.md`, section 4, repair 1). For `p` affine in `w`, whose leading
coefficient is linear in `x`, this coefficient is `m * (1 + 3 * x) + n * (3 * x - 2)` with
`m = f3hMass p`, `n = f3hContact p`, and the completion adds `m * x * (1 + x) * (2 - x)`.
-/

@[expose] public noncomputable section

namespace QED.ThreeLoopE.F3hRepair

/-! ### The coefficients -/

/-- Coefficient of `D₀ ^ 0 * D₃ ^ 1` in `f3hNum` (generated). -/
def f3hC01 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    13824 * w₁ * x₁ * w₂ * x₂ - 9216 * w₁ * x₁ * w₂ - 4608 * w₁ * x₁ * x₂ ^ 3 + 9216 * w₁ * x₁ * x₂
    - 9216 * w₁ * w₂ * x₂ - 7680 * w₁ * w₂ + 3072 * w₁ * x₂ ^ 3 - 4608 * w₁ * x₂ ^ 2 - 6144 * w₁ *
    x₂ - 4608 * x₁ ^ 3 * w₂ * x₂ + 3072 * x₁ ^ 3 * w₂ + 1536 * x₁ ^ 3 * x₂ ^ 3 - 3072 * x₁ ^ 3 * x₂
    - 4608 * x₁ ^ 2 * w₂ - 1536 * x₁ ^ 2 * x₂ ^ 2 + 9216 * x₁ * w₂ * x₂ - 6144 * x₁ * w₂ - 3072 *
    x₁ * x₂ ^ 3 + 6144 * x₁ * x₂

/-- Coefficient of `D₀ ^ 0 * D₃ ^ 2` in `f3hNum` (generated). -/
def f3hC02 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -41472 * w₁ * x₁ * w₂ * x₂ + 16128 * w₁ * x₁ * w₂ + 18432 * w₁ * x₁ * x₂ ^ 3 - 13824 * w₁ * x₁
    * x₂ ^ 2 - 25344 * w₁ * x₁ * x₂ + 4608 * w₁ * x₁ + 16128 * w₁ * w₂ * x₂ - 9984 * w₁ * w₂ - 8448
    * w₁ * x₂ ^ 3 + 13824 * w₁ * x₂ ^ 2 + 2304 * w₁ * x₂ - 3072 * w₁ + 18432 * x₁ ^ 3 * w₂ * x₂ -
    8448 * x₁ ^ 3 * w₂ - 7680 * x₁ ^ 3 * x₂ ^ 3 + 4608 * x₁ ^ 3 * x₂ ^ 2 + 11520 * x₁ ^ 3 * x₂ -
    1536 * x₁ ^ 3 - 13824 * x₁ ^ 2 * w₂ * x₂ + 13824 * x₁ ^ 2 * w₂ + 4608 * x₁ ^ 2 * x₂ ^ 3 + 768 *
    x₁ ^ 2 * x₂ ^ 2 - 8448 * x₁ ^ 2 * x₂ - 25344 * x₁ * w₂ * x₂ + 2304 * x₁ * w₂ + 11520 * x₁ * x₂
    ^ 3 - 8448 * x₁ * x₂ ^ 2 - 18432 * x₁ * x₂ + 3072 * x₁ + 4608 * w₂ * x₂ - 3072 * w₂ - 1536 * x₂
    ^ 3 + 3072 * x₂

/-- Coefficient of `D₀ ^ 1 * D₃ ^ 0` in `f3hNum` (generated). -/
def f3hC10 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -69120 * w₁ * x₁ * w₂ * x₂ - 23040 * w₁ * x₁ * w₂ + 23040 * w₁ * x₁ * x₂ ^ 3 - 23040 * w₁ * x₁
    * x₂ ^ 2 - 46080 * w₁ * x₁ * x₂ - 23040 * w₁ * w₂ * x₂ - 7680 * w₁ * w₂ + 7680 * w₁ * x₂ ^ 3 -
    7680 * w₁ * x₂ ^ 2 - 15360 * w₁ * x₂ + 23040 * x₁ ^ 3 * w₂ * x₂ + 7680 * x₁ ^ 3 * w₂ - 7680 *
    x₁ ^ 3 * x₂ ^ 3 + 7680 * x₁ ^ 3 * x₂ ^ 2 + 15360 * x₁ ^ 3 * x₂ - 23040 * x₁ ^ 2 * w₂ * x₂ -
    7680 * x₁ ^ 2 * w₂ + 7680 * x₁ ^ 2 * x₂ ^ 3 - 7680 * x₁ ^ 2 * x₂ ^ 2 - 15360 * x₁ ^ 2 * x₂ -
    46080 * x₁ * w₂ * x₂ - 15360 * x₁ * w₂ + 15360 * x₁ * x₂ ^ 3 - 15360 * x₁ * x₂ ^ 2 - 30720 * x₁
    * x₂

/-- Coefficient of `D₀ ^ 0 * D₃ ^ 3` in `f3hNum` (generated). -/
def f3hC03 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    32256 * w₁ * x₁ * w₂ * x₂ - 17664 * w₁ * x₁ * w₂ - 24576 * w₁ * x₁ * x₂ ^ 3 + 35328 * w₁ * x₁ *
    x₂ ^ 2 + 9600 * w₁ * x₁ * x₂ - 11136 * w₁ * x₁ - 17664 * w₁ * w₂ * x₂ + 12672 * w₁ * w₂ + 11264
    * w₁ * x₂ ^ 3 - 20352 * w₁ * x₂ ^ 2 + 5760 * w₁ * x₂ - 640 * w₁ - 24576 * x₁ ^ 3 * w₂ * x₂ +
    11264 * x₁ ^ 3 * w₂ + 14336 * x₁ ^ 3 * x₂ ^ 3 - 16384 * x₁ ^ 3 * x₂ ^ 2 - 11648 * x₁ ^ 3 * x₂ +
    5248 * x₁ ^ 3 + 35328 * x₁ ^ 2 * w₂ * x₂ - 20352 * x₁ ^ 2 * w₂ - 16384 * x₁ ^ 2 * x₂ ^ 3 +
    15744 * x₁ ^ 2 * x₂ ^ 2 + 16512 * x₁ ^ 2 * x₂ - 4480 * x₁ ^ 2 + 9600 * x₁ * w₂ * x₂ + 5760 * x₁
    * w₂ - 11648 * x₁ * x₂ ^ 3 + 16512 * x₁ * x₂ ^ 2 + 9216 * x₁ * x₂ - 8192 * x₁ - 11136 * w₂ * x₂
    - 640 * w₂ + 5248 * x₂ ^ 3 - 4480 * x₂ ^ 2 - 8192 * x₂ + 1536

/-- Coefficient of `D₀ ^ 1 * D₃ ^ 1` in `f3hNum` (generated). -/
def f3hC11 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    122112 * w₁ * x₁ * w₂ * x₂ - 8448 * w₁ * x₁ * w₂ - 63744 * w₁ * x₁ * x₂ ^ 3 + 88320 * w₁ * x₁ *
    x₂ ^ 2 + 66048 * w₁ * x₁ * x₂ - 30720 * w₁ * x₁ - 8448 * w₁ * w₂ * x₂ - 19200 * w₁ * w₂ - 4864
    * w₁ * x₂ ^ 3 + 13056 * w₁ * x₂ ^ 2 - 10752 * w₁ * x₂ - 10240 * w₁ - 63744 * x₁ ^ 3 * w₂ * x₂ -
    4864 * x₁ ^ 3 * w₂ + 28928 * x₁ ^ 3 * x₂ ^ 3 - 37120 * x₁ ^ 3 * x₂ ^ 2 - 37376 * x₁ ^ 3 * x₂ +
    10240 * x₁ ^ 3 + 88320 * x₁ ^ 2 * w₂ * x₂ + 13056 * x₁ ^ 2 * w₂ - 37120 * x₁ ^ 2 * x₂ ^ 3 +
    45312 * x₁ ^ 2 * x₂ ^ 2 + 53760 * x₁ ^ 2 * x₂ - 10240 * x₁ ^ 2 + 66048 * x₁ * w₂ * x₂ - 10752 *
    x₁ * w₂ - 37376 * x₁ * x₂ ^ 3 + 53760 * x₁ * x₂ ^ 2 + 33792 * x₁ * x₂ - 20480 * x₁ - 30720 * w₂
    * x₂ - 10240 * w₂ + 10240 * x₂ ^ 3 - 10240 * x₂ ^ 2 - 20480 * x₂

/-- Coefficient of `D₀ ^ 0 * D₃ ^ 4` in `f3hNum` (generated). -/
def f3hC04 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -6912 * w₁ * x₁ * w₂ * x₂ + 6144 * w₁ * x₁ * w₂ + 13056 * w₁ * x₁ * x₂ ^ 3 - 28416 * w₁ * x₁ *
    x₂ ^ 2 + 14208 * w₁ * x₁ * x₂ + 384 * w₁ * x₁ + 6144 * w₁ * w₂ * x₂ - 5376 * w₁ * w₂ - 7936 *
    w₁ * x₂ ^ 3 + 18304 * w₁ * x₂ ^ 2 - 11648 * w₁ * x₂ + 2048 * w₁ + 13056 * x₁ ^ 3 * w₂ * x₂ -
    7936 * x₁ ^ 3 * w₂ - 12544 * x₁ ^ 3 * x₂ ^ 3 + 21248 * x₁ ^ 3 * x₂ ^ 2 - 1536 * x₁ ^ 3 * x₂ -
    3840 * x₁ ^ 3 - 28416 * x₁ ^ 2 * w₂ * x₂ + 18304 * x₁ ^ 2 * w₂ + 21248 * x₁ ^ 2 * x₂ ^ 3 -
    35584 * x₁ ^ 2 * x₂ ^ 2 + 2304 * x₁ ^ 2 * x₂ + 4992 * x₁ ^ 2 + 14208 * x₁ * w₂ * x₂ - 11648 *
    x₁ * w₂ - 1536 * x₁ * x₂ ^ 3 + 2304 * x₁ * x₂ ^ 2 - 1280 * x₁ * x₂ + 3328 * x₁ + 384 * w₂ * x₂
    + 2048 * w₂ - 3840 * x₂ ^ 3 + 4992 * x₂ ^ 2 + 3328 * x₂ - 3584

/-- Coefficient of `D₀ ^ 1 * D₃ ^ 2` in `f3hNum` (generated). -/
def f3hC12 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -71424 * w₁ * x₁ * w₂ * x₂ + 29952 * w₁ * x₁ * w₂ + 64512 * w₁ * x₁ * x₂ ^ 3 - 115200 * w₁ * x₁
    * x₂ ^ 2 - 384 * w₁ * x₁ * x₂ + 27264 * w₁ * x₁ + 29952 * w₁ * w₂ * x₂ - 10368 * w₁ * w₂ -
    12800 * w₁ * x₂ ^ 3 + 14464 * w₁ * x₂ ^ 2 + 22144 * w₁ * x₂ - 12416 * w₁ + 64512 * x₁ ^ 3 * w₂
    * x₂ - 12800 * x₁ ^ 3 * w₂ - 42752 * x₁ ^ 3 * x₂ ^ 3 + 67840 * x₁ ^ 3 * x₂ ^ 2 + 22144 * x₁ ^ 3
    * x₂ - 19328 * x₁ ^ 3 - 115200 * x₁ ^ 2 * w₂ * x₂ + 14464 * x₁ ^ 2 * w₂ + 67840 * x₁ ^ 2 * x₂ ^
    3 - 102016 * x₁ ^ 2 * x₂ ^ 2 - 49536 * x₁ ^ 2 * x₂ + 30080 * x₁ ^ 2 - 384 * x₁ * w₂ * x₂ +
    22144 * x₁ * w₂ + 22144 * x₁ * x₂ ^ 3 - 49536 * x₁ * x₂ ^ 2 + 27136 * x₁ * x₂ + 10496 * x₁ +
    27264 * w₂ * x₂ - 12416 * w₂ - 19328 * x₂ ^ 3 + 30080 * x₂ ^ 2 + 10496 * x₂ - 12800

/-- Coefficient of `D₀ ^ 2 * D₃ ^ 0` in `f3hNum` (generated). -/
def f3hC20 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -27648 * w₁ * x₁ * w₂ * x₂ - 9216 * w₁ * x₁ * w₂ + 9216 * w₁ * x₁ * x₂ ^ 3 - 9216 * w₁ * x₁ *
    x₂ ^ 2 - 18432 * w₁ * x₁ * x₂ - 9216 * w₁ * w₂ * x₂ - 3072 * w₁ * w₂ + 3072 * w₁ * x₂ ^ 3 -
    3072 * w₁ * x₂ ^ 2 - 6144 * w₁ * x₂ + 9216 * x₁ ^ 3 * w₂ * x₂ + 3072 * x₁ ^ 3 * w₂ - 3072 * x₁
    ^ 3 * x₂ ^ 3 + 3072 * x₁ ^ 3 * x₂ ^ 2 + 6144 * x₁ ^ 3 * x₂ - 9216 * x₁ ^ 2 * w₂ * x₂ - 3072 *
    x₁ ^ 2 * w₂ + 3072 * x₁ ^ 2 * x₂ ^ 3 - 3072 * x₁ ^ 2 * x₂ ^ 2 - 6144 * x₁ ^ 2 * x₂ - 18432 * x₁
    * w₂ * x₂ - 6144 * x₁ * w₂ + 6144 * x₁ * x₂ ^ 3 - 6144 * x₁ * x₂ ^ 2 - 12288 * x₁ * x₂

/-- Coefficient of `D₀ ^ 0 * D₃ ^ 5` in `f3hNum` (generated). -/
def f3hC05 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -2304 * w₁ * x₁ * x₂ ^ 3 + 6912 * w₁ * x₁ * x₂ ^ 2 - 6912 * w₁ * x₁ * x₂ + 2304 * w₁ * x₁ +
    2048 * w₁ * x₂ ^ 3 - 6144 * w₁ * x₂ ^ 2 + 6144 * w₁ * x₂ - 2048 * w₁ - 2304 * x₁ ^ 3 * w₂ * x₂
    + 2048 * x₁ ^ 3 * w₂ + 5120 * x₁ ^ 3 * x₂ ^ 3 - 11776 * x₁ ^ 3 * x₂ ^ 2 + 7040 * x₁ ^ 3 * x₂ -
    640 * x₁ ^ 3 + 6912 * x₁ ^ 2 * w₂ * x₂ - 6144 * x₁ ^ 2 * w₂ - 11776 * x₁ ^ 2 * x₂ ^ 3 + 27520 *
    x₁ ^ 2 * x₂ ^ 2 - 17280 * x₁ ^ 2 * x₂ + 2304 * x₁ ^ 2 - 6912 * x₁ * w₂ * x₂ + 6144 * x₁ * w₂ +
    7040 * x₁ * x₂ ^ 3 - 17280 * x₁ * x₂ ^ 2 + 12032 * x₁ * x₂ - 2560 * x₁ + 2304 * w₂ * x₂ - 2048
    * w₂ - 640 * x₂ ^ 3 + 2304 * x₂ ^ 2 - 2560 * x₂ + 1152

/-- Coefficient of `D₀ ^ 1 * D₃ ^ 3` in `f3hNum` (generated). -/
def f3hC13 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    13824 * w₁ * x₁ * w₂ * x₂ - 12288 * w₁ * x₁ * w₂ - 28416 * w₁ * x₁ * x₂ ^ 3 + 63744 * w₁ * x₁ *
    x₂ ^ 2 - 31872 * w₁ * x₁ * x₂ - 1920 * w₁ * x₁ - 12288 * w₁ * w₂ * x₂ + 10752 * w₁ * w₂ + 14080
    * w₁ * x₂ ^ 3 - 30080 * w₁ * x₂ ^ 2 + 12160 * w₁ * x₂ + 2304 * w₁ - 28416 * x₁ ^ 3 * w₂ * x₂ +
    14080 * x₁ ^ 3 * w₂ + 30976 * x₁ ^ 3 * x₂ ^ 3 - 59648 * x₁ ^ 3 * x₂ ^ 2 + 10496 * x₁ ^ 3 * x₂ +
    9728 * x₁ ^ 3 + 63744 * x₁ ^ 2 * w₂ * x₂ - 30080 * x₁ ^ 2 * w₂ - 59648 * x₁ ^ 2 * x₂ ^ 3 +
    110592 * x₁ ^ 2 * x₂ ^ 2 - 9216 * x₁ ^ 2 * x₂ - 21888 * x₁ ^ 2 - 31872 * x₁ * w₂ * x₂ + 12160 *
    x₁ * w₂ + 10496 * x₁ * x₂ ^ 3 - 9216 * x₁ * x₂ ^ 2 - 26112 * x₁ * x₂ + 13056 * x₁ - 1920 * w₂ *
    x₂ + 2304 * w₂ + 9728 * x₂ ^ 3 - 21888 * x₂ ^ 2 + 13056 * x₂ - 512

/-- Coefficient of `D₀ ^ 2 * D₃ ^ 1` in `f3hNum` (generated). -/
def f3hC21 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    32256 * w₁ * x₁ * w₂ * x₂ - 6144 * w₁ * x₁ * w₂ - 19968 * w₁ * x₁ * x₂ ^ 3 + 30720 * w₁ * x₁ *
    x₂ ^ 2 + 15360 * w₁ * x₁ * x₂ - 12288 * w₁ * x₁ - 6144 * w₁ * w₂ * x₂ - 7680 * w₁ * w₂ - 1024 *
    w₁ * x₂ ^ 3 + 4608 * w₁ * x₂ ^ 2 - 6144 * w₁ * x₂ - 4096 * w₁ - 19968 * x₁ ^ 3 * w₂ * x₂ - 1024
    * x₁ ^ 3 * w₂ + 9728 * x₁ ^ 3 * x₂ ^ 3 - 13312 * x₁ ^ 3 * x₂ ^ 2 - 11264 * x₁ ^ 3 * x₂ + 4096 *
    x₁ ^ 3 + 30720 * x₁ ^ 2 * w₂ * x₂ + 4608 * x₁ ^ 2 * w₂ - 13312 * x₁ ^ 2 * x₂ ^ 3 + 16896 * x₁ ^
    2 * x₂ ^ 2 + 18432 * x₁ ^ 2 * x₂ - 4096 * x₁ ^ 2 + 15360 * x₁ * w₂ * x₂ - 6144 * x₁ * w₂ -
    11264 * x₁ * x₂ ^ 3 + 18432 * x₁ * x₂ ^ 2 + 6144 * x₁ * x₂ - 8192 * x₁ - 12288 * w₂ * x₂ - 4096
    * w₂ + 4096 * x₂ ^ 3 - 4096 * x₂ ^ 2 - 8192 * x₂

/-- Coefficient of `D₀ ^ 0 * D₃ ^ 6` in `f3hNum` (generated). -/
def f3hC06 (_w₁ x₁ _w₂ x₂ : ℝ) : ℝ :=
    -768 * x₁ ^ 3 * x₂ ^ 3 + 2304 * x₁ ^ 3 * x₂ ^ 2 - 2304 * x₁ ^ 3 * x₂ + 768 * x₁ ^ 3 + 2304 * x₁
    ^ 2 * x₂ ^ 3 - 6912 * x₁ ^ 2 * x₂ ^ 2 + 6912 * x₁ ^ 2 * x₂ - 2304 * x₁ ^ 2 - 2304 * x₁ * x₂ ^ 3
    + 6912 * x₁ * x₂ ^ 2 - 6912 * x₁ * x₂ + 2304 * x₁ + 768 * x₂ ^ 3 - 2304 * x₂ ^ 2 + 2304 * x₂ -
    768

/-- Coefficient of `D₀ ^ 1 * D₃ ^ 4` in `f3hNum` (generated). -/
def f3hC14 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    4608 * w₁ * x₁ * x₂ ^ 3 - 13824 * w₁ * x₁ * x₂ ^ 2 + 13824 * w₁ * x₁ * x₂ - 4608 * w₁ * x₁ -
    4096 * w₁ * x₂ ^ 3 + 12288 * w₁ * x₂ ^ 2 - 12288 * w₁ * x₂ + 4096 * w₁ + 4608 * x₁ ^ 3 * w₂ *
    x₂ - 4096 * x₁ ^ 3 * w₂ - 11008 * x₁ ^ 3 * x₂ ^ 3 + 25856 * x₁ ^ 3 * x₂ ^ 2 - 15232 * x₁ ^ 3 *
    x₂ + 896 * x₁ ^ 3 - 13824 * x₁ ^ 2 * w₂ * x₂ + 12288 * x₁ ^ 2 * w₂ + 25856 * x₁ ^ 2 * x₂ ^ 3 -
    60032 * x₁ ^ 2 * x₂ ^ 2 + 34176 * x₁ ^ 2 * x₂ - 1536 * x₁ ^ 2 + 13824 * x₁ * w₂ * x₂ - 12288 *
    x₁ * w₂ - 15232 * x₁ * x₂ ^ 3 + 34176 * x₁ * x₂ ^ 2 - 16384 * x₁ * x₂ - 1024 * x₁ - 4608 * w₂ *
    x₂ + 4096 * w₂ + 896 * x₂ ^ 3 - 1536 * x₂ ^ 2 - 1024 * x₂ + 1152

/-- Coefficient of `D₀ ^ 2 * D₃ ^ 2` in `f3hNum` (generated). -/
def f3hC22 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -6912 * w₁ * x₁ * w₂ * x₂ + 6144 * w₁ * x₁ * w₂ + 13056 * w₁ * x₁ * x₂ ^ 3 - 28416 * w₁ * x₁ *
    x₂ ^ 2 + 10752 * w₁ * x₁ * x₂ + 3840 * w₁ * x₁ + 6144 * w₁ * w₂ * x₂ - 5376 * w₁ * w₂ - 4096 *
    w₁ * x₂ ^ 3 + 5632 * w₁ * x₂ ^ 2 + 5632 * w₁ * x₂ - 6400 * w₁ + 13056 * x₁ ^ 3 * w₂ * x₂ - 4096
    * x₁ ^ 3 * w₂ - 11008 * x₁ ^ 3 * x₂ ^ 3 + 19712 * x₁ ^ 3 * x₂ ^ 2 + 1536 * x₁ ^ 3 * x₂ - 5376 *
    x₁ ^ 3 - 28416 * x₁ ^ 2 * w₂ * x₂ + 5632 * x₁ ^ 2 * w₂ + 19712 * x₁ ^ 2 * x₂ ^ 3 - 32512 * x₁ ^
    2 * x₂ ^ 2 - 9216 * x₁ ^ 2 * x₂ + 9984 * x₁ ^ 2 + 10752 * x₁ * w₂ * x₂ + 5632 * x₁ * w₂ + 1536
    * x₁ * x₂ ^ 3 - 9216 * x₁ * x₂ ^ 2 + 16384 * x₁ * x₂ - 512 * x₁ + 3840 * w₂ * x₂ - 6400 * w₂ -
    5376 * x₂ ^ 3 + 9984 * x₂ ^ 2 - 512 * x₂ - 5120

/-- Coefficient of `D₀ ^ 1 * D₃ ^ 5` in `f3hNum` (generated). -/
def f3hC15 (_w₁ x₁ _w₂ x₂ : ℝ) : ℝ :=
    1536 * x₁ ^ 3 * x₂ ^ 3 - 4608 * x₁ ^ 3 * x₂ ^ 2 + 4608 * x₁ ^ 3 * x₂ - 1536 * x₁ ^ 3 - 4608 *
    x₁ ^ 2 * x₂ ^ 3 + 13824 * x₁ ^ 2 * x₂ ^ 2 - 13824 * x₁ ^ 2 * x₂ + 4608 * x₁ ^ 2 + 4608 * x₁ *
    x₂ ^ 3 - 13824 * x₁ * x₂ ^ 2 + 13824 * x₁ * x₂ - 4608 * x₁ - 1536 * x₂ ^ 3 + 4608 * x₂ ^ 2 -
    4608 * x₂ + 1536

/-- Coefficient of `D₀ ^ 2 * D₃ ^ 3` in `f3hNum` (generated). -/
def f3hC23 (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    -2304 * w₁ * x₁ * x₂ ^ 3 + 6912 * w₁ * x₁ * x₂ ^ 2 - 6912 * w₁ * x₁ * x₂ + 2304 * w₁ * x₁ +
    2048 * w₁ * x₂ ^ 3 - 6144 * w₁ * x₂ ^ 2 + 6144 * w₁ * x₂ - 2048 * w₁ - 2304 * x₁ ^ 3 * w₂ * x₂
    + 2048 * x₁ ^ 3 * w₂ + 5120 * x₁ ^ 3 * x₂ ^ 3 - 11776 * x₁ ^ 3 * x₂ ^ 2 + 5888 * x₁ ^ 3 * x₂ +
    512 * x₁ ^ 3 + 6912 * x₁ ^ 2 * w₂ * x₂ - 6144 * x₁ ^ 2 * w₂ - 11776 * x₁ ^ 2 * x₂ ^ 3 + 25600 *
    x₁ ^ 2 * x₂ ^ 2 - 9984 * x₁ ^ 2 * x₂ - 3072 * x₁ ^ 2 - 6912 * x₁ * w₂ * x₂ + 6144 * x₁ * w₂ +
    5888 * x₁ * x₂ ^ 3 - 9984 * x₁ * x₂ ^ 2 - 2560 * x₁ * x₂ + 5888 * x₁ + 2304 * w₂ * x₂ - 2048 *
    w₂ + 512 * x₂ ^ 3 - 3072 * x₂ ^ 2 + 5888 * x₂ - 3072

/-- Coefficient of `D₀ ^ 2 * D₃ ^ 4` in `f3hNum` (generated). -/
def f3hC24 (_w₁ x₁ _w₂ x₂ : ℝ) : ℝ :=
    -768 * x₁ ^ 3 * x₂ ^ 3 + 2304 * x₁ ^ 3 * x₂ ^ 2 - 2304 * x₁ ^ 3 * x₂ + 768 * x₁ ^ 3 + 2304 * x₁
    ^ 2 * x₂ ^ 3 - 6912 * x₁ ^ 2 * x₂ ^ 2 + 6912 * x₁ ^ 2 * x₂ - 2304 * x₁ ^ 2 - 2304 * x₁ * x₂ ^ 3
    + 6912 * x₁ * x₂ ^ 2 - 6912 * x₁ * x₂ + 2304 * x₁ + 768 * x₂ ^ 3 - 2304 * x₂ ^ 2 + 2304 * x₂ -
    768

/-- The factor of `D₃ ^ 3` in `f3hHigh`. -/
def f3hHighA (D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    f3hC03 w₁ x₁ w₂ x₂ + D₃ * f3hC04 w₁ x₁ w₂ x₂ + D₃ ^ 2 * f3hC05 w₁ x₁ w₂ x₂ + D₃ ^ 3 * f3hC06 w₁
    x₁ w₂ x₂

/-- The factor of `D₀ * D₃` in `f3hHigh`. -/
def f3hHighB (D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    f3hC11 w₁ x₁ w₂ x₂ + D₃ * f3hC12 w₁ x₁ w₂ x₂ + D₃ ^ 2 * f3hC13 w₁ x₁ w₂ x₂ + D₃ ^ 3 * f3hC14 w₁
    x₁ w₂ x₂ + D₃ ^ 4 * f3hC15 w₁ x₁ w₂ x₂

/-- The factor of `D₀ ^ 2` in `f3hHigh`. -/
def f3hHighC (D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
    f3hC20 w₁ x₁ w₂ x₂ + D₃ * f3hC21 w₁ x₁ w₂ x₂ + D₃ ^ 2 * f3hC22 w₁ x₁ w₂ x₂ + D₃ ^ 3 * f3hC23 w₁
    x₁ w₂ x₂ + D₃ ^ 4 * f3hC24 w₁ x₁ w₂ x₂

/-- The part of `f3hNum` of order two, when `D₀` has order two and `D₃` order one. -/
def f3hTwo (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
  D₃ ^ 2 * f3hC02 w₁ x₁ w₂ x₂ + D₀ * f3hC10 w₁ x₁ w₂ x₂

/-- The part of `f3hNum` of order at least three, when `D₀` has order two and `D₃` order one. -/
def f3hHigh (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
  D₃ ^ 3 * f3hHighA D₃ w₁ x₁ w₂ x₂ + D₀ * D₃ * f3hHighB D₃ w₁ x₁ w₂ x₂ +
    D₀ ^ 2 * f3hHighC D₃ w₁ x₁ w₂ x₂

/-- The merged numerator of `f3h` at `d = 4`, by powers of `D₀` and `D₃`. -/
def f3hNum (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
  D₃ * f3hC01 w₁ x₁ w₂ x₂ + f3hTwo D₀ D₃ w₁ x₁ w₂ x₂ + f3hHigh D₀ D₃ w₁ x₁ w₂ x₂

/-! ### The block operation -/

/-- The coefficient of the mass insertion in the leading ultraviolet coefficient of `p`. -/
def f3hMass (p : ℝ → ℝ → ℝ) : ℝ :=
  (p 1 0 - p 0 0) / 3 + 2 * ((p 1 1 - p 0 1) - (p 1 0 - p 0 0)) / 9

/-- The coefficient of the contact shape `3 * x - 2` in the leading ultraviolet coefficient. -/
def f3hContact (p : ℝ → ℝ → ℝ) : ℝ :=
  ((p 1 1 - p 0 1) - (p 1 0 - p 0 0)) / 9 - (p 1 0 - p 0 0) / 3

/-- The leading ultraviolet term of `p` in one block with the on-shell mass subtraction. -/
def f3hShell (p : ℝ → ℝ → ℝ) (w x : ℝ) : ℝ :=
  w * (p 1 x - p 0 x) + f3hMass p * (x * (1 + x) * (2 - x))

/-- `f3hShell` in block `1`. -/
def f3hTA (F : ℝ → ℝ → ℝ → ℝ → ℝ) (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
  f3hShell (fun w x => F w x w₂ x₂) w₁ x₁

/-- `f3hShell` in block `2`. -/
def f3hTB (F : ℝ → ℝ → ℝ → ℝ → ℝ) (w₁ x₁ w₂ x₂ : ℝ) : ℝ :=
  f3hShell (fun w x => F w₁ x₁ w x) w₂ x₂

/-- `p` is affine in `w` and its leading coefficient has the two shapes `1 + 3 * x`, `3 * x - 2`. -/
def F3hSplit (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ w x, p w x = w * (f3hMass p * (1 + 3 * x) + f3hContact p * (3 * x - 2)) + p 0 x

theorem F3hSplit.add {p q : ℝ → ℝ → ℝ} (hp : F3hSplit p) (hq : F3hSplit q) :
    F3hSplit fun w x => p w x + q w x := by
  intro w x
  have h₁ := hp w x
  have h₂ := hq w x
  simp only [f3hMass, f3hContact] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

theorem F3hSplit.smul {p : ℝ → ℝ → ℝ} (c : ℝ) (hp : F3hSplit p) :
    F3hSplit fun w x => c * p w x := by
  intro w x
  have h₁ := hp w x
  simp only [f3hMass, f3hContact] at h₁ ⊢
  linear_combination c * h₁

theorem f3hC01_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC01 w₂ x₂ w₁ x₁ = f3hC01 w₁ x₁ w₂ x₂ := by
  simp only [f3hC01]; ring

theorem f3hC01_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC01 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC01]; ring

theorem f3hC02_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC02 w₂ x₂ w₁ x₁ = f3hC02 w₁ x₁ w₂ x₂ := by
  simp only [f3hC02]; ring

theorem f3hC02_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC02 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC02]; ring

theorem f3hC10_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC10 w₂ x₂ w₁ x₁ = f3hC10 w₁ x₁ w₂ x₂ := by
  simp only [f3hC10]; ring

theorem f3hC10_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC10 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC10]; ring

theorem f3hC03_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC03 w₂ x₂ w₁ x₁ = f3hC03 w₁ x₁ w₂ x₂ := by
  simp only [f3hC03]; ring

theorem f3hC03_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC03 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC03]; ring

theorem f3hC11_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC11 w₂ x₂ w₁ x₁ = f3hC11 w₁ x₁ w₂ x₂ := by
  simp only [f3hC11]; ring

theorem f3hC11_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC11 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC11]; ring

theorem f3hC04_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC04 w₂ x₂ w₁ x₁ = f3hC04 w₁ x₁ w₂ x₂ := by
  simp only [f3hC04]; ring

theorem f3hC04_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC04 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC04]; ring

theorem f3hC12_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC12 w₂ x₂ w₁ x₁ = f3hC12 w₁ x₁ w₂ x₂ := by
  simp only [f3hC12]; ring

theorem f3hC12_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC12 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC12]; ring

theorem f3hC20_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC20 w₂ x₂ w₁ x₁ = f3hC20 w₁ x₁ w₂ x₂ := by
  simp only [f3hC20]; ring

theorem f3hC20_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC20 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC20]; ring

theorem f3hC05_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC05 w₂ x₂ w₁ x₁ = f3hC05 w₁ x₁ w₂ x₂ := by
  simp only [f3hC05]; ring

theorem f3hC05_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC05 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC05]; ring

theorem f3hC13_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC13 w₂ x₂ w₁ x₁ = f3hC13 w₁ x₁ w₂ x₂ := by
  simp only [f3hC13]; ring

theorem f3hC13_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC13 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC13]; ring

theorem f3hC21_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC21 w₂ x₂ w₁ x₁ = f3hC21 w₁ x₁ w₂ x₂ := by
  simp only [f3hC21]; ring

theorem f3hC21_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC21 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC21]; ring

theorem f3hC06_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC06 w₂ x₂ w₁ x₁ = f3hC06 w₁ x₁ w₂ x₂ := by
  simp only [f3hC06]; ring

theorem f3hC06_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC06 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC06]; ring

theorem f3hC14_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC14 w₂ x₂ w₁ x₁ = f3hC14 w₁ x₁ w₂ x₂ := by
  simp only [f3hC14]; ring

theorem f3hC14_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC14 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC14]; ring

theorem f3hC22_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC22 w₂ x₂ w₁ x₁ = f3hC22 w₁ x₁ w₂ x₂ := by
  simp only [f3hC22]; ring

theorem f3hC22_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC22 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC22]; ring

theorem f3hC15_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC15 w₂ x₂ w₁ x₁ = f3hC15 w₁ x₁ w₂ x₂ := by
  simp only [f3hC15]; ring

theorem f3hC15_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC15 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC15]; ring

theorem f3hC23_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC23 w₂ x₂ w₁ x₁ = f3hC23 w₁ x₁ w₂ x₂ := by
  simp only [f3hC23]; ring

theorem f3hC23_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC23 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC23]; ring

theorem f3hC24_swap (w₁ x₁ w₂ x₂ : ℝ) : f3hC24 w₂ x₂ w₁ x₁ = f3hC24 w₁ x₁ w₂ x₂ := by
  simp only [f3hC24]; ring

theorem f3hC24_split (w₂ x₂ : ℝ) : F3hSplit fun w x => f3hC24 w x w₂ x₂ := by
  intro w x; simp only [f3hMass, f3hContact, f3hC24]; ring

/-- `f3hNum` is symmetric under the exchange of the two self-energy blocks. -/
theorem f3hNum_swap (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) :
    f3hNum D₀ D₃ w₂ x₂ w₁ x₁ = f3hNum D₀ D₃ w₁ x₁ w₂ x₂ := by
  simp only [f3hNum, f3hTwo, f3hHigh, f3hHighA, f3hHighB, f3hHighC,
    f3hC01_swap w₁ x₁ w₂ x₂, f3hC02_swap w₁ x₁ w₂ x₂, f3hC10_swap w₁ x₁ w₂ x₂, f3hC03_swap w₁ x₁ w₂
    x₂, f3hC11_swap w₁ x₁ w₂ x₂, f3hC04_swap w₁ x₁ w₂ x₂, f3hC12_swap w₁ x₁ w₂ x₂, f3hC20_swap w₁
    x₁ w₂ x₂, f3hC05_swap w₁ x₁ w₂ x₂, f3hC13_swap w₁ x₁ w₂ x₂, f3hC21_swap w₁ x₁ w₂ x₂,
    f3hC06_swap w₁ x₁ w₂ x₂, f3hC14_swap w₁ x₁ w₂ x₂, f3hC22_swap w₁ x₁ w₂ x₂, f3hC15_swap w₁ x₁ w₂
    x₂, f3hC23_swap w₁ x₁ w₂ x₂, f3hC24_swap w₁ x₁ w₂ x₂]

/-- **Shape of the ultraviolet coefficient.** `f3hNum` is affine in `w₁`, with leading coefficient
`m * (1 + 3 * x₁) + n * (3 * x₁ - 2)`. By `f3hNum_swap` the same holds in block `2`. -/
theorem f3hNum_split (w₂ x₂ D₀ D₃ : ℝ) : F3hSplit fun w x => f3hNum D₀ D₃ w x w₂ x₂ := by
  have h (i j : ℕ) {p : ℝ → ℝ → ℝ} (hp : F3hSplit p) := hp.smul (D₀ ^ i * D₃ ^ j)
  have h01 := h 0 1 (f3hC01_split w₂ x₂)
  have h02 := h 0 2 (f3hC02_split w₂ x₂)
  have h10 := h 1 0 (f3hC10_split w₂ x₂)
  have h03 := h 0 3 (f3hC03_split w₂ x₂)
  have h11 := h 1 1 (f3hC11_split w₂ x₂)
  have h04 := h 0 4 (f3hC04_split w₂ x₂)
  have h12 := h 1 2 (f3hC12_split w₂ x₂)
  have h20 := h 2 0 (f3hC20_split w₂ x₂)
  have h05 := h 0 5 (f3hC05_split w₂ x₂)
  have h13 := h 1 3 (f3hC13_split w₂ x₂)
  have h21 := h 2 1 (f3hC21_split w₂ x₂)
  have h06 := h 0 6 (f3hC06_split w₂ x₂)
  have h14 := h 1 4 (f3hC14_split w₂ x₂)
  have h22 := h 2 2 (f3hC22_split w₂ x₂)
  have h15 := h 1 5 (f3hC15_split w₂ x₂)
  have h23 := h 2 3 (f3hC23_split w₂ x₂)
  have h24 := h 2 4 (f3hC24_split w₂ x₂)
  have key :=
    ((((((((((((((((h01.add h02).add h10).add h03).add h11).add h04).add h12).add h20).add h05).add
    h13).add h21).add h06).add h14).add h22).add h15).add h23).add h24)
  convert key using 3
  simp only [f3hNum, f3hTwo, f3hHigh, f3hHighA, f3hHighB, f3hHighC]
  ring

end QED.ThreeLoopE.F3hRepair
