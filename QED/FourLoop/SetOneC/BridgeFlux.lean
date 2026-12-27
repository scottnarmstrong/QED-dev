/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeField

/-!
# A vector field with a given divergence

At momenta `K` and `L`, with the root `q` of `K (a d q)² - (1 + d (1 - d) K + a (1 - a) L) q + L`,
the integrand of the two classes over the triangle plus two auxiliary functions is the divergence
of the vector field `(fluxP0 + fluxP1 / p, fluxQ0 + fluxQ1 / p) / (3 K L)`, where
`p = L + K (a d q)²`. The file has the four polynomials, their partial derivatives (`...x` in the
weight that is differentiated, `...q` in the root), the polynomial identity (`flux_identity`) and
the values on the three edges after the symmetrization `x ↦ 1 - x`.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The first component of the field, polynomial part. -/
def fluxP0 (K L a d q : ℝ) : ℝ :=
  (64 * L + 168 * K + 64 * d * K * L + 24 * d * K ^ 2 - 64 * d ^ 2 * K * L - 24 * d ^ 2 * K ^ 2) *
  q + (448 * L ^ 2 + 1600 * K * L - 288 * d * K * L) * a + (-64 * L + 64 * L ^ 2 - 408 * K + 168 *
  K * L + 48 * K ^ 2 + 96 * d * K * L - 24 * d * K ^ 2 - 96 * d ^ 2 * K * L - 264 * d ^ 2 * K ^ 2
  + 288 * d ^ 3 * K ^ 2) * a * q + (-64 * d * K + 64 * d ^ 2 * K - 64 * d ^ 2 * K ^ 2 + 128 * d ^
  3 * K ^ 2 - 64 * d ^ 4 * K ^ 2) * a * q ^ 2 + (-192 * K * L) * a ^ 2 + (-128 * L ^ 2 + 240 * K -
  480 * K * L + 48 * K ^ 2 - 768 * d * K - 336 * d * K ^ 2 + 240 * d ^ 2 * K ^ 2) * a ^ 2 * q +
  (120 * K + 96 * d * K - 64 * d * K * L) * a ^ 2 * q ^ 2 + (64 * L ^ 2 + 456 * K * L - 288 * d *
  K * L) * a ^ 3 * q + (-72 * K + 120 * K * L + 192 * d * K + 64 * d * K * L - 48 * d * K ^ 2) * a
  ^ 3 * q ^ 2 + (-144 * K * L) * a ^ 4 * q + (-48 * K - 192 * K * L - 192 * d * K) * a ^ 4 * q ^ 2
  + (24 * K * L) * a ^ 5 * q ^ 2 + (48 * K * L) * a ^ 6 * q ^ 2

/-- The derivative of `fluxP0` in `a` at fixed `q`. -/
def fluxP0x (K L a d q : ℝ) : ℝ :=
  (448 * L ^ 2 + 1600 * K * L - 288 * d * K * L) + (-64 * L + 64 * L ^ 2 - 408 * K + 168 * K * L +
  48 * K ^ 2 + 96 * d * K * L - 24 * d * K ^ 2 - 96 * d ^ 2 * K * L - 264 * d ^ 2 * K ^ 2 + 288 *
  d ^ 3 * K ^ 2) * q + (-64 * d * K + 64 * d ^ 2 * K - 64 * d ^ 2 * K ^ 2 + 128 * d ^ 3 * K ^ 2 -
  64 * d ^ 4 * K ^ 2) * q ^ 2 + (-384 * K * L) * a + (-256 * L ^ 2 + 480 * K - 960 * K * L + 96 *
  K ^ 2 - 1536 * d * K - 672 * d * K ^ 2 + 480 * d ^ 2 * K ^ 2) * a * q + (240 * K + 192 * d * K -
  128 * d * K * L) * a * q ^ 2 + (192 * L ^ 2 + 1368 * K * L - 864 * d * K * L) * a ^ 2 * q +
  (-216 * K + 360 * K * L + 576 * d * K + 192 * d * K * L - 144 * d * K ^ 2) * a ^ 2 * q ^ 2 +
  (-576 * K * L) * a ^ 3 * q + (-192 * K - 768 * K * L - 768 * d * K) * a ^ 3 * q ^ 2 + (120 * K *
  L) * a ^ 4 * q ^ 2 + (288 * K * L) * a ^ 5 * q ^ 2

/-- The derivative of `fluxP0` in `q`. -/
def fluxP0q (K L a d q : ℝ) : ℝ :=
  (64 * L + 168 * K + 64 * d * K * L + 24 * d * K ^ 2 - 64 * d ^ 2 * K * L - 24 * d ^ 2 * K ^ 2) +
  (-64 * L + 64 * L ^ 2 - 408 * K + 168 * K * L + 48 * K ^ 2 + 96 * d * K * L - 24 * d * K ^ 2 -
  96 * d ^ 2 * K * L - 264 * d ^ 2 * K ^ 2 + 288 * d ^ 3 * K ^ 2) * a + (-128 * d * K + 128 * d ^
  2 * K - 128 * d ^ 2 * K ^ 2 + 256 * d ^ 3 * K ^ 2 - 128 * d ^ 4 * K ^ 2) * a * q + (-128 * L ^ 2
  + 240 * K - 480 * K * L + 48 * K ^ 2 - 768 * d * K - 336 * d * K ^ 2 + 240 * d ^ 2 * K ^ 2) * a
  ^ 2 + (240 * K + 192 * d * K - 128 * d * K * L) * a ^ 2 * q + (64 * L ^ 2 + 456 * K * L - 288 *
  d * K * L) * a ^ 3 + (-144 * K + 240 * K * L + 384 * d * K + 128 * d * K * L - 96 * d * K ^ 2) *
  a ^ 3 * q + (-144 * K * L) * a ^ 4 + (-96 * K - 384 * K * L - 384 * d * K) * a ^ 4 * q + (48 * K
  * L) * a ^ 5 * q + (96 * K * L) * a ^ 6 * q

/-- The first component of the field, numerator of the part with denominator `p`. -/
def fluxP1 (K L a d q : ℝ) : ℝ :=
  (192 * L ^ 3 - 768 * K * L + 576 * K * L ^ 2 - 384 * K ^ 2 * L + 768 * d * K * L + 384 * d * K ^
  2 * L) + (-192 * L ^ 3 - 576 * K * L ^ 2) * a + (288 * K * L - 576 * d * K * L) * a * q + (384 *
  d * K + 96 * d * K * L + 576 * d * K ^ 2 + 48 * d * K ^ 3 - 192 * d ^ 2 * K * L - 576 * d ^ 2 *
  K ^ 2) * a * q ^ 2 + (-288 * K * L + 576 * d * K * L) * a ^ 2 * q + (384 * d * K * L + 96 * d *
  K * L ^ 2 - 192 * d * K ^ 2 + 480 * d * K ^ 2 * L - 96 * d * K ^ 3) * a ^ 2 * q ^ 2 + (-384 * d
  * K * L - 96 * d * K * L ^ 2 - 480 * d * K ^ 2 * L) * a ^ 3 * q ^ 2

/-- The derivative of `fluxP1` in `a` at fixed `q`. -/
def fluxP1x (K L a d q : ℝ) : ℝ :=
  (-192 * L ^ 3 - 576 * K * L ^ 2) + (288 * K * L - 576 * d * K * L) * q + (384 * d * K + 96 * d *
  K * L + 576 * d * K ^ 2 + 48 * d * K ^ 3 - 192 * d ^ 2 * K * L - 576 * d ^ 2 * K ^ 2) * q ^ 2 +
  (-576 * K * L + 1152 * d * K * L) * a * q + (768 * d * K * L + 192 * d * K * L ^ 2 - 384 * d * K
  ^ 2 + 960 * d * K ^ 2 * L - 192 * d * K ^ 3) * a * q ^ 2 + (-1152 * d * K * L - 288 * d * K * L
  ^ 2 - 1440 * d * K ^ 2 * L) * a ^ 2 * q ^ 2

/-- The derivative of `fluxP1` in `q`. -/
def fluxP1q (K L a d q : ℝ) : ℝ :=
  (288 * K * L - 576 * d * K * L) * a + (768 * d * K + 192 * d * K * L + 1152 * d * K ^ 2 + 96 * d
  * K ^ 3 - 384 * d ^ 2 * K * L - 1152 * d ^ 2 * K ^ 2) * a * q + (-288 * K * L + 576 * d * K * L)
  * a ^ 2 + (768 * d * K * L + 192 * d * K * L ^ 2 - 384 * d * K ^ 2 + 960 * d * K ^ 2 * L - 192 *
  d * K ^ 3) * a ^ 2 * q + (-768 * d * K * L - 192 * d * K * L ^ 2 - 960 * d * K ^ 2 * L) * a ^ 3
  * q

/-- The second component of the field, polynomial part. -/
def fluxQ0 (K L a d q : ℝ) : ℝ :=
  (-144 * a ^ 2 * L ^ 2) + (144 + 48 * L + 184 * K - 48 * K * L + 192 * a + 144 * a * L - 48 * a *
  L ^ 2 - 192 * a * K + 40 * a * K * L - 384 * a ^ 2 * L + 48 * a ^ 2 * L ^ 2 + 56 * a ^ 2 * K * L
  + 192 * a ^ 3 * L + 144 * a ^ 3 * L ^ 2 - 144 * a ^ 4 * L ^ 2) * q + (96 * a * K * L) * d +
  (-184 * K + 48 * K * L + 136 * K ^ 2 + 768 * a * K - 328 * a * K * L + 408 * a ^ 2 * K * L + 288
  * a ^ 3 * K * L) * d * q + (-144 * a * K - 200 * a ^ 2 * K + 72 * a ^ 2 * K * L + 288 * a ^ 3 *
  K - 176 * a ^ 3 * K * L - 88 * a ^ 4 * K * L + 192 * a ^ 5 * K * L) * d * q ^ 2 + (-96 * K * L -
  320 * K ^ 2 + 192 * a * K + 144 * a * K * L + 192 * a * K ^ 2) * d ^ 2 * q + (96 * K * L - 8 * K
  ^ 2 + 96 * a * K ^ 2) * d ^ 3 * q + (144 * K ^ 2) * d ^ 4 * q

/-- The derivative of `fluxQ0` in `d` at fixed `q`. -/
def fluxQ0x (K L a d q : ℝ) : ℝ :=
  (96 * a * K * L) + (-184 * K + 48 * K * L + 136 * K ^ 2 + 768 * a * K - 328 * a * K * L + 408 *
  a ^ 2 * K * L + 288 * a ^ 3 * K * L) * q + (-144 * a * K - 200 * a ^ 2 * K + 72 * a ^ 2 * K * L
  + 288 * a ^ 3 * K - 176 * a ^ 3 * K * L - 88 * a ^ 4 * K * L + 192 * a ^ 5 * K * L) * q ^ 2 +
  (-192 * K * L - 640 * K ^ 2 + 384 * a * K + 288 * a * K * L + 384 * a * K ^ 2) * d * q + (288 *
  K * L - 24 * K ^ 2 + 288 * a * K ^ 2) * d ^ 2 * q + (576 * K ^ 2) * d ^ 3 * q

/-- The derivative of `fluxQ0` in `q`. -/
def fluxQ0q (K L a d q : ℝ) : ℝ :=
  (144 + 48 * L + 184 * K - 48 * K * L + 192 * a + 144 * a * L - 48 * a * L ^ 2 - 192 * a * K + 40
  * a * K * L - 384 * a ^ 2 * L + 48 * a ^ 2 * L ^ 2 + 56 * a ^ 2 * K * L + 192 * a ^ 3 * L + 144
  * a ^ 3 * L ^ 2 - 144 * a ^ 4 * L ^ 2) + (-184 * K + 48 * K * L + 136 * K ^ 2 + 768 * a * K -
  328 * a * K * L + 408 * a ^ 2 * K * L + 288 * a ^ 3 * K * L) * d + (-288 * a * K - 400 * a ^ 2 *
  K + 144 * a ^ 2 * K * L + 576 * a ^ 3 * K - 352 * a ^ 3 * K * L - 176 * a ^ 4 * K * L + 384 * a
  ^ 5 * K * L) * d * q + (-96 * K * L - 320 * K ^ 2 + 192 * a * K + 144 * a * K * L + 192 * a * K
  ^ 2) * d ^ 2 + (96 * K * L - 8 * K ^ 2 + 96 * a * K ^ 2) * d ^ 3 + (144 * K ^ 2) * d ^ 4

/-- The second component of the field, numerator of the part with denominator `p`. -/
def fluxQ1 (K L a d q : ℝ) : ℝ :=
  (768 * L ^ 2 + 192 * L ^ 3 + 960 * K * L ^ 2 - 768 * a * L ^ 2 - 384 * a * K * L ^ 2) + (-288 *
  a * L ^ 2 + 864 * a ^ 2 * L ^ 2 - 576 * a ^ 3 * L ^ 2) * q + (-192 * L ^ 3 - 576 * K * L ^ 2) *
  d + (-384 * a * K - 96 * a * K * L - 192 * a * K ^ 2 - 48 * a * K ^ 2 * L) * d * q ^ 2 + (192 *
  a * K * L + 96 * a * K * L ^ 2 - 384 * a * K ^ 2 + 384 * a * K ^ 2 * L - 192 * a * K ^ 3) * d ^
  2 * q ^ 2 + (-96 * a * K * L ^ 2 + 384 * a * K ^ 2 - 288 * a * K ^ 2 * L + 192 * a * K ^ 3) * d
  ^ 3 * q ^ 2

/-- The derivative of `fluxQ1` in `d` at fixed `q`. -/
def fluxQ1x (K L a d q : ℝ) : ℝ :=
  (-192 * L ^ 3 - 576 * K * L ^ 2) + (-384 * a * K - 96 * a * K * L - 192 * a * K ^ 2 - 48 * a * K
  ^ 2 * L) * q ^ 2 + (384 * a * K * L + 192 * a * K * L ^ 2 - 768 * a * K ^ 2 + 768 * a * K ^ 2 *
  L - 384 * a * K ^ 3) * d * q ^ 2 + (-288 * a * K * L ^ 2 + 1152 * a * K ^ 2 - 864 * a * K ^ 2 *
  L + 576 * a * K ^ 3) * d ^ 2 * q ^ 2

/-- The derivative of `fluxQ1` in `q`. -/
def fluxQ1q (K L a d q : ℝ) : ℝ :=
  (-288 * a * L ^ 2 + 864 * a ^ 2 * L ^ 2 - 576 * a ^ 3 * L ^ 2) + (-768 * a * K - 192 * a * K * L
  - 384 * a * K ^ 2 - 96 * a * K ^ 2 * L) * d * q + (384 * a * K * L + 192 * a * K * L ^ 2 - 768 *
  a * K ^ 2 + 768 * a * K ^ 2 * L - 384 * a * K ^ 3) * d ^ 2 * q + (-192 * a * K * L ^ 2 + 768 * a
  * K ^ 2 - 576 * a * K ^ 2 * L + 384 * a * K ^ 3) * d ^ 3 * q

/-- The coefficient of `K ^ 0 * L ^ 4` in the cofactor of the equation for the root. -/
def cofactor04 (a _d q : ℝ) : ℝ :=
  -64 - 64 * q + 192 * a * q - 128 * a ^ 2 * q

/-- The coefficient of `K ^ 1 * L ^ 2` in the cofactor of the equation for the root. -/
def cofactor12 (a d q : ℝ) : ℝ :=
  -336 * q + 864 * d * q - 384 * a * q - 768 * a * d * q ^ 2 + 1824 * a ^ 2 * d * q ^ 2 + 384 * a
  ^ 3 * d * q ^ 2

/-- The coefficient of `K ^ 1 * L ^ 3` in the cofactor of the equation for the root. -/
def cofactor13 (a d q : ℝ) : ℝ :=
  -448 - 120 * q + 288 * d + 32 * d * q - 128 * d ^ 2 * q + 288 * a + 840 * a * q - 64 * a * d * q
  ^ 2 + 384 * a * d ^ 2 * q ^ 2 - 1040 * a ^ 2 * q - 240 * a ^ 2 * q ^ 2 + 576 * a ^ 2 * d * q +
  32 * a ^ 2 * d * q ^ 2 - 704 * a ^ 2 * d ^ 2 * q ^ 2 - 128 * a ^ 2 * d ^ 2 * q ^ 3 + 624 * a ^ 3
  * q ^ 2 + 384 * a ^ 3 * d ^ 2 * q ^ 3 - 192 * a ^ 4 * q ^ 2 + 288 * a ^ 4 * d * q ^ 2 - 256 * a
  ^ 4 * d ^ 2 * q ^ 3 - 192 * a ^ 5 * q ^ 2

/-- The coefficient of `K ^ 2 * L ^ 1` in the cofactor of the equation for the root. -/
def cofactor21 (a d q : ℝ) : ℝ :=
  768 * a * d * q ^ 2 - 1536 * a * d ^ 2 * q ^ 2 - 672 * a ^ 2 * d ^ 2 * q ^ 3 + 1728 * a ^ 2 * d
  ^ 3 * q ^ 3 - 768 * a ^ 3 * d ^ 2 * q ^ 3 + 768 * a ^ 3 * d ^ 3 * q ^ 3 + 576 * a ^ 4 * d ^ 3 *
  q ^ 4 + 768 * a ^ 5 * d ^ 3 * q ^ 4

/-- The coefficient of `K ^ 2 * L ^ 2` in the cofactor of the equation for the root. -/
def cofactor22 (a d q : ℝ) : ℝ :=
  -88 * q + 504 * d * q - 416 * d ^ 2 * q - 96 * a * q + 288 * a * d * q - 960 * a * d * q ^ 2 +
  96 * a * d ^ 2 * q + 1488 * a * d ^ 2 * q ^ 2 - 288 * a * d ^ 3 * q ^ 2 + 2112 * a ^ 2 * d * q ^
  2 - 3392 * a ^ 2 * d ^ 2 * q ^ 2 - 240 * a ^ 2 * d ^ 2 * q ^ 3 + 576 * a ^ 2 * d ^ 3 * q ^ 2 -
  128 * a ^ 2 * d ^ 3 * q ^ 3 - 64 * a ^ 2 * d ^ 4 * q ^ 3 - 96 * a ^ 3 * d * q ^ 2 + 576 * a ^ 3
  * d ^ 2 * q ^ 2 + 1776 * a ^ 3 * d ^ 2 * q ^ 3 - 672 * a ^ 3 * d ^ 3 * q ^ 3 + 256 * a ^ 3 * d ^
  3 * q ^ 4 - 2176 * a ^ 4 * d ^ 2 * q ^ 3 - 480 * a ^ 4 * d ^ 2 * q ^ 4 + 1152 * a ^ 4 * d ^ 3 *
  q ^ 3 - 704 * a ^ 4 * d ^ 3 * q ^ 4 + 320 * a ^ 4 * d ^ 4 * q ^ 4 - 64 * a ^ 4 * d ^ 4 * q ^ 5 +
  1248 * a ^ 5 * d ^ 2 * q ^ 4 + 192 * a ^ 5 * d ^ 4 * q ^ 5 - 384 * a ^ 6 * d ^ 2 * q ^ 4 + 576 *
  a ^ 6 * d ^ 3 * q ^ 4 - 128 * a ^ 6 * d ^ 4 * q ^ 5 - 384 * a ^ 7 * d ^ 2 * q ^ 4

/-- The coefficient of `K ^ 3 * L ^ 0` in the cofactor of the equation for the root. -/
def cofactor30 (a d q : ℝ) : ℝ :=
  -336 * a ^ 4 * d ^ 4 * q ^ 5 + 864 * a ^ 4 * d ^ 5 * q ^ 5 - 384 * a ^ 5 * d ^ 4 * q ^ 5 + 768 *
  a ^ 5 * d ^ 5 * q ^ 5 + 288 * a ^ 6 * d ^ 5 * q ^ 6 + 384 * a ^ 7 * d ^ 5 * q ^ 6

/-- The coefficient of `K ^ 3 * L ^ 1` in the cofactor of the equation for the root. -/
def cofactor31 (a d q : ℝ) : ℝ :=
  384 * a * d * q ^ 2 - 768 * a * d ^ 2 * q ^ 2 - 176 * a ^ 2 * d ^ 2 * q ^ 3 + 1008 * a ^ 2 * d ^
  3 * q ^ 3 - 832 * a ^ 2 * d ^ 4 * q ^ 3 - 192 * a ^ 3 * d ^ 2 * q ^ 3 - 192 * a ^ 3 * d ^ 3 * q
  ^ 3 + 192 * a ^ 3 * d ^ 4 * q ^ 3 + 672 * a ^ 3 * d ^ 4 * q ^ 4 - 576 * a ^ 3 * d ^ 5 * q ^ 4 +
  384 * a ^ 4 * d ^ 3 * q ^ 4 - 832 * a ^ 4 * d ^ 4 * q ^ 4 - 120 * a ^ 4 * d ^ 4 * q ^ 5 + 288 *
  a ^ 4 * d ^ 5 * q ^ 4 - 352 * a ^ 4 * d ^ 5 * q ^ 5 + 256 * a ^ 4 * d ^ 6 * q ^ 5 - 192 * a ^ 5
  * d ^ 3 * q ^ 4 + 288 * a ^ 5 * d ^ 4 * q ^ 4 + 1032 * a ^ 5 * d ^ 4 * q ^ 5 - 576 * a ^ 5 * d ^
  5 * q ^ 5 + 128 * a ^ 5 * d ^ 5 * q ^ 6 - 1232 * a ^ 6 * d ^ 4 * q ^ 5 - 240 * a ^ 6 * d ^ 4 * q
  ^ 6 + 576 * a ^ 6 * d ^ 5 * q ^ 5 - 352 * a ^ 6 * d ^ 5 * q ^ 6 + 192 * a ^ 6 * d ^ 6 * q ^ 6 +
  624 * a ^ 7 * d ^ 4 * q ^ 6 - 192 * a ^ 8 * d ^ 4 * q ^ 6 + 288 * a ^ 8 * d ^ 5 * q ^ 6 - 192 *
  a ^ 9 * d ^ 4 * q ^ 6

/-- The coefficient of `K ^ 4 * L ^ 0` in the cofactor of the equation for the root. -/
def cofactor40 (a d q : ℝ) : ℝ :=
  -88 * a ^ 4 * d ^ 4 * q ^ 5 + 504 * a ^ 4 * d ^ 5 * q ^ 5 - 416 * a ^ 4 * d ^ 6 * q ^ 5 - 96 * a
  ^ 5 * d ^ 4 * q ^ 5 - 480 * a ^ 5 * d ^ 5 * q ^ 5 + 96 * a ^ 5 * d ^ 6 * q ^ 5 + 336 * a ^ 5 * d
  ^ 6 * q ^ 6 - 288 * a ^ 5 * d ^ 7 * q ^ 6 + 192 * a ^ 6 * d ^ 5 * q ^ 6 - 192 * a ^ 6 * d ^ 6 *
  q ^ 6 - 192 * a ^ 6 * d ^ 7 * q ^ 7 + 192 * a ^ 6 * d ^ 8 * q ^ 7 - 96 * a ^ 7 * d ^ 5 * q ^ 6 +
  96 * a ^ 7 * d ^ 6 * q ^ 7 + 96 * a ^ 7 * d ^ 7 * q ^ 7 - 96 * a ^ 8 * d ^ 6 * q ^ 7

/-- The numerator of the polynomial part of the vertex class on the triangle, over `32 / 3`. -/
def vertexNum (K L a d t : ℝ) : ℝ :=
  -6 * (1 - 2 * (d * (1 - d))) * t + 3 * (1 - 2 * d) * (2 * a - 1) * t ^ 2 +
    2 * (1 + 2 * (a * (1 - a))) * t ^ 3 - (d * (1 - d) - a * (1 - a)) * (3 * L * t - K * t ^ 3)

/-- **The polynomial identity** behind the divergence, with denominators cleared. -/
theorem flux_identity {K L a d q m p : ℝ} (hm : m = L - K * (a * d * q) ^ 2)
    (hp : p = L + K * (a * d * q) ^ 2)
    (h : K * (a * d * q) ^ 2 - (1 + d * (1 - d) * K + a * (1 - a) * L) * q + L = 0) :
    (18 * K ^ 2 * ((1 - a - d) * (16 * d * (1 - d * (1 + a ^ 2 * q)) * (4 * a * q +
      (1 - a * (1 - a) * q) * (3 + (d * (1 + a ^ 2 * q)) ^ 2 * K))) * q ^ 2) +
      48 * K * (2 - K) * (2 - L) * (1 - a - d) * q ^ 2 -
      fluxP0q K L a d q * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L)) -
      fluxQ0q K L a d q * (q ^ 2 * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K))) * p ^ 2 +
    (-48 * K ^ 2 * (1 - a - d) * d * (6 * (4 * d - 3) * q +
      3 * ((8 * d - 3) * a ^ 2 - (4 * d - 3) * (a * (1 - a))) * q ^ 2 +
      2 * (4 * d * a ^ 4 - (8 * d - 3) * a ^ 2 * (a * (1 - a))) * q ^ 3 -
      6 * d * a ^ 4 * (a * (1 - a)) * q ^ 4) +
      48 * K * q * (2 * (K + L - 2) - K * (a * d * q)) -
      fluxP0x K L a d q - fluxQ0x K L a d q) * (m * p ^ 2) +
    (96 * K ^ 2 * vertexNum K L a d (a * d * q) * q +
      192 * K ^ 2 * (1 - a - d) * ((a * d * q) ^ 2 - 3) *
        (m * (d * q) + a * d * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L))) +
      96 * K * q * (4 - (K + L) ^ 2) * (a * d * q) - fluxP1x K L a d q -
      fluxQ1x K L a d q) * (m * p) -
    (fluxP1q K L a d q * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L)) +
      fluxQ1q K L a d q * (q ^ 2 * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K))) * p +
    2 * K * (a * d * q) * (fluxP1 K L a d q * (d * q) + fluxQ1 K L a d q * (a * q)) * m +
    2 * K * (a * d * q) * (a * d) *
      (fluxP1 K L a d q * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L)) +
      fluxQ1 K L a d q * (q ^ 2 * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K))) = 0 := by
  subst hm hp
  refine Eq.trans ?_ (mul_eq_zero_of_right
    (cofactor04 a d q * L ^ 4 + cofactor12 a d q * K * L ^ 2 + cofactor13 a d q * K * L ^ 3 +
    cofactor21 a d q * K ^ 2 * L + cofactor22 a d q * K ^ 2 * L ^ 2 + cofactor30 a d q * K ^ 3 +
    cofactor31 a d q * K ^ 3 * L + cofactor40 a d q * K ^ 4) h)
  simp only [vertexNum, fluxP0x, fluxP0q, fluxP1, fluxP1x, fluxP1q, fluxQ0x, fluxQ0q, fluxQ1,
    fluxQ1x,
    fluxQ1q, cofactor04, cofactor12, cofactor13, cofactor21, cofactor22, cofactor30, cofactor31,
    cofactor40]
  ring1

theorem hasDerivAt_monomial {x q' : ℝ} {q : ℝ → ℝ} (h : HasDerivAt q q' x) (i k : ℕ) (c : ℝ) :
    HasDerivAt (fun x => c * x ^ i * q x ^ k)
      (c * (i * x ^ (i - 1)) * q x ^ k + c * x ^ i * (k * q x ^ (k - 1) * q')) x :=
  ((hasDerivAt_pow i x).const_mul c).fun_mul (h.fun_pow k)

theorem hasDerivAt_fluxP0 {K L a d q' : ℝ} {q : ℝ → ℝ} (h : HasDerivAt q q' a) :
    HasDerivAt (fun a => fluxP0 K L a d (q a))
      (fluxP0x K L a d (q a) + fluxP0q K L a d (q a) * q') a := by
  have pw := fun (i k : ℕ) (c : ℝ) => hasDerivAt_monomial h i k c
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv
    (((((((((((((pw 0 1 (64 * L + 168 * K + 64 * d * K * L + 24 * d * K ^ 2 - 64 * d ^ 2 * K * L -
    24 * d ^ 2 * K ^ 2)).fun_add (pw 1 0 (448 * L ^ 2 + 1600 * K * L - 288 * d * K * L))).fun_add
    (pw 1 1 (-64 * L + 64 * L ^ 2 - 408 * K + 168 * K * L + 48 * K ^ 2 + 96 * d * K * L - 24 * d *
    K ^ 2 - 96 * d ^ 2 * K * L - 264 * d ^ 2 * K ^ 2 + 288 * d ^ 3 * K ^ 2))).fun_add (pw 1 2 (-64
    * d * K + 64 * d ^ 2 * K - 64 * d ^ 2 * K ^ 2 + 128 * d ^ 3 * K ^ 2 - 64 * d ^ 4 * K ^
    2))).fun_add (pw 2 0 (-192 * K * L))).fun_add (pw 2 1 (-128 * L ^ 2 + 240 * K - 480 * K * L +
    48 * K ^ 2 - 768 * d * K - 336 * d * K ^ 2 + 240 * d ^ 2 * K ^ 2))).fun_add (pw 2 2 (120 * K +
    96 * d * K - 64 * d * K * L))).fun_add (pw 3 1 (64 * L ^ 2 + 456 * K * L - 288 * d * K *
    L))).fun_add (pw 3 2 (-72 * K + 120 * K * L + 192 * d * K + 64 * d * K * L - 48 * d * K ^
    2))).fun_add (pw 4 1 (-144 * K * L))).fun_add (pw 4 2 (-48 * K - 192 * K * L - 192 * d *
    K))).fun_add (pw 5 2 (24 * K * L))).fun_add (pw 6 2 (48 * K * L))) ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · simp only [fluxP0x, fluxP0q]
    push_cast
    ring
  · simp only [fluxP0]
    ring

theorem hasDerivAt_fluxP1 {K L a d q' : ℝ} {q : ℝ → ℝ} (h : HasDerivAt q q' a) :
    HasDerivAt (fun a => fluxP1 K L a d (q a))
      (fluxP1x K L a d (q a) + fluxP1q K L a d (q a) * q') a := by
  have pw := fun (i k : ℕ) (c : ℝ) => hasDerivAt_monomial h i k c
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv
    (((((((pw 0 0 (192 * L ^ 3 - 768 * K * L + 576 * K * L ^ 2 - 384 * K ^ 2 * L + 768 * d * K * L
    + 384 * d * K ^ 2 * L)).fun_add (pw 1 0 (-192 * L ^ 3 - 576 * K * L ^ 2))).fun_add (pw 1 1
    (288 * K * L - 576 * d * K * L))).fun_add (pw 1 2 (384 * d * K + 96 * d * K * L + 576 * d * K
    ^ 2 + 48 * d * K ^ 3 - 192 * d ^ 2 * K * L - 576 * d ^ 2 * K ^ 2))).fun_add (pw 2 1 (-288 * K
    * L + 576 * d * K * L))).fun_add (pw 2 2 (384 * d * K * L + 96 * d * K * L ^ 2 - 192 * d * K ^
    2 + 480 * d * K ^ 2 * L - 96 * d * K ^ 3))).fun_add (pw 3 2 (-384 * d * K * L - 96 * d * K * L
    ^ 2 - 480 * d * K ^ 2 * L))) ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · simp only [fluxP1x, fluxP1q]
    push_cast
    ring
  · simp only [fluxP1]
    ring

theorem hasDerivAt_fluxQ0 {K L a d q' : ℝ} {q : ℝ → ℝ} (h : HasDerivAt q q' d) :
    HasDerivAt (fun d => fluxQ0 K L a d (q d))
      (fluxQ0x K L a d (q d) + fluxQ0q K L a d (q d) * q') d := by
  have pw := fun (i k : ℕ) (c : ℝ) => hasDerivAt_monomial h i k c
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv
    ((((((((pw 0 0 (-144 * a ^ 2 * L ^ 2)).fun_add (pw 0 1 (144 + 48 * L + 184 * K - 48 * K * L +
    192 * a + 144 * a * L - 48 * a * L ^ 2 - 192 * a * K + 40 * a * K * L - 384 * a ^ 2 * L + 48 *
    a ^ 2 * L ^ 2 + 56 * a ^ 2 * K * L + 192 * a ^ 3 * L + 144 * a ^ 3 * L ^ 2 - 144 * a ^ 4 * L ^
    2))).fun_add (pw 1 0 (96 * a * K * L))).fun_add (pw 1 1 (-184 * K + 48 * K * L + 136 * K ^ 2 +
    768 * a * K - 328 * a * K * L + 408 * a ^ 2 * K * L + 288 * a ^ 3 * K * L))).fun_add (pw 1 2
    (-144 * a * K - 200 * a ^ 2 * K + 72 * a ^ 2 * K * L + 288 * a ^ 3 * K - 176 * a ^ 3 * K * L -
    88 * a ^ 4 * K * L + 192 * a ^ 5 * K * L))).fun_add (pw 2 1 (-96 * K * L - 320 * K ^ 2 + 192 *
    a * K + 144 * a * K * L + 192 * a * K ^ 2))).fun_add (pw 3 1 (96 * K * L - 8 * K ^ 2 + 96 * a
    * K ^ 2))).fun_add (pw 4 1 (144 * K ^ 2))) ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · simp only [fluxQ0x, fluxQ0q]
    push_cast
    ring
  · simp only [fluxQ0]
    ring

theorem hasDerivAt_fluxQ1 {K L a d q' : ℝ} {q : ℝ → ℝ} (h : HasDerivAt q q' d) :
    HasDerivAt (fun d => fluxQ1 K L a d (q d))
      (fluxQ1x K L a d (q d) + fluxQ1q K L a d (q d) * q') d := by
  have pw := fun (i k : ℕ) (c : ℝ) => hasDerivAt_monomial h i k c
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv
    ((((((pw 0 0 (768 * L ^ 2 + 192 * L ^ 3 + 960 * K * L ^ 2 - 768 * a * L ^ 2 - 384 * a * K * L
    ^ 2)).fun_add (pw 0 1 (-288 * a * L ^ 2 + 864 * a ^ 2 * L ^ 2 - 576 * a ^ 3 * L ^ 2))).fun_add
    (pw 1 0 (-192 * L ^ 3 - 576 * K * L ^ 2))).fun_add (pw 1 2 (-384 * a * K - 96 * a * K * L -
    192 * a * K ^ 2 - 48 * a * K ^ 2 * L))).fun_add (pw 2 2 (192 * a * K * L + 96 * a * K * L ^ 2
    - 384 * a * K ^ 2 + 384 * a * K ^ 2 * L - 192 * a * K ^ 3))).fun_add (pw 3 2 (-96 * a * K * L
    ^ 2 + 384 * a * K ^ 2 - 288 * a * K ^ 2 * L + 192 * a * K ^ 3))) ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · simp only [fluxQ1x, fluxQ1q]
    push_cast
    ring
  · simp only [fluxQ1]
    ring

/-- The field on the edge `a = 0`. -/
theorem fluxP_edge {K L x q : ℝ} (hL : L ≠ 0) (h : q * (1 + x * (1 - x) * K) = L) :
    fluxP0 K L 0 x q + fluxP1 K L 0 x q / L +
      (fluxP0 K L 0 (1 - x) q + fluxP1 K L 0 (1 - x) q / L) =
      288 * K * q - 2 * (-256 * L ^ 2 + 384 * K - 600 * K * L + 192 * K ^ 2) := by
  simp only [fluxP0, fluxP1]
  field_simp
  linear_combination
    (128 * L ^ 2 + 48 * K * L) * h

/-- The field on the edge `d = 0`. -/
theorem fluxQ_edge {K L x q : ℝ} (hL : L ≠ 0) (h : q * (1 + x * (1 - x) * L) = L) :
    fluxQ0 K L x 0 q + fluxQ1 K L x 0 q / L +
      (fluxQ0 K L (1 - x) 0 q + fluxQ1 K L (1 - x) 0 q / L) =
      288 * K * q - 2 * (-624 * L - 144 * L ^ 2 - 712 * K * L) := by
  simp only [fluxQ0, fluxQ1]
  field_simp
  linear_combination
    (480 * L + 48 * L ^ 2 - 112 * K * L - 288 * x * L ^ 2 + 288 * x ^ 2 * L ^ 2) * h

/-- The field on the edge `a + d = 1`. -/
theorem flux_edge {K L x q p : ℝ} (hp : p = L + K * (x * (1 - x) * q) ^ 2) (hp0 : p ≠ 0)
    (h : K * (x * (1 - x) * q) ^ 2 - (1 + x * (1 - x) * K + x * (1 - x) * L) * q + L = 0) :
    fluxP0 K L x (1 - x) q + fluxP1 K L x (1 - x) q / p +
      (fluxQ0 K L x (1 - x) q + fluxQ1 K L x (1 - x) q / p) +
      (fluxP0 K L (1 - x) x q + fluxP1 K L (1 - x) x q / p +
        (fluxQ0 K L (1 - x) x q + fluxQ1 K L (1 - x) x q / p)) =
      -48 * K * (1 - 4 * (x * (1 - x))) * (K * (x * (1 - x)) * q ^ 2 - (K + L) * q) +
        2 * (624 * L + 400 * L ^ 2 - 384 * K + 1552 * K * L - 192 * K ^ 2) := by
  have e : ∀ A B C D E F G H R : ℝ, (A + C + E + G - R) * p + (B + D + F + H) = 0 →
      A + B / p + (C + D / p) + (E + F / p + (G + H / p)) = R := fun A B C D E F G H R h => by
    field_simp
    linear_combination h
  refine e _ _ _ _ _ _ _ _ _ ?_
  simp only [fluxP0, fluxP1, fluxQ0, fluxQ1, hp]
  linear_combination
    (-480 * L - 112 * L ^ 2 - 160 * K * L + 288 * x * L ^ 2 - 288 * x ^ 2 * L ^ 2 - 480 * x ^ 2 *
    q ^ 2 * K - 112 * x ^ 2 * q ^ 2 * K * L - 160 * x ^ 2 * q ^ 2 * K ^ 2 + 960 * x ^ 3 * q ^ 2 *
    K + 512 * x ^ 3 * q ^ 2 * K * L + 320 * x ^ 3 * q ^ 2 * K ^ 2 - 480 * x ^ 4 * q ^ 2 * K - 976
    * x ^ 4 * q ^ 2 * K * L - 160 * x ^ 4 * q ^ 2 * K ^ 2 + 864 * x ^ 5 * q ^ 2 * K * L - 288 * x
    ^ 6 * q ^ 2 * K * L) * h

end

end QED.FourLoop.DressedLoop.Bridge

end
