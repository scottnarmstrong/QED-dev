/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs

/-!
# The constant of the light-by-light term: the sum over the six orderings

Rational identities: the coefficients of the triangle function, of the three logarithms and of `1`
in `∑ i, lead_i * closed_i` for one ordering of the three momenta, over the common denominator.
-/

@[expose] public section

namespace QED.TotalProof.Lbl

/-! ### The leading kernels as functions of the squares -/

/-- `s₁³ s₂³ s₃` times the leading kernel `lead2`. -/
noncomputable def ordLead2 (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₂ * (7 * s₁ + s₂ - s₃) * triDisc s₁ s₂ s₃

/-- `s₁³ s₂³ s₃` times the leading kernel `lead3`. -/
noncomputable def ordLead3 (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ * s₂ * (s₁ ^ 2 - 2 * s₁ * s₂ + s₁ * s₃ + s₂ ^ 2 + s₂ * s₃ - 2 * s₃ ^ 2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead4`. -/
noncomputable def ordLead4 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * s₂ * (s₁ - s₂ + s₃) * (s₁ ^ 2 - 8 * s₁ * s₂ - 2 * s₁ * s₃ + s₂ ^ 2 - 2 * s₂ * s₃ + s₃
    ^ 2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead5`. -/
noncomputable def ordLead5 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * s₁ * s₂ * (3 * s₁ ^ 3 - 5 * s₁ ^ 2 * s₂ + 5 * s₁ ^ 2 * s₃ + s₁ * s₂ ^ 2 + 6 * s₁ * s₂
    * s₃ - 7 * s₁ * s₃ ^ 2 + s₂ ^ 3 - 3 * s₂ ^ 2 * s₃ + 3 * s₂ * s₃ ^ 2 - s₃ ^ 3) / (2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead6`. -/
noncomputable def ordLead6 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * (2 * s₁ ^ 5 - 3 * s₁ ^ 4 * s₂ - 5 * s₁ ^ 4 * s₃ - 4 * s₁ ^ 3 * s₂ ^ 2 - 3 * s₁ ^ 3 *
    s₂ * s₃ + 3 * s₁ ^ 3 * s₃ ^ 2 + 10 * s₁ ^ 2 * s₂ ^ 3 + 15 * s₁ ^ 2 * s₂ ^ 2 * s₃ + 2 * s₁ ^
    2 * s₂ * s₃ ^ 2 + s₁ ^ 2 * s₃ ^ 3 - 6 * s₁ * s₂ ^ 4 - 5 * s₁ * s₂ ^ 3 * s₃ + 7 * s₁ * s₂ ^ 2
    * s₃ ^ 2 + 5 * s₁ * s₂ * s₃ ^ 3 - s₁ * s₃ ^ 4 + s₂ ^ 5 - 2 * s₂ ^ 4 * s₃ + 2 * s₂ ^ 2 * s₃ ^
    3 - s₂ * s₃ ^ 4) / (2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead7`. -/
noncomputable def ordLead7 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * s₁ * (2 * s₁ ^ 4 - 5 * s₁ ^ 3 * s₃ + 4 * s₁ ^ 2 * s₂ ^ 2 - 7 * s₁ ^ 2 * s₂ * s₃ + 3 *
    s₁ ^ 2 * s₃ ^ 2 - 4 * s₁ * s₂ ^ 3 + s₁ * s₂ ^ 2 * s₃ + 2 * s₁ * s₂ * s₃ ^ 2 + s₁ * s₃ ^ 3 -
    2 * s₂ ^ 4 + 7 * s₂ ^ 3 * s₃ - 9 * s₂ ^ 2 * s₃ ^ 2 + 5 * s₂ * s₃ ^ 3 - s₃ ^ 4) / (2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead8`. -/
noncomputable def ordLead8 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * s₁ * (s₁ ^ 4 - 10 * s₁ ^ 3 * s₂ - 2 * s₁ ^ 3 * s₃ + 4 * s₁ ^ 2 * s₂ ^ 2 + 4 * s₁ ^ 2
    * s₂ * s₃ + 6 * s₁ * s₂ ^ 3 - 10 * s₁ * s₂ ^ 2 * s₃ + 2 * s₁ * s₂ * s₃ ^ 2 + 2 * s₁ * s₃ ^ 3
    - s₂ ^ 4 + 4 * s₂ ^ 3 * s₃ - 6 * s₂ ^ 2 * s₃ ^ 2 + 4 * s₂ * s₃ ^ 3 - s₃ ^ 4) / (2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead9`. -/
noncomputable def ordLead9 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * s₁ * s₂ * s₃ * (2 * s₁ ^ 2 - 4 * s₁ * s₂ - s₁ * s₃ + 2 * s₂ ^ 2 - s₂ * s₃ - s₃ ^ 2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead10`. -/
noncomputable def ordLead10 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * s₁ * s₂ * (s₁ + s₂ + s₃) * triDisc s₁ s₂ s₃ / (2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead11`. -/
noncomputable def ordLead11 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * (s₁ ^ 5 - 7 * s₁ ^ 4 * s₂ - 2 * s₁ ^ 4 * s₃ + 8 * s₁ ^ 3 * s₂ ^ 2 - 12 * s₁ ^ 3 * s₂
    * s₃ + 10 * s₁ ^ 2 * s₂ ^ 2 * s₃ + 12 * s₁ ^ 2 * s₂ * s₃ ^ 2 + 2 * s₁ ^ 2 * s₃ ^ 3 - s₁ * s₂
    ^ 4 + 8 * s₁ * s₂ ^ 3 * s₃ - 14 * s₁ * s₂ ^ 2 * s₃ ^ 2 + 8 * s₁ * s₂ * s₃ ^ 3 - s₁ * s₃ ^ 4
    - s₂ ^ 5 + 4 * s₂ ^ 4 * s₃ - 6 * s₂ ^ 3 * s₃ ^ 2 + 4 * s₂ ^ 2 * s₃ ^ 3 - s₂ * s₃ ^ 4) / (2)

/-- `s₁³ s₂³ s₃` times the leading kernel `lead12`. -/
noncomputable def ordLead12 (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-1) * (s₁ - s₂) * (s₁ ^ 4 + 4 * s₁ ^ 3 * s₂ - 4 * s₁ ^ 3 * s₃ + 14 * s₁ ^ 2 * s₂ ^ 2 - 12 *
    s₁ ^ 2 * s₂ * s₃ + 6 * s₁ ^ 2 * s₃ ^ 2 + 4 * s₁ * s₂ ^ 3 - 12 * s₁ * s₂ ^ 2 * s₃ + 12 * s₁ *
    s₂ * s₃ ^ 2 - 4 * s₁ * s₃ ^ 3 + s₂ ^ 4 - 4 * s₂ ^ 3 * s₃ + 6 * s₂ ^ 2 * s₃ ^ 2 - 4 * s₂ * s₃
    ^ 3 + s₃ ^ 4) / (4)

/-! ### The coefficients of one ordering -/

/-- The coefficient of `s₁ ^ 13` in `ordNumPhi`. -/
noncomputable def ordNumPhi13 (s₂ s₃ : ℝ) : ℝ :=
  24 * s₂ - 12 * s₃

/-- The coefficient of `s₁ ^ 12` in `ordNumPhi`. -/
noncomputable def ordNumPhi12 (s₂ s₃ : ℝ) : ℝ :=
  60 * s₂ * s₃ + 108 * s₃ ^ 2

/-- The coefficient of `s₁ ^ 11` in `ordNumPhi`. -/
noncomputable def ordNumPhi11 (s₂ s₃ : ℝ) : ℝ :=
  -768 * s₂ ^ 3 - 360 * s₂ ^ 2 * s₃ - 2952 * s₂ * s₃ ^ 2 - 420 * s₃ ^ 3

/-- The coefficient of `s₁ ^ 10` in `ordNumPhi`. -/
noncomputable def ordNumPhi10 (s₂ s₃ : ℝ) : ℝ :=
  2976 * s₂ ^ 4 - 216 * s₂ ^ 3 * s₃ - 2544 * s₂ ^ 2 * s₃ ^ 2 + 17844 * s₂ * s₃ ^ 3 + 900 * s₃
    ^ 4

/-- The coefficient of `s₁ ^ 9` in `ordNumPhi`. -/
noncomputable def ordNumPhi9 (s₂ s₃ : ℝ) : ℝ :=
  -4104 * s₂ ^ 5 + 7836 * s₂ ^ 4 * s₃ + 21768 * s₂ ^ 3 * s₃ ^ 2 + 252 * s₂ ^ 2 * s₃ ^ 3 -
    52800 * s₂ * s₃ ^ 4 - 1080 * s₃ ^ 5

/-- The coefficient of `s₁ ^ 8` in `ordNumPhi`. -/
noncomputable def ordNumPhi8 (s₂ s₃ : ℝ) : ℝ :=
  -1152 * s₂ ^ 6 - 25644 * s₂ ^ 5 * s₃ - 4452 * s₂ ^ 4 * s₃ ^ 2 - 115404 * s₂ ^ 3 * s₃ ^ 3 +
    42780 * s₂ ^ 2 * s₃ ^ 4 + 94296 * s₂ * s₃ ^ 5 + 504 * s₃ ^ 6

/-- The coefficient of `s₁ ^ 7` in `ordNumPhi`. -/
noncomputable def ordNumPhi7 (s₂ s₃ : ℝ) : ℝ :=
  12096 * s₂ ^ 7 + 37200 * s₂ ^ 6 * s₃ - 35376 * s₂ ^ 5 * s₃ ^ 2 + 76344 * s₂ ^ 4 * s₃ ^ 3 +
    211488 * s₂ ^ 3 * s₃ ^ 4 - 100128 * s₂ ^ 2 * s₃ ^ 5 - 110544 * s₂ * s₃ ^ 6 + 504 * s₃ ^ 7

/-- The coefficient of `s₁ ^ 6` in `ordNumPhi`. -/
noncomputable def ordNumPhi6 (s₂ s₃ : ℝ) : ℝ :=
  -19008 * s₂ ^ 8 - 23760 * s₂ ^ 7 * s₃ + 7104 * s₂ ^ 6 * s₃ ^ 2 + 191496 * s₂ ^ 5 * s₃ ^ 3 -
    288456 * s₂ ^ 4 * s₃ ^ 4 - 126720 * s₂ ^ 3 * s₃ ^ 5 + 73056 * s₂ ^ 2 * s₃ ^ 6 + 88680 * s₂ *
    s₃ ^ 7 - 1080 * s₃ ^ 8

/-- The coefficient of `s₁ ^ 5` in `ordNumPhi`. -/
noncomputable def ordNumPhi5 (s₂ s₃ : ℝ) : ℝ :=
  15624 * s₂ ^ 9 - 1236 * s₂ ^ 8 * s₃ + 32112 * s₂ ^ 7 * s₃ ^ 2 - 192552 * s₂ ^ 6 * s₃ ^ 3 -
    3744 * s₂ ^ 5 * s₃ ^ 4 + 234960 * s₂ ^ 4 * s₃ ^ 5 - 42672 * s₂ ^ 3 * s₃ ^ 6 + 17832 * s₂ ^ 2
    * s₃ ^ 7 - 49704 * s₂ * s₃ ^ 8 + 900 * s₃ ^ 9

/-- The coefficient of `s₁ ^ 4` in `ordNumPhi`. -/
noncomputable def ordNumPhi4 (s₂ s₃ : ℝ) : ℝ :=
  -7296 * s₂ ^ 10 + 11364 * s₂ ^ 9 * s₃ - 5148 * s₂ ^ 8 * s₃ ^ 2 - 80472 * s₂ ^ 7 * s₃ ^ 3 +
    276264 * s₂ ^ 6 * s₃ ^ 4 - 264336 * s₂ ^ 5 * s₃ ^ 5 + 21216 * s₂ ^ 4 * s₃ ^ 6 + 83160 * s₂ ^
    3 * s₃ ^ 7 - 53832 * s₂ ^ 2 * s₃ ^ 8 + 19500 * s₂ * s₃ ^ 9 - 420 * s₃ ^ 10

/-- The coefficient of `s₁ ^ 3` in `ordNumPhi`. -/
noncomputable def ordNumPhi3 (s₂ s₃ : ℝ) : ℝ :=
  1728 * s₂ ^ 11 - 6504 * s₂ ^ 10 * s₃ - 15048 * s₂ ^ 9 * s₃ ^ 2 + 129132 * s₂ ^ 8 * s₃ ^ 3 -
    219936 * s₂ ^ 7 * s₃ ^ 4 + 84192 * s₂ ^ 6 * s₃ ^ 5 + 76272 * s₂ ^ 5 * s₃ ^ 6 - 30840 * s₂ ^
    4 * s₃ ^ 7 - 42144 * s₂ ^ 3 * s₃ ^ 8 + 28200 * s₂ ^ 2 * s₃ ^ 9 - 5160 * s₂ * s₃ ^ 10 + 108 *
    s₃ ^ 11

/-- The coefficient of `s₁ ^ 2` in `ordNumPhi`. -/
noncomputable def ordNumPhi2 (s₂ s₃ : ℝ) : ℝ :=
  -96 * s₂ ^ 12 + 1320 * s₂ ^ 11 * s₃ + 1968 * s₂ ^ 10 * s₃ ^ 2 - 12348 * s₂ ^ 9 * s₃ ^ 3 -
    3708 * s₂ ^ 8 * s₃ ^ 4 + 56448 * s₂ ^ 7 * s₃ ^ 5 - 79104 * s₂ ^ 6 * s₃ ^ 6 + 49464 * s₂ ^ 5
    * s₃ ^ 7 - 22392 * s₂ ^ 4 * s₃ ^ 8 + 13368 * s₂ ^ 3 * s₃ ^ 9 - 5712 * s₂ ^ 2 * s₃ ^ 10 + 804
    * s₂ * s₃ ^ 11 - 12 * s₃ ^ 12

/-- The coefficient of `s₁ ^ 1` in `ordNumPhi`. -/
noncomputable def ordNumPhi1 (s₂ s₃ : ℝ) : ℝ :=
  -24 * s₂ ^ 13 - 60 * s₂ ^ 12 * s₃ + 2568 * s₂ ^ 11 * s₃ ^ 2 - 14292 * s₂ ^ 10 * s₃ ^ 3 +
    38112 * s₂ ^ 9 * s₃ ^ 4 - 58584 * s₂ ^ 8 * s₃ ^ 5 + 54096 * s₂ ^ 7 * s₃ ^ 6 - 28200 * s₂ ^ 6
    * s₃ ^ 7 + 5352 * s₂ ^ 5 * s₃ ^ 8 + 2388 * s₂ ^ 4 * s₃ ^ 9 - 1752 * s₂ ^ 3 * s₃ ^ 10 + 444 *
    s₂ ^ 2 * s₃ ^ 11 - 48 * s₂ * s₃ ^ 12

/-- The coefficient of `s₁ ^ 0` in `ordNumPhi`. -/
noncomputable def ordNumPhi0 (s₂ s₃ : ℝ) : ℝ :=
  12 * s₂ ^ 13 * s₃ - 108 * s₂ ^ 12 * s₃ ^ 2 + 420 * s₂ ^ 11 * s₃ ^ 3 - 900 * s₂ ^ 10 * s₃ ^ 4
    + 1080 * s₂ ^ 9 * s₃ ^ 5 - 504 * s₂ ^ 8 * s₃ ^ 6 - 504 * s₂ ^ 7 * s₃ ^ 7 + 1080 * s₂ ^ 6 *
    s₃ ^ 8 - 900 * s₂ ^ 5 * s₃ ^ 9 + 420 * s₂ ^ 4 * s₃ ^ 10 - 108 * s₂ ^ 3 * s₃ ^ 11 + 12 * s₂ ^
    2 * s₃ ^ 12

/-- The numerator of the coefficient `Phi` of one ordering. -/
noncomputable def ordNumPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ ^ 13 * ordNumPhi13 s₂ s₃ + s₁ ^ 12 * ordNumPhi12 s₂ s₃ + s₁ ^ 11 * ordNumPhi11 s₂ s₃ + s₁
    ^ 10 * ordNumPhi10 s₂ s₃ + s₁ ^ 9 * ordNumPhi9 s₂ s₃ + s₁ ^ 8 * ordNumPhi8 s₂ s₃ + s₁ ^ 7 *
    ordNumPhi7 s₂ s₃ + s₁ ^ 6 * ordNumPhi6 s₂ s₃ + s₁ ^ 5 * ordNumPhi5 s₂ s₃ + s₁ ^ 4 *
    ordNumPhi4 s₂ s₃ + s₁ ^ 3 * ordNumPhi3 s₂ s₃ + s₁ ^ 2 * ordNumPhi2 s₂ s₃ + s₁ * ordNumPhi1
    s₂ s₃ + ordNumPhi0 s₂ s₃

/-- The coefficient of `s₁ ^ 13` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P13 (_s₂ _s₃ : ℝ) : ℝ :=
  14

/-- The coefficient of `s₁ ^ 12` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P12 (s₂ s₃ : ℝ) : ℝ :=
  -442 * s₂ - 60 * s₃

/-- The coefficient of `s₁ ^ 11` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P11 (s₂ s₃ : ℝ) : ℝ :=
  2304 * s₂ ^ 2 + 2720 * s₂ * s₃ - 64 * s₃ ^ 2

/-- The coefficient of `s₁ ^ 10` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P10 (s₂ s₃ : ℝ) : ℝ :=
  -5240 * s₂ ^ 3 - 9932 * s₂ ^ 2 * s₃ - 948 * s₂ * s₃ ^ 2 + 960 * s₃ ^ 3

/-- The coefficient of `s₁ ^ 9` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P9 (s₂ s₃ : ℝ) : ℝ :=
  7270 * s₂ ^ 4 + 16784 * s₂ ^ 3 * s₃ + 36032 * s₂ ^ 2 * s₃ ^ 2 - 27928 * s₂ * s₃ ^ 3 - 2790 *
    s₃ ^ 4

/-- The coefficient of `s₁ ^ 8` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P8 (s₂ s₃ : ℝ) : ℝ :=
  -11226 * s₂ ^ 5 - 27912 * s₂ ^ 4 * s₃ - 61772 * s₂ ^ 3 * s₃ ^ 2 - 62616 * s₂ ^ 2 * s₃ ^ 3 +
    91966 * s₂ * s₃ ^ 4 + 4152 * s₃ ^ 5

/-- The coefficient of `s₁ ^ 7` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P7 (s₂ s₃ : ℝ) : ℝ :=
  22608 * s₂ ^ 6 + 44880 * s₂ ^ 5 * s₃ - 48352 * s₂ ^ 4 * s₃ ^ 2 + 220536 * s₂ ^ 3 * s₃ ^ 3 +
    23936 * s₂ ^ 2 * s₃ ^ 4 - 143768 * s₂ * s₃ ^ 5 - 3360 * s₃ ^ 6

/-- The coefficient of `s₁ ^ 6` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P6 (s₂ s₃ : ℝ) : ℝ :=
  -34272 * s₂ ^ 7 - 29320 * s₂ ^ 6 * s₃ + 122504 * s₂ ^ 5 * s₃ ^ 2 - 23688 * s₂ ^ 4 * s₃ ^ 3 -
    285544 * s₂ ^ 3 * s₃ ^ 4 + 19040 * s₂ ^ 2 * s₃ ^ 5 + 133504 * s₂ * s₃ ^ 6 + 1008 * s₃ ^ 7

/-- The coefficient of `s₁ ^ 5` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P5 (s₂ s₃ : ℝ) : ℝ :=
  31578 * s₂ ^ 8 - 24528 * s₂ ^ 7 * s₃ + 22432 * s₂ ^ 6 * s₃ ^ 2 - 292296 * s₂ ^ 5 * s₃ ^ 3 +
    278660 * s₂ ^ 4 * s₃ ^ 4 + 35264 * s₂ ^ 3 * s₃ ^ 5 + 40464 * s₂ ^ 2 * s₃ ^ 6 - 80744 * s₂ *
    s₃ ^ 7 + 690 * s₃ ^ 8

/-- The coefficient of `s₁ ^ 4` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P4 (s₂ s₃ : ℝ) : ℝ :=
  -16430 * s₂ ^ 9 + 48516 * s₂ ^ 8 * s₃ - 116296 * s₂ ^ 7 * s₃ ^ 2 + 180696 * s₂ ^ 6 * s₃ ^ 3
    - 36236 * s₂ ^ 5 * s₃ ^ 4 - 174264 * s₂ ^ 4 * s₃ ^ 5 + 179656 * s₂ ^ 3 * s₃ ^ 6 - 99400 * s₂
    ^ 2 * s₃ ^ 7 + 34618 * s₂ * s₃ ^ 8 - 860 * s₃ ^ 9

/-- The coefficient of `s₁ ^ 3` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P3 (s₂ s₃ : ℝ) : ℝ :=
  3952 * s₂ ^ 10 - 23728 * s₂ ^ 9 * s₃ + 39968 * s₂ ^ 8 * s₃ ^ 2 + 71688 * s₂ ^ 7 * s₃ ^ 3 -
    269872 * s₂ ^ 6 * s₃ ^ 4 + 218072 * s₂ ^ 5 * s₃ ^ 5 + 46272 * s₂ ^ 4 * s₃ ^ 6 - 141448 * s₂
    ^ 3 * s₃ ^ 7 + 65888 * s₂ ^ 2 * s₃ ^ 8 - 11176 * s₂ * s₃ ^ 9 + 384 * s₃ ^ 10

/-- The coefficient of `s₁ ^ 2` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P2 (s₂ s₃ : ℝ) : ℝ :=
  24 * s₂ ^ 11 + 1300 * s₂ ^ 10 * s₃ + 10028 * s₂ ^ 9 * s₃ ^ 2 - 67320 * s₂ ^ 8 * s₃ ^ 3 +
    145944 * s₂ ^ 7 * s₃ ^ 4 - 166944 * s₂ ^ 6 * s₃ ^ 5 + 131040 * s₂ ^ 5 * s₃ ^ 6 - 91128 * s₂
    ^ 4 * s₃ ^ 7 + 52560 * s₂ ^ 3 * s₃ ^ 8 - 17844 * s₂ ^ 2 * s₃ ^ 9 + 2420 * s₂ * s₃ ^ 10 - 80
    * s₃ ^ 11

/-- The coefficient of `s₁ ^ 1` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P1 (s₂ s₃ : ℝ) : ℝ :=
  -142 * s₂ ^ 12 + 1280 * s₂ ^ 11 * s₃ - 3424 * s₂ ^ 10 * s₃ ^ 2 - 672 * s₂ ^ 9 * s₃ ^ 3 +
    23058 * s₂ ^ 8 * s₃ ^ 4 - 58176 * s₂ ^ 7 * s₃ ^ 5 + 76944 * s₂ ^ 6 * s₃ ^ 6 - 62592 * s₂ ^ 5
    * s₃ ^ 7 + 32502 * s₂ ^ 4 * s₃ ^ 8 - 10688 * s₂ ^ 3 * s₃ ^ 9 + 2128 * s₂ ^ 2 * s₃ ^ 10 - 224
    * s₂ * s₃ ^ 11 + 6 * s₃ ^ 12

/-- The coefficient of `s₁ ^ 0` in `ordNumLog₁`. -/
noncomputable def ordNumLog₁P0 (s₂ s₃ : ℝ) : ℝ :=
  2 * s₂ ^ 13 - 108 * s₂ ^ 11 * s₃ ^ 2 + 640 * s₂ ^ 10 * s₃ ^ 3 - 1890 * s₂ ^ 9 * s₃ ^ 4 +
    3456 * s₂ ^ 8 * s₃ ^ 5 - 4200 * s₂ ^ 7 * s₃ ^ 6 + 3456 * s₂ ^ 6 * s₃ ^ 7 - 1890 * s₂ ^ 5 *
    s₃ ^ 8 + 640 * s₂ ^ 4 * s₃ ^ 9 - 108 * s₂ ^ 3 * s₃ ^ 10 + 2 * s₂ * s₃ ^ 12

/-- The numerator of the coefficient `Log₁` of one ordering. -/
noncomputable def ordNumLog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ ^ 13 * ordNumLog₁P13 s₂ s₃ + s₁ ^ 12 * ordNumLog₁P12 s₂ s₃ + s₁ ^ 11 * ordNumLog₁P11 s₂
    s₃ + s₁ ^ 10 * ordNumLog₁P10 s₂ s₃ + s₁ ^ 9 * ordNumLog₁P9 s₂ s₃ + s₁ ^ 8 * ordNumLog₁P8 s₂
    s₃ + s₁ ^ 7 * ordNumLog₁P7 s₂ s₃ + s₁ ^ 6 * ordNumLog₁P6 s₂ s₃ + s₁ ^ 5 * ordNumLog₁P5 s₂ s₃
    + s₁ ^ 4 * ordNumLog₁P4 s₂ s₃ + s₁ ^ 3 * ordNumLog₁P3 s₂ s₃ + s₁ ^ 2 * ordNumLog₁P2 s₂ s₃ +
    s₁ * ordNumLog₁P1 s₂ s₃ + ordNumLog₁P0 s₂ s₃

/-- The coefficient of `s₁ ^ 13` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P13 (_s₂ _s₃ : ℝ) : ℝ :=
  (-2)

/-- The coefficient of `s₁ ^ 12` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P12 (s₂ _s₃ : ℝ) : ℝ :=
  222 * s₂

/-- The coefficient of `s₁ ^ 11` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P11 (s₂ s₃ : ℝ) : ℝ :=
  -1200 * s₂ ^ 2 - 2384 * s₂ * s₃ + 108 * s₃ ^ 2

/-- The coefficient of `s₁ ^ 10` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P10 (s₂ s₃ : ℝ) : ℝ :=
  3080 * s₂ ^ 3 + 11036 * s₂ ^ 2 * s₃ + 9760 * s₂ * s₃ ^ 2 - 640 * s₃ ^ 3

/-- The coefficient of `s₁ ^ 9` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P9 (s₂ s₃ : ℝ) : ℝ :=
  -7146 * s₂ ^ 4 - 27472 * s₂ ^ 3 * s₃ - 60820 * s₂ ^ 2 * s₃ ^ 2 - 19856 * s₂ * s₃ ^ 3 + 1890
    * s₃ ^ 4

/-- The coefficient of `s₁ ^ 8` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P8 (s₂ s₃ : ℝ) : ℝ :=
  18606 * s₂ ^ 5 + 56844 * s₂ ^ 4 * s₃ + 89144 * s₂ ^ 3 * s₃ ^ 2 + 175992 * s₂ ^ 2 * s₃ ^ 3 +
    19134 * s₂ * s₃ ^ 4 - 3456 * s₃ ^ 5

/-- The coefficient of `s₁ ^ 7` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P7 (s₂ s₃ : ℝ) : ℝ :=
  -37584 * s₂ ^ 6 - 83760 * s₂ ^ 5 * s₃ - 4472 * s₂ ^ 4 * s₃ ^ 2 - 201576 * s₂ ^ 3 * s₃ ^ 3 -
    273960 * s₂ ^ 2 * s₃ ^ 4 + 288 * s₂ * s₃ ^ 5 + 4200 * s₃ ^ 6

/-- The coefficient of `s₁ ^ 6` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P6 (s₂ s₃ : ℝ) : ℝ :=
  48288 * s₂ ^ 7 + 57544 * s₂ ^ 6 * s₃ - 19904 * s₂ ^ 5 * s₃ ^ 2 - 180376 * s₂ ^ 4 * s₃ ^ 3 +
    284256 * s₂ ^ 3 * s₃ ^ 4 + 239520 * s₂ ^ 2 * s₃ ^ 5 - 23184 * s₂ * s₃ ^ 6 - 3456 * s₃ ^ 7

/-- The coefficient of `s₁ ^ 5` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P5 (s₂ s₃ : ℝ) : ℝ :=
  -37014 * s₂ ^ 8 + 12240 * s₂ ^ 7 * s₃ - 85144 * s₂ ^ 6 * s₃ ^ 2 + 320808 * s₂ ^ 5 * s₃ ^ 3 +
    67196 * s₂ ^ 4 * s₃ ^ 4 - 161272 * s₂ ^ 3 * s₃ ^ 5 - 129360 * s₂ ^ 2 * s₃ ^ 6 + 29472 * s₂ *
    s₃ ^ 7 + 1890 * s₃ ^ 8

/-- The coefficient of `s₁ ^ 4` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P4 (s₂ s₃ : ℝ) : ℝ :=
  14906 * s₂ ^ 9 - 41208 * s₂ ^ 8 * s₃ + 81904 * s₂ ^ 7 * s₃ ^ 2 + 35112 * s₂ ^ 6 * s₃ ^ 3 -
    268436 * s₂ ^ 5 * s₃ ^ 4 + 196728 * s₂ ^ 4 * s₃ ^ 5 - 63312 * s₂ ^ 3 * s₃ ^ 6 + 64920 * s₂ ^
    2 * s₃ ^ 7 - 19974 * s₂ * s₃ ^ 8 - 640 * s₃ ^ 9

/-- The coefficient of `s₁ ^ 3` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P3 (s₂ s₃ : ℝ) : ℝ :=
  -1344 * s₂ ^ 10 + 16576 * s₂ ^ 9 * s₃ + 6220 * s₂ ^ 8 * s₃ ^ 2 - 190168 * s₂ ^ 7 * s₃ ^ 3 +
    285752 * s₂ ^ 6 * s₃ ^ 4 - 29824 * s₂ ^ 5 * s₃ ^ 5 - 181640 * s₂ ^ 4 * s₃ ^ 6 + 126696 * s₂
    ^ 3 * s₃ ^ 7 - 40872 * s₂ ^ 2 * s₃ ^ 8 + 8496 * s₂ * s₃ ^ 9 + 108 * s₃ ^ 10

/-- The coefficient of `s₁ ^ 2` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P2 (s₂ s₃ : ℝ) : ℝ :=
  -1128 * s₂ ^ 11 + 2780 * s₂ ^ 10 * s₃ - 17824 * s₂ ^ 9 * s₃ ^ 2 + 36888 * s₂ ^ 8 * s₃ ^ 3 +
    208 * s₂ ^ 7 * s₃ ^ 4 - 38464 * s₂ ^ 6 * s₃ ^ 5 - 25392 * s₂ ^ 5 * s₃ ^ 6 + 90952 * s₂ ^ 4 *
    s₃ ^ 7 - 63880 * s₂ ^ 3 * s₃ ^ 8 + 18180 * s₂ ^ 2 * s₃ ^ 9 - 2320 * s₂ * s₃ ^ 10

/-- The coefficient of `s₁ ^ 1` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P1 (s₂ s₃ : ℝ) : ℝ :=
  322 * s₂ ^ 12 - 2240 * s₂ ^ 11 * s₃ + 1260 * s₂ ^ 10 * s₃ ^ 2 + 22696 * s₂ ^ 9 * s₃ ^ 3 -
    79342 * s₂ ^ 8 * s₃ ^ 4 + 130328 * s₂ ^ 7 * s₃ ^ 5 - 129808 * s₂ ^ 6 * s₃ ^ 6 + 87752 * s₂ ^
    5 * s₃ ^ 7 - 43666 * s₂ ^ 4 * s₃ ^ 8 + 16072 * s₂ ^ 3 * s₃ ^ 9 - 3740 * s₂ ^ 2 * s₃ ^ 10 +
    368 * s₂ * s₃ ^ 11 - 2 * s₃ ^ 12

/-- The coefficient of `s₁ ^ 0` in `ordNumLog₂`. -/
noncomputable def ordNumLog₂P0 (s₂ s₃ : ℝ) : ℝ :=
  -6 * s₂ ^ 13 + 44 * s₂ ^ 12 * s₃ - 232 * s₂ ^ 11 * s₃ ^ 2 + 1120 * s₂ ^ 10 * s₃ ^ 3 - 3930 *
    s₂ ^ 9 * s₃ ^ 4 + 9192 * s₂ ^ 8 * s₃ ^ 5 - 14448 * s₂ ^ 7 * s₃ ^ 6 + 15504 * s₂ ^ 6 * s₃ ^ 7
    - 11370 * s₂ ^ 5 * s₃ ^ 8 + 5580 * s₂ ^ 4 * s₃ ^ 9 - 1736 * s₂ ^ 3 * s₃ ^ 10 + 304 * s₂ ^ 2
    * s₃ ^ 11 - 22 * s₂ * s₃ ^ 12

/-- The numerator of the coefficient `Log₂` of one ordering. -/
noncomputable def ordNumLog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ ^ 13 * ordNumLog₂P13 s₂ s₃ + s₁ ^ 12 * ordNumLog₂P12 s₂ s₃ + s₁ ^ 11 * ordNumLog₂P11 s₂
    s₃ + s₁ ^ 10 * ordNumLog₂P10 s₂ s₃ + s₁ ^ 9 * ordNumLog₂P9 s₂ s₃ + s₁ ^ 8 * ordNumLog₂P8 s₂
    s₃ + s₁ ^ 7 * ordNumLog₂P7 s₂ s₃ + s₁ ^ 6 * ordNumLog₂P6 s₂ s₃ + s₁ ^ 5 * ordNumLog₂P5 s₂ s₃
    + s₁ ^ 4 * ordNumLog₂P4 s₂ s₃ + s₁ ^ 3 * ordNumLog₂P3 s₂ s₃ + s₁ ^ 2 * ordNumLog₂P2 s₂ s₃ +
    s₁ * ordNumLog₂P1 s₂ s₃ + ordNumLog₂P0 s₂ s₃

/-- The coefficient of `s₁ ^ 13` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P13 (_s₂ _s₃ : ℝ) : ℝ :=
  (-12)

/-- The coefficient of `s₁ ^ 12` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P12 (s₂ s₃ : ℝ) : ℝ :=
  220 * s₂ + 60 * s₃

/-- The coefficient of `s₁ ^ 11` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P11 (s₂ s₃ : ℝ) : ℝ :=
  -1104 * s₂ ^ 2 - 336 * s₂ * s₃ - 44 * s₃ ^ 2

/-- The coefficient of `s₁ ^ 10` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P10 (s₂ s₃ : ℝ) : ℝ :=
  2160 * s₂ ^ 3 - 1104 * s₂ ^ 2 * s₃ - 8812 * s₂ * s₃ ^ 2 - 320 * s₃ ^ 3

/-- The coefficient of `s₁ ^ 9` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P9 (s₂ s₃ : ℝ) : ℝ :=
  -124 * s₂ ^ 4 + 10688 * s₂ ^ 3 * s₃ + 24788 * s₂ ^ 2 * s₃ ^ 2 + 47784 * s₂ * s₃ ^ 3 + 900 *
    s₃ ^ 4

/-- The coefficient of `s₁ ^ 8` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P8 (s₂ s₃ : ℝ) : ℝ :=
  -7380 * s₂ ^ 5 - 28932 * s₂ ^ 4 * s₃ - 27372 * s₂ ^ 3 * s₃ ^ 2 - 113376 * s₂ ^ 2 * s₃ ^ 3 -
    111100 * s₂ * s₃ ^ 4 - 696 * s₃ ^ 5

/-- The coefficient of `s₁ ^ 7` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P7 (s₂ s₃ : ℝ) : ℝ :=
  14976 * s₂ ^ 6 + 38880 * s₂ ^ 5 * s₃ + 52824 * s₂ ^ 4 * s₃ ^ 2 - 18960 * s₂ ^ 3 * s₃ ^ 3 +
    250024 * s₂ ^ 2 * s₃ ^ 4 + 143480 * s₂ * s₃ ^ 5 - 840 * s₃ ^ 6

/-- The coefficient of `s₁ ^ 6` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P6 (s₂ s₃ : ℝ) : ℝ :=
  -14016 * s₂ ^ 7 - 28224 * s₂ ^ 6 * s₃ - 102600 * s₂ ^ 5 * s₃ ^ 2 + 204064 * s₂ ^ 4 * s₃ ^ 3
    + 1288 * s₂ ^ 3 * s₃ ^ 4 - 258560 * s₂ ^ 2 * s₃ ^ 5 - 110320 * s₂ * s₃ ^ 6 + 2448 * s₃ ^ 7

/-- The coefficient of `s₁ ^ 5` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P5 (s₂ s₃ : ℝ) : ℝ :=
  5436 * s₂ ^ 8 + 12288 * s₂ ^ 7 * s₃ + 62712 * s₂ ^ 6 * s₃ ^ 2 - 28512 * s₂ ^ 5 * s₃ ^ 3 -
    345856 * s₂ ^ 4 * s₃ ^ 4 + 126008 * s₂ ^ 3 * s₃ ^ 5 + 88896 * s₂ ^ 2 * s₃ ^ 6 + 51272 * s₂ *
    s₃ ^ 7 - 2580 * s₃ ^ 8

/-- The coefficient of `s₁ ^ 4` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P4 (s₂ s₃ : ℝ) : ℝ :=
  1524 * s₂ ^ 9 - 7308 * s₂ ^ 8 * s₃ + 34392 * s₂ ^ 7 * s₃ ^ 2 - 215808 * s₂ ^ 6 * s₃ ^ 3 +
    304672 * s₂ ^ 5 * s₃ ^ 4 - 22464 * s₂ ^ 4 * s₃ ^ 5 - 116344 * s₂ ^ 3 * s₃ ^ 6 + 34480 * s₂ ^
    2 * s₃ ^ 7 - 14644 * s₂ * s₃ ^ 8 + 1500 * s₃ ^ 9

/-- The coefficient of `s₁ ^ 3` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P3 (s₂ s₃ : ℝ) : ℝ :=
  -2608 * s₂ ^ 10 + 7152 * s₂ ^ 9 * s₃ - 46188 * s₂ ^ 8 * s₃ ^ 2 + 118480 * s₂ ^ 7 * s₃ ^ 3 -
    15880 * s₂ ^ 6 * s₃ ^ 4 - 188248 * s₂ ^ 5 * s₃ ^ 5 + 135368 * s₂ ^ 4 * s₃ ^ 6 + 14752 * s₂ ^
    3 * s₃ ^ 7 - 25016 * s₂ ^ 2 * s₃ ^ 8 + 2680 * s₂ * s₃ ^ 9 - 492 * s₃ ^ 10

/-- The coefficient of `s₁ ^ 2` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P2 (s₂ s₃ : ℝ) : ℝ :=
  1104 * s₂ ^ 11 - 4080 * s₂ ^ 10 * s₃ + 7796 * s₂ ^ 9 * s₃ ^ 2 + 30432 * s₂ ^ 8 * s₃ ^ 3 -
    146152 * s₂ ^ 7 * s₃ ^ 4 + 205408 * s₂ ^ 6 * s₃ ^ 5 - 105648 * s₂ ^ 5 * s₃ ^ 6 + 176 * s₂ ^
    4 * s₃ ^ 7 + 11320 * s₂ ^ 3 * s₃ ^ 8 - 336 * s₂ ^ 2 * s₃ ^ 9 - 100 * s₂ * s₃ ^ 10 + 80 * s₃
    ^ 11

/-- The coefficient of `s₁ ^ 1` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P1 (s₂ s₃ : ℝ) : ℝ :=
  -180 * s₂ ^ 12 + 960 * s₂ ^ 11 * s₃ + 2164 * s₂ ^ 10 * s₃ ^ 2 - 22024 * s₂ ^ 9 * s₃ ^ 3 +
    56284 * s₂ ^ 8 * s₃ ^ 4 - 72152 * s₂ ^ 7 * s₃ ^ 5 + 52864 * s₂ ^ 6 * s₃ ^ 6 - 25160 * s₂ ^ 5
    * s₃ ^ 7 + 11164 * s₂ ^ 4 * s₃ ^ 8 - 5384 * s₂ ^ 3 * s₃ ^ 9 + 1612 * s₂ ^ 2 * s₃ ^ 10 - 144
    * s₂ * s₃ ^ 11 - 4 * s₃ ^ 12

/-- The coefficient of `s₁ ^ 0` in `ordNumLog₃`. -/
noncomputable def ordNumLog₃P0 (s₂ s₃ : ℝ) : ℝ :=
  4 * s₂ ^ 13 - 44 * s₂ ^ 12 * s₃ + 340 * s₂ ^ 11 * s₃ ^ 2 - 1760 * s₂ ^ 10 * s₃ ^ 3 + 5820 *
    s₂ ^ 9 * s₃ ^ 4 - 12648 * s₂ ^ 8 * s₃ ^ 5 + 18648 * s₂ ^ 7 * s₃ ^ 6 - 18960 * s₂ ^ 6 * s₃ ^
    7 + 13260 * s₂ ^ 5 * s₃ ^ 8 - 6220 * s₂ ^ 4 * s₃ ^ 9 + 1844 * s₂ ^ 3 * s₃ ^ 10 - 304 * s₂ ^
    2 * s₃ ^ 11 + 20 * s₂ * s₃ ^ 12

/-- The numerator of the coefficient `Log₃` of one ordering. -/
noncomputable def ordNumLog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ ^ 13 * ordNumLog₃P13 s₂ s₃ + s₁ ^ 12 * ordNumLog₃P12 s₂ s₃ + s₁ ^ 11 * ordNumLog₃P11 s₂
    s₃ + s₁ ^ 10 * ordNumLog₃P10 s₂ s₃ + s₁ ^ 9 * ordNumLog₃P9 s₂ s₃ + s₁ ^ 8 * ordNumLog₃P8 s₂
    s₃ + s₁ ^ 7 * ordNumLog₃P7 s₂ s₃ + s₁ ^ 6 * ordNumLog₃P6 s₂ s₃ + s₁ ^ 5 * ordNumLog₃P5 s₂ s₃
    + s₁ ^ 4 * ordNumLog₃P4 s₂ s₃ + s₁ ^ 3 * ordNumLog₃P3 s₂ s₃ + s₁ ^ 2 * ordNumLog₃P2 s₂ s₃ +
    s₁ * ordNumLog₃P1 s₂ s₃ + ordNumLog₃P0 s₂ s₃

/-- The coefficient of `s₁ ^ 13` in `ordNumOne`. -/
noncomputable def ordNumOne13 (_s₂ _s₃ : ℝ) : ℝ :=
  (-30)

/-- The coefficient of `s₁ ^ 12` in `ordNumOne`. -/
noncomputable def ordNumOne12 (s₂ s₃ : ℝ) : ℝ :=
  670 * s₂ + 270 * s₃

/-- The coefficient of `s₁ ^ 11` in `ordNumOne`. -/
noncomputable def ordNumOne11 (s₂ s₃ : ℝ) : ℝ :=
  -4384 * s₂ ^ 2 - 5984 * s₂ * s₃ - 1042 * s₃ ^ 2

/-- The coefficient of `s₁ ^ 10` in `ordNumOne`. -/
noncomputable def ordNumOne10 (s₂ s₃ : ℝ) : ℝ :=
  14624 * s₂ ^ 3 + 27848 * s₂ ^ 2 * s₃ + 20474 * s₂ * s₃ ^ 2 + 2170 * s₃ ^ 3

/-- The coefficient of `s₁ ^ 9` in `ordNumOne`. -/
noncomputable def ordNumOne9 (s₂ s₃ : ℝ) : ℝ :=
  -30014 * s₂ ^ 4 - 56440 * s₂ ^ 3 * s₃ - 77994 * s₂ ^ 2 * s₃ ^ 2 - 31844 * s₂ * s₃ ^ 3 - 2340
    * s₃ ^ 4

/-- The coefficient of `s₁ ^ 8` in `ordNumOne`. -/
noncomputable def ordNumOne8 (s₂ s₃ : ℝ) : ℝ :=
  42366 * s₂ ^ 5 + 56926 * s₂ ^ 4 * s₃ + 116730 * s₂ ^ 3 * s₃ ^ 2 + 126390 * s₂ ^ 2 * s₃ ^ 3 +
    11592 * s₂ * s₃ ^ 4 + 300 * s₃ ^ 5

/-- The coefficient of `s₁ ^ 7` in `ordNumOne`. -/
noncomputable def ordNumOne7 (s₂ s₃ : ℝ) : ℝ :=
  -45744 * s₂ ^ 6 - 25792 * s₂ ^ 5 * s₃ - 46868 * s₂ ^ 4 * s₃ ^ 2 - 161808 * s₂ ^ 3 * s₃ ^ 3 -
    132856 * s₂ ^ 2 * s₃ ^ 4 + 37776 * s₂ * s₃ ^ 5 + 2940 * s₃ ^ 6

/-- The coefficient of `s₁ ^ 6` in `ordNumOne`. -/
noncomputable def ordNumOne6 (s₂ s₃ : ℝ) : ℝ :=
  41904 * s₂ ^ 7 - 5376 * s₂ ^ 6 * s₃ - 70108 * s₂ ^ 5 * s₃ ^ 2 + 57108 * s₂ ^ 4 * s₃ ^ 3 +
    141640 * s₂ ^ 3 * s₃ ^ 4 + 101848 * s₂ ^ 2 * s₃ ^ 5 - 68124 * s₂ * s₃ ^ 6 - 4716 * s₃ ^ 7

/-- The coefficient of `s₁ ^ 5` in `ordNumOne`. -/
noncomputable def ordNumOne5 (s₂ s₃ : ℝ) : ℝ :=
  -33402 * s₂ ^ 8 + 30544 * s₂ ^ 7 * s₃ + 68460 * s₂ ^ 6 * s₃ ^ 2 + 1096 * s₂ ^ 5 * s₃ ^ 3 -
    17808 * s₂ ^ 4 * s₃ ^ 4 - 60224 * s₂ ^ 3 * s₃ ^ 5 - 68796 * s₂ ^ 2 * s₃ ^ 6 + 53160 * s₂ *
    s₃ ^ 7 + 3930 * s₃ ^ 8

/-- The coefficient of `s₁ ^ 4` in `ordNumOne`. -/
noncomputable def ordNumOne4 (s₂ s₃ : ℝ) : ℝ :=
  21114 * s₂ ^ 9 - 49750 * s₂ ^ 8 * s₃ + 50164 * s₂ ^ 7 * s₃ ^ 2 - 53636 * s₂ ^ 6 * s₃ ^ 3 +
    24200 * s₂ ^ 5 * s₃ ^ 4 + 15536 * s₂ ^ 4 * s₃ ^ 5 - 28756 * s₂ ^ 3 * s₃ ^ 6 + 44804 * s₂ ^ 2
    * s₃ ^ 7 - 21666 * s₂ * s₃ ^ 8 - 2010 * s₃ ^ 9

/-- The coefficient of `s₁ ^ 3` in `ordNumOne`. -/
noncomputable def ordNumOne3 (s₂ s₃ : ℝ) : ℝ :=
  -9136 * s₂ ^ 10 + 43104 * s₂ ^ 9 * s₃ - 113050 * s₂ ^ 8 * s₃ ^ 2 + 163504 * s₂ ^ 7 * s₃ ^ 3
    - 130600 * s₂ ^ 6 * s₃ ^ 4 + 93168 * s₂ ^ 5 * s₃ ^ 5 - 90668 * s₂ ^ 4 * s₃ ^ 6 + 61840 * s₂
    ^ 3 * s₃ ^ 7 - 23000 * s₂ ^ 2 * s₃ ^ 8 + 4208 * s₂ * s₃ ^ 9 + 630 * s₃ ^ 10

/-- The coefficient of `s₁ ^ 2` in `ordNumOne`. -/
noncomputable def ordNumOne2 (s₂ s₃ : ℝ) : ℝ :=
  2224 * s₂ ^ 11 - 17928 * s₂ ^ 10 * s₃ + 64738 * s₂ ^ 9 * s₃ ^ 2 - 128494 * s₂ ^ 8 * s₃ ^ 3 +
    139064 * s₂ ^ 7 * s₃ ^ 4 - 58168 * s₂ ^ 6 * s₃ ^ 5 - 37492 * s₂ ^ 5 * s₃ ^ 6 + 61292 * s₂ ^
    4 * s₃ ^ 7 - 32056 * s₂ ^ 3 * s₃ ^ 8 + 7216 * s₂ ^ 2 * s₃ ^ 9 - 286 * s₂ * s₃ ^ 10 - 110 *
    s₃ ^ 11

/-- The coefficient of `s₁ ^ 1` in `ordNumOne`. -/
noncomputable def ordNumOne1 (s₂ s₃ : ℝ) : ℝ :=
  -170 * s₂ ^ 12 + 2280 * s₂ ^ 11 * s₃ - 9730 * s₂ ^ 10 * s₃ ^ 2 + 19324 * s₂ ^ 9 * s₃ ^ 3 -
    18732 * s₂ ^ 8 * s₃ ^ 4 + 7104 * s₂ ^ 7 * s₃ ^ 5 - 1428 * s₂ ^ 6 * s₃ ^ 6 + 6792 * s₂ ^ 5 *
    s₃ ^ 7 - 9714 * s₂ ^ 4 * s₃ ^ 8 + 5432 * s₂ ^ 3 * s₃ ^ 9 - 1194 * s₂ ^ 2 * s₃ ^ 10 + 28 * s₂
    * s₃ ^ 11 + 8 * s₃ ^ 12

/-- The coefficient of `s₁ ^ 0` in `ordNumOne`. -/
noncomputable def ordNumOne0 (s₂ s₃ : ℝ) : ℝ :=
  -22 * s₂ ^ 13 + 298 * s₂ ^ 12 * s₃ - 1774 * s₂ ^ 11 * s₃ ^ 2 + 6190 * s₂ ^ 10 * s₃ ^ 3 -
    14160 * s₂ ^ 9 * s₃ ^ 4 + 22404 * s₂ ^ 8 * s₃ ^ 5 - 25116 * s₂ ^ 7 * s₃ ^ 6 + 20028 * s₂ ^ 6
    * s₃ ^ 7 - 11190 * s₂ ^ 5 * s₃ ^ 8 + 4210 * s₂ ^ 4 * s₃ ^ 9 - 982 * s₂ ^ 3 * s₃ ^ 10 + 118 *
    s₂ ^ 2 * s₃ ^ 11 - 4 * s₂ * s₃ ^ 12

/-- The numerator of the coefficient `One` of one ordering. -/
noncomputable def ordNumOne (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ ^ 13 * ordNumOne13 s₂ s₃ + s₁ ^ 12 * ordNumOne12 s₂ s₃ + s₁ ^ 11 * ordNumOne11 s₂ s₃ + s₁
    ^ 10 * ordNumOne10 s₂ s₃ + s₁ ^ 9 * ordNumOne9 s₂ s₃ + s₁ ^ 8 * ordNumOne8 s₂ s₃ + s₁ ^ 7 *
    ordNumOne7 s₂ s₃ + s₁ ^ 6 * ordNumOne6 s₂ s₃ + s₁ ^ 5 * ordNumOne5 s₂ s₃ + s₁ ^ 4 *
    ordNumOne4 s₂ s₃ + s₁ ^ 3 * ordNumOne3 s₂ s₃ + s₁ ^ 2 * ordNumOne2 s₂ s₃ + s₁ * ordNumOne1
    s₂ s₃ + ordNumOne0 s₂ s₃

/-- The numerator of `coPPhi` over `3 triDisc ^ 5`. -/
noncomputable def coPPhiNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₁ * s₂ * (s₁ ^ 4 - 4 * s₁ ^ 3 * s₂ + 6 * s₁ ^ 2 * s₂ ^ 2 - 4 * s₁ ^ 2 * s₃ ^ 2 - 4 *
    s₁ * s₂ ^ 3 + 2 * s₁ * s₂ * s₃ ^ 2 + 4 * s₁ * s₃ ^ 3 + s₂ ^ 4 - 4 * s₂ ^ 2 * s₃ ^ 2 + 4 * s₂
    * s₃ ^ 3 - s₃ ^ 4) * (3 * triDisc s₁ s₂ s₃ ^ 2)

theorem coPPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coPPhi s₁ s₂ s₃ = coPPhiNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coPPhi coPPhiNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coPLog₁` over `3 triDisc ^ 5`. -/
noncomputable def coPLog₁Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * s₁ * (3 * s₁ ^ 4 + 7 * s₁ ^ 3 * s₂ - 11 * s₁ ^ 3 * s₃ - 39 * s₁ ^ 2 * s₂ ^ 2 + 10 *
    s₁ ^ 2 * s₂ * s₃ + 15 * s₁ ^ 2 * s₃ ^ 2 + 45 * s₁ * s₂ ^ 3 - 33 * s₁ * s₂ ^ 2 * s₃ - 15 * s₁
    * s₂ * s₃ ^ 2 - 9 * s₁ * s₃ ^ 3 - 16 * s₂ ^ 4 + 34 * s₂ ^ 3 * s₃ - 18 * s₂ ^ 2 * s₃ ^ 2 - 2
    * s₂ * s₃ ^ 3 + 2 * s₃ ^ 4) * (1 * triDisc s₁ s₂ s₃ ^ 2)

theorem coPLog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coPLog₁ s₁ s₂ s₃ = coPLog₁Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coPLog₁ coPLog₁Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coPLog₂` over `3 triDisc ^ 5`. -/
noncomputable def coPLog₂Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * s₂ * (16 * s₁ ^ 4 - 45 * s₁ ^ 3 * s₂ - 34 * s₁ ^ 3 * s₃ + 39 * s₁ ^ 2 * s₂ ^ 2 + 33 * s₁
    ^ 2 * s₂ * s₃ + 18 * s₁ ^ 2 * s₃ ^ 2 - 7 * s₁ * s₂ ^ 3 - 10 * s₁ * s₂ ^ 2 * s₃ + 15 * s₁ *
    s₂ * s₃ ^ 2 + 2 * s₁ * s₃ ^ 3 - 3 * s₂ ^ 4 + 11 * s₂ ^ 3 * s₃ - 15 * s₂ ^ 2 * s₃ ^ 2 + 9 *
    s₂ * s₃ ^ 3 - 2 * s₃ ^ 4) * (1 * triDisc s₁ s₂ s₃ ^ 2)

theorem coPLog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coPLog₂ s₁ s₂ s₃ = coPLog₂Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coPLog₂ coPLog₂Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coPLog₃` over `3 triDisc ^ 5`. -/
noncomputable def coPLog₃Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (3 * s₁ ^ 5 - 9 * s₁ ^ 4 * s₂ - 11 * s₁ ^ 4 * s₃ + 6 * s₁ ^ 3 * s₂ ^ 2 + 44 * s₁ ^ 3 *
    s₂ * s₃ + 15 * s₁ ^ 3 * s₃ ^ 2 + 6 * s₁ ^ 2 * s₂ ^ 3 - 66 * s₁ ^ 2 * s₂ ^ 2 * s₃ - 33 * s₁ ^
    2 * s₂ * s₃ ^ 2 - 9 * s₁ ^ 2 * s₃ ^ 3 - 9 * s₁ * s₂ ^ 4 + 44 * s₁ * s₂ ^ 3 * s₃ - 33 * s₁ *
    s₂ ^ 2 * s₃ ^ 2 - 4 * s₁ * s₂ * s₃ ^ 3 + 2 * s₁ * s₃ ^ 4 + 3 * s₂ ^ 5 - 11 * s₂ ^ 4 * s₃ +
    15 * s₂ ^ 3 * s₃ ^ 2 - 9 * s₂ ^ 2 * s₃ ^ 3 + 2 * s₂ * s₃ ^ 4) * (1 * triDisc s₁ s₂ s₃ ^ 2)

theorem coPLog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coPLog₃ s₁ s₂ s₃ = coPLog₃Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coPLog₃ coPLog₃Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coPOne` over `3 triDisc ^ 5`. -/
noncomputable def coPOneNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  4 * (7 * s₁ ^ 3 - 7 * s₁ ^ 2 * s₂ - 19 * s₁ ^ 2 * s₃ - 7 * s₁ * s₂ ^ 2 + 2 * s₁ * s₂ * s₃ +
    17 * s₁ * s₃ ^ 2 + 7 * s₂ ^ 3 - 19 * s₂ ^ 2 * s₃ + 17 * s₂ * s₃ ^ 2 - 5 * s₃ ^ 3) * (1 *
    triDisc s₁ s₂ s₃ ^ 3)

theorem coPOne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coPOne s₁ s₂ s₃ = coPOneNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coPOne coPOneNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coQPhi` over `3 triDisc ^ 5`. -/
noncomputable def coQPhiNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  32 * s₃ * (s₁ ^ 9 + 2 * s₁ ^ 8 * s₂ - 4 * s₁ ^ 8 * s₃ - 25 * s₁ ^ 7 * s₂ ^ 2 + 27 * s₁ ^ 7 *
    s₂ * s₃ + 4 * s₁ ^ 7 * s₃ ^ 2 + 53 * s₁ ^ 6 * s₂ ^ 3 + 2 * s₁ ^ 6 * s₂ ^ 2 * s₃ - 85 * s₁ ^
    6 * s₂ * s₃ ^ 2 + 4 * s₁ ^ 6 * s₃ ^ 3 - 31 * s₁ ^ 5 * s₂ ^ 4 - 187 * s₁ ^ 5 * s₂ ^ 3 * s₃ +
    233 * s₁ ^ 5 * s₂ ^ 2 * s₃ ^ 2 + 41 * s₁ ^ 5 * s₂ * s₃ ^ 3 - 10 * s₁ ^ 5 * s₃ ^ 4 - 31 * s₁
    ^ 4 * s₂ ^ 5 + 324 * s₁ ^ 4 * s₂ ^ 4 * s₃ - 152 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 - 262 * s₁ ^ 4 *
    s₂ ^ 2 * s₃ ^ 3 + 77 * s₁ ^ 4 * s₂ * s₃ ^ 4 + 4 * s₁ ^ 4 * s₃ ^ 5 + 53 * s₁ ^ 3 * s₂ ^ 6 -
    187 * s₁ ^ 3 * s₂ ^ 5 * s₃ - 152 * s₁ ^ 3 * s₂ ^ 4 * s₃ ^ 2 + 442 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3
    - 61 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4 - 75 * s₁ ^ 3 * s₂ * s₃ ^ 5 + 4 * s₁ ^ 3 * s₃ ^ 6 - 25 * s₁
    ^ 2 * s₂ ^ 7 + 2 * s₁ ^ 2 * s₂ ^ 6 * s₃ + 233 * s₁ ^ 2 * s₂ ^ 5 * s₃ ^ 2 - 262 * s₁ ^ 2 * s₂
    ^ 4 * s₃ ^ 3 - 61 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 4 + 112 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 5 + 5 * s₁ ^ 2 *
    s₂ * s₃ ^ 6 - 4 * s₁ ^ 2 * s₃ ^ 7 + 2 * s₁ * s₂ ^ 8 + 27 * s₁ * s₂ ^ 7 * s₃ - 85 * s₁ * s₂ ^
    6 * s₃ ^ 2 + 41 * s₁ * s₂ ^ 5 * s₃ ^ 3 + 77 * s₁ * s₂ ^ 4 * s₃ ^ 4 - 75 * s₁ * s₂ ^ 3 * s₃ ^
    5 + 5 * s₁ * s₂ ^ 2 * s₃ ^ 6 + 7 * s₁ * s₂ * s₃ ^ 7 + s₁ * s₃ ^ 8 + s₂ ^ 9 - 4 * s₂ ^ 8 * s₃
    + 4 * s₂ ^ 7 * s₃ ^ 2 + 4 * s₂ ^ 6 * s₃ ^ 3 - 10 * s₂ ^ 5 * s₃ ^ 4 + 4 * s₂ ^ 4 * s₃ ^ 5 + 4
    * s₂ ^ 3 * s₃ ^ 6 - 4 * s₂ ^ 2 * s₃ ^ 7 + s₂ * s₃ ^ 8) * (3 * triDisc s₁ s₂ s₃ ^ 0)

theorem coQPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coQPhi s₁ s₂ s₃ = coQPhiNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coQPhi coQPhiNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coQLog₁` over `3 triDisc ^ 5`. -/
noncomputable def coQLog₁Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * (s₁ ^ 9 - 5 * s₁ ^ 8 * s₂ + 26 * s₁ ^ 8 * s₃ + 8 * s₁ ^ 7 * s₂ ^ 2 + 44 * s₁ ^ 7 *
    s₂ * s₃ - 88 * s₁ ^ 7 * s₃ ^ 2 - 481 * s₁ ^ 6 * s₂ ^ 2 * s₃ + 422 * s₁ ^ 6 * s₂ * s₃ ^ 2 +
    37 * s₁ ^ 6 * s₃ ^ 3 - 14 * s₁ ^ 5 * s₂ ^ 4 + 840 * s₁ ^ 5 * s₂ ^ 3 * s₃ - 82 * s₁ ^ 5 * s₂
    ^ 2 * s₃ ^ 2 - 936 * s₁ ^ 5 * s₂ * s₃ ^ 3 + 156 * s₁ ^ 5 * s₃ ^ 4 + 14 * s₁ ^ 4 * s₂ ^ 5 -
    345 * s₁ ^ 4 * s₂ ^ 4 * s₃ - 1596 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 + 2326 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^
    3 + 18 * s₁ ^ 4 * s₂ * s₃ ^ 4 - 201 * s₁ ^ 4 * s₃ ^ 5 - 396 * s₁ ^ 3 * s₂ ^ 5 * s₃ + 2340 *
    s₁ ^ 3 * s₂ ^ 4 * s₃ ^ 2 - 1676 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 1248 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4
    + 792 * s₁ ^ 3 * s₂ * s₃ ^ 5 + 44 * s₁ ^ 3 * s₃ ^ 6 - 8 * s₁ ^ 2 * s₂ ^ 7 + 421 * s₁ ^ 2 *
    s₂ ^ 6 * s₃ - 1106 * s₁ ^ 2 * s₂ ^ 5 * s₃ ^ 2 - 171 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 + 1864 * s₁ ^
    2 * s₂ ^ 3 * s₃ ^ 4 - 805 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 5 - 238 * s₁ ^ 2 * s₂ * s₃ ^ 6 + 43 * s₁
    ^ 2 * s₃ ^ 7 + 5 * s₁ * s₂ ^ 8 - 104 * s₁ * s₂ ^ 7 * s₃ + 70 * s₁ * s₂ ^ 6 * s₃ ^ 2 + 500 *
    s₁ * s₂ ^ 5 * s₃ ^ 3 - 812 * s₁ * s₂ ^ 4 * s₃ ^ 4 + 208 * s₁ * s₂ ^ 3 * s₃ ^ 5 + 242 * s₁ *
    s₂ ^ 2 * s₃ ^ 6 - 92 * s₁ * s₂ * s₃ ^ 7 - 17 * s₁ * s₃ ^ 8 - s₂ ^ 9 - 5 * s₂ ^ 8 * s₃ + 40 *
    s₂ ^ 7 * s₃ ^ 2 - 80 * s₂ ^ 6 * s₃ ^ 3 + 46 * s₂ ^ 5 * s₃ ^ 4 + 46 * s₂ ^ 4 * s₃ ^ 5 - 80 *
    s₂ ^ 3 * s₃ ^ 6 + 40 * s₂ ^ 2 * s₃ ^ 7 - 5 * s₂ * s₃ ^ 8 - s₃ ^ 9)

theorem coQLog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coQLog₁ s₁ s₂ s₃ = coQLog₁Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coQLog₁ coQLog₁Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coQLog₂` over `3 triDisc ^ 5`. -/
noncomputable def coQLog₂Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * (s₁ ^ 9 - 5 * s₁ ^ 8 * s₂ + 5 * s₁ ^ 8 * s₃ + 8 * s₁ ^ 7 * s₂ ^ 2 + 104 * s₁ ^ 7 * s₂ *
    s₃ - 40 * s₁ ^ 7 * s₃ ^ 2 - 421 * s₁ ^ 6 * s₂ ^ 2 * s₃ - 70 * s₁ ^ 6 * s₂ * s₃ ^ 2 + 80 * s₁
    ^ 6 * s₃ ^ 3 - 14 * s₁ ^ 5 * s₂ ^ 4 + 396 * s₁ ^ 5 * s₂ ^ 3 * s₃ + 1106 * s₁ ^ 5 * s₂ ^ 2 *
    s₃ ^ 2 - 500 * s₁ ^ 5 * s₂ * s₃ ^ 3 - 46 * s₁ ^ 5 * s₃ ^ 4 + 14 * s₁ ^ 4 * s₂ ^ 5 + 345 * s₁
    ^ 4 * s₂ ^ 4 * s₃ - 2340 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 + 171 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 3 + 812 *
    s₁ ^ 4 * s₂ * s₃ ^ 4 - 46 * s₁ ^ 4 * s₃ ^ 5 - 840 * s₁ ^ 3 * s₂ ^ 5 * s₃ + 1596 * s₁ ^ 3 *
    s₂ ^ 4 * s₃ ^ 2 + 1676 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 1864 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4 - 208 *
    s₁ ^ 3 * s₂ * s₃ ^ 5 + 80 * s₁ ^ 3 * s₃ ^ 6 - 8 * s₁ ^ 2 * s₂ ^ 7 + 481 * s₁ ^ 2 * s₂ ^ 6 *
    s₃ + 82 * s₁ ^ 2 * s₂ ^ 5 * s₃ ^ 2 - 2326 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 + 1248 * s₁ ^ 2 * s₂ ^
    3 * s₃ ^ 4 + 805 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 5 - 242 * s₁ ^ 2 * s₂ * s₃ ^ 6 - 40 * s₁ ^ 2 * s₃
    ^ 7 + 5 * s₁ * s₂ ^ 8 - 44 * s₁ * s₂ ^ 7 * s₃ - 422 * s₁ * s₂ ^ 6 * s₃ ^ 2 + 936 * s₁ * s₂ ^
    5 * s₃ ^ 3 - 18 * s₁ * s₂ ^ 4 * s₃ ^ 4 - 792 * s₁ * s₂ ^ 3 * s₃ ^ 5 + 238 * s₁ * s₂ ^ 2 * s₃
    ^ 6 + 92 * s₁ * s₂ * s₃ ^ 7 + 5 * s₁ * s₃ ^ 8 - s₂ ^ 9 - 26 * s₂ ^ 8 * s₃ + 88 * s₂ ^ 7 * s₃
    ^ 2 - 37 * s₂ ^ 6 * s₃ ^ 3 - 156 * s₂ ^ 5 * s₃ ^ 4 + 201 * s₂ ^ 4 * s₃ ^ 5 - 44 * s₂ ^ 3 *
    s₃ ^ 6 - 43 * s₂ ^ 2 * s₃ ^ 7 + 17 * s₂ * s₃ ^ 8 + s₃ ^ 9)

theorem coQLog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coQLog₂ s₁ s₂ s₃ = coQLog₂Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coQLog₂ coQLog₂Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coQLog₃` over `3 triDisc ^ 5`. -/
noncomputable def coQLog₃Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (21 * s₁ ^ 8 - 60 * s₁ ^ 7 * s₂ - 48 * s₁ ^ 7 * s₃ - 60 * s₁ ^ 6 * s₂ ^ 2 + 492 *
    s₁ ^ 6 * s₂ * s₃ - 43 * s₁ ^ 6 * s₃ ^ 2 + 444 * s₁ ^ 5 * s₂ ^ 3 - 1188 * s₁ ^ 5 * s₂ ^ 2 *
    s₃ - 436 * s₁ ^ 5 * s₂ * s₃ ^ 2 + 202 * s₁ ^ 5 * s₃ ^ 3 - 690 * s₁ ^ 4 * s₂ ^ 4 + 744 * s₁ ^
    4 * s₂ ^ 3 * s₃ + 2155 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 794 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 155 * s₁ ^
    4 * s₃ ^ 4 + 444 * s₁ ^ 3 * s₂ ^ 5 + 744 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 3352 * s₁ ^ 3 * s₂ ^ 3 *
    s₃ ^ 2 + 616 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 + 1000 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 36 * s₁ ^ 3 * s₃ ^ 5
    - 60 * s₁ ^ 2 * s₂ ^ 6 - 1188 * s₁ ^ 2 * s₂ ^ 5 * s₃ + 2155 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 616
    * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 - 1610 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 + 4 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 83
    * s₁ ^ 2 * s₃ ^ 6 - 60 * s₁ * s₂ ^ 7 + 492 * s₁ * s₂ ^ 6 * s₃ - 436 * s₁ * s₂ ^ 5 * s₃ ^ 2 -
    794 * s₁ * s₂ ^ 4 * s₃ ^ 3 + 1000 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 4 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 184 *
    s₁ * s₂ * s₃ ^ 6 - 22 * s₁ * s₃ ^ 7 + 21 * s₂ ^ 8 - 48 * s₂ ^ 7 * s₃ - 43 * s₂ ^ 6 * s₃ ^ 2
    + 202 * s₂ ^ 5 * s₃ ^ 3 - 155 * s₂ ^ 4 * s₃ ^ 4 - 36 * s₂ ^ 3 * s₃ ^ 5 + 83 * s₂ ^ 2 * s₃ ^
    6 - 22 * s₂ * s₃ ^ 7 - 2 * s₃ ^ 8)

theorem coQLog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coQLog₃ s₁ s₂ s₃ = coQLog₃Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coQLog₃ coQLog₃Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coQOne` over `3 triDisc ^ 5`. -/
noncomputable def coQOneNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (4 * s₁ ^ 7 - 20 * s₁ ^ 6 * s₂ + 43 * s₁ ^ 6 * s₃ + 36 * s₁ ^ 5 * s₂ ^ 2 + 10 * s₁ ^ 5 *
    s₂ * s₃ - 156 * s₁ ^ 5 * s₃ ^ 2 - 20 * s₁ ^ 4 * s₂ ^ 3 - 427 * s₁ ^ 4 * s₂ ^ 2 * s₃ + 492 *
    s₁ ^ 4 * s₂ * s₃ ^ 2 + 123 * s₁ ^ 4 * s₃ ^ 3 - 20 * s₁ ^ 3 * s₂ ^ 4 + 748 * s₁ ^ 3 * s₂ ^ 3
    * s₃ - 336 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 2 - 644 * s₁ ^ 3 * s₂ * s₃ ^ 3 + 68 * s₁ ^ 3 * s₃ ^ 4 +
    36 * s₁ ^ 2 * s₂ ^ 5 - 427 * s₁ ^ 2 * s₂ ^ 4 * s₃ - 336 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 2 + 1090 *
    s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 3 - 108 * s₁ ^ 2 * s₂ * s₃ ^ 4 - 111 * s₁ ^ 2 * s₃ ^ 5 - 20 * s₁ * s₂
    ^ 6 + 10 * s₁ * s₂ ^ 5 * s₃ + 492 * s₁ * s₂ ^ 4 * s₃ ^ 2 - 644 * s₁ * s₂ ^ 3 * s₃ ^ 3 - 108
    * s₁ * s₂ ^ 2 * s₃ ^ 4 + 250 * s₁ * s₂ * s₃ ^ 5 + 20 * s₁ * s₃ ^ 6 + 4 * s₂ ^ 7 + 43 * s₂ ^
    6 * s₃ - 156 * s₂ ^ 5 * s₃ ^ 2 + 123 * s₂ ^ 4 * s₃ ^ 3 + 68 * s₂ ^ 3 * s₃ ^ 4 - 111 * s₂ ^ 2
    * s₃ ^ 5 + 20 * s₂ * s₃ ^ 6 + 9 * s₃ ^ 7) * (1 * triDisc s₁ s₂ s₃ ^ 1)

theorem coQOne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coQOne s₁ s₂ s₃ = coQOneNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coQOne coQOneNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coRPhi` over `3 triDisc ^ 5`. -/
noncomputable def coRPhiNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  64 * s₃ * (s₁ ^ 8 + 4 * s₁ ^ 7 * s₂ - 5 * s₁ ^ 7 * s₃ - 26 * s₁ ^ 6 * s₂ ^ 2 + 13 * s₁ ^ 6 *
    s₂ * s₃ + 9 * s₁ ^ 6 * s₃ ^ 2 + 36 * s₁ ^ 5 * s₂ ^ 3 + 63 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 80 * s₁ ^
    5 * s₂ * s₃ ^ 2 - 5 * s₁ ^ 5 * s₃ ^ 3 - 195 * s₁ ^ 4 * s₂ ^ 3 * s₃ + 55 * s₁ ^ 4 * s₂ ^ 2 *
    s₃ ^ 2 + 111 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 5 * s₁ ^ 4 * s₃ ^ 4 - 36 * s₁ ^ 3 * s₂ ^ 5 + 150 * s₁
    ^ 3 * s₂ ^ 4 * s₃ + 136 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 185 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 - 44 *
    s₁ ^ 3 * s₂ * s₃ ^ 4 + 9 * s₁ ^ 3 * s₃ ^ 5 + 26 * s₁ ^ 2 * s₂ ^ 6 - 188 * s₁ ^ 2 * s₂ ^ 4 *
    s₃ ^ 2 + 99 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 + 81 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 13 * s₁ ^ 2 * s₂ *
    s₃ ^ 5 - 5 * s₁ ^ 2 * s₃ ^ 6 - 4 * s₁ * s₂ ^ 7 - 28 * s₁ * s₂ ^ 6 * s₃ + 64 * s₁ * s₂ ^ 5 *
    s₃ ^ 2 + 5 * s₁ * s₂ ^ 4 * s₃ ^ 3 - 60 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 14 * s₁ * s₂ ^ 2 * s₃ ^ 5 +
    8 * s₁ * s₂ * s₃ ^ 6 + s₁ * s₃ ^ 7 - s₂ ^ 8 + 2 * s₂ ^ 7 * s₃ + 4 * s₂ ^ 6 * s₃ ^ 2 - 15 *
    s₂ ^ 5 * s₃ ^ 3 + 15 * s₂ ^ 4 * s₃ ^ 4 - 4 * s₂ ^ 3 * s₃ ^ 5 - 2 * s₂ ^ 2 * s₃ ^ 6 + s₂ * s₃
    ^ 7) * (3 * triDisc s₁ s₂ s₃ ^ 0)

theorem coRPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coRPhi s₁ s₂ s₃ = coRPhiNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coRPhi coRPhiNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coRLog₁` over `3 triDisc ^ 5`. -/
noncomputable def coRLog₁Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * (2 * s₁ ^ 8 - 6 * s₁ ^ 7 * s₂ + 52 * s₁ ^ 7 * s₃ - 5 * s₁ ^ 6 * s₂ ^ 2 + 162 * s₁ ^
    6 * s₂ * s₃ - 243 * s₁ ^ 6 * s₃ ^ 2 + 44 * s₁ ^ 5 * s₂ ^ 3 - 878 * s₁ ^ 5 * s₂ ^ 2 * s₃ +
    356 * s₁ ^ 5 * s₂ * s₃ ^ 2 + 366 * s₁ ^ 5 * s₃ ^ 3 - 75 * s₁ ^ 4 * s₂ ^ 4 + 876 * s₁ ^ 4 *
    s₂ ^ 3 * s₃ + 1436 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 1744 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 145 * s₁ ^ 4 *
    s₃ ^ 4 + 58 * s₁ ^ 3 * s₂ ^ 5 + 216 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 3088 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2
    + 1016 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 + 1590 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 152 * s₁ ^ 3 * s₃ ^ 5 - 19
    * s₁ ^ 2 * s₂ ^ 6 - 646 * s₁ ^ 2 * s₂ ^ 5 * s₃ + 1553 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 864 * s₁
    ^ 2 * s₂ ^ 3 * s₃ ^ 3 - 1745 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 170 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 163 *
    s₁ ^ 2 * s₃ ^ 6 + 194 * s₁ * s₂ ^ 6 * s₃ + 92 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 1150 * s₁ * s₂ ^ 4 *
    s₃ ^ 3 + 1000 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 70 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 164 * s₁ * s₂ * s₃ ^ 6 -
    42 * s₁ * s₃ ^ 7 + s₂ ^ 8 + 24 * s₂ ^ 7 * s₃ - 106 * s₂ ^ 6 * s₃ ^ 2 + 136 * s₂ ^ 5 * s₃ ^ 3
    - 136 * s₂ ^ 3 * s₃ ^ 5 + 106 * s₂ ^ 2 * s₃ ^ 6 - 24 * s₂ * s₃ ^ 7 - s₃ ^ 8)

theorem coRLog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coRLog₁ s₁ s₂ s₃ = coRLog₁Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coRLog₁ coRLog₁Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coRLog₂` over `3 triDisc ^ 5`. -/
noncomputable def coRLog₂Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * (2 * s₁ ^ 8 - 6 * s₁ ^ 7 * s₂ + 8 * s₁ ^ 7 * s₃ - 5 * s₁ ^ 6 * s₂ ^ 2 + 230 * s₁ ^ 6 *
    s₂ * s₃ - 88 * s₁ ^ 6 * s₃ ^ 2 + 44 * s₁ ^ 5 * s₂ ^ 3 - 602 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 546 *
    s₁ ^ 5 * s₂ * s₃ ^ 2 + 248 * s₁ ^ 5 * s₃ ^ 3 - 75 * s₁ ^ 4 * s₂ ^ 4 + 16 * s₁ ^ 4 * s₂ ^ 3 *
    s₃ + 2451 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 + 42 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 340 * s₁ ^ 4 * s₃ ^ 4 +
    58 * s₁ ^ 3 * s₂ ^ 5 + 1076 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 2248 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 2520
    * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 + 902 * s₁ ^ 3 * s₂ * s₃ ^ 4 + 248 * s₁ ^ 3 * s₃ ^ 5 - 19 * s₁ ^
    2 * s₂ ^ 6 - 922 * s₁ ^ 2 * s₂ ^ 5 * s₃ - 362 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 3136 * s₁ ^ 2 *
    s₂ ^ 3 * s₃ ^ 3 + 101 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 822 * s₁ ^ 2 * s₂ * s₃ ^ 5 - 88 * s₁ ^ 2
    * s₃ ^ 6 + 126 * s₁ * s₂ ^ 6 * s₃ + 922 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 1280 * s₁ * s₂ ^ 4 * s₃ ^ 3
    - 532 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 594 * s₁ * s₂ ^ 2 * s₃ ^ 5 + 162 * s₁ * s₂ * s₃ ^ 6 + 8 * s₁
    * s₃ ^ 7 + s₂ ^ 8 + 68 * s₂ ^ 7 * s₃ - 129 * s₂ ^ 6 * s₃ ^ 2 - 138 * s₂ ^ 5 * s₃ ^ 3 + 449 *
    s₂ ^ 4 * s₃ ^ 4 - 272 * s₂ ^ 3 * s₃ ^ 5 - 19 * s₂ ^ 2 * s₃ ^ 6 + 38 * s₂ * s₃ ^ 7 + 2 * s₃ ^
    8)

theorem coRLog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coRLog₂ s₁ s₂ s₃ = coRLog₂Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coRLog₂ coRLog₂Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coRLog₃` over `3 triDisc ^ 5`. -/
noncomputable def coRLog₃Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (44 * s₁ ^ 7 - 68 * s₁ ^ 6 * s₂ - 155 * s₁ ^ 6 * s₃ - 276 * s₁ ^ 5 * s₂ ^ 2 + 902
    * s₁ ^ 5 * s₂ * s₃ + 118 * s₁ ^ 5 * s₃ ^ 2 + 860 * s₁ ^ 4 * s₂ ^ 3 - 1015 * s₁ ^ 4 * s₂ ^ 2
    * s₃ - 1786 * s₁ ^ 4 * s₂ * s₃ ^ 2 + 195 * s₁ ^ 4 * s₃ ^ 3 - 860 * s₁ ^ 3 * s₂ ^ 4 - 840 *
    s₁ ^ 3 * s₂ ^ 3 * s₃ + 3536 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 2 + 688 * s₁ ^ 3 * s₂ * s₃ ^ 3 - 400 *
    s₁ ^ 3 * s₃ ^ 4 + 276 * s₁ ^ 2 * s₂ ^ 5 + 1915 * s₁ ^ 2 * s₂ ^ 4 * s₃ - 2272 * s₁ ^ 2 * s₂ ^
    3 * s₃ ^ 2 - 1846 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 3 + 652 * s₁ ^ 2 * s₂ * s₃ ^ 4 + 251 * s₁ ^ 2 *
    s₃ ^ 5 + 68 * s₁ * s₂ ^ 6 - 830 * s₁ * s₂ ^ 5 * s₃ + 130 * s₁ * s₂ ^ 4 * s₃ ^ 2 + 1532 * s₁
    * s₂ ^ 3 * s₃ ^ 3 - 524 * s₁ * s₂ ^ 2 * s₃ ^ 4 - 326 * s₁ * s₂ * s₃ ^ 5 - 50 * s₁ * s₃ ^ 6 -
    44 * s₂ ^ 7 + 23 * s₂ ^ 6 * s₃ + 274 * s₂ ^ 5 * s₃ ^ 2 - 449 * s₂ ^ 4 * s₃ ^ 3 + 136 * s₂ ^
    3 * s₃ ^ 4 + 125 * s₂ ^ 2 * s₃ ^ 5 - 62 * s₂ * s₃ ^ 6 - 3 * s₃ ^ 7)

theorem coRLog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coRLog₃ s₁ s₂ s₃ = coRLog₃Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coRLog₃ coRLog₃Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coROne` over `3 triDisc ^ 5`. -/
noncomputable def coROneNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (11 * s₁ ^ 6 - 48 * s₁ ^ 5 * s₂ + 56 * s₁ ^ 5 * s₃ + 75 * s₁ ^ 4 * s₂ ^ 2 + 236 * s₁ ^ 4
    * s₂ * s₃ - 317 * s₁ ^ 4 * s₃ ^ 2 - 40 * s₁ ^ 3 * s₂ ^ 3 - 920 * s₁ ^ 3 * s₂ ^ 2 * s₃ + 204
    * s₁ ^ 3 * s₂ * s₃ ^ 2 + 488 * s₁ ^ 3 * s₃ ^ 3 - 15 * s₁ ^ 2 * s₂ ^ 4 + 784 * s₁ ^ 2 * s₂ ^
    3 * s₃ + 714 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 - 836 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 287 * s₁ ^ 2 * s₃ ^ 4
    + 24 * s₁ * s₂ ^ 5 - 32 * s₁ * s₂ ^ 4 * s₃ - 876 * s₁ * s₂ ^ 3 * s₃ ^ 2 + 496 * s₁ * s₂ ^ 2
    * s₃ ^ 3 + 356 * s₁ * s₂ * s₃ ^ 4 + 32 * s₁ * s₃ ^ 5 - 7 * s₂ ^ 6 - 124 * s₂ ^ 5 * s₃ + 275
    * s₂ ^ 4 * s₃ ^ 2 - 28 * s₂ ^ 3 * s₃ ^ 3 - 221 * s₂ ^ 2 * s₃ ^ 4 + 88 * s₂ * s₃ ^ 5 + 17 *
    s₃ ^ 6) * (1 * triDisc s₁ s₂ s₃ ^ 1)

theorem coROne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coROne s₁ s₂ s₃ = coROneNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coROne coROneNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coSPhi` over `3 triDisc ^ 5`. -/
noncomputable def coSPhiNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * s₁ * s₂ * (s₁ ^ 5 - 3 * s₁ ^ 4 * s₂ + 3 * s₁ ^ 4 * s₃ + 2 * s₁ ^ 3 * s₂ ^ 2 + 12 *
    s₁ ^ 3 * s₂ * s₃ - 12 * s₁ ^ 3 * s₃ ^ 2 + 2 * s₁ ^ 2 * s₂ ^ 3 - 30 * s₁ ^ 2 * s₂ ^ 2 * s₃ +
    18 * s₁ ^ 2 * s₂ * s₃ ^ 2 + 8 * s₁ ^ 2 * s₃ ^ 3 - 3 * s₁ * s₂ ^ 4 + 12 * s₁ * s₂ ^ 3 * s₃ +
    18 * s₁ * s₂ ^ 2 * s₃ ^ 2 - 30 * s₁ * s₂ * s₃ ^ 3 + 3 * s₁ * s₃ ^ 4 + s₂ ^ 5 + 3 * s₂ ^ 4 *
    s₃ - 12 * s₂ ^ 3 * s₃ ^ 2 + 8 * s₂ ^ 2 * s₃ ^ 3 + 3 * s₂ * s₃ ^ 4 - 3 * s₃ ^ 5) * (3 *
    triDisc s₁ s₂ s₃ ^ 1)

theorem coSPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coSPhi s₁ s₂ s₃ = coSPhiNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coSPhi coSPhiNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coSLog₁` over `3 triDisc ^ 5`. -/
noncomputable def coSLog₁Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₁ * (s₁ ^ 5 + 26 * s₁ ^ 4 * s₂ - 2 * s₁ ^ 4 * s₃ - 64 * s₁ ^ 3 * s₂ ^ 2 + 56 * s₁ ^ 3
    * s₂ * s₃ - 2 * s₁ ^ 3 * s₃ ^ 2 + 26 * s₁ ^ 2 * s₂ ^ 3 + 136 * s₁ ^ 2 * s₂ ^ 2 * s₃ - 158 *
    s₁ ^ 2 * s₂ * s₃ ^ 2 + 8 * s₁ ^ 2 * s₃ ^ 3 + 31 * s₁ * s₂ ^ 4 - 212 * s₁ * s₂ ^ 3 * s₃ + 144
    * s₁ * s₂ ^ 2 * s₃ ^ 2 + 44 * s₁ * s₂ * s₃ ^ 3 - 7 * s₁ * s₃ ^ 4 - 20 * s₂ ^ 5 + 22 * s₂ ^ 4
    * s₃ + 52 * s₂ ^ 3 * s₃ ^ 2 - 88 * s₂ ^ 2 * s₃ ^ 3 + 32 * s₂ * s₃ ^ 4 + 2 * s₃ ^ 5) * (1 *
    triDisc s₁ s₂ s₃ ^ 1)

theorem coSLog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coSLog₁ s₁ s₂ s₃ = coSLog₁Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coSLog₁ coSLog₁Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coSLog₂` over `3 triDisc ^ 5`. -/
noncomputable def coSLog₂Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * s₂ * (20 * s₁ ^ 5 - 31 * s₁ ^ 4 * s₂ - 22 * s₁ ^ 4 * s₃ - 26 * s₁ ^ 3 * s₂ ^ 2 + 212
    * s₁ ^ 3 * s₂ * s₃ - 52 * s₁ ^ 3 * s₃ ^ 2 + 64 * s₁ ^ 2 * s₂ ^ 3 - 136 * s₁ ^ 2 * s₂ ^ 2 *
    s₃ - 144 * s₁ ^ 2 * s₂ * s₃ ^ 2 + 88 * s₁ ^ 2 * s₃ ^ 3 - 26 * s₁ * s₂ ^ 4 - 56 * s₁ * s₂ ^ 3
    * s₃ + 158 * s₁ * s₂ ^ 2 * s₃ ^ 2 - 44 * s₁ * s₂ * s₃ ^ 3 - 32 * s₁ * s₃ ^ 4 - s₂ ^ 5 + 2 *
    s₂ ^ 4 * s₃ + 2 * s₂ ^ 3 * s₃ ^ 2 - 8 * s₂ ^ 2 * s₃ ^ 3 + 7 * s₂ * s₃ ^ 4 - 2 * s₃ ^ 5) * (1
    * triDisc s₁ s₂ s₃ ^ 1)

theorem coSLog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coSLog₂ s₁ s₂ s₃ = coSLog₂Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coSLog₂ coSLog₂Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coSLog₃` over `3 triDisc ^ 5`. -/
noncomputable def coSLog₃Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * (s₁ ^ 6 + 6 * s₁ ^ 5 * s₂ - 2 * s₁ ^ 5 * s₃ - 33 * s₁ ^ 4 * s₂ ^ 2 + 78 * s₁ ^ 4 *
    s₂ * s₃ - 2 * s₁ ^ 4 * s₃ ^ 2 + 52 * s₁ ^ 3 * s₂ ^ 3 - 76 * s₁ ^ 3 * s₂ ^ 2 * s₃ - 106 * s₁
    ^ 3 * s₂ * s₃ ^ 2 + 8 * s₁ ^ 3 * s₃ ^ 3 - 33 * s₁ ^ 2 * s₂ ^ 4 - 76 * s₁ ^ 2 * s₂ ^ 3 * s₃ +
    288 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 - 44 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 7 * s₁ ^ 2 * s₃ ^ 4 + 6 * s₁ *
    s₂ ^ 5 + 78 * s₁ * s₂ ^ 4 * s₃ - 106 * s₁ * s₂ ^ 3 * s₃ ^ 2 - 44 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 64
    * s₁ * s₂ * s₃ ^ 4 + 2 * s₁ * s₃ ^ 5 + s₂ ^ 6 - 2 * s₂ ^ 5 * s₃ - 2 * s₂ ^ 4 * s₃ ^ 2 + 8 *
    s₂ ^ 3 * s₃ ^ 3 - 7 * s₂ ^ 2 * s₃ ^ 4 + 2 * s₂ * s₃ ^ 5) * (1 * triDisc s₁ s₂ s₃ ^ 1)

theorem coSLog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coSLog₃ s₁ s₂ s₃ = coSLog₃Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coSLog₃ coSLog₃Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coSOne` over `3 triDisc ^ 5`. -/
noncomputable def coSOneNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * (5 * s₁ ^ 4 + 32 * s₁ ^ 3 * s₂ - 14 * s₁ ^ 3 * s₃ - 74 * s₁ ^ 2 * s₂ ^ 2 + 50 * s₁ ^
    2 * s₂ * s₃ + 12 * s₁ ^ 2 * s₃ ^ 2 + 32 * s₁ * s₂ ^ 3 + 50 * s₁ * s₂ ^ 2 * s₃ - 80 * s₁ * s₂
    * s₃ ^ 2 - 2 * s₁ * s₃ ^ 3 + 5 * s₂ ^ 4 - 14 * s₂ ^ 3 * s₃ + 12 * s₂ ^ 2 * s₃ ^ 2 - 2 * s₂ *
    s₃ ^ 3 - s₃ ^ 4) * (1 * triDisc s₁ s₂ s₃ ^ 2)

theorem coSOne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coSOne s₁ s₂ s₃ = coSOneNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coSOne coSOneNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coTPhi` over `3 triDisc ^ 5`. -/
noncomputable def coTPhiNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-64) * (s₁ ^ 8 * s₂ + s₁ ^ 8 * s₃ - 5 * s₁ ^ 7 * s₂ ^ 2 + 5 * s₁ ^ 7 * s₂ * s₃ - 5 * s₁ ^ 7
    * s₃ ^ 2 + 9 * s₁ ^ 6 * s₂ ^ 3 - 4 * s₁ ^ 6 * s₂ ^ 2 * s₃ - 4 * s₁ ^ 6 * s₂ * s₃ ^ 2 + 9 *
    s₁ ^ 6 * s₃ ^ 3 - 5 * s₁ ^ 5 * s₂ ^ 4 - 45 * s₁ ^ 5 * s₂ ^ 3 * s₃ + 90 * s₁ ^ 5 * s₂ ^ 2 *
    s₃ ^ 2 - 45 * s₁ ^ 5 * s₂ * s₃ ^ 3 - 5 * s₁ ^ 5 * s₃ ^ 4 - 5 * s₁ ^ 4 * s₂ ^ 5 + 86 * s₁ ^ 4
    * s₂ ^ 4 * s₃ - 81 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 - 81 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 3 + 86 * s₁ ^ 4
    * s₂ * s₃ ^ 4 - 5 * s₁ ^ 4 * s₃ ^ 5 + 9 * s₁ ^ 3 * s₂ ^ 6 - 45 * s₁ ^ 3 * s₂ ^ 5 * s₃ - 81 *
    s₁ ^ 3 * s₂ ^ 4 * s₃ ^ 2 + 246 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 81 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4 -
    45 * s₁ ^ 3 * s₂ * s₃ ^ 5 + 9 * s₁ ^ 3 * s₃ ^ 6 - 5 * s₁ ^ 2 * s₂ ^ 7 - 4 * s₁ ^ 2 * s₂ ^ 6
    * s₃ + 90 * s₁ ^ 2 * s₂ ^ 5 * s₃ ^ 2 - 81 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 - 81 * s₁ ^ 2 * s₂ ^ 3
    * s₃ ^ 4 + 90 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 5 - 4 * s₁ ^ 2 * s₂ * s₃ ^ 6 - 5 * s₁ ^ 2 * s₃ ^ 7 +
    s₁ * s₂ ^ 8 + 5 * s₁ * s₂ ^ 7 * s₃ - 4 * s₁ * s₂ ^ 6 * s₃ ^ 2 - 45 * s₁ * s₂ ^ 5 * s₃ ^ 3 +
    86 * s₁ * s₂ ^ 4 * s₃ ^ 4 - 45 * s₁ * s₂ ^ 3 * s₃ ^ 5 - 4 * s₁ * s₂ ^ 2 * s₃ ^ 6 + 5 * s₁ *
    s₂ * s₃ ^ 7 + s₁ * s₃ ^ 8 + s₂ ^ 8 * s₃ - 5 * s₂ ^ 7 * s₃ ^ 2 + 9 * s₂ ^ 6 * s₃ ^ 3 - 5 * s₂
    ^ 5 * s₃ ^ 4 - 5 * s₂ ^ 4 * s₃ ^ 5 + 9 * s₂ ^ 3 * s₃ ^ 6 - 5 * s₂ ^ 2 * s₃ ^ 7 + s₂ * s₃ ^
    8) * (3 * triDisc s₁ s₂ s₃ ^ 0)

theorem coTPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coTPhi s₁ s₂ s₃ = coTPhiNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coTPhi coTPhiNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coTLog₁` over `3 triDisc ^ 5`. -/
noncomputable def coTLog₁Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  32 * (2 * s₁ ^ 8 + 21 * s₁ ^ 7 * s₂ + 21 * s₁ ^ 7 * s₃ - 113 * s₁ ^ 6 * s₂ ^ 2 + 106 * s₁ ^
    6 * s₂ * s₃ - 113 * s₁ ^ 6 * s₃ ^ 2 + 181 * s₁ ^ 5 * s₂ ^ 3 - 101 * s₁ ^ 5 * s₂ ^ 2 * s₃ -
    101 * s₁ ^ 5 * s₂ * s₃ ^ 2 + 181 * s₁ ^ 5 * s₃ ^ 3 - 85 * s₁ ^ 4 * s₂ ^ 4 - 478 * s₁ ^ 4 *
    s₂ ^ 3 * s₃ + 1114 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 478 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 85 * s₁ ^ 4 *
    s₃ ^ 4 - 57 * s₁ ^ 3 * s₂ ^ 5 + 669 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 648 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2
    - 648 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 + 669 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 57 * s₁ ^ 3 * s₃ ^ 5 + 69 *
    s₁ ^ 2 * s₂ ^ 6 - 160 * s₁ ^ 2 * s₂ ^ 5 * s₃ - 557 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 1296 * s₁ ^
    2 * s₂ ^ 3 * s₃ ^ 3 - 557 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 160 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 69 * s₁
    ^ 2 * s₃ ^ 6 - 17 * s₁ * s₂ ^ 7 - 53 * s₁ * s₂ ^ 6 * s₃ + 261 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 191 *
    s₁ * s₂ ^ 4 * s₃ ^ 3 - 191 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 261 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 53 * s₁ *
    s₂ * s₃ ^ 6 - 17 * s₁ * s₃ ^ 7 - s₂ ^ 8 - 4 * s₂ ^ 7 * s₃ + 44 * s₂ ^ 6 * s₃ ^ 2 - 124 * s₂
    ^ 5 * s₃ ^ 3 + 170 * s₂ ^ 4 * s₃ ^ 4 - 124 * s₂ ^ 3 * s₃ ^ 5 + 44 * s₂ ^ 2 * s₃ ^ 6 - 4 * s₂
    * s₃ ^ 7 - s₃ ^ 8)

theorem coTLog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coTLog₁ s₁ s₂ s₃ = coTLog₁Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coTLog₁ coTLog₁Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coTLog₂` over `3 triDisc ^ 5`. -/
noncomputable def coTLog₂Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (s₁ ^ 8 + 17 * s₁ ^ 7 * s₂ + 4 * s₁ ^ 7 * s₃ - 69 * s₁ ^ 6 * s₂ ^ 2 + 53 * s₁ ^ 6 *
    s₂ * s₃ - 44 * s₁ ^ 6 * s₃ ^ 2 + 57 * s₁ ^ 5 * s₂ ^ 3 + 160 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 261 *
    s₁ ^ 5 * s₂ * s₃ ^ 2 + 124 * s₁ ^ 5 * s₃ ^ 3 + 85 * s₁ ^ 4 * s₂ ^ 4 - 669 * s₁ ^ 4 * s₂ ^ 3
    * s₃ + 557 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 + 191 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 170 * s₁ ^ 4 * s₃ ^ 4 -
    181 * s₁ ^ 3 * s₂ ^ 5 + 478 * s₁ ^ 3 * s₂ ^ 4 * s₃ + 648 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 1296 *
    s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 + 191 * s₁ ^ 3 * s₂ * s₃ ^ 4 + 124 * s₁ ^ 3 * s₃ ^ 5 + 113 * s₁ ^ 2
    * s₂ ^ 6 + 101 * s₁ ^ 2 * s₂ ^ 5 * s₃ - 1114 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 648 * s₁ ^ 2 * s₂
    ^ 3 * s₃ ^ 3 + 557 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 261 * s₁ ^ 2 * s₂ * s₃ ^ 5 - 44 * s₁ ^ 2 *
    s₃ ^ 6 - 21 * s₁ * s₂ ^ 7 - 106 * s₁ * s₂ ^ 6 * s₃ + 101 * s₁ * s₂ ^ 5 * s₃ ^ 2 + 478 * s₁ *
    s₂ ^ 4 * s₃ ^ 3 - 669 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 160 * s₁ * s₂ ^ 2 * s₃ ^ 5 + 53 * s₁ * s₂ *
    s₃ ^ 6 + 4 * s₁ * s₃ ^ 7 - 2 * s₂ ^ 8 - 21 * s₂ ^ 7 * s₃ + 113 * s₂ ^ 6 * s₃ ^ 2 - 181 * s₂
    ^ 5 * s₃ ^ 3 + 85 * s₂ ^ 4 * s₃ ^ 4 + 57 * s₂ ^ 3 * s₃ ^ 5 - 69 * s₂ ^ 2 * s₃ ^ 6 + 17 * s₂
    * s₃ ^ 7 + s₃ ^ 8)

theorem coTLog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coTLog₂ s₁ s₂ s₃ = coTLog₂Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coTLog₂ coTLog₂Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coTLog₃` over `3 triDisc ^ 5`. -/
noncomputable def coTLog₃Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (s₁ ^ 8 + 4 * s₁ ^ 7 * s₂ + 17 * s₁ ^ 7 * s₃ - 44 * s₁ ^ 6 * s₂ ^ 2 + 53 * s₁ ^ 6 *
    s₂ * s₃ - 69 * s₁ ^ 6 * s₃ ^ 2 + 124 * s₁ ^ 5 * s₂ ^ 3 - 261 * s₁ ^ 5 * s₂ ^ 2 * s₃ + 160 *
    s₁ ^ 5 * s₂ * s₃ ^ 2 + 57 * s₁ ^ 5 * s₃ ^ 3 - 170 * s₁ ^ 4 * s₂ ^ 4 + 191 * s₁ ^ 4 * s₂ ^ 3
    * s₃ + 557 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 669 * s₁ ^ 4 * s₂ * s₃ ^ 3 + 85 * s₁ ^ 4 * s₃ ^ 4 +
    124 * s₁ ^ 3 * s₂ ^ 5 + 191 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 1296 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 + 648 *
    s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 + 478 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 181 * s₁ ^ 3 * s₃ ^ 5 - 44 * s₁ ^ 2
    * s₂ ^ 6 - 261 * s₁ ^ 2 * s₂ ^ 5 * s₃ + 557 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 648 * s₁ ^ 2 * s₂ ^
    3 * s₃ ^ 3 - 1114 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 + 101 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 113 * s₁ ^ 2 *
    s₃ ^ 6 + 4 * s₁ * s₂ ^ 7 + 53 * s₁ * s₂ ^ 6 * s₃ + 160 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 669 * s₁ *
    s₂ ^ 4 * s₃ ^ 3 + 478 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 101 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 106 * s₁ * s₂ *
    s₃ ^ 6 - 21 * s₁ * s₃ ^ 7 + s₂ ^ 8 + 17 * s₂ ^ 7 * s₃ - 69 * s₂ ^ 6 * s₃ ^ 2 + 57 * s₂ ^ 5 *
    s₃ ^ 3 + 85 * s₂ ^ 4 * s₃ ^ 4 - 181 * s₂ ^ 3 * s₃ ^ 5 + 113 * s₂ ^ 2 * s₃ ^ 6 - 21 * s₂ * s₃
    ^ 7 - 2 * s₃ ^ 8)

theorem coTLog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coTLog₃ s₁ s₂ s₃ = coTLog₃Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coTLog₃ coTLog₃Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]

/-- The numerator of `coTOne` over `3 triDisc ^ 5`. -/
noncomputable def coTOneNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (5 * s₁ ^ 6 + 2 * s₁ ^ 5 * s₂ + 2 * s₁ ^ 5 * s₃ - 53 * s₁ ^ 4 * s₂ ^ 2 + 83 * s₁ ^ 4
    * s₂ * s₃ - 53 * s₁ ^ 4 * s₃ ^ 2 + 92 * s₁ ^ 3 * s₂ ^ 3 - 85 * s₁ ^ 3 * s₂ ^ 2 * s₃ - 85 *
    s₁ ^ 3 * s₂ * s₃ ^ 2 + 92 * s₁ ^ 3 * s₃ ^ 3 - 53 * s₁ ^ 2 * s₂ ^ 4 - 85 * s₁ ^ 2 * s₂ ^ 3 *
    s₃ + 312 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 - 85 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 53 * s₁ ^ 2 * s₃ ^ 4 + 2 *
    s₁ * s₂ ^ 5 + 83 * s₁ * s₂ ^ 4 * s₃ - 85 * s₁ * s₂ ^ 3 * s₃ ^ 2 - 85 * s₁ * s₂ ^ 2 * s₃ ^ 3
    + 83 * s₁ * s₂ * s₃ ^ 4 + 2 * s₁ * s₃ ^ 5 + 5 * s₂ ^ 6 + 2 * s₂ ^ 5 * s₃ - 53 * s₂ ^ 4 * s₃
    ^ 2 + 92 * s₂ ^ 3 * s₃ ^ 3 - 53 * s₂ ^ 2 * s₃ ^ 4 + 2 * s₂ * s₃ ^ 5 + 5 * s₃ ^ 6) * (1 *
    triDisc s₁ s₂ s₃ ^ 1)

theorem coTOne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coTOne s₁ s₂ s₃ = coTOneNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coTOne coTOneNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coUPhi` over `3 triDisc ^ 5`. -/
noncomputable def coUPhiNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (s₁ - s₂) * (s₁ ^ 5 + 7 * s₁ ^ 4 * s₂ - 3 * s₁ ^ 4 * s₃ - 8 * s₁ ^ 3 * s₂ ^ 2 + 6
    * s₁ ^ 3 * s₂ * s₃ + 2 * s₁ ^ 3 * s₃ ^ 2 - 8 * s₁ ^ 2 * s₂ ^ 3 + 54 * s₁ ^ 2 * s₂ ^ 2 * s₃ -
    36 * s₁ ^ 2 * s₂ * s₃ ^ 2 + 2 * s₁ ^ 2 * s₃ ^ 3 + 7 * s₁ * s₂ ^ 4 + 6 * s₁ * s₂ ^ 3 * s₃ -
    36 * s₁ * s₂ ^ 2 * s₃ ^ 2 + 26 * s₁ * s₂ * s₃ ^ 3 - 3 * s₁ * s₃ ^ 4 + s₂ ^ 5 - 3 * s₂ ^ 4 *
    s₃ + 2 * s₂ ^ 3 * s₃ ^ 2 + 2 * s₂ ^ 2 * s₃ ^ 3 - 3 * s₂ * s₃ ^ 4 + s₃ ^ 5) * (3 * triDisc s₁
    s₂ s₃ ^ 1)

theorem coUPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coUPhi s₁ s₂ s₃ = coUPhiNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coUPhi coUPhiNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coULog₁` over `3 triDisc ^ 5`. -/
noncomputable def coULog₁Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * (s₁ ^ 6 + 28 * s₁ ^ 5 * s₃ - 9 * s₁ ^ 4 * s₂ ^ 2 + 120 * s₁ ^ 4 * s₂ * s₃ - 71 * s₁ ^
    4 * s₃ ^ 2 + 16 * s₁ ^ 3 * s₂ ^ 3 - 202 * s₁ ^ 3 * s₂ ^ 2 * s₃ + 92 * s₁ ^ 3 * s₂ * s₃ ^ 2 +
    34 * s₁ ^ 3 * s₃ ^ 3 - 9 * s₁ ^ 2 * s₂ ^ 4 - 62 * s₁ ^ 2 * s₂ ^ 3 * s₃ + 432 * s₁ ^ 2 * s₂ ^
    2 * s₃ ^ 2 - 318 * s₁ ^ 2 * s₂ * s₃ ^ 3 + 29 * s₁ ^ 2 * s₃ ^ 4 + 110 * s₁ * s₂ ^ 4 * s₃ -
    164 * s₁ * s₂ ^ 3 * s₃ ^ 2 - 24 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 100 * s₁ * s₂ * s₃ ^ 4 - 22 * s₁ *
    s₃ ^ 5 + s₂ ^ 6 + 6 * s₂ ^ 5 * s₃ - 33 * s₂ ^ 4 * s₃ ^ 2 + 52 * s₂ ^ 3 * s₃ ^ 3 - 33 * s₂ ^
    2 * s₃ ^ 4 + 6 * s₂ * s₃ ^ 5 + s₃ ^ 6) * (1 * triDisc s₁ s₂ s₃ ^ 1)

theorem coULog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coULog₁ s₁ s₂ s₃ = coULog₁Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coULog₁ coULog₁Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coULog₂` over `3 triDisc ^ 5`. -/
noncomputable def coULog₂Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (s₁ ^ 6 + 6 * s₁ ^ 5 * s₃ - 9 * s₁ ^ 4 * s₂ ^ 2 + 110 * s₁ ^ 4 * s₂ * s₃ - 33 * s₁ ^ 4 *
    s₃ ^ 2 + 16 * s₁ ^ 3 * s₂ ^ 3 - 62 * s₁ ^ 3 * s₂ ^ 2 * s₃ - 164 * s₁ ^ 3 * s₂ * s₃ ^ 2 + 52
    * s₁ ^ 3 * s₃ ^ 3 - 9 * s₁ ^ 2 * s₂ ^ 4 - 202 * s₁ ^ 2 * s₂ ^ 3 * s₃ + 432 * s₁ ^ 2 * s₂ ^ 2
    * s₃ ^ 2 - 24 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 33 * s₁ ^ 2 * s₃ ^ 4 + 120 * s₁ * s₂ ^ 4 * s₃ + 92 *
    s₁ * s₂ ^ 3 * s₃ ^ 2 - 318 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 100 * s₁ * s₂ * s₃ ^ 4 + 6 * s₁ * s₃ ^ 5
    + s₂ ^ 6 + 28 * s₂ ^ 5 * s₃ - 71 * s₂ ^ 4 * s₃ ^ 2 + 34 * s₂ ^ 3 * s₃ ^ 3 + 29 * s₂ ^ 2 * s₃
    ^ 4 - 22 * s₂ * s₃ ^ 5 + s₃ ^ 6) * (1 * triDisc s₁ s₂ s₃ ^ 1)

theorem coULog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coULog₂ s₁ s₂ s₃ = coULog₂Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coULog₂ coULog₂Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coULog₃` over `3 triDisc ^ 5`. -/
noncomputable def coULog₃Num (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (s₁ - s₂) * (11 * s₁ ^ 4 + 16 * s₁ ^ 3 * s₂ - 19 * s₁ ^ 3 * s₃ - 54 * s₁ ^ 2 * s₂
    ^ 2 + 109 * s₁ ^ 2 * s₂ * s₃ - 9 * s₁ ^ 2 * s₃ ^ 2 + 16 * s₁ * s₂ ^ 3 + 109 * s₁ * s₂ ^ 2 *
    s₃ - 156 * s₁ * s₂ * s₃ ^ 2 + 31 * s₁ * s₃ ^ 3 + 11 * s₂ ^ 4 - 19 * s₂ ^ 3 * s₃ - 9 * s₂ ^ 2
    * s₃ ^ 2 + 31 * s₂ * s₃ ^ 3 - 14 * s₃ ^ 4) * (1 * triDisc s₁ s₂ s₃ ^ 1)

theorem coULog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coULog₃ s₁ s₂ s₃ = coULog₃Num s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coULog₃ coULog₃Num
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The numerator of `coUOne` over `3 triDisc ^ 5`. -/
noncomputable def coUOneNum (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (s₁ - s₂) * (3 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ + 17 * s₁ ^ 2 * s₃ - 3 * s₁ * s₂ ^ 2 + 82 * s₁
    * s₂ * s₃ - 43 * s₁ * s₃ ^ 2 + 3 * s₂ ^ 3 + 17 * s₂ ^ 2 * s₃ - 43 * s₂ * s₃ ^ 2 + 23 * s₃ ^
    3) * (1 * triDisc s₁ s₂ s₃ ^ 2)

theorem coUOne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    coUOne s₁ s₂ s₃ = coUOneNum s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  unfold coUOne coUOneNum
  generalize triDisc s₁ s₂ s₃ = L at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

private theorem triDisc_perm0 (s₁ s₂ s₃ : ℝ) : triDisc s₁ s₃ s₂ = triDisc s₁ s₂ s₃ := by
  unfold triDisc; ring

private theorem triDisc_perm1 (s₁ s₂ s₃ : ℝ) : triDisc s₃ s₁ s₂ = triDisc s₁ s₂ s₃ := by
  unfold triDisc; ring

private theorem triDisc_perm2 (s₁ s₂ s₃ : ℝ) : triDisc s₃ s₂ s₁ = triDisc s₁ s₂ s₃ := by
  unfold triDisc; ring

private theorem ordPolyPhi (s₁ s₂ s₃ : ℝ) :
    ordLead2 s₁ s₂ s₃ * coPPhiNum s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQPhiNum s₁ s₂ s₃ + ordLead4
      s₁ s₂ s₃ * coQPhiNum s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRPhiNum s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃
      * coRPhiNum s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRPhiNum s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ *
      coSPhiNum s₃ s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSPhiNum s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ *
      coTPhiNum s₁ s₂ s₃ - ordLead11 s₁ s₂ s₃ * coUPhiNum s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ *
      coUPhiNum s₁ s₂ s₃ =
      ordNumPhi s₁ s₂ s₃ := by
  unfold ordLead2 ordLead3 ordLead4 ordLead5 ordLead6 ordLead7 ordLead8 ordLead9 ordLead10 ordLead11
    ordLead12 coPPhiNum coQPhiNum coRPhiNum coSPhiNum coTPhiNum coUPhiNum ordNumPhi ordNumPhi13
    ordNumPhi12 ordNumPhi11 ordNumPhi10 ordNumPhi9 ordNumPhi8 ordNumPhi7 ordNumPhi6 ordNumPhi5
    ordNumPhi4 ordNumPhi3 ordNumPhi2 ordNumPhi1 ordNumPhi0 triDisc
  ring

theorem ordNumPhi_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    ordLead2 s₁ s₂ s₃ * coPPhi s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQPhi s₁ s₂ s₃ + ordLead4 s₁ s₂
      s₃ * coQPhi s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRPhi s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃ * coRPhi s₃
      s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRPhi s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ * coSPhi s₃ s₂ s₁ +
      ordLead9 s₁ s₂ s₃ * coSPhi s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ * coTPhi s₁ s₂ s₃ - ordLead11 s₁
      s₂ s₃ * coUPhi s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ * coUPhi s₁ s₂ s₃ =
      ordNumPhi s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  rw [coPPhi_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coQPhi_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coQPhi_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coRPhi_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coRPhi_eq (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) (by rwa [triDisc_perm1]),
    coRPhi_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coSPhi_eq (s₁ := s₃) (s₂ := s₂) (s₃ := s₁) (by rwa [triDisc_perm2]),
    coSPhi_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coTPhi_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coUPhi_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coUPhi_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    ← ordPolyPhi]
  simp only [triDisc_perm0 s₁ s₂ s₃, triDisc_perm1 s₁ s₂ s₃, triDisc_perm2 s₁ s₂ s₃,
    mul_div_assoc', ← add_div, ← sub_div]

private theorem ordPolyLog₁ (s₁ s₂ s₃ : ℝ) :
    ordLead2 s₁ s₂ s₃ * coPLog₁Num s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQLog₁Num s₁ s₂ s₃ +
      ordLead4 s₁ s₂ s₃ * coQLog₁Num s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRLog₁Num s₁ s₂ s₃ +
      ordLead6 s₁ s₂ s₃ * coRLog₂Num s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRLog₁Num s₁ s₃ s₂ +
      ordLead8 s₁ s₂ s₃ * coSLog₃Num s₃ s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSLog₁Num s₁ s₂ s₃ +
      ordLead10 s₁ s₂ s₃ * coTLog₁Num s₁ s₂ s₃ - ordLead11 s₁ s₂ s₃ * coULog₁Num s₁ s₃ s₂ +
      ordLead12 s₁ s₂ s₃ * coULog₁Num s₁ s₂ s₃ =
      ordNumLog₁ s₁ s₂ s₃ := by
  unfold ordLead2 ordLead3 ordLead4 ordLead5 ordLead6 ordLead7 ordLead8 ordLead9 ordLead10 ordLead11
    ordLead12 coPLog₁Num coQLog₁Num coRLog₁Num coRLog₂Num coSLog₃Num coSLog₁Num coTLog₁Num
    coULog₁Num ordNumLog₁ ordNumLog₁P13 ordNumLog₁P12 ordNumLog₁P11 ordNumLog₁P10 ordNumLog₁P9
    ordNumLog₁P8 ordNumLog₁P7 ordNumLog₁P6 ordNumLog₁P5 ordNumLog₁P4 ordNumLog₁P3 ordNumLog₁P2
    ordNumLog₁P1 ordNumLog₁P0 triDisc
  ring

theorem ordNumLog₁_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    ordLead2 s₁ s₂ s₃ * coPLog₁ s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQLog₁ s₁ s₂ s₃ + ordLead4 s₁
      s₂ s₃ * coQLog₁ s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRLog₁ s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃ *
      coRLog₂ s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRLog₁ s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ * coSLog₃ s₃
      s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSLog₁ s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ * coTLog₁ s₁ s₂ s₃ -
      ordLead11 s₁ s₂ s₃ * coULog₁ s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ * coULog₁ s₁ s₂ s₃ =
      ordNumLog₁ s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  rw [coPLog₁_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coQLog₁_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coQLog₁_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coRLog₁_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coRLog₂_eq (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) (by rwa [triDisc_perm1]),
    coRLog₁_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coSLog₃_eq (s₁ := s₃) (s₂ := s₂) (s₃ := s₁) (by rwa [triDisc_perm2]),
    coSLog₁_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coTLog₁_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coULog₁_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coULog₁_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    ← ordPolyLog₁]
  simp only [triDisc_perm0 s₁ s₂ s₃, triDisc_perm1 s₁ s₂ s₃, triDisc_perm2 s₁ s₂ s₃,
    mul_div_assoc', ← add_div, ← sub_div]

private theorem ordPolyLog₂ (s₁ s₂ s₃ : ℝ) :
    ordLead2 s₁ s₂ s₃ * coPLog₃Num s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQLog₂Num s₁ s₂ s₃ +
      ordLead4 s₁ s₂ s₃ * coQLog₃Num s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRLog₂Num s₁ s₂ s₃ +
      ordLead6 s₁ s₂ s₃ * coRLog₃Num s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRLog₃Num s₁ s₃ s₂ +
      ordLead8 s₁ s₂ s₃ * coSLog₂Num s₃ s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSLog₂Num s₁ s₂ s₃ +
      ordLead10 s₁ s₂ s₃ * coTLog₂Num s₁ s₂ s₃ - ordLead11 s₁ s₂ s₃ * coULog₃Num s₁ s₃ s₂ +
      ordLead12 s₁ s₂ s₃ * coULog₂Num s₁ s₂ s₃ =
      ordNumLog₂ s₁ s₂ s₃ := by
  unfold ordLead2 ordLead3 ordLead4 ordLead5 ordLead6 ordLead7 ordLead8 ordLead9 ordLead10 ordLead11
    ordLead12 coPLog₃Num coQLog₂Num coQLog₃Num coRLog₂Num coRLog₃Num coSLog₂Num coTLog₂Num
    coULog₃Num coULog₂Num ordNumLog₂ ordNumLog₂P13 ordNumLog₂P12 ordNumLog₂P11 ordNumLog₂P10
    ordNumLog₂P9 ordNumLog₂P8 ordNumLog₂P7 ordNumLog₂P6 ordNumLog₂P5 ordNumLog₂P4 ordNumLog₂P3
    ordNumLog₂P2 ordNumLog₂P1 ordNumLog₂P0 triDisc
  ring

theorem ordNumLog₂_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    ordLead2 s₁ s₂ s₃ * coPLog₃ s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQLog₂ s₁ s₂ s₃ + ordLead4 s₁
      s₂ s₃ * coQLog₃ s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRLog₂ s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃ *
      coRLog₃ s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRLog₃ s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ * coSLog₂ s₃
      s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSLog₂ s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ * coTLog₂ s₁ s₂ s₃ -
      ordLead11 s₁ s₂ s₃ * coULog₃ s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ * coULog₂ s₁ s₂ s₃ =
      ordNumLog₂ s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  rw [coPLog₃_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coQLog₂_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coQLog₃_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coRLog₂_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coRLog₃_eq (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) (by rwa [triDisc_perm1]),
    coRLog₃_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coSLog₂_eq (s₁ := s₃) (s₂ := s₂) (s₃ := s₁) (by rwa [triDisc_perm2]),
    coSLog₂_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coTLog₂_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coULog₃_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coULog₂_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    ← ordPolyLog₂]
  simp only [triDisc_perm0 s₁ s₂ s₃, triDisc_perm1 s₁ s₂ s₃, triDisc_perm2 s₁ s₂ s₃,
    mul_div_assoc', ← add_div, ← sub_div]

private theorem ordPolyLog₃ (s₁ s₂ s₃ : ℝ) :
    ordLead2 s₁ s₂ s₃ * coPLog₂Num s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQLog₃Num s₁ s₂ s₃ +
      ordLead4 s₁ s₂ s₃ * coQLog₂Num s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRLog₃Num s₁ s₂ s₃ +
      ordLead6 s₁ s₂ s₃ * coRLog₁Num s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRLog₂Num s₁ s₃ s₂ +
      ordLead8 s₁ s₂ s₃ * coSLog₁Num s₃ s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSLog₃Num s₁ s₂ s₃ +
      ordLead10 s₁ s₂ s₃ * coTLog₃Num s₁ s₂ s₃ - ordLead11 s₁ s₂ s₃ * coULog₂Num s₁ s₃ s₂ +
      ordLead12 s₁ s₂ s₃ * coULog₃Num s₁ s₂ s₃ =
      ordNumLog₃ s₁ s₂ s₃ := by
  unfold ordLead2 ordLead3 ordLead4 ordLead5 ordLead6 ordLead7 ordLead8 ordLead9 ordLead10 ordLead11
    ordLead12 coPLog₂Num coQLog₃Num coQLog₂Num coRLog₃Num coRLog₁Num coRLog₂Num coSLog₁Num
    coSLog₃Num coTLog₃Num coULog₂Num coULog₃Num ordNumLog₃ ordNumLog₃P13 ordNumLog₃P12
    ordNumLog₃P11 ordNumLog₃P10 ordNumLog₃P9 ordNumLog₃P8 ordNumLog₃P7 ordNumLog₃P6 ordNumLog₃P5
    ordNumLog₃P4 ordNumLog₃P3 ordNumLog₃P2 ordNumLog₃P1 ordNumLog₃P0 triDisc
  ring

theorem ordNumLog₃_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    ordLead2 s₁ s₂ s₃ * coPLog₂ s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQLog₃ s₁ s₂ s₃ + ordLead4 s₁
      s₂ s₃ * coQLog₂ s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coRLog₃ s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃ *
      coRLog₁ s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coRLog₂ s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ * coSLog₁ s₃
      s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSLog₃ s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ * coTLog₃ s₁ s₂ s₃ -
      ordLead11 s₁ s₂ s₃ * coULog₂ s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ * coULog₃ s₁ s₂ s₃ =
      ordNumLog₃ s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  rw [coPLog₂_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coQLog₃_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coQLog₂_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coRLog₃_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coRLog₁_eq (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) (by rwa [triDisc_perm1]),
    coRLog₂_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coSLog₁_eq (s₁ := s₃) (s₂ := s₂) (s₃ := s₁) (by rwa [triDisc_perm2]),
    coSLog₃_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coTLog₃_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coULog₂_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coULog₃_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    ← ordPolyLog₃]
  simp only [triDisc_perm0 s₁ s₂ s₃, triDisc_perm1 s₁ s₂ s₃, triDisc_perm2 s₁ s₂ s₃,
    mul_div_assoc', ← add_div, ← sub_div]

private theorem ordPolyOne (s₁ s₂ s₃ : ℝ) :
    ordLead2 s₁ s₂ s₃ * coPOneNum s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQOneNum s₁ s₂ s₃ + ordLead4
      s₁ s₂ s₃ * coQOneNum s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coROneNum s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃
      * coROneNum s₃ s₁ s₂ + ordLead7 s₁ s₂ s₃ * coROneNum s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ *
      coSOneNum s₃ s₂ s₁ + ordLead9 s₁ s₂ s₃ * coSOneNum s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ *
      coTOneNum s₁ s₂ s₃ - ordLead11 s₁ s₂ s₃ * coUOneNum s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ *
      coUOneNum s₁ s₂ s₃ =
      ordNumOne s₁ s₂ s₃ := by
  unfold ordLead2 ordLead3 ordLead4 ordLead5 ordLead6 ordLead7 ordLead8 ordLead9 ordLead10 ordLead11
    ordLead12 coPOneNum coQOneNum coROneNum coSOneNum coTOneNum coUOneNum ordNumOne ordNumOne13
    ordNumOne12 ordNumOne11 ordNumOne10 ordNumOne9 ordNumOne8 ordNumOne7 ordNumOne6 ordNumOne5
    ordNumOne4 ordNumOne3 ordNumOne2 ordNumOne1 ordNumOne0 triDisc
  ring

theorem ordNumOne_eq {s₁ s₂ s₃ : ℝ} (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    ordLead2 s₁ s₂ s₃ * coPOne s₁ s₃ s₂ + ordLead3 s₁ s₂ s₃ * coQOne s₁ s₂ s₃ + ordLead4 s₁ s₂
      s₃ * coQOne s₁ s₃ s₂ + ordLead5 s₁ s₂ s₃ * coROne s₁ s₂ s₃ + ordLead6 s₁ s₂ s₃ * coROne s₃
      s₁ s₂ + ordLead7 s₁ s₂ s₃ * coROne s₁ s₃ s₂ + ordLead8 s₁ s₂ s₃ * coSOne s₃ s₂ s₁ +
      ordLead9 s₁ s₂ s₃ * coSOne s₁ s₂ s₃ + ordLead10 s₁ s₂ s₃ * coTOne s₁ s₂ s₃ - ordLead11 s₁
      s₂ s₃ * coUOne s₁ s₃ s₂ + ordLead12 s₁ s₂ s₃ * coUOne s₁ s₂ s₃ =
      ordNumOne s₁ s₂ s₃ / (3 * triDisc s₁ s₂ s₃ ^ 5) := by
  rw [coPOne_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coQOne_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coQOne_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coROne_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coROne_eq (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) (by rwa [triDisc_perm1]),
    coROne_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coSOne_eq (s₁ := s₃) (s₂ := s₂) (s₃ := s₁) (by rwa [triDisc_perm2]),
    coSOne_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coTOne_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    coUOne_eq (s₁ := s₁) (s₂ := s₃) (s₃ := s₂) (by rwa [triDisc_perm0]),
    coUOne_eq (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hL,
    ← ordPolyOne]
  simp only [triDisc_perm0 s₁ s₂ s₃, triDisc_perm1 s₁ s₂ s₃, triDisc_perm2 s₁ s₂ s₃,
    mul_div_assoc', ← add_div, ← sub_div]

end QED.TotalProof.Lbl

end
