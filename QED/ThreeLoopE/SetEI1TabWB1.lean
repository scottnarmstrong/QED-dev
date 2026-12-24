/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1TabWB1Gt1
public import QED.ThreeLoopE.SetEI1TabWB1Gt2
public import QED.ThreeLoopE.SetEI1TabWB1Lt1
public import QED.ThreeLoopE.SetEI1TabWB1Lt2

/-!
# The table `WB1`, the output of the `t` step of side B

`i1TabWB1 p q u` is the parameter `WB1` of `I1H7` and `I1H8`: the finite part in `t` of the 29
terms of `i1J3_terms`. That it is this finite part is not proved in this file. It is written in the
charts of `i1TabWB2`; the factor `u * p * q` comes from the `dlog` measures. Each row has one pole
in `u`, of order one or two.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- The numerators of the coefficients of the rows, chart `gt`. -/
noncomputable def i1BNGt (s g : ℝ) : ℕ → ℝ
  | 1 => g ^ 4
  | 2 => g ^ 4
  | 3 => g ^ 6
  | 4 => -g ^ 6 * s
  | 5 => g ^ 6 * s ^ 2 * (g + 1) ^ 2
  | 6 => g ^ 4 * (2 * s * g ^ 4 + 2 * s * g ^ 3 - 3 * s * g ^ 2 - 4 * s * g - s + 2 * g ^ 3 - 3 * g
      ^ 2 - 4 * g - 1)
  | 7 => -g ^ 4 * (s * g ^ 2 - 2 * s * g - s - 2 * g - 1)
  | 8 => -g ^ 4 * (2 * s ^ 2 * g ^ 6 + 6 * s ^ 2 * g ^ 5 + 3 * s ^ 2 * g ^ 4 - 8 * s ^ 2 * g ^ 3 -
      12 * s ^ 2 * g ^ 2 - 6 * s ^ 2 * g - s ^ 2 - 4 * g ^ 4 + 4 * g ^ 3 + 11 * g ^ 2 + 6 * g + 1)
  | 9 => -g ^ 2 * (4 * s ^ 3 * g ^ 8 + 10 * s ^ 3 * g ^ 7 + s ^ 3 * g ^ 6 - 12 * s ^ 3 * g ^ 5 + 3
      * s ^ 3 * g ^ 4 + 26 * s ^ 3 * g ^ 3 + 23 * s ^ 3 * g ^ 2 + 8 * s ^ 3 * g + s ^ 3 + 4 * s ^ 2
      * g ^ 7 + 2 * s ^ 2 * g ^ 6 - 8 * s ^ 2 * g ^ 5 + 4 * s ^ 2 * g ^ 4 + 26 * s ^ 2 * g ^ 3 + 23
      * s ^ 2 * g ^ 2 + 8 * s ^ 2 * g + s ^ 2 - 8 * s * g ^ 6 + 8 * s * g ^ 5 + 6 * s * g ^ 4 - 20
      * s * g ^ 3 - 22 * s * g ^ 2 - 8 * s * g - s + 16 * g ^ 5 + 8 * g ^ 4 - 20 * g ^ 3 - 22 * g ^
      2 - 8 * g - 1)
  | 10 => -g ^ 2 * (4 * s ^ 2 * g ^ 6 + 2 * s ^ 2 * g ^ 5 - 7 * s ^ 2 * g ^ 4 + 10 * s ^ 2 * g ^ 2
      + 6 * s ^ 2 * g + s ^ 2 + 8 * s * g ^ 5 - 12 * s * g ^ 4 + 20 * s * g ^ 2 + 12 * s * g + 2 *
      s - 8 * g ^ 4 + 10 * g ^ 2 + 6 * g + 1)
  | 11 => g ^ 2
  | 12 => g ^ 2
  | 13 => g ^ 6
  | 14 => -g ^ 4
  | 15 => g ^ 6
  | 16 => g ^ 4
  | 17 => -g ^ 4
  | 18 => -g ^ 2 * (s ^ 2 * g ^ 2 + 2 * s ^ 2 * g + s ^ 2 - 2 * s * g ^ 2 + 4 * s * g + 2 * s - g ^
      2 + 2 * g + 1)
  | 19 => g ^ 2
  | 20 => g ^ 4
  | _ => -g ^ 4 * (s * g + s + 1) * (s * g + s + 2 * g + 1)

/-- The denominators of the coefficients of the rows, chart `gt`. -/
noncomputable def i1BDGt (s g : ℝ) : ℕ → ℝ
  | 1 => 2 * s * (g + 1) ^ 2 * (s + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 2 => 2 * (s + 1) ^ 2 * (2 * g + 1) ^ 2
  | 3 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) ^ 2
  | 4 => 2 * (s + 1) ^ 2 * (2 * g + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) ^ 2
  | 5 => 2 * (s + 1) ^ 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) ^ 2
  | 6 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2 * (2 * g + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) ^ 2
  | 7 => 2 * s * (g + 1) ^ 2 * (s + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) ^ 2
  | 8 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
      ^ 2
  | 9 => 2 * s * (g + 1) ^ 2 * (s + 1) ^ 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g +
      1) ^ 2
  | 10 => 2 * s * (g + 1) ^ 2 * (s + 1) ^ 2 * (2 * g + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
      ^ 2
  | 11 => 2 * s * (g + 1) ^ 2 * (s + 1)
  | 12 => 2 * (s + 1) * (2 * g + 1)
  | 13 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2 * (2 * g + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 14 => 2 * s * (g + 1) ^ 2 * (s + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 15 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2 * (2 * g + 1) * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 16 => 2 * s * (g + 1) ^ 2 * (s + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 17 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 18 => 2 * s * (g + 1) ^ 2 * (s + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1)
  | 19 => 2 * (g + 1) ^ 2 * (s + 1) ^ 2
  | 20 => 2 * (s + 1) ^ 2 * (2 * g + 1) ^ 2
  | _ => 2 * s * (g + 1) ^ 2 * (s + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) ^ 2

/-- Row `i` of the chart `gt`, with the pole `(u + i1BUGt s g j) ^ k` and the words `T`. -/
noncomputable def i1BRowGt (s g u : ℝ) (i j k : ℕ) (T : List I1B1Term) : ℝ :=
  i1BNGt s g i / i1BDGt s g i / (u + i1BUGt s g j) ^ k *
    i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt T u s g

/-- Side B after `t` in the chart `gt`, without the factor `u * p * q`. -/
noncomputable def i1B1Gt (s g u : ℝ) : ℝ :=
  i1BRowGt s g u 1 0 1 i1BGt1 + i1BRowGt s g u 2 14 1 i1BGt2 + i1BRowGt s g u 3 3 1 i1BGt3 +
    i1BRowGt s g u 4 3 1 i1BGt4 + i1BRowGt s g u 5 3 1 i1BGt5 + i1BRowGt s g u 6 3 1 i1BGt6 +
    i1BRowGt s g u 7 3 1 i1BGt7 + i1BRowGt s g u 8 3 1 i1BGt8 + i1BRowGt s g u 9 3 1 i1BGt9 +
    i1BRowGt s g u 10 3 1 i1BGt10 + i1BRowGt s g u 11 3 2 i1BGt11 + i1BRowGt s g u 12 3 2 i1BGt12 +
    i1BRowGt s g u 13 4 1 i1BGt13 + i1BRowGt s g u 14 4 1 i1BGt14 + i1BRowGt s g u 15 5 1 i1BGt15 +
    i1BRowGt s g u 16 5 1 i1BGt16 + i1BRowGt s g u 17 5 1 i1BGt17 + i1BRowGt s g u 18 5 1 i1BGt18 +
    i1BRowGt s g u 19 7 1 i1BGt19 + i1BRowGt s g u 20 12 1 i1BGt20 + i1BRowGt s g u 21 13 1 i1BGt21

/-- The numerators of the coefficients of the rows, chart `lt`. -/
noncomputable def i1BNLt (s g : ℝ) : ℕ → ℝ
  | 1 => (g + 1) ^ 4
  | 2 => g ^ 8 * s * (g + 1) ^ 2
  | 3 => g ^ 6 * s * (g + 1) ^ 2 * (2 * g ^ 2 - 2 * g - 1)
  | 4 => g ^ 6 * (g + 1) ^ 2
  | 5 => -g ^ 4 * (g + 1) ^ 2 * (2 * g ^ 2 - 2 * g - 1)
  | 6 => g ^ 2 * (g + 1) ^ 2 * (2 * s * g ^ 6 - 4 * s * g ^ 5 + 2 * s * g ^ 4 + 4 * s * g ^ 3 + s *
      g ^ 2 + 8 * g ^ 5 - 8 * g ^ 4 - 4 * g ^ 3 + 9 * g ^ 2 + 6 * g + 1)
  | 7 => -g ^ 2 * (g + 1) ^ 4
  | 8 => (g + 1) ^ 2 * (2 * s ^ 2 * g ^ 8 - 4 * s ^ 2 * g ^ 7 + 2 * s ^ 2 * g ^ 6 + 4 * s ^ 2 * g ^
      5 + s ^ 2 * g ^ 4 + 8 * g ^ 6 + 16 * g ^ 5 - 2 * g ^ 4 - 26 * g ^ 3 - 23 * g ^ 2 - 8 * g - 1)
  | 9 => (g + 1) ^ 2 * (2 * s ^ 3 * g ^ 10 - 4 * s ^ 3 * g ^ 9 + 2 * s ^ 3 * g ^ 8 + 4 * s ^ 3 * g
      ^ 7 + s ^ 3 * g ^ 6 + 8 * g ^ 7 + 44 * g ^ 6 + 102 * g ^ 5 + 129 * g ^ 4 + 96 * g ^ 3 + 42 *
      g ^ 2 + 10 * g + 1)
  | 10 => g ^ 4 * s * (g + 1) ^ 2
  | 11 => -g ^ 2 * (g + 1) ^ 2
  | 12 => g ^ 4 * (g + 1) ^ 4
  | 13 => g ^ 4 * (g + 1) ^ 4
  | 14 => -g ^ 4 * (g + 1) ^ 4
  | 15 => -g ^ 2 * (g + 1) ^ 2 * (2 * s * g ^ 3 + s * g ^ 2 - 2 * g ^ 4 - 2 * g ^ 3 + 3 * g ^ 2 + 4
      * g + 1)
  | 16 => g ^ 2 * (g + 1) ^ 4
  | 17 => -(g + 1) ^ 2 * (s ^ 2 * g ^ 4 + 2 * g ^ 4 + 2 * g ^ 3 - 3 * g ^ 2 - 4 * g - 1)
  | 18 => -g ^ 4 * (g + 1) ^ 4
  | 19 => -(g + 1) ^ 4 * (2 * s * g ^ 4 - 2 * s * g ^ 3 - s * g ^ 2 - 2 * g ^ 3 - 5 * g ^ 2 - 4 * g
      - 1)
  | 20 => g ^ 2 * (g + 1) ^ 2
  | _ => -(g + 1) ^ 4 * (s * g ^ 2 + g + 1) * (s * g ^ 2 + 2 * g ^ 2 + 3 * g + 1)

/-- The denominators of the coefficients of the rows, chart `lt`. -/
noncomputable def i1BDLt (s g : ℝ) : ℕ → ℝ
  | 1 => 2 * s * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1)
  | 2 => 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 3 => 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 4 => 2 * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 5 => 2 * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 6 => 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 7 => 2 * s * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 8 => 2 * s * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 9 => 2 * g ^ 2 * s ^ 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g
      + 1) ^ 2
  | 10 => 2 * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1)
  | 11 => 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1)
  | 12 => 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 13 => 2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 14 => 2 * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 15 => 2 * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 16 => 2 * s * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 17 => 2 * s * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 18 => 2 * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 19 => 2 * s * (2 * g + 1) * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | 20 => 2 * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2
  | _ => 2 * g ^ 2 * s ^ 2 * (s * g ^ 2 + 2 * g + 1) * (s * g ^ 2 + g ^ 2 + 2 * g + 1) ^ 2

/-- Row `i` of the chart `lt`, with the pole `(u + i1BULt s g j) ^ k` and the words `T`. -/
noncomputable def i1BRowLt (s g u : ℝ) (i j k : ℕ) (T : List I1B1Term) : ℝ :=
  i1BNLt s g i / i1BDLt s g i / (u + i1BULt s g j) ^ k *
    i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt T u s g

/-- Side B after `t` in the chart `lt`, without the factor `u * p * q`. -/
noncomputable def i1B1Lt (s g u : ℝ) : ℝ :=
  i1BRowLt s g u 1 0 1 i1BLt1 + i1BRowLt s g u 2 3 1 i1BLt2 + i1BRowLt s g u 3 3 1 i1BLt3 +
    i1BRowLt s g u 4 3 1 i1BLt4 + i1BRowLt s g u 5 3 1 i1BLt5 + i1BRowLt s g u 6 3 1 i1BLt6 +
    i1BRowLt s g u 7 3 1 i1BLt7 + i1BRowLt s g u 8 3 1 i1BLt8 + i1BRowLt s g u 9 3 1 i1BLt9 +
    i1BRowLt s g u 10 3 2 i1BLt10 + i1BRowLt s g u 11 3 2 i1BLt11 + i1BRowLt s g u 12 14 1 i1BLt12
    + i1BRowLt s g u 13 5 1 i1BLt13 + i1BRowLt s g u 14 8 1 i1BLt14 + i1BRowLt s g u 15 8 1 i1BLt15
    + i1BRowLt s g u 16 8 1 i1BLt16 + i1BRowLt s g u 17 8 1 i1BLt17 + i1BRowLt s g u 18 9 1 i1BLt18
    + i1BRowLt s g u 19 9 1 i1BLt19 + i1BRowLt s g u 20 10 1 i1BLt20 + i1BRowLt s g u 21 12 1
    i1BLt21

/-- **The table `WB1`.** -/
noncomputable def i1TabWB1 (p q u : ℝ) : ℝ :=
  if q < p then u * p * q * i1B1Gt q (i1WB2Par ((1 + p) / (1 + q))) u
  else u * p * q * i1B1Lt (p * ((1 + q) / (1 + p))) (i1WB2Par ((1 + q) / (1 + p))) u

end QED.ThreeLoopE

end
