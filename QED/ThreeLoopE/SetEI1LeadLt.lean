/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Cert
public import QED.Polylog.HPLCertTab
public import QED.ThreeLoopE.SetEI1FinWB3

/-!
# The power-divergent terms of `WB3lt` at `g = ∞` vanish

Three combinations of values at `1`, one for each power of the logarithm. They vanish as numbers,
not as words. Generated certificates, checked by the kernel with `QED.Polylog.HPL4.Cert4.check`.

## Main results

* `QED.ThreeLoopE.i1BLeadLt0_eq_zero`, `i1BLeadLt1_eq_zero`, `i1BLeadLt2_eq_zero`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- Chart `lt`, `log ^ 0`: the words with the constant `1` of weight 5, without denominators. -/
def i1BLeadLt0K0W5 : List (ℤ × List Letter4) := [
  (-17, [.zero, .zero, .zero, .zero, .one]), (88, [.zero, .zero, .zero, .zero, .qb]),
  (17, [.zero, .zero, .zero, .zero, .negOne]), (1, [.zero, .zero, .zero, .one, .one]),
  (12, [.zero, .zero, .zero, .one, .qb]), (19, [.zero, .zero, .zero, .one, .negOne]),
  (12, [.zero, .zero, .zero, .qb, .one]), (-12, [.zero, .zero, .zero, .qb, .negOne]),
  (19, [.zero, .zero, .zero, .negOne, .one]), (-12, [.zero, .zero, .zero, .negOne, .qb]),
  (-49, [.zero, .zero, .zero, .negOne, .negOne]), (8, [.zero, .zero, .one, .zero, .one]),
  (-24, [.zero, .zero, .one, .zero, .qb]), (-7, [.zero, .zero, .one, .zero, .negOne]),
  (12, [.zero, .zero, .one, .one, .one]), (4, [.zero, .zero, .one, .one, .qb]),
  (-15, [.zero, .zero, .one, .one, .negOne]), (-8, [.zero, .zero, .one, .negOne, .one]),
  (68, [.zero, .zero, .one, .negOne, .qb]), (-10, [.zero, .zero, .one, .negOne, .negOne]),
  (-64, [.zero, .zero, .qb, .zero, .qb]), (-32, [.zero, .zero, .qb, .one, .one]),
  (-64, [.zero, .zero, .qb, .one, .qb]), (32, [.zero, .zero, .qb, .one, .negOne]),
  (32, [.zero, .zero, .qb, .negOne, .one]), (64, [.zero, .zero, .qb, .negOne, .qb]),
  (-32, [.zero, .zero, .qb, .negOne, .negOne]), (18, [.zero, .zero, .negOne, .zero, .one]),
  (24, [.zero, .zero, .negOne, .zero, .qb]), (-17, [.zero, .zero, .negOne, .zero, .negOne]),
  (3, [.zero, .zero, .negOne, .one, .one]), (68, [.zero, .zero, .negOne, .one, .qb]),
  (1, [.zero, .zero, .negOne, .one, .negOne]), (8, [.zero, .zero, .negOne, .negOne, .one]),
  (4, [.zero, .zero, .negOne, .negOne, .qb]), (-3, [.zero, .zero, .negOne, .negOne, .negOne]),
  (-2, [.zero, .one, .zero, .zero, .one]), (-36, [.zero, .one, .zero, .zero, .qb]),
  (4, [.zero, .one, .zero, .zero, .negOne]), (9, [.zero, .one, .zero, .one, .one]),
  (8, [.zero, .one, .zero, .one, .qb]), (-10, [.zero, .one, .zero, .one, .negOne]),
  (-2, [.zero, .one, .zero, .negOne, .one]), (40, [.zero, .one, .zero, .negOne, .qb]),
  (-9, [.zero, .one, .zero, .negOne, .negOne]), (2, [.zero, .one, .one, .zero, .one]),
  (-4, [.zero, .one, .one, .zero, .qb]), (-8, [.zero, .one, .one, .zero, .negOne]),
  (-6, [.zero, .one, .one, .one, .negOne]), (4, [.zero, .one, .one, .qb, .one]),
  (-4, [.zero, .one, .one, .qb, .negOne]), (-4, [.zero, .one, .one, .negOne, .one]),
  (8, [.zero, .one, .one, .negOne, .qb]), (-4, [.zero, .one, .one, .negOne, .negOne]),
  (-6, [.zero, .one, .negOne, .zero, .one]), (28, [.zero, .one, .negOne, .zero, .qb]),
  (-10, [.zero, .one, .negOne, .one, .one]), (-16, [.zero, .one, .negOne, .one, .qb]),
  (4, [.zero, .one, .negOne, .one, .negOne]), (4, [.zero, .one, .negOne, .qb, .one]),
  (-4, [.zero, .one, .negOne, .qb, .negOne]), (-4, [.zero, .one, .negOne, .negOne, .one]),
  (-8, [.zero, .one, .negOne, .negOne, .qb]), (2, [.zero, .one, .negOne, .negOne, .negOne]),
  (8, [.zero, .qb, .zero, .zero, .one]), (-80, [.zero, .qb, .zero, .zero, .qb]),
  (-8, [.zero, .qb, .zero, .zero, .negOne]), (-12, [.zero, .qb, .zero, .one, .one]),
  (-32, [.zero, .qb, .zero, .one, .qb]), (12, [.zero, .qb, .zero, .one, .negOne]),
  (12, [.zero, .qb, .zero, .negOne, .one]), (32, [.zero, .qb, .zero, .negOne, .qb]),
  (-12, [.zero, .qb, .zero, .negOne, .negOne]), (-16, [.zero, .qb, .one, .zero, .one]),
  (-32, [.zero, .qb, .one, .zero, .qb]), (16, [.zero, .qb, .one, .zero, .negOne]),
  (-4, [.zero, .qb, .one, .one, .one]), (-16, [.zero, .qb, .one, .one, .qb]),
  (4, [.zero, .qb, .one, .one, .negOne]), (-4, [.zero, .qb, .one, .negOne, .one]),
  (-16, [.zero, .qb, .one, .negOne, .qb]), (4, [.zero, .qb, .one, .negOne, .negOne]),
  (16, [.zero, .qb, .negOne, .zero, .one]), (32, [.zero, .qb, .negOne, .zero, .qb]),
  (-16, [.zero, .qb, .negOne, .zero, .negOne]), (-4, [.zero, .qb, .negOne, .one, .one]),
  (-16, [.zero, .qb, .negOne, .one, .qb]), (4, [.zero, .qb, .negOne, .one, .negOne]),
  (-4, [.zero, .qb, .negOne, .negOne, .one]), (-16, [.zero, .qb, .negOne, .negOne, .qb]),
  (4, [.zero, .qb, .negOne, .negOne, .negOne]), (29, [.zero, .negOne, .zero, .zero, .one]),
  (36, [.zero, .negOne, .zero, .zero, .qb]), (-27, [.zero, .negOne, .zero, .zero, .negOne]),
  (3, [.zero, .negOne, .zero, .one, .one]), (40, [.zero, .negOne, .zero, .one, .qb]),
  (-5, [.zero, .negOne, .zero, .one, .negOne]), (3, [.zero, .negOne, .zero, .negOne, .one]),
  (8, [.zero, .negOne, .zero, .negOne, .qb]), (-1, [.zero, .negOne, .zero, .negOne, .negOne]),
  (-2, [.zero, .negOne, .one, .zero, .one]), (28, [.zero, .negOne, .one, .zero, .qb]),
  (4, [.zero, .negOne, .one, .zero, .negOne]), (-4, [.zero, .negOne, .one, .one, .one]),
  (8, [.zero, .negOne, .one, .one, .qb]), (-4, [.zero, .negOne, .one, .one, .negOne]),
  (4, [.zero, .negOne, .one, .qb, .one]), (-4, [.zero, .negOne, .one, .qb, .negOne]),
  (4, [.zero, .negOne, .one, .negOne, .one]), (16, [.zero, .negOne, .one, .negOne, .qb]),
  (-4, [.zero, .negOne, .one, .negOne, .negOne]), (-1, [.zero, .negOne, .negOne, .zero, .one]),
  (-4, [.zero, .negOne, .negOne, .zero, .qb]), (3, [.zero, .negOne, .negOne, .zero, .negOne]),
  (-4, [.zero, .negOne, .negOne, .one, .one]), (-8, [.zero, .negOne, .negOne, .one, .qb]),
  (2, [.zero, .negOne, .negOne, .one, .negOne]), (4, [.zero, .negOne, .negOne, .qb, .one]),
  (-4, [.zero, .negOne, .negOne, .qb, .negOne]), (25, [.negOne, .zero, .zero, .zero, .one]),
  (-25, [.negOne, .zero, .zero, .zero, .negOne]), (6, [.negOne, .zero, .zero, .one, .one]),
  (-5, [.negOne, .zero, .zero, .one, .negOne]), (-5, [.negOne, .zero, .zero, .negOne, .one]),
  (4, [.negOne, .zero, .one, .zero, .one]), (-6, [.negOne, .zero, .one, .zero, .negOne]),
  (-4, [.negOne, .zero, .one, .one, .negOne]), (-4, [.negOne, .zero, .one, .negOne, .one]),
  (-3, [.negOne, .zero, .negOne, .zero, .one]), (1, [.negOne, .zero, .negOne, .zero, .negOne]),
  (-4, [.negOne, .zero, .negOne, .one, .one]), (3, [.negOne, .negOne, .zero, .zero, .one]),
  (-3, [.negOne, .negOne, .zero, .zero, .negOne]),
  (-2, [.negOne, .negOne, .zero, .one, .negOne]), (-2, [.negOne, .negOne, .zero, .negOne, .one])]

/-- Rows of the certificate of `i1BLeadLt0K0W5`, part 0. -/
def i1BLeadLt0K0W5Rows0 : List Entry4 := [
  ⟨-2379456, .mob [.negOne, .negOne, .qb, .negOne, .negOne], []⟩,
  ⟨1669, .sq [.zero, .zero, .zero, .zero, .negOne], []⟩,
  ⟨-4997728, .mob [.negOne, .negOne, .negOne, .negOne, .qb], []⟩,
  ⟨-1196112, .mob [.negOne, .negOne, .negOne, .qb, .negOne], []⟩,
  ⟨662434, .sq [.zero, .zero, .zero, .one, .negOne], []⟩,
  ⟨661912, .sq [.zero, .zero, .zero, .negOne, .one], []⟩,
  ⟨298446, .sq [.zero, .zero, .one, .zero, .negOne], []⟩,
  ⟨362884, .sq [.zero, .zero, .negOne, .zero, .one], []⟩,
  ⟨102163, .sq [.zero, .one, .zero, .zero, .negOne], []⟩,
  ⟨167241, .sq [.zero, .negOne, .zero, .zero, .one], []⟩,
  ⟨74513, .sq [.negOne, .zero, .zero, .zero, .one], []⟩,
  ⟨-2991248, .mob [.zero, .negOne, .negOne, .negOne, .qb], []⟩,
  ⟨1297200, .mob [.zero, .negOne, .negOne, .qb, .negOne], []⟩,
  ⟨4100848, .mob [.zero, .negOne, .qb, .negOne, .negOne], []⟩,
  ⟨8282768, .mob [.zero, .qb, .negOne, .negOne, .negOne], []⟩,
  ⟨5313136, .mob [.negOne, .zero, .negOne, .negOne, .qb], []⟩,
  ⟨2970400, .mob [.negOne, .zero, .negOne, .qb, .negOne], []⟩,
  ⟨-3775680, .mob [.negOne, .zero, .qb, .negOne, .negOne], []⟩,
  ⟨50304, .mob [.negOne, .one, .negOne, .negOne, .qb], []⟩,
  ⟨10865952, .mob [.negOne, .one, .negOne, .qb, .negOne], []⟩,
  ⟨-3983264, .mob [.negOne, .one, .qb, .negOne, .negOne], []⟩,
  ⟨5258688, .mob [.negOne, .negOne, .zero, .negOne, .qb], []⟩,
  ⟨1379648, .mob [.negOne, .negOne, .zero, .qb, .negOne], []⟩,
  ⟨670448, .mob [.negOne, .negOne, .one, .negOne, .qb], []⟩,
  ⟨1954224, .mob [.negOne, .negOne, .one, .qb, .negOne], []⟩,
  ⟨3920672, .mob [.negOne, .negOne, .negOne, .zero, .qb], []⟩,
  ⟨678064, .mob [.negOne, .negOne, .negOne, .one, .qb], []⟩,
  ⟨2268992, .mob [.zero, .negOne, .qb, .negOne, .one], []⟩,
  ⟨5405568, .mob [.negOne, .zero, .qb, .one, .negOne], []⟩,
  ⟨185632, .mob [.negOne, .one, .qb, .zero, .negOne], []⟩,
  ⟨603692, .sq [.zero, .zero, .one, .one, .negOne], []⟩,
  ⟨377966, .sq [.zero, .zero, .one, .negOne, .one], []⟩,
  ⟨148772, .sq [.zero, .zero, .negOne, .one, .one], []⟩,
  ⟨970808, .sq [.zero, .one, .zero, .one, .negOne], []⟩,
  ⟨1054441, .sq [.zero, .one, .zero, .negOne, .one], []⟩,
  ⟨-554488, .sq [.zero, .one, .one, .zero, .negOne], []⟩,
  ⟨1553689, .sq [.zero, .one, .negOne, .zero, .one], []⟩,
  ⟨594360, .sq [.zero, .negOne, .zero, .one, .one], []⟩,
  ⟨1242282, .sq [.zero, .negOne, .one, .zero, .one], []⟩,
  ⟨1039616, .sq [.negOne, .zero, .zero, .one, .one], []⟩,
  ⟨1188546, .sq [.negOne, .zero, .one, .zero, .one], []⟩,
  ⟨-393024, .sq [.negOne, .one, .zero, .zero, .one], []⟩,
  ⟨12378368, .mob [.zero, .zero, .negOne, .negOne, .qb], []⟩,
  ⟨7994944, .mob [.zero, .zero, .negOne, .qb, .negOne], []⟩,
  ⟨3365168, .mob [.zero, .zero, .qb, .negOne, .negOne], []⟩,
  ⟨16051776, .mob [.zero, .one, .negOne, .negOne, .qb], []⟩,
  ⟨11591840, .mob [.zero, .one, .negOne, .qb, .negOne], []⟩,
  ⟨8842768, .mob [.zero, .one, .qb, .negOne, .negOne], []⟩,
  ⟨11445040, .mob [.zero, .negOne, .zero, .negOne, .qb], []⟩,
  ⟨10776848, .mob [.zero, .negOne, .zero, .qb, .negOne], []⟩,
  ⟨7770256, .mob [.zero, .negOne, .one, .negOne, .qb], []⟩,
  ⟨4387216, .mob [.zero, .negOne, .one, .qb, .negOne], []⟩,
  ⟨-813152, .mob [.zero, .negOne, .negOne, .zero, .qb], []⟩,
  ⟨8529792, .mob [.zero, .negOne, .negOne, .one, .qb], []⟩,
  ⟨6920896, .mob [.zero, .negOne, .negOne, .qb, .one], []⟩,
  ⟨8554960, .mob [.zero, .negOne, .qb, .zero, .negOne], []⟩,
  ⟨1572304, .mob [.zero, .negOne, .qb, .one, .negOne], []⟩,
  ⟨5055904, .mob [.zero, .qb, .zero, .negOne, .negOne], []⟩,
  ⟨4289408, .mob [.zero, .qb, .one, .negOne, .negOne], []⟩,
  ⟨1583504, .mob [.zero, .qb, .negOne, .zero, .negOne], []⟩,
  ⟨1095888, .mob [.zero, .qb, .negOne, .one, .negOne], []⟩,
  ⟨13033632, .mob [.negOne, .zero, .zero, .negOne, .qb], []⟩,
  ⟨13000224, .mob [.negOne, .zero, .zero, .qb, .negOne], []⟩,
  ⟨11048480, .mob [.negOne, .zero, .one, .negOne, .qb], []⟩,
  ⟨12006688, .mob [.negOne, .zero, .one, .qb, .negOne], []⟩,
  ⟨157968, .mob [.negOne, .zero, .negOne, .zero, .qb], []⟩,
  ⟨2057328, .mob [.negOne, .zero, .negOne, .one, .qb], []⟩,
  ⟨13786288, .mob [.negOne, .zero, .qb, .zero, .negOne], []⟩,
  ⟨-1814208, .mob [.negOne, .one, .zero, .negOne, .qb], []⟩,
  ⟨-867200, .mob [.negOne, .one, .zero, .qb, .negOne], []⟩,
  ⟨13282688, .mob [.negOne, .one, .one, .qb, .negOne], []⟩,
  ⟨3825088, .mob [.negOne, .one, .negOne, .zero, .qb], []⟩,
  ⟨-98752, .mob [.negOne, .negOne, .zero, .zero, .qb], []⟩,
  ⟨3161856, .mob [.negOne, .negOne, .zero, .one, .qb], []⟩,
  ⟨2667488, .mob [.negOne, .negOne, .one, .zero, .qb], []⟩,
  ⟨-1192208, .sq [.negOne], [.zero, .zero, .zero, .one]⟩,
  ⟨-3937696, .sq [.negOne], [.zero, .zero, .one, .one]⟩,
  ⟨7198352, .sq [.negOne], [.zero, .zero, .one, .negOne]⟩,
  ⟨6939664, .sq [.negOne], [.zero, .zero, .negOne, .one]⟩,
  ⟨-5201920, .sq [.negOne], [.zero, .one, .zero, .one]⟩,
  ⟨5524520, .sq [.negOne], [.zero, .one, .zero, .negOne]⟩,
  ⟨-3942496, .sq [.negOne], [.zero, .one, .one, .one]⟩,
  ⟨6274608, .sq [.negOne], [.zero, .one, .one, .negOne]⟩,
  ⟨5967248, .sq [.negOne], [.zero, .one, .negOne, .one]⟩,
  ⟨4388848, .sq [.negOne], [.zero, .one, .negOne, .negOne]⟩,
  ⟨9011224, .sq [.negOne], [.zero, .negOne, .zero, .one]⟩,
  ⟨432416, .sq [.negOne], [.zero, .negOne, .one, .one]⟩,
  ⟨-1383392, .sq [.negOne], [.zero, .negOne, .one, .negOne]⟩,
  ⟨-156048, .sq [.negOne], [.zero, .negOne, .negOne, .one]⟩,
  ⟨350448, .sq [.negOne], [.negOne, .zero, .zero, .one]⟩,
  ⟨5917904, .sq [.negOne], [.negOne, .zero, .zero, .negOne]⟩,
  ⟨-3256512, .sq [.negOne], [.negOne, .zero, .one, .one]⟩,
  ⟨4035344, .sq [.negOne], [.negOne, .zero, .one, .negOne]⟩,
  ⟨-3332592, .sq [.negOne], [.negOne, .one, .zero, .one]⟩,
  ⟨-2426160, .sq [.negOne], [.negOne, .one, .zero, .negOne]⟩,
  ⟨207600, .sq [.zero, .negOne], [.zero, .zero, .one]⟩,
  ⟨-447484, .sq [.zero, .zero, .negOne], [.zero, .one]⟩,
  ⟨-1044, .sq [.zero, .zero, .zero, .negOne], [.negOne]⟩,
  ⟨-142928, .mob [.negOne, .qb, .negOne], [.zero, .negOne]⟩,
  ⟨304912, .sq [.zero, .negOne], [.zero, .one, .one]⟩,
  ⟨-1935536, .sq [.zero, .negOne], [.zero, .one, .negOne]⟩,
  ⟨-2070536, .sq [.zero, .negOne], [.zero, .negOne, .one]⟩,
  ⟨1971248, .sq [.zero, .one, .one, .one, .negOne], []⟩,
  ⟨1380408, .sq [.zero, .one, .one, .negOne, .one], []⟩,
  ⟨724648, .sq [.zero, .one, .negOne, .one, .one], []⟩,
  ⟨3544, .sq [.zero, .negOne, .one, .one, .one], []⟩,
  ⟨-723048, .sq [.negOne, .one, .zero, .one, .one], []⟩,
  ⟨-67288, .sq [.negOne, .one, .one, .zero, .one], []⟩,
  ⟨-240984, .sq [.zero, .negOne], [.negOne, .zero, .one]⟩,
  ⟨-408752, .sq [.zero, .negOne], [.negOne, .zero, .negOne]⟩,
  ⟨-11796000, .mob [.zero, .zero, .zero, .negOne, .qb], []⟩,
  ⟨-11763072, .mob [.zero, .zero, .zero, .qb, .negOne], []⟩,
  ⟨-7532128, .mob [.zero, .zero, .one, .negOne, .qb], []⟩,
  ⟨-5265184, .mob [.zero, .zero, .one, .qb, .negOne], []⟩,
  ⟨-3934912, .mob [.zero, .zero, .negOne, .zero, .qb], []⟩,
  ⟨-8587104, .mob [.zero, .zero, .negOne, .one, .qb], []⟩,
  ⟨-5261088, .mob [.zero, .zero, .negOne, .qb, .one], []⟩,
  ⟨-7563360, .mob [.zero, .zero, .qb, .zero, .negOne], []⟩,
  ⟨-1799280, .mob [.zero, .zero, .qb, .one, .negOne], []⟩,
  ⟨-2848112, .mob [.zero, .zero, .qb, .negOne, .one], []⟩,
  ⟨-4525888, .mob [.zero, .one, .zero, .negOne, .qb], []⟩,
  ⟨-5298080, .mob [.zero, .one, .zero, .qb, .negOne], []⟩,
  ⟨4009312, .mob [.zero, .one, .one, .negOne, .qb], []⟩,
  ⟨-1710112, .mob [.zero, .one, .one, .qb, .negOne], []⟩,
  ⟨-2691072, .mob [.zero, .one, .negOne, .zero, .qb], []⟩,
  ⟨3905536, .mob [.zero, .one, .negOne, .one, .qb], []⟩,
  ⟨4056352, .mob [.zero, .one, .negOne, .qb, .one], []⟩,
  ⟨-4162896, .mob [.zero, .one, .qb, .zero, .negOne], []⟩,
  ⟨-1037888, .mob [.zero, .one, .qb, .one, .negOne], []⟩,
  ⟨561008, .mob [.zero, .one, .qb, .negOne, .one], []⟩,
  ⟨-14112, .mob [.zero, .negOne, .zero, .zero, .qb], []⟩,
  ⟨511584, .mob [.zero, .negOne, .zero, .one, .qb], []⟩,
  ⟨-2688672, .mob [.zero, .negOne, .one, .zero, .qb], []⟩,
  ⟨-511232, .mob [.zero, .negOne, .one, .one, .qb], []⟩,
  ⟨-3789504, .mob [.zero, .qb, .zero, .zero, .negOne], []⟩,
  ⟨1057376, .mob [.zero, .qb, .zero, .one, .negOne], []⟩,
  ⟨13152, .mob [.zero, .qb, .one, .zero, .negOne], []⟩,
  ⟨-234112, .mob [.zero, .qb, .one, .one, .negOne], []⟩,
  ⟨-16704, .mob [.negOne, .zero, .zero, .zero, .qb], []⟩,
  ⟨295520, .mob [.negOne, .zero, .one, .zero, .qb], []⟩,
  ⟨542400, .mob [.negOne, .one, .zero, .zero, .qb], []⟩,
  ⟨6166528, .mob [.negOne, .one, .one, .zero, .qb], []⟩,
  ⟨67460, .sq [.zero, .zero, .one, .negOne], [.negOne]⟩,
  ⟨70244, .sq [.zero, .zero, .negOne, .one], [.negOne]⟩,
  ⟨89632, .sq [.zero, .one, .zero, .negOne], [.negOne]⟩,
  ⟨1541632, .sq [.zero, .negOne], [.negOne, .one, .one]⟩,
  ⟨956272, .sq [.zero, .negOne], [.negOne, .one, .negOne]⟩,
  ⟨666872, .sq [.zero, .negOne], [.negOne, .negOne, .one]⟩,
  ⟨616296, .sq [.zero, .negOne], [.negOne, .negOne, .negOne]⟩,
  ⟨67800, .sq [.zero, .zero, .negOne], [.negOne, .one]⟩,
  ⟨-12344, .sq [.zero, .zero, .negOne], [.negOne, .negOne]⟩,
  ⟨210468, .sq [.zero, .one, .negOne], [.zero, .one]⟩,
  ⟨-101368, .sq [.zero, .negOne, .one], [.zero, .one]⟩,
  ⟨-3320672, .sq [.negOne, .one], [.negOne, .one, .one]⟩,
  ⟨-2606360, .sq [.negOne, .one], [.negOne, .one, .negOne]⟩,
  ⟨-444896, .sq [.negOne, .one], [.negOne, .negOne, .one]⟩,
  ⟨-460072, .sq [.negOne, .one], [.negOne, .negOne, .negOne]⟩,
  ⟨2613584, .sq [.negOne, .one], [.zero, .one, .one]⟩,
  ⟨-96096, .sq [.negOne, .one], [.zero, .one, .negOne]⟩,
  ⟨-162704, .sq [.zero, .one, .one, .negOne], [.negOne]⟩,
  ⟨111592, .sq [.zero, .negOne, .one, .one], [.negOne]⟩,
  ⟨162008, .sq [.negOne, .zero, .one, .one], [.negOne]⟩,
  ⟨-1947920, .mob [.zero, .zero, .qb, .one, .one], []⟩,
  ⟨1714960, .mob [.zero, .one, .qb, .zero, .one], []⟩,
  ⟨4176, .sq [.negOne, .one, .one, .one, .one], []⟩,
  ⟨124664, .sq [.zero, .one, .negOne], [.negOne, .one]⟩,
  ⟨-372136, .sq [.zero, .one, .negOne], [.negOne, .negOne]⟩,
  ⟨-12944, .sq [.zero, .negOne, .one], [.negOne, .one]⟩,
  ⟨-260464, .sq [.zero, .negOne, .one], [.negOne, .negOne]⟩,
  ⟨8352, .mob [.zero, .zero, .zero, .zero, .qb], []⟩,
  ⟨-1226528, .mob [.zero, .zero, .zero, .one, .qb], []⟩,
  ⟨-1210304, .mob [.zero, .zero, .zero, .qb, .one], []⟩,
  ⟨-672704, .mob [.zero, .zero, .one, .zero, .qb], []⟩,
  ⟨2500288, .mob [.zero, .zero, .one, .one, .qb], []⟩,
  ⟨-254560, .mob [.zero, .zero, .qb, .zero, .one], []⟩,
  ⟨-271200, .mob [.zero, .one, .zero, .zero, .qb], []⟩,
  ⟨229792, .mob [.zero, .one, .zero, .one, .qb], []⟩,
  ⟨-3325312, .mob [.zero, .one, .one, .zero, .qb], []⟩,
  ⟨176, .sq [.zero, .zero, .zero, .negOne, .negOne], []⟩,
  ⟨-912, .sq [.zero, .zero, .negOne, .zero, .negOne], []⟩,
  ⟨-1280, .sq [.zero, .negOne, .zero, .zero, .negOne], []⟩,
  ⟨-509440, .mob [.negOne, .negOne, .negOne, .qa, .qa], []⟩,
  ⟨-1096960, .mob [.negOne, .negOne, .qa, .negOne, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .negOne, .qa, .qa, .negOne], []⟩,
  ⟨-1720960, .mob [.negOne, .qa, .negOne, .negOne, .qa], []⟩,
  ⟨-210680, .sq [.zero, .zero, .one, .negOne, .negOne], []⟩,
  ⟨-120976, .sq [.zero, .zero, .negOne, .one, .negOne], []⟩,
  ⟨-26760, .sq [.zero, .zero, .negOne, .negOne, .one], []⟩,
  ⟨-165472, .sq [.zero, .one, .zero, .negOne, .negOne], []⟩,
  ⟨-119785, .sq [.zero, .one, .negOne, .zero, .negOne], []⟩,
  ⟨-135209, .sq [.zero, .negOne, .zero, .one, .negOne], []⟩,
  ⟨-176705, .sq [.zero, .negOne, .zero, .negOne, .one], []⟩,
  ⟨13879, .sq [.zero, .negOne, .one, .zero, .negOne], []⟩,
  ⟨-252712, .sq [.zero, .negOne, .negOne, .zero, .one], []⟩,
  ⟨-179602, .sq [.negOne, .zero, .zero, .one, .negOne], []⟩,
  ⟨-180298, .sq [.negOne, .zero, .zero, .negOne, .one], []⟩,
  ⟨13431, .sq [.negOne, .zero, .one, .zero, .negOne], []⟩,
  ⟨-253649, .sq [.negOne, .zero, .negOne, .zero, .one], []⟩,
  ⟨176480, .sq [.negOne, .one, .zero, .zero, .negOne], []⟩,
  ⟨-180232, .sq [.negOne, .negOne, .zero, .zero, .one], []⟩]

/-- Rows of the certificate of `i1BLeadLt0K0W5`, part 1. -/
def i1BLeadLt0K0W5Rows1 : List Entry4 := [
  ⟨-2602176, .mob [.zero, .negOne, .negOne, .qa, .qa], []⟩,
  ⟨-1174208, .mob [.zero, .negOne, .qa, .negOne, .qa], []⟩,
  ⟨976512, .mob [.zero, .negOne, .qa, .qa, .negOne], []⟩,
  ⟨224064, .mob [.zero, .qa, .negOne, .negOne, .qa], []⟩,
  ⟨-7088256, .mob [.zero, .qa, .negOne, .qa, .one], []⟩,
  ⟨5740544, .mob [.zero, .qa, .qa, .negOne, .negOne], []⟩,
  ⟨-2878144, .mob [.negOne, .zero, .negOne, .qa, .qa], []⟩,
  ⟨-1995744, .mob [.negOne, .zero, .qa, .negOne, .qa], []⟩,
  ⟨-899584, .mob [.negOne, .zero, .qa, .qa, .negOne], []⟩,
  ⟨5795328, .mob [.negOne, .one, .negOne, .qa, .qa], []⟩,
  ⟨5362688, .mob [.negOne, .one, .qa, .negOne, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .one, .qa, .qa, .negOne], []⟩,
  ⟨-2912448, .mob [.negOne, .negOne, .zero, .qa, .qa], []⟩,
  ⟨-601088, .mob [.negOne, .negOne, .one, .qa, .qa], []⟩,
  ⟨-2043744, .mob [.negOne, .negOne, .qa, .zero, .qa], []⟩,
  ⟨-755968, .mob [.negOne, .negOne, .qa, .one, .qa], []⟩,
  ⟨-971456, .mob [.negOne, .qa, .zero, .negOne, .qa], []⟩,
  ⟨147840, .mob [.negOne, .qa, .zero, .qa, .negOne], []⟩,
  ⟨5360768, .mob [.negOne, .qa, .one, .negOne, .qa], []⟩,
  ⟨-809600, .mob [.negOne, .qa, .negOne, .zero, .qa], []⟩,
  ⟨-1314304, .mob [.negOne, .qa, .negOne, .one, .qa], []⟩,
  ⟨-6874272, .mob [.qa, .zero, .negOne, .one, .qa], []⟩,
  ⟨-292800, .mob [.qa, .one, .negOne, .zero, .qa], []⟩,
  ⟨55520, .mob [.qa, .negOne, .zero, .negOne, .qa], []⟩,
  ⟨7566272, .mob [.negOne, .negOne, .negOne, .qb, .qb], []⟩,
  ⟨4533088, .mob [.negOne, .negOne, .qb, .negOne, .qb], []⟩,
  ⟨1245952, .mob [.negOne, .negOne, .qb, .qb, .negOne], []⟩,
  ⟨3605600, .mob [.negOne, .qb, .negOne, .negOne, .qb], []⟩,
  ⟨301376, .sq [.zero, .one, .one, .negOne, .negOne], []⟩,
  ⟨137536, .sq [.zero, .one, .negOne, .one, .negOne], []⟩,
  ⟨-27008, .sq [.zero, .one, .negOne, .negOne, .one], []⟩,
  ⟨-1024, .sq [.zero, .negOne, .one, .one, .negOne], []⟩,
  ⟨-133792, .sq [.zero, .negOne, .one, .negOne, .one], []⟩,
  ⟨-242112, .sq [.zero, .negOne, .negOne, .one, .one], []⟩,
  ⟨-135168, .sq [.negOne, .zero, .one, .negOne, .one], []⟩,
  ⟨-220480, .sq [.negOne, .zero, .negOne, .one, .one], []⟩,
  ⟨-9888, .sq [.negOne, .one, .zero, .one, .negOne], []⟩,
  ⟨6160, .sq [.negOne, .one, .zero, .negOne, .one], []⟩,
  ⟨-27776, .sq [.negOne, .one, .one, .zero, .negOne], []⟩,
  ⟨29424, .sq [.negOne, .one, .negOne, .zero, .one], []⟩,
  ⟨-196480, .sq [.negOne, .negOne, .zero, .one, .one], []⟩,
  ⟨59680, .sq [.negOne, .negOne, .one, .zero, .one], []⟩,
  ⟨-4119168, .mob [.zero, .zero, .negOne, .qa, .qa], []⟩,
  ⟨-948352, .mob [.zero, .zero, .qa, .negOne, .qa], []⟩,
  ⟨2369920, .mob [.zero, .zero, .qa, .qa, .negOne], []⟩,
  ⟨-6194560, .mob [.zero, .one, .negOne, .qa, .qa], []⟩,
  ⟨-5745024, .mob [.zero, .one, .qa, .negOne, .qa], []⟩,
  ⟨-2437440, .mob [.zero, .one, .qa, .qa, .negOne], []⟩,
  ⟨-2338432, .mob [.zero, .negOne, .zero, .qa, .qa], []⟩,
  ⟨-5908992, .mob [.zero, .negOne, .one, .qa, .qa], []⟩,
  ⟨60256, .mob [.zero, .negOne, .qa, .zero, .qa], []⟩,
  ⟨-6191584, .mob [.zero, .negOne, .qa, .one, .qa], []⟩,
  ⟨-5684352, .mob [.zero, .negOne, .qa, .qa, .one], []⟩,
  ⟨-593856, .mob [.zero, .qa, .zero, .negOne, .qa], []⟩,
  ⟨746368, .mob [.zero, .qa, .zero, .qa, .negOne], []⟩,
  ⟨-6216992, .mob [.zero, .qa, .one, .negOne, .qa], []⟩,
  ⟨892160, .mob [.zero, .qa, .one, .qa, .negOne], []⟩,
  ⟨1013536, .mob [.zero, .qa, .negOne, .zero, .qa], []⟩,
  ⟨-4714176, .mob [.zero, .qa, .negOne, .one, .qa], []⟩,
  ⟨-5684736, .mob [.zero, .qa, .qa, .zero, .negOne], []⟩,
  ⟨-335360, .mob [.zero, .qa, .qa, .one, .negOne], []⟩,
  ⟨-346112, .mob [.negOne, .zero, .zero, .qa, .qa], []⟩,
  ⟨109824, .mob [.negOne, .zero, .one, .qa, .qa], []⟩,
  ⟨-330624, .mob [.negOne, .zero, .qa, .zero, .qa], []⟩,
  ⟨-51968, .mob [.negOne, .zero, .qa, .one, .qa], []⟩,
  ⟨33792, .mob [.negOne, .one, .zero, .qa, .qa], []⟩,
  ⟨5703680, .mob [.negOne, .one, .one, .qa, .qa], []⟩,
  ⟨-1155072, .mob [.negOne, .one, .qa, .zero, .qa], []⟩,
  ⟨5703680, .mob [.negOne, .one, .qa, .one, .qa], []⟩,
  ⟨-1012544, .mob [.negOne, .qa, .zero, .one, .qa], []⟩,
  ⟨-871296, .mob [.negOne, .qa, .one, .zero, .qa], []⟩,
  ⟨5703680, .mob [.negOne, .qa, .one, .one, .qa], []⟩,
  ⟨32640, .mob [.qa, .zero, .zero, .negOne, .qa], []⟩,
  ⟨-488544, .mob [.qa, .zero, .one, .negOne, .qa], []⟩,
  ⟨-180640, .mob [.qa, .one, .zero, .negOne, .qa], []⟩,
  ⟨830268, .sq [.zero, .zero, .negOne, .negOne], [.negOne]⟩,
  ⟨395912, .sq [.zero, .negOne, .zero, .negOne], [.negOne]⟩,
  ⟨352960, .sq [.negOne, .zero, .zero, .negOne], [.negOne]⟩,
  ⟨1948400, .sq [.negOne], [.negOne, .negOne, .negOne, .qb]⟩,
  ⟨368320, .sq [.negOne], [.negOne, .negOne, .qb, .negOne]⟩,
  ⟨-1425088, .mob [.zero, .negOne, .negOne, .qb, .qb], []⟩,
  ⟨-2609088, .mob [.zero, .negOne, .qb, .negOne, .qb], []⟩,
  ⟨-3158656, .mob [.zero, .negOne, .qb, .qb, .negOne], []⟩,
  ⟨-2928832, .mob [.zero, .qb, .negOne, .negOne, .qb], []⟩,
  ⟨-2597248, .mob [.zero, .qb, .negOne, .qb, .negOne], []⟩,
  ⟨-1747008, .mob [.zero, .qb, .qb, .negOne, .negOne], []⟩,
  ⟨-3503104, .mob [.negOne, .zero, .negOne, .qb, .qb], []⟩,
  ⟨-2240512, .mob [.negOne, .zero, .qb, .negOne, .qb], []⟩,
  ⟨-931200, .mob [.negOne, .zero, .qb, .qb, .negOne], []⟩,
  ⟨-62720, .mob [.negOne, .one, .negOne, .qb, .qb], []⟩,
  ⟨1270272, .mob [.negOne, .one, .qb, .negOne, .qb], []⟩,
  ⟨2518528, .mob [.negOne, .one, .qb, .qb, .negOne], []⟩,
  ⟨-4069504, .mob [.negOne, .negOne, .zero, .qb, .qb], []⟩,
  ⟨663360, .mob [.negOne, .negOne, .one, .qb, .qb], []⟩,
  ⟨-899840, .mob [.negOne, .negOne, .qb, .zero, .qb], []⟩,
  ⟨369568, .mob [.negOne, .negOne, .qb, .one, .qb], []⟩,
  ⟨-696128, .mob [.negOne, .qb, .zero, .negOne, .qb], []⟩,
  ⟨-808896, .mob [.negOne, .qb, .zero, .qb, .negOne], []⟩,
  ⟨366272, .mob [.negOne, .qb, .one, .negOne, .qb], []⟩,
  ⟨-777472, .mob [.negOne, .qb, .negOne, .zero, .qb], []⟩,
  ⟨744160, .mob [.negOne, .qb, .negOne, .one, .qb], []⟩,
  ⟨-1118752, .mob [.qb, .zero, .negOne, .negOne, .qb], []⟩,
  ⟨809728, .mob [.qb, .one, .negOne, .negOne, .qb], []⟩,
  ⟨-767040, .mob [.qb, .negOne, .zero, .negOne, .qb], []⟩,
  ⟨-163536, .sq [.negOne], [.zero, .negOne, .negOne, .qb]⟩,
  ⟨-299856, .sq [.negOne], [.zero, .negOne, .qb, .negOne]⟩,
  ⟨-79056, .sq [.negOne], [.zero, .qb, .negOne, .negOne]⟩,
  ⟨-346880, .sq [.negOne], [.negOne, .zero, .negOne, .qb]⟩,
  ⟨55680, .sq [.negOne], [.negOne, .zero, .qb, .negOne]⟩,
  ⟨-25152, .sq [.negOne], [.negOne, .one, .negOne, .qb]⟩,
  ⟨654432, .sq [.negOne], [.negOne, .one, .qb, .negOne]⟩,
  ⟨-755072, .sq [.negOne], [.negOne, .negOne, .zero, .qb]⟩,
  ⟨146896, .sq [.negOne], [.negOne, .negOne, .one, .qb]⟩,
  ⟨-86912, .mob [.negOne, .qa], [.negOne, .negOne, .qa]⟩,
  ⟨-59088, .st [(1, .evenM)] [(1, .oddM), (3, .oddM)], []⟩,
  ⟨185480, .st [(2, .oddM)] [(3, .oddM)], []⟩,
  ⟨-266872, .sq [.zero, .negOne, .negOne], [.zero, .one]⟩,
  ⟨-4255456, .sq [.negOne], [.zero, .zero, .negOne, .qb]⟩,
  ⟨-4266592, .sq [.negOne], [.zero, .zero, .qb, .negOne]⟩,
  ⟨214048, .sq [.negOne], [.zero, .one, .negOne, .qb]⟩,
  ⟨-1039712, .sq [.negOne], [.zero, .one, .qb, .negOne]⟩,
  ⟨-2608784, .sq [.negOne], [.zero, .negOne, .zero, .qb]⟩,
  ⟨-23088, .sq [.negOne], [.zero, .negOne, .one, .qb]⟩,
  ⟨-428048, .sq [.negOne], [.zero, .negOne, .qb, .one]⟩,
  ⟨-2616528, .sq [.negOne], [.zero, .qb, .zero, .negOne]⟩,
  ⟨-1029952, .sq [.negOne], [.zero, .qb, .one, .negOne]⟩,
  ⟨-941712, .sq [.negOne], [.zero, .qb, .negOne, .one]⟩,
  ⟨-991456, .sq [.negOne], [.negOne, .zero, .one, .qb]⟩,
  ⟨-240736, .sq [.negOne], [.negOne, .zero, .qb, .one]⟩,
  ⟨-13088, .sq [.negOne], [.negOne, .one, .qb, .one]⟩,
  ⟨644160, .sq [.negOne], [.negOne, .qb, .zero, .one]⟩,
  ⟨174208, .sq [.negOne], [.negOne, .qb, .one, .one]⟩,
  ⟨-1441856, .sq [.negOne], [.qb, .zero, .zero, .negOne]⟩,
  ⟨-285760, .sq [.negOne], [.qb, .zero, .one, .negOne]⟩,
  ⟨-48624, .sq [.negOne], [.qb, .zero, .negOne, .one]⟩,
  ⟨245504, .sq [.negOne], [.qb, .one, .zero, .negOne]⟩,
  ⟨200384, .sq [.negOne], [.qb, .one, .one, .negOne]⟩,
  ⟨187296, .sq [.negOne], [.qb, .one, .negOne, .one]⟩,
  ⟨752064, .sq [.negOne], [.qb, .negOne, .zero, .one]⟩,
  ⟨174208, .sq [.negOne], [.qb, .negOne, .one, .one]⟩,
  ⟨-555672, .st [(1, .oddM)] [(4, .oddM)], []⟩,
  ⟨135872, .sq [.negOne, .one, .one, .negOne, .one], []⟩,
  ⟨409280, .sq [.negOne, .one, .negOne, .one, .one], []⟩,
  ⟨816896, .sq [.negOne, .negOne, .one, .one, .one], []⟩,
  ⟨-2938368, .mob [.zero, .zero, .one, .qa, .qa], []⟩,
  ⟨2328128, .mob [.zero, .zero, .qa, .one, .qa], []⟩,
  ⟨7758464, .mob [.zero, .zero, .qa, .qa, .one], []⟩,
  ⟨-4361280, .mob [.zero, .one, .zero, .qa, .qa], []⟩,
  ⟨-5723520, .mob [.zero, .one, .one, .qa, .qa], []⟩,
  ⟨-793600, .mob [.zero, .one, .qa, .zero, .qa], []⟩,
  ⟨-5723520, .mob [.zero, .one, .qa, .one, .qa], []⟩,
  ⟨-3299648, .mob [.zero, .one, .qa, .qa, .one], []⟩,
  ⟨4048416, .mob [.zero, .qa, .zero, .one, .qa], []⟩,
  ⟨6440576, .mob [.zero, .qa, .zero, .qa, .one], []⟩,
  ⟨1211616, .mob [.zero, .qa, .one, .zero, .qa], []⟩,
  ⟨-5710720, .mob [.zero, .qa, .one, .one, .qa], []⟩,
  ⟨5736320, .mob [.qa, .zero, .zero, .one, .qa], []⟩,
  ⟨719664, .mob [.negOne, .qa], [.negOne, .zero, .qa]⟩,
  ⟨-86912, .mob [.negOne, .qa], [.negOne, .one, .qa]⟩,
  ⟨-101168, .st [(1, .evenM)] [(4, .oddP)], []⟩,
  ⟨-643232, .st [(2, .evenM)] [(3, .oddP)], []⟩,
  ⟨73712, .st [(2, .oddP)] [(3, .evenM)], []⟩,
  ⟨358960, .st [(1, .oddM)] [(1, .evenM), (3, .oddM)], []⟩,
  ⟨-557620, .st [(2, .evenM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨163296, .sq [.zero, .one, .negOne, .negOne], [.negOne]⟩,
  ⟨61544, .sq [.zero, .negOne, .one, .negOne], [.negOne]⟩,
  ⟨-44664, .sq [.zero, .negOne, .negOne, .one], [.negOne]⟩,
  ⟨-49664, .sq [.negOne, .one, .zero, .negOne], [.negOne]⟩,
  ⟨-435852, .st [(1, .evenM)] [(2, .oddM), (2, .oddM)], []⟩,
  ⟨196552, .st [(1, .evenM)] [(3, .oddM), (1, .oddM)], []⟩,
  ⟨145024, .sq [.zero, .negOne], [.zero, .negOne, .qb]⟩,
  ⟨-125376, .sq [.zero, .negOne], [.zero, .qb, .negOne]⟩,
  ⟨15520, .sq [.zero, .negOne, .negOne], [.negOne, .one]⟩,
  ⟨-275024, .sq [.zero, .negOne, .negOne], [.negOne, .negOne]⟩,
  ⟨194780, .st [(2, .oddM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨1073840, .mob [.negOne, .qa], [.zero, .negOne, .qa]⟩,
  ⟨744240, .mob [.negOne, .qa], [.zero, .qa, .negOne]⟩,
  ⟨-356480, .st [(1, .oddM)] [(1, .oddM), (3, .evenM)], []⟩,
  ⟨-37240, .st [(1, .oddM)] [(3, .evenM), (1, .oddM)], []⟩,
  ⟨-188232, .st [(2, .evenP)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨190640, .st [(2, .oddP)] [(2, .evenM), (1, .evenM)], []⟩,
  ⟨314172, .st [(1, .oddM)] [(2, .evenM), (2, .oddM)], []⟩,
  ⟨-951616, .mob [.zero, .zero, .negOne, .qb, .qb], []⟩,
  ⟨21696, .mob [.zero, .zero, .qb, .negOne, .qb], []⟩,
  ⟨540864, .mob [.zero, .zero, .qb, .qb, .negOne], []⟩,
  ⟨-19712, .mob [.zero, .one, .negOne, .qb, .qb], []⟩,
  ⟨-1216512, .mob [.zero, .one, .qb, .negOne, .qb], []⟩,
  ⟨-2189568, .mob [.zero, .one, .qb, .qb, .negOne], []⟩,
  ⟨-792768, .mob [.zero, .negOne, .zero, .qb, .qb], []⟩,
  ⟨1462464, .mob [.zero, .negOne, .one, .qb, .qb], []⟩,
  ⟨-340864, .mob [.zero, .negOne, .qb, .zero, .qb], []⟩,
  ⟨461824, .mob [.zero, .negOne, .qb, .one, .qb], []⟩,
  ⟨-901888, .mob [.zero, .qb, .zero, .negOne, .qb], []⟩,
  ⟨-645120, .mob [.zero, .qb, .zero, .qb, .negOne], []⟩,
  ⟨-979648, .mob [.zero, .qb, .one, .negOne, .qb], []⟩,
  ⟨-1449920, .mob [.zero, .qb, .one, .qb, .negOne], []⟩,
  ⟨138624, .mob [.zero, .qb, .negOne, .zero, .qb], []⟩,
  ⟨-244352, .mob [.zero, .qb, .qb, .zero, .negOne], []⟩,
  ⟨-477120, .mob [.zero, .qb, .qb, .one, .negOne], []⟩,
  ⟨1989568, .mob [.negOne, .zero, .zero, .qb, .qb], []⟩]

/-- Rows of the certificate of `i1BLeadLt0K0W5`, part 2. -/
def i1BLeadLt0K0W5Rows2 : List Entry4 := [
  ⟨687232, .mob [.negOne, .zero, .qb, .zero, .qb], []⟩,
  ⟨2430720, .mob [.negOne, .one, .zero, .qb, .qb], []⟩,
  ⟨1153280, .mob [.negOne, .one, .qb, .zero, .qb], []⟩,
  ⟨153856, .mob [.negOne, .qb, .one, .zero, .qb], []⟩,
  ⟨85804, .st [(1, .oddM)] [(2, .oddM), (2, .evenM)], []⟩,
  ⟨203096, .st [(1, .oddM)] [(3, .oddM), (1, .evenM)], []⟩,
  ⟨-235308, .st [(2, .oddM)] [(2, .oddM), (1, .evenM)], []⟩,
  ⟨1854848, .mob [.negOne, .qa], [.zero, .zero, .qa]⟩,
  ⟨333312, .mob [.negOne, .qa], [.zero, .one, .qa]⟩,
  ⟨143872, .sq [.zero, .negOne], [.negOne, .negOne, .qb]⟩,
  ⟨79488, .sq [.zero, .negOne], [.negOne, .qb, .negOne]⟩,
  ⟨21072, .st [(2, .oddP)] [(1, .evenM), (2, .evenM)], []⟩,
  ⟨-391336, .st [(1, .evenM)] [(3, .oddP), (1, .evenM)], []⟩,
  ⟨-511544, .st [(1, .oddM)] [(3, .evenP), (1, .oddM)], []⟩,
  ⟨120608, .st [(1, .evenM), (1, .evenM)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨-4544, .st [(1, .oddM), (1, .oddM)] [(1, .evenM), (2, .evenM)], []⟩,
  ⟨-273792, .sq [.negOne, .one], [.qb, .one, .one]⟩,
  ⟨402176, .sq [.negOne, .one], [.qb, .negOne, .one]⟩,
  ⟨-100192, .sq [.negOne, .one, .one, .negOne], [.negOne]⟩,
  ⟨464, .sq [.negOne, .negOne, .one, .one], [.negOne]⟩,
  ⟨288320, .sq [.zero, .negOne], [.negOne, .one, .qb]⟩,
  ⟨102360, .st [(2, .evenP)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨41192, .st [(1, .oddM)] [(3, .oddP), (1, .oddM)], []⟩,
  ⟨6544, .sq [.negOne, .one, .negOne], [.negOne, .one]⟩,
  ⟨-336772, .st [(2, .evenM)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨-705920, .sq [.zero, .zero, .negOne], [.negOne, .qb]⟩,
  ⟨-12608, .st [(1, .oddM), (1, .oddM)] [(2, .evenM), (1, .evenM)], []⟩,
  ⟨5824, .st [(1, .oddM), (1, .evenM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨1984, .st [(1, .evenM), (1, .oddM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨137792, .sq [.zero, .negOne], [.negOne, .qb, .one]⟩,
  ⟨-310768, .st [(1, .evenM), (1, .oddM)] [(3, .oddM)], []⟩,
  ⟨280228, .st [(2, .oddM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨-1416352, .mob [.zero, .qa], [.zero, .qa, .one]⟩,
  ⟨574176, .st [(1, .evenM), (1, .evenM)] [(3, .oddP)], []⟩,
  ⟨136944, .st [(1, .oddM), (1, .oddM)] [(3, .evenP)], []⟩,
  ⟨-153276, .st [(1, .evenM)] [(2, .oddP), (2, .evenM)], []⟩,
  ⟨-71188, .st [(1, .oddM)] [(2, .evenP), (2, .oddM)], []⟩,
  ⟨97732, .st [(2, .oddP)] [(2, .evenP), (1, .evenM)], []⟩,
  ⟨800, .st [(1, .evenM), (1, .evenM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨17280, .st [(1, .evenM), (1, .oddM)] [(2, .oddM), (1, .evenM)], []⟩,
  ⟨-75200, .st [(1, .oddM), (1, .evenM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨39392, .st [(1, .evenM), (1, .evenM)] [(1, .oddM), (1, .oddM)], [.negOne]⟩,
  ⟨968000, .mob [.zero, .qa], [.qa, .zero, .one]⟩,
  ⟨2123680, .mob [.zero, .qa], [.qa, .zero, .negOne]⟩,
  ⟨165312, .mob [.zero, .qa], [.qa, .one, .negOne]⟩,
  ⟨-1051936, .mob [.zero, .qa], [.qa, .negOne, .one]⟩,
  ⟨133952, .sq [.negOne, .zero, .one], [.qb, .one]⟩,
  ⟨-229396, .st [(2, .oddM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨-95296, .st [(2, .oddM)] [(2, .oddM)], [.negOne]⟩,
  ⟨-19696, .st [(1, .evenM), (1, .oddM)] [(1, .oddM), (1, .evenM)], [.negOne]⟩,
  ⟨198164, .st [(1, .oddM)] [(2, .oddP), (2, .oddM)], []⟩,
  ⟨-57428, .st [(2, .evenP)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨74608, .st [(1, .oddM), (1, .oddM)] [(3, .evenM)], []⟩,
  ⟨-327356, .st [(2, .evenM)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨308604, .st [(2, .oddM)] [(2, .evenP), (1, .oddM)], []⟩,
  ⟨-72628, .st [(2, .oddP)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨-182224, .st [(2, .oddP)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨-195516, .st [(2, .oddM)] [(2, .oddP), (1, .oddM)], []⟩,
  ⟨48384, .st [(1, .evenM)] [(1, .oddM), (2, .oddM)], [.negOne]⟩,
  ⟨-167008, .st [(1, .evenM)] [(1, .oddM), (1, .oddM)], [.negOne, .negOne]⟩,
  ⟨-452816, .st [(1, .oddM), (1, .evenM)] [(3, .oddM)], []⟩,
  ⟨2423872, .mob [.zero, .qa, .qa], [.zero, .one]⟩,
  ⟨-290352, .st [(2, .oddP)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨-712960, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .one, .one]⟩,
  ⟨-718688, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .one, .negOne]⟩,
  ⟨118592, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .negOne, .one]⟩,
  ⟨112864, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .negOne, .negOne]⟩,
  ⟨-32352, .st [(1, .evenM)] [(1, .oddM), (1, .oddM)], [.negOne, .one]⟩,
  ⟨5632, .mob [.zero, .zero, .zero, .qb, .qb], []⟩,
  ⟨748544, .mob [.zero, .zero, .one, .qb, .qb], []⟩,
  ⟨3584, .mob [.zero, .zero, .qb, .zero, .qb], []⟩,
  ⟨1196032, .mob [.zero, .zero, .qb, .one, .qb], []⟩,
  ⟨1202688, .mob [.zero, .zero, .qb, .qb, .one], []⟩,
  ⟨-937472, .mob [.zero, .one, .zero, .qb, .qb], []⟩,
  ⟨2411008, .mob [.zero, .one, .one, .qb, .qb], []⟩,
  ⟨-223744, .mob [.zero, .one, .qb, .zero, .qb], []⟩,
  ⟨1100288, .mob [.zero, .one, .qb, .one, .qb], []⟩,
  ⟨715440, .st [(1, .oddM)] [(1, .oddM)], [.zero, .one, .one]⟩,
  ⟨797072, .st [(1, .oddM)] [(1, .oddM)], [.zero, .one, .negOne]⟩,
  ⟨761376, .st [(1, .oddM)] [(1, .oddM)], [.zero, .negOne, .one]⟩,
  ⟨-37280, .st [(1, .evenM)] [(1, .oddM), (1, .oddM)], [.zero, .one]⟩,
  ⟨-102112, .st [(1, .oddM)] [(1, .evenM), (2, .oddM)], [.negOne]⟩,
  ⟨-66768, .st [(1, .evenM)] [(2, .oddP)], [.zero, .one]⟩,
  ⟨-290664, .st [(1, .evenM)] [(2, .oddP)], [.zero, .negOne]⟩,
  ⟨67328, .st [(1, .oddM)] [(1, .evenM), (1, .oddM)], [.negOne, .negOne]⟩,
  ⟨-27872, .st [(2, .evenM)] [(2, .oddP)], [.negOne]⟩,
  ⟨53504, .st [(1, .evenM), (1, .evenM)] [(2, .oddP)], [.negOne]⟩,
  ⟨68768, .st [(1, .oddM), (1, .oddM)] [(2, .evenP)], [.negOne]⟩,
  ⟨-10624, .st [(2, .evenP)] [(1, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨-77728, .st [(1, .evenM), (1, .oddM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨-512, .st [(1, .oddM), (1, .oddM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨-44032, .st [(2, .evenP)] [(1, .evenM), (1, .evenM), (1, .oddP)], []⟩,
  ⟨-9600, .st [(2, .evenP)] [(1, .oddM), (1, .oddM), (1, .evenP)], []⟩,
  ⟨99184, .st [(1, .evenM), (1, .oddM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨8128, .st [(1, .oddM), (1, .evenM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨-27936, .st [(1, .evenM), (1, .oddM)] [(2, .oddM)], [.negOne]⟩,
  ⟨34848, .st [(1, .oddM)] [(2, .evenM), (1, .oddM)], [.negOne]⟩,
  ⟨281792, .st [(1, .evenM)] [(2, .oddP)], [.negOne, .one]⟩,
  ⟨-5120, .st [(2, .oddP)] [(1, .oddM), (1, .oddM), (1, .evenP)], []⟩,
  ⟨-3584, .st [(2, .oddP)] [(1, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨-64096, .st [(1, .oddM)] [(2, .oddM), (1, .evenM)], [.negOne]⟩,
  ⟨-103248, .st [(1, .oddM)] [(2, .evenP), (1, .oddM)], [.negOne]⟩,
  ⟨-28592, .st [(1, .evenM)] [(2, .oddP), (1, .evenM)], [.negOne]⟩,
  ⟨-71360, .st [(1, .oddM), (1, .oddM)] [(2, .evenM)], [.negOne]⟩,
  ⟨229056, .mob [.qa, .negOne, .qb, .negOne, .qa], []⟩,
  ⟨17184, .sq [.zero, .one, .negOne, .negOne, .negOne], []⟩,
  ⟨18256, .sq [.zero, .negOne, .one, .negOne, .negOne], []⟩,
  ⟨16800, .sq [.zero, .negOne, .negOne, .one, .negOne], []⟩,
  ⟨12816, .sq [.zero, .negOne, .negOne, .negOne, .one], []⟩,
  ⟨78736, .sq [.negOne, .zero, .one, .negOne, .negOne], []⟩,
  ⟨43120, .sq [.negOne, .zero, .negOne, .one, .negOne], []⟩,
  ⟨9040, .sq [.negOne, .zero, .negOne, .negOne, .one], []⟩,
  ⟨3616, .sq [.negOne, .one, .negOne, .zero, .negOne], []⟩,
  ⟨80512, .sq [.negOne, .negOne, .zero, .one, .negOne], []⟩,
  ⟨7568, .sq [.negOne, .negOne, .zero, .negOne, .one], []⟩,
  ⟨4704, .sq [.negOne, .negOne, .one, .zero, .negOne], []⟩,
  ⟨8400, .sq [.negOne, .negOne, .negOne, .zero, .one], []⟩,
  ⟨256000, .mob [.negOne, .negOne, .qa, .qa, .qb], []⟩,
  ⟨256000, .mob [.negOne, .negOne, .qa, .qb, .qa], []⟩,
  ⟨256000, .mob [.negOne, .negOne, .qb, .qa, .qa], []⟩,
  ⟨213504, .mob [.negOne, .qa, .negOne, .qa, .qb], []⟩,
  ⟨213504, .mob [.negOne, .qa, .negOne, .qb, .qa], []⟩,
  ⟨213504, .mob [.negOne, .qa, .qb, .negOne, .qa], []⟩,
  ⟨256000, .mob [.negOne, .qb, .negOne, .qa, .qa], []⟩,
  ⟨213504, .mob [.negOne, .qb, .qa, .negOne, .qa], []⟩,
  ⟨33792, .mob [.qa, .negOne, .qa, .negOne, .qb], []⟩,
  ⟨4096, .mob [.qa, .qa, .negOne, .negOne, .qb], []⟩,
  ⟨-1024, .sq [.negOne, .one, .one, .negOne, .negOne], []⟩,
  ⟨3200, .sq [.negOne, .one, .negOne, .one, .negOne], []⟩,
  ⟨10496, .sq [.negOne, .one, .negOne, .negOne, .one], []⟩,
  ⟨8448, .sq [.negOne, .negOne, .one, .one, .negOne], []⟩,
  ⟨29440, .sq [.negOne, .negOne, .one, .negOne, .one], []⟩,
  ⟨56832, .sq [.negOne, .negOne, .negOne, .one, .one], []⟩,
  ⟨-45312, .mob [.zero, .negOne, .qa, .qa, .qb], []⟩,
  ⟨-45312, .mob [.zero, .negOne, .qa, .qb, .qa], []⟩,
  ⟨-45312, .mob [.zero, .negOne, .qb, .qa, .qa], []⟩,
  ⟨24960, .mob [.zero, .qa, .negOne, .qa, .qb], []⟩,
  ⟨24960, .mob [.zero, .qa, .negOne, .qb, .qa], []⟩,
  ⟨-194816, .mob [.zero, .qa, .qa, .negOne, .qb], []⟩,
  ⟨-202496, .mob [.zero, .qa, .qa, .qb, .negOne], []⟩,
  ⟨14848, .mob [.zero, .qa, .qb, .negOne, .qa], []⟩,
  ⟨-101248, .mob [.zero, .qa, .qb, .qa, .negOne], []⟩,
  ⟨-57856, .mob [.zero, .qb, .negOne, .qa, .qa], []⟩,
  ⟨14848, .mob [.zero, .qb, .qa, .negOne, .qa], []⟩,
  ⟨256000, .mob [.negOne, .one, .qa, .qa, .qb], []⟩,
  ⟨256000, .mob [.negOne, .one, .qa, .qb, .qa], []⟩,
  ⟨256000, .mob [.negOne, .one, .qb, .qa, .qa], []⟩,
  ⟨213504, .mob [.negOne, .qa, .one, .qa, .qb], []⟩,
  ⟨213504, .mob [.negOne, .qa, .one, .qb, .qa], []⟩,
  ⟨2048, .mob [.negOne, .qa, .qb, .zero, .qa], []⟩,
  ⟨213504, .mob [.negOne, .qa, .qb, .one, .qa], []⟩,
  ⟨4096, .mob [.negOne, .qb, .zero, .qa, .qa], []⟩,
  ⟨256000, .mob [.negOne, .qb, .one, .qa, .qa], []⟩,
  ⟨2048, .mob [.negOne, .qb, .qa, .zero, .qa], []⟩,
  ⟨213504, .mob [.negOne, .qb, .qa, .one, .qa], []⟩,
  ⟨180992, .mob [.qa, .zero, .negOne, .qa, .qb], []⟩,
  ⟨180992, .mob [.qa, .zero, .negOne, .qb, .qa], []⟩,
  ⟨238976, .mob [.qa, .zero, .qa, .negOne, .qb], []⟩,
  ⟨93952, .mob [.qa, .zero, .qb, .negOne, .qa], []⟩,
  ⟨127488, .mob [.qa, .one, .negOne, .qa, .qb], []⟩,
  ⟨127488, .mob [.qa, .one, .negOne, .qb, .qa], []⟩,
  ⟨31744, .mob [.qa, .one, .qa, .negOne, .qb], []⟩,
  ⟨292800, .mob [.qa, .one, .qb, .negOne, .qa], []⟩,
  ⟨383360, .mob [.qa, .negOne, .zero, .qa, .qb], []⟩,
  ⟨383360, .mob [.qa, .negOne, .zero, .qb, .qa], []⟩,
  ⟨-27904, .mob [.qa, .negOne, .qa, .zero, .qb], []⟩,
  ⟨69632, .mob [.qa, .negOne, .qa, .one, .qb], []⟩,
  ⟨183808, .mob [.qa, .qa, .zero, .negOne, .qb], []⟩,
  ⟨67584, .mob [.qa, .qa, .one, .negOne, .qb], []⟩,
  ⟨33792, .mob [.qa, .qa, .negOne, .zero, .qb], []⟩,
  ⟨67584, .mob [.qa, .qa, .negOne, .one, .qb], []⟩,
  ⟨-28224, .sq [.zero, .negOne, .negOne, .negOne], [.negOne]⟩,
  ⟨9408, .sq [.negOne, .negOne, .zero, .negOne], [.negOne]⟩,
  ⟨75776, .sq [.negOne], [.negOne, .negOne, .qb, .qb]⟩,
  ⟨-37888, .sq [.negOne], [.negOne, .qb, .negOne, .qb]⟩,
  ⟨75776, .sq [.negOne], [.negOne, .qb, .qb, .negOne]⟩,
  ⟨-33792, .sq [.negOne], [.qb, .negOne, .negOne, .qb]⟩,
  ⟨-73216, .sq [.negOne], [.qb, .negOne, .qb, .negOne]⟩,
  ⟨227328, .mob [.negOne, .qb, .qb, .qb, .negOne], []⟩,
  ⟨-100352, .mob [.qb, .negOne, .qb, .negOne, .qb], []⟩,
  ⟨46848, .sq [.negOne], [.zero, .negOne, .qb, .qb]⟩,
  ⟨60544, .sq [.negOne], [.zero, .qb, .negOne, .qb]⟩,
  ⟨98816, .sq [.negOne], [.zero, .qb, .qb, .negOne]⟩,
  ⟨-37888, .sq [.negOne], [.negOne, .one, .qb, .qb]⟩,
  ⟨-17408, .sq [.negOne], [.negOne, .qb, .zero, .qb]⟩,
  ⟨-37888, .sq [.negOne], [.negOne, .qb, .one, .qb]⟩,
  ⟨-37888, .sq [.negOne], [.negOne, .qb, .qb, .one]⟩,
  ⟨539264, .sq [.negOne], [.qb, .zero, .negOne, .qb]⟩,
  ⟨-44288, .sq [.negOne], [.qb, .zero, .qb, .negOne]⟩,
  ⟨-4096, .sq [.negOne], [.qb, .one, .negOne, .qb]⟩,
  ⟨-37888, .sq [.negOne], [.qb, .negOne, .one, .qb]⟩,
  ⟨-27136, .sq [.negOne], [.qb, .negOne, .qb, .one]⟩,
  ⟨37888, .sq [.negOne], [.qb, .qb, .one, .negOne]⟩,
  ⟨454656, .mob [.negOne, .negOne, .qb, .qb, .qb], []⟩,
  ⟨-101248, .mob [.zero, .qa, .qb, .qa, .one], []⟩,
  ⟨112896, .mob [.qa, .zero, .qb, .one, .qa], []⟩,
  ⟨165312, .mob [.qa, .one, .qb, .zero, .qa], []⟩,
  ⟨128000, .sq [.negOne], [.negOne, .negOne, .qa, .qa]⟩,
  ⟨106752, .sq [.negOne], [.negOne, .qa, .negOne, .qa]⟩,
  ⟨5600, .st [(1, .evenM)] [(1, .oddM), (1, .oddP), (2, .oddM)], []⟩]

/-- Rows of the certificate of `i1BLeadLt0K0W5`, part 3. -/
def i1BLeadLt0K0W5Rows3 : List Entry4 := [
  ⟨9664, .st [(1, .evenM)] [(1, .oddM), (2, .oddP), (1, .oddM)], []⟩,
  ⟨-45312, .mob [.zero, .one, .qa, .qa, .qb], []⟩,
  ⟨-45312, .mob [.zero, .one, .qa, .qb, .qa], []⟩,
  ⟨-45312, .mob [.zero, .one, .qb, .qa, .qa], []⟩,
  ⟨-9472, .mob [.zero, .qa, .zero, .qa, .qb], []⟩,
  ⟨-9472, .mob [.zero, .qa, .zero, .qb, .qa], []⟩,
  ⟨6016, .mob [.zero, .qa, .one, .qa, .qb], []⟩,
  ⟨6016, .mob [.zero, .qa, .one, .qb, .qa], []⟩,
  ⟨-18944, .mob [.zero, .qa, .qa, .zero, .qb], []⟩,
  ⟨-232704, .mob [.zero, .qa, .qa, .one, .qb], []⟩,
  ⟨-202496, .mob [.zero, .qa, .qa, .qb, .one], []⟩,
  ⟨32768, .mob [.zero, .qa, .qb, .zero, .qa], []⟩,
  ⟨48640, .mob [.zero, .qa, .qb, .one, .qa], []⟩,
  ⟨65536, .mob [.zero, .qb, .zero, .qa, .qa], []⟩,
  ⟨9728, .mob [.zero, .qb, .one, .qa, .qa], []⟩,
  ⟨32768, .mob [.zero, .qb, .qa, .zero, .qa], []⟩,
  ⟨48640, .mob [.zero, .qb, .qa, .one, .qa], []⟩,
  ⟨180992, .mob [.qa, .zero, .one, .qa, .qb], []⟩,
  ⟨180992, .mob [.qa, .zero, .one, .qb, .qa], []⟩,
  ⟨6528, .mob [.qa, .zero, .qa, .one, .qb], []⟩,
  ⟨255872, .mob [.qa, .one, .zero, .qa, .qb], []⟩,
  ⟨255872, .mob [.qa, .one, .zero, .qb, .qa], []⟩,
  ⟨-27904, .mob [.qa, .one, .qa, .zero, .qb], []⟩,
  ⟨67584, .mob [.qa, .one, .qa, .one, .qb], []⟩,
  ⟨-72192, .mob [.qa, .qa, .zero, .one, .qb], []⟩,
  ⟨33792, .mob [.qa, .qa, .one, .zero, .qb], []⟩,
  ⟨131072, .mob [.qa, .qa, .one, .one, .qb], []⟩,
  ⟨-20608, .sq [.negOne], [.zero, .negOne, .qa, .qa]⟩,
  ⟨-6336, .sq [.negOne], [.zero, .qa, .negOne, .qa]⟩,
  ⟨-177152, .sq [.negOne], [.zero, .qa, .qa, .negOne]⟩,
  ⟨2048, .sq [.negOne], [.negOne, .zero, .qa, .qa]⟩,
  ⟨128000, .sq [.negOne], [.negOne, .one, .qa, .qa]⟩,
  ⟨1024, .sq [.negOne], [.negOne, .qa, .zero, .qa]⟩,
  ⟨106752, .sq [.negOne], [.negOne, .qa, .one, .qa]⟩,
  ⟨-514816, .sq [.negOne], [.qa, .zero, .negOne, .qa]⟩,
  ⟨63744, .sq [.negOne], [.qa, .one, .negOne, .qa]⟩,
  ⟨-1707776, .sq [.negOne], [.zero, .zero, .qa, .qa]⟩,
  ⟨-22656, .sq [.negOne], [.zero, .one, .qa, .qa]⟩,
  ⟨-861568, .sq [.negOne], [.zero, .qa, .zero, .qa]⟩,
  ⟨60736, .sq [.negOne], [.zero, .qa, .one, .qa]⟩,
  ⟨-814464, .sq [.negOne], [.qa, .zero, .zero, .qa]⟩,
  ⟨-21888, .st [(1, .oddM)] [(1, .oddM), (3, .evenP)], []⟩,
  ⟨-33600, .sq [.negOne, .negOne, .negOne], [.zero, .one]⟩,
  ⟨28416, .sq [.negOne, .negOne, .negOne], [.negOne, .one]⟩,
  ⟨-3664, .st [(2, .oddM)] [(2, .oddM), (1, .evenP)], []⟩,
  ⟨2144, .st [(1, .oddM)] [(1, .evenM), (2, .evenP), (1, .oddM)], []⟩,
  ⟨219552, .st [(1, .oddM)] [(1, .oddM), (3, .oddP)], []⟩,
  ⟨47872, .sq [.zero, .negOne, .negOne], [.negOne, .qb]⟩,
  ⟨-7968, .st [(1, .oddM)] [(1, .evenM), (1, .evenP), (2, .oddM)], []⟩,
  ⟨-438240, .st [(2, .evenM)] [(2, .evenM), (1, .oddP)], []⟩,
  ⟨-3280, .st [(2, .oddM)] [(2, .oddM), (1, .oddP)], []⟩,
  ⟨-8928, .st [(1, .oddM)] [(1, .evenM), (2, .oddP), (1, .oddM)], []⟩,
  ⟨2048, .mob [.negOne, .qa], [.zero, .qa, .qb]⟩,
  ⟨2048, .mob [.negOne, .qa], [.zero, .qb, .qa]⟩,
  ⟨-58112, .sq [.zero, .negOne], [.negOne, .qb, .qb]⟩,
  ⟨-218112, .st [(1, .oddM)] [(2, .oddM), (2, .evenP)], []⟩,
  ⟨-217440, .st [(1, .oddM)] [(3, .oddM), (1, .evenP)], []⟩,
  ⟨-2624, .st [(2, .oddP)] [(2, .evenM), (1, .evenP)], []⟩,
  ⟨5600, .st [(1, .evenM)] [(1, .oddM), (1, .evenP), (2, .oddM)], []⟩,
  ⟨-8272, .st [(1, .evenM)] [(1, .oddM), (2, .evenP), (1, .oddM)], []⟩,
  ⟨2656, .st [(1, .evenM)] [(2, .oddM), (1, .oddP), (1, .oddM)], []⟩,
  ⟨-1008, .st [(1, .oddM)] [(1, .evenM), (2, .oddM), (1, .evenM)], []⟩,
  ⟨-7968, .st [(1, .oddM)] [(1, .evenM), (1, .oddP), (2, .oddM)], []⟩,
  ⟨102400, .mob [.zero, .qb, .negOne, .qb, .qb], []⟩,
  ⟨102400, .mob [.zero, .qb, .qb, .negOne, .qb], []⟩,
  ⟨-151552, .mob [.negOne, .qb, .zero, .qb, .qb], []⟩,
  ⟨-151552, .mob [.negOne, .qb, .qb, .zero, .qb], []⟩,
  ⟨-37888, .sq [.negOne, .one], [.qb, .qb, .one]⟩,
  ⟨-5856, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (2, .oddP)], []⟩,
  ⟨2656, .st [(1, .evenM)] [(1, .oddM), (2, .oddM), (1, .oddP)], []⟩,
  ⟨-768, .st [(2, .evenP)] [(2, .evenM), (1, .oddP)], []⟩,
  ⟨-2240, .st [(2, .oddP)] [(2, .evenM), (1, .oddP)], []⟩,
  ⟨-3232, .st [(1, .oddM), (1, .oddM)] [(1, .evenM), (2, .evenP)], []⟩,
  ⟨446560, .sq [.zero, .negOne], [.qa, .zero, .qa]⟩,
  ⟨-218208, .st [(1, .oddM)] [(3, .oddM), (1, .oddP)], []⟩,
  ⟨8640, .st [(1, .evenM)] [(2, .oddP), (1, .oddM), (1, .oddM)], []⟩,
  ⟨87072, .st [(1, .evenM)] [(1, .oddM), (2, .evenM), (1, .oddM)], []⟩,
  ⟨-60480, .st [(1, .evenM)] [(1, .oddM), (2, .oddM), (1, .evenM)], []⟩,
  ⟨46464, .sq [.zero, .negOne], [.qa, .qa, .negOne]⟩,
  ⟨3520, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (2, .evenP)], []⟩,
  ⟨2656, .st [(1, .evenM)] [(1, .oddM), (2, .oddM), (1, .evenP)], []⟩,
  ⟨3792, .st [(1, .oddM)] [(1, .evenM), (1, .oddM), (2, .evenP)], []⟩,
  ⟨2944, .st [(1, .oddM)] [(1, .oddM), (1, .evenP), (2, .evenM)], []⟩,
  ⟨13888, .st [(1, .oddM)] [(1, .oddM), (2, .evenP), (1, .evenM)], []⟩,
  ⟨1056, .st [(1, .oddM)] [(2, .evenM), (1, .evenP), (1, .oddM)], []⟩,
  ⟨-2368, .st [(1, .oddM), (1, .oddM)] [(1, .evenM), (1, .evenM), (1, .evenM)], []⟩,
  ⟨18528, .sq [.zero, .negOne], [.qa, .negOne, .qa]⟩,
  ⟨1504, .st [(1, .evenM)] [(2, .evenP), (1, .oddM), (1, .oddM)], []⟩,
  ⟨2656, .st [(1, .evenM)] [(2, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨1840, .st [(1, .oddM)] [(1, .evenM), (1, .oddM), (2, .evenM)], []⟩,
  ⟨-5120, .st [(1, .oddM)] [(1, .evenM), (2, .evenM), (1, .oddM)], []⟩,
  ⟨2944, .st [(1, .oddM)] [(1, .oddM), (2, .evenM), (1, .evenM)], []⟩,
  ⟨976, .st [(1, .oddM)] [(2, .evenM), (1, .oddM), (1, .evenM)], []⟩,
  ⟨768, .st [(1, .evenM)] [(3, .oddP), (1, .oddP)], []⟩,
  ⟨21888, .st [(1, .evenM)] [(1, .evenM), (1, .oddP), (2, .evenM)], []⟩,
  ⟨2112, .st [(1, .evenM)] [(1, .evenM), (2, .evenM), (1, .oddP)], []⟩,
  ⟨5216, .st [(1, .evenM)] [(1, .evenM), (2, .oddP), (1, .evenM)], []⟩,
  ⟨2112, .st [(1, .evenM)] [(2, .evenM), (1, .evenM), (1, .oddP)], []⟩,
  ⟨2944, .st [(1, .oddM)] [(1, .oddM), (1, .oddP), (2, .evenM)], []⟩,
  ⟨-11072, .st [(1, .oddM)] [(1, .oddM), (2, .oddP), (1, .evenM)], []⟩,
  ⟨1056, .st [(1, .oddM)] [(2, .evenM), (1, .oddP), (1, .oddM)], []⟩,
  ⟨1184, .st [(1, .oddM)] [(1, .evenM), (1, .evenM), (1, .evenM), (1, .oddM)], []⟩,
  ⟨-15008, .sq [.zero, .negOne], [.qa, .one, .qa]⟩,
  ⟨-41088, .sq [.zero, .negOne], [.qa, .qa, .one]⟩,
  ⟨2656, .st [(1, .evenM)] [(2, .oddM), (1, .evenP), (1, .oddM)], []⟩,
  ⟨2656, .st [(1, .evenM)] [(2, .oddM), (1, .oddM), (1, .evenP)], []⟩,
  ⟨59328, .st [(1, .evenM)] [(1, .evenM), (2, .oddM), (1, .oddM)], []⟩,
  ⟨45552, .st [(1, .evenM)] [(1, .oddM), (1, .evenM), (2, .oddM)], []⟩,
  ⟨1856, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (1, .evenM), (1, .evenM)], []⟩,
  ⟨14464, .mob [.zero, .qa], [.qa, .zero, .qb]⟩,
  ⟨33792, .mob [.zero, .qa], [.qa, .one, .qb]⟩,
  ⟨928, .st [(1, .oddM)] [(2, .oddM), (1, .evenM), (1, .evenM)], []⟩,
  ⟨128, .st [(1, .oddM), (1, .evenM)] [(1, .evenM), (1, .oddM), (1, .evenM)], []⟩,
  ⟨-512, .st [(1, .evenM), (1, .evenM)] [(1, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨-256, .st [(1, .evenM)] [(2, .oddP), (1, .evenM), (1, .evenP)], []⟩,
  ⟨512, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (1, .oddP), (1, .evenM)], []⟩]

/-- The certificate of `i1BLeadLt0K0W5`. -/
def i1BLeadLt0K0W5Cert : Cert4 where
  scale := 512
  rows :=
    i1BLeadLt0K0W5Rows0 ++ (i1BLeadLt0K0W5Rows1 ++ (i1BLeadLt0K0W5Rows2 ++ (i1BLeadLt0K0W5Rows3)))
  rest := [
  (731680, [.zero, .zero, .zero, .zero, .one]), (750757, [.zero, .zero, .zero, .zero, .negOne]),
  (1762176, [.zero, .zero, .zero, .one, .one]), (-171858, [.zero, .zero, .zero, .one, .negOne]),
  (-173916, [.zero, .zero, .zero, .negOne, .one]),
  (345480, [.zero, .zero, .zero, .negOne, .negOne]),
  (1769008, [.zero, .zero, .one, .zero, .one]), (-1065386, [.zero, .zero, .one, .zero, .negOne]),
  (-8579136, [.zero, .zero, .one, .one, .one]), (-11128324, [.zero, .zero, .one, .one, .negOne]),
  (-11831354, [.zero, .zero, .one, .negOne, .one]),
  (-336640, [.zero, .zero, .one, .negOne, .negOne]),
  (1263784, [.zero, .zero, .negOne, .zero, .one]),
  (-332276, [.zero, .zero, .negOne, .zero, .negOne]),
  (-10587884, [.zero, .zero, .negOne, .one, .one]),
  (1391296, [.zero, .zero, .negOne, .one, .negOne]),
  (1173776, [.zero, .zero, .negOne, .negOne, .one]),
  (4400156, [.zero, .zero, .negOne, .negOne, .negOne]),
  (363184, [.zero, .one, .zero, .zero, .one]), (-1924121, [.zero, .one, .zero, .zero, .negOne]),
  (-4287520, [.zero, .one, .zero, .one, .one]), (-7866384, [.zero, .one, .zero, .one, .negOne]),
  (-8019099, [.zero, .one, .zero, .negOne, .one]),
  (4031128, [.zero, .one, .zero, .negOne, .negOne]),
  (-1429856, [.zero, .one, .one, .zero, .one]), (-1684552, [.zero, .one, .one, .zero, .negOne]),
  (-1974320, [.zero, .one, .one, .one, .negOne]), (49448, [.zero, .one, .one, .negOne, .one]),
  (12523136, [.zero, .one, .one, .negOne, .negOne]),
  (-6486259, [.zero, .one, .negOne, .zero, .one]),
  (399039, [.zero, .one, .negOne, .zero, .negOne]),
  (3684680, [.zero, .one, .negOne, .one, .one]),
  (13939240, [.zero, .one, .negOne, .one, .negOne]),
  (13694912, [.zero, .one, .negOne, .negOne, .one]),
  (14268424, [.zero, .one, .negOne, .negOne, .negOne]),
  (641081, [.zero, .negOne, .zero, .zero, .one]),
  (-517604, [.zero, .negOne, .zero, .zero, .negOne]),
  (-7715496, [.zero, .negOne, .zero, .one, .one]),
  (8839411, [.zero, .negOne, .zero, .one, .negOne]),
  (8482499, [.zero, .negOne, .zero, .negOne, .one]),
  (1078524, [.zero, .negOne, .zero, .negOne, .negOne]),
  (-5321102, [.zero, .negOne, .one, .zero, .one]),
  (2253903, [.zero, .negOne, .one, .zero, .negOne]),
  (9387816, [.zero, .negOne, .one, .one, .one]),
  (13762584, [.zero, .negOne, .one, .one, .negOne]),
  (11760240, [.zero, .negOne, .one, .negOne, .one]),
  (6673712, [.zero, .negOne, .one, .negOne, .negOne]),
  (11215424, [.zero, .negOne, .negOne, .zero, .one]),
  (-6070184, [.zero, .negOne, .negOne, .zero, .negOne]),
  (12676272, [.zero, .negOne, .negOne, .one, .one]),
  (7692504, [.zero, .negOne, .negOne, .one, .negOne]),
  (3271472, [.zero, .negOne, .negOne, .negOne, .one]),
  (3936832, [.zero, .negOne, .negOne, .negOne, .negOne]),
  (-914303, [.negOne, .zero, .zero, .zero, .one]),
  (176748, [.negOne, .zero, .zero, .zero, .negOne]),
  (-5395296, [.negOne, .zero, .zero, .one, .one]),
  (4519642, [.negOne, .zero, .zero, .one, .negOne]),
  (5008386, [.negOne, .zero, .zero, .negOne, .one]),
  (9957356, [.negOne, .zero, .zero, .negOne, .negOne]),
  (-3977438, [.negOne, .zero, .one, .zero, .one]),
  (5370847, [.negOne, .zero, .one, .zero, .negOne]),
  (9402544, [.negOne, .zero, .one, .one, .one]),
  (10141320, [.negOne, .zero, .one, .one, .negOne]),
  (6806256, [.negOne, .zero, .one, .negOne, .one]),
  (13226288, [.negOne, .zero, .one, .negOne, .negOne]),
  (4931455, [.negOne, .zero, .negOne, .zero, .one]),
  (1789024, [.negOne, .zero, .negOne, .zero, .negOne]),
  (10663520, [.negOne, .zero, .negOne, .one, .one]),
  (8209896, [.negOne, .zero, .negOne, .one, .negOne]),
  (1572952, [.negOne, .zero, .negOne, .negOne, .one]),
  (-9999368, [.negOne, .zero, .negOne, .negOne, .negOne]),
  (2932288, [.negOne, .one, .zero, .zero, .one]),
  (-2596936, [.negOne, .one, .zero, .zero, .negOne]),
  (5415080, [.negOne, .one, .zero, .one, .one]),
  (1468200, [.negOne, .one, .zero, .one, .negOne]),
  (1088464, [.negOne, .one, .zero, .negOne, .one]),
  (2923744, [.negOne, .one, .zero, .negOne, .negOne]),
  (1629832, [.negOne, .one, .one, .zero, .one]),
  (2668576, [.negOne, .one, .one, .zero, .negOne]), (-4176, [.negOne, .one, .one, .one, .one]),
  (8352, [.negOne, .one, .one, .one, .negOne]), (339264, [.negOne, .one, .one, .negOne, .one]),
  (3980512, [.negOne, .one, .one, .negOne, .negOne]),
  (3872768, [.negOne, .one, .negOne, .zero, .one]),
  (6120128, [.negOne, .one, .negOne, .zero, .negOne]),
  (1006336, [.negOne, .one, .negOne, .one, .one]),
  (-9056816, [.negOne, .one, .negOne, .one, .negOne]),
  (-8564144, [.negOne, .one, .negOne, .negOne, .one]),
  (-17312872, [.negOne, .one, .negOne, .negOne, .negOne]),
  (-862696, [.negOne, .negOne, .zero, .zero, .one]),
  (-8306264, [.negOne, .negOne, .zero, .zero, .negOne]),
  (8361904, [.negOne, .negOne, .zero, .one, .one]),
  (-180528, [.negOne, .negOne, .zero, .one, .negOne]),
  (2973496, [.negOne, .negOne, .zero, .negOne, .one]),
  (-6509280, [.negOne, .negOne, .zero, .negOne, .negOne]),
  (4419744, [.negOne, .negOne, .one, .zero, .one]),
  (6453464, [.negOne, .negOne, .one, .zero, .negOne]),
  (2001120, [.negOne, .negOne, .one, .one, .one]),
  (-17489200, [.negOne, .negOne, .one, .one, .negOne]),
  (-16224032, [.negOne, .negOne, .one, .negOne, .one]),
  (-35182544, [.negOne, .negOne, .one, .negOne, .negOne]),
  (-3286224, [.negOne, .negOne, .negOne, .zero, .one]),
  (51128, [.negOne, .negOne, .negOne, .zero, .negOne]),
  (-22982896, [.negOne, .negOne, .negOne, .one, .one]),
  (-30205624, [.negOne, .negOne, .negOne, .one, .negOne]),
  (-10013504, [.negOne, .negOne, .negOne, .negOne, .one]),
  (-19018720, [.negOne, .negOne, .negOne, .negOne, .negOne])]

/-- The value of `i1BLeadLt0K0W5`. -/
theorem i1BLeadLt0K0W5_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K0W5 =
    HplCertK.val
      [(7, ⟨-9, 3⟩), (15, ⟨-1, 5⟩), (18, ⟨1, 239⟩), (20, ⟨-1, 3⟩)] :=
  Cert4.eval_eq i1BLeadLt0K0W5Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 0`: the words with the constant `1`, without denominators. -/
def i1BLeadLt0K0 : List (ℤ × List Letter4) := [
  (-25, [.zero, .zero, .zero, .one]), (25, [.zero, .zero, .zero, .negOne]),
  (-6, [.zero, .zero, .one, .one]), (5, [.zero, .zero, .one, .negOne]),
  (5, [.zero, .zero, .negOne, .one]), (-4, [.zero, .one, .zero, .one]),
  (6, [.zero, .one, .zero, .negOne]), (4, [.zero, .one, .one, .negOne]),
  (4, [.zero, .one, .negOne, .one]), (3, [.zero, .negOne, .zero, .one]),
  (-1, [.zero, .negOne, .zero, .negOne]), (4, [.zero, .negOne, .one, .one]),
  (-3, [.negOne, .zero, .zero, .one]), (3, [.negOne, .zero, .zero, .negOne]),
  (2, [.negOne, .zero, .one, .negOne]), (2, [.negOne, .zero, .negOne, .one])]

/-- The certificate of `i1BLeadLt0K0`. -/
def i1BLeadLt0K0Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-25, [.zero, .zero, .zero, .one]), (25, [.zero, .zero, .zero, .negOne]),
  (-6, [.zero, .zero, .one, .one]), (5, [.zero, .zero, .one, .negOne]),
  (5, [.zero, .zero, .negOne, .one]), (-4, [.zero, .one, .zero, .one]),
  (6, [.zero, .one, .zero, .negOne]), (4, [.zero, .one, .one, .negOne]),
  (4, [.zero, .one, .negOne, .one]), (3, [.zero, .negOne, .zero, .one]),
  (-1, [.zero, .negOne, .zero, .negOne]), (4, [.zero, .negOne, .one, .one]),
  (-3, [.negOne, .zero, .zero, .one]), (3, [.negOne, .zero, .zero, .negOne]),
  (2, [.negOne, .zero, .one, .negOne]), (2, [.negOne, .zero, .negOne, .one])]

/-- The value of `i1BLeadLt0K0`. -/
theorem i1BLeadLt0K0_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K0 =
    HplCertK.val
      [(9, ⟨-1, 239⟩), (10, ⟨1, 1⟩)] :=
  Cert4.eval_eq i1BLeadLt0K0Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 0`: the words with the constant `ζ(2)`, without denominators. -/
def i1BLeadLt0K1 : List (ℤ × List Letter4) := [
  (-3, [.zero, .zero, .one]), (3, [.zero, .zero, .negOne]), (3, [.zero, .one]),
  (-5, [.zero, .one, .one]), (-4, [.zero, .one, .negOne]), (-3, [.zero, .negOne]),
  (-4, [.zero, .negOne, .one]), (1, [.zero, .negOne, .negOne]), (-3, [.negOne, .zero, .one]),
  (3, [.negOne, .zero, .negOne])]

/-- The certificate of `i1BLeadLt0K1`. -/
def i1BLeadLt0K1Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-3, [.zero, .zero, .one]), (3, [.zero, .zero, .negOne]), (3, [.zero, .one]),
  (-5, [.zero, .one, .one]), (-4, [.zero, .one, .negOne]), (-3, [.zero, .negOne]),
  (-4, [.zero, .negOne, .one]), (1, [.zero, .negOne, .negOne]), (-3, [.negOne, .zero, .one]),
  (3, [.negOne, .zero, .negOne])]

/-- The value of `i1BLeadLt0K1`. -/
theorem i1BLeadLt0K1_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K1 =
    HplCertK.val
      [(3, ⟨1, 3⟩), (5, ⟨-7, 0⟩), (6, ⟨-1, 3⟩)] :=
  Cert4.eval_eq i1BLeadLt0K1Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 0`: the words with the constant `ζ(3)`, without denominators. -/
def i1BLeadLt0K2 : List (ℤ × List Letter4) := [
  (4, [.zero, .one]), (-4, [.zero, .negOne]), (-1, [.negOne]), (1, [.negOne, .negOne])]

/-- The certificate of `i1BLeadLt0K2`. -/
def i1BLeadLt0K2Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (4, [.zero, .one]), (-4, [.zero, .negOne]), (-1, [.negOne]), (1, [.negOne, .negOne])]

/-- The value of `i1BLeadLt0K2`. -/
theorem i1BLeadLt0K2_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K2 =
    HplCertK.val
      [(2, ⟨-1, 0⟩), (3, ⟨1, 2⟩), (4, ⟨1, 1⟩)] :=
  Cert4.eval_eq i1BLeadLt0K2Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 0`: the words with the constant `ζ(2)²`, without denominators. -/
def i1BLeadLt0K3 : List (ℤ × List Letter4) := [
  (-27, []), (27, [.negOne])]

/-- The certificate of `i1BLeadLt0K3`. -/
def i1BLeadLt0K3Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-27, []), (27, [.negOne])]

/-- The value of `i1BLeadLt0K3`. -/
theorem i1BLeadLt0K3_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K3 =
    HplCertK.val
      [(1, ⟨-27, 0⟩), (2, ⟨27, 0⟩)] :=
  Cert4.eval_eq i1BLeadLt0K3Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 0`: the words with the constant `ζ(2) ζ(3)`, without denominators. -/
def i1BLeadLt0K4 : List (ℤ × List Letter4) := [
  (7, [])]

/-- The certificate of `i1BLeadLt0K4`. -/
def i1BLeadLt0K4Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (7, [])]

/-- The value of `i1BLeadLt0K4`. -/
theorem i1BLeadLt0K4_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K4 =
    HplCertK.val
      [(1, ⟨7, 0⟩)] :=
  Cert4.eval_eq i1BLeadLt0K4Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 0`: the words with the constant `ζ(5)`, without denominators. -/
def i1BLeadLt0K5 : List (ℤ × List Letter4) := [
  (9, [])]

/-- The certificate of `i1BLeadLt0K5`. -/
def i1BLeadLt0K5Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (9, [])]

/-- The value of `i1BLeadLt0K5`. -/
theorem i1BLeadLt0K5_eval : combEval (fun w => hpl4 w 1) i1BLeadLt0K5 =
    HplCertK.val
      [(1, ⟨9, 0⟩)] :=
  Cert4.eval_eq i1BLeadLt0K5Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 1`: the words with the constant `1`, without denominators. -/
def i1BLeadLt1K0 : List (ℤ × List Letter4) := [
  (-25, [.zero, .zero, .zero, .one]), (25, [.zero, .zero, .zero, .negOne]),
  (3, [.zero, .zero, .one]), (-6, [.zero, .zero, .one, .one]),
  (5, [.zero, .zero, .one, .negOne]), (-3, [.zero, .zero, .negOne]),
  (5, [.zero, .zero, .negOne, .one]), (-4, [.zero, .one, .zero, .one]),
  (6, [.zero, .one, .zero, .negOne]), (4, [.zero, .one, .one, .negOne]),
  (-2, [.zero, .one, .negOne]), (4, [.zero, .one, .negOne, .one]),
  (3, [.zero, .negOne, .zero, .one]), (-1, [.zero, .negOne, .zero, .negOne]),
  (-2, [.zero, .negOne, .one]), (4, [.zero, .negOne, .one, .one]),
  (-3, [.negOne, .zero, .zero, .one]), (3, [.negOne, .zero, .zero, .negOne]),
  (2, [.negOne, .zero, .one, .negOne]), (2, [.negOne, .zero, .negOne, .one])]

/-- The certificate of `i1BLeadLt1K0`. -/
def i1BLeadLt1K0Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-25, [.zero, .zero, .zero, .one]), (25, [.zero, .zero, .zero, .negOne]),
  (3, [.zero, .zero, .one]), (-6, [.zero, .zero, .one, .one]),
  (5, [.zero, .zero, .one, .negOne]), (-3, [.zero, .zero, .negOne]),
  (5, [.zero, .zero, .negOne, .one]), (-4, [.zero, .one, .zero, .one]),
  (6, [.zero, .one, .zero, .negOne]), (4, [.zero, .one, .one, .negOne]),
  (-2, [.zero, .one, .negOne]), (4, [.zero, .one, .negOne, .one]),
  (3, [.zero, .negOne, .zero, .one]), (-1, [.zero, .negOne, .zero, .negOne]),
  (-2, [.zero, .negOne, .one]), (4, [.zero, .negOne, .one, .one]),
  (-3, [.negOne, .zero, .zero, .one]), (3, [.negOne, .zero, .zero, .negOne]),
  (2, [.negOne, .zero, .one, .negOne]), (2, [.negOne, .zero, .negOne, .one])]

/-- The value of `i1BLeadLt1K0`. -/
theorem i1BLeadLt1K0_eval : combEval (fun w => hpl4 w 1) i1BLeadLt1K0 =
    HplCertK.val
      [(5, ⟨-1, 1⟩), (9, ⟨-1, 239⟩), (10, ⟨1, 1⟩)] :=
  Cert4.eval_eq i1BLeadLt1K0Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 1`: the words with the constant `ζ(2)`, without denominators. -/
def i1BLeadLt1K1 : List (ℤ × List Letter4) := [
  (3, [.zero, .one]), (-3, [.zero, .negOne])]

/-- The certificate of `i1BLeadLt1K1`. -/
def i1BLeadLt1K1Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (3, [.zero, .one]), (-3, [.zero, .negOne])]

/-- The value of `i1BLeadLt1K1`. -/
theorem i1BLeadLt1K1_eval : combEval (fun w => hpl4 w 1) i1BLeadLt1K1 =
    HplCertK.val
      [(3, ⟨1, 3⟩)] :=
  Cert4.eval_eq i1BLeadLt1K1Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 1`: the words with the constant `ζ(3)`, without denominators. -/
def i1BLeadLt1K2 : List (ℤ × List Letter4) := [
  (1, []), (-1, [.negOne])]

/-- The certificate of `i1BLeadLt1K2`. -/
def i1BLeadLt1K2Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (1, []), (-1, [.negOne])]

/-- The value of `i1BLeadLt1K2`. -/
theorem i1BLeadLt1K2_eval : combEval (fun w => hpl4 w 1) i1BLeadLt1K2 =
    HplCertK.val
      [(1, ⟨1, 0⟩), (2, ⟨-1, 0⟩)] :=
  Cert4.eval_eq i1BLeadLt1K2Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 1`: the words with the constant `ζ(2)²`, without denominators. -/
def i1BLeadLt1K3 : List (ℤ × List Letter4) := [
  (-27, [])]

/-- The certificate of `i1BLeadLt1K3`. -/
def i1BLeadLt1K3Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-27, [])]

/-- The value of `i1BLeadLt1K3`. -/
theorem i1BLeadLt1K3_eval : combEval (fun w => hpl4 w 1) i1BLeadLt1K3 =
    HplCertK.val
      [(1, ⟨-27, 0⟩)] :=
  Cert4.eval_eq i1BLeadLt1K3Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 2`: the words with the constant `1`, without denominators. -/
def i1BLeadLt2K0 : List (ℤ × List Letter4) := [
  (3, [.zero, .zero, .one]), (-3, [.zero, .zero, .negOne]), (-2, [.zero, .one, .negOne]),
  (-2, [.zero, .negOne, .one])]

/-- The certificate of `i1BLeadLt2K0`. -/
def i1BLeadLt2K0Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (3, [.zero, .zero, .one]), (-3, [.zero, .zero, .negOne]), (-2, [.zero, .one, .negOne]),
  (-2, [.zero, .negOne, .one])]

/-- The value of `i1BLeadLt2K0`. -/
theorem i1BLeadLt2K0_eval : combEval (fun w => hpl4 w 1) i1BLeadLt2K0 =
    HplCertK.val
      [(5, ⟨-1, 1⟩)] :=
  Cert4.eval_eq i1BLeadLt2K0Cert (by decide +kernel)

/-- Chart `lt`, `log ^ 2`: the words with the constant `ζ(3)`, without denominators. -/
def i1BLeadLt2K2 : List (ℤ × List Letter4) := [
  (1, [])]

/-- The certificate of `i1BLeadLt2K2`. -/
def i1BLeadLt2K2Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (1, [])]

/-- The value of `i1BLeadLt2K2`. -/
theorem i1BLeadLt2K2_eval : combEval (fun w => hpl4 w 1) i1BLeadLt2K2 =
    HplCertK.val
      [(1, ⟨1, 0⟩)] :=
  Cert4.eval_eq i1BLeadLt2K2Cert (by decide +kernel)

/-- **The power-divergent term of `WB3lt` with `log ^ 0` vanishes.** -/
theorem i1BLeadLt0_eq_zero : vEval i1BKap (i1BLeadLt 0) = 0 := by
  rw [vEval_split i1BKap (V := i1BLeadLt 0) (L := [
    (1 / 2, .d0, i1BLeadLt0K0W5),
    (1 / 2, .d0, i1BLeadLt0K0),
    (1 / 2, .d1, i1BLeadLt0K1),
    (1 / 4, .d2, i1BLeadLt0K2),
    (1 / 40, .d3, i1BLeadLt0K3),
    (1 / 2, .d4, i1BLeadLt0K4),
    (1 / 8, .d5, i1BLeadLt0K5)]) (by decide +kernel)]
  simp only [
    splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap, i1BConst,
    i1BLeadLt0K0W5_eval, i1BLeadLt0K0_eval, i1BLeadLt0K1_eval, i1BLeadLt0K2_eval,
    i1BLeadLt0K3_eval, i1BLeadLt0K4_eval, i1BLeadLt0K5_eval]
  hpl_cert_simp
  ring

/-- **The power-divergent term of `WB3lt` with `log ^ 1` vanishes.** -/
theorem i1BLeadLt1_eq_zero : vEval i1BKap (i1BLeadLt 1) = 0 := by
  rw [vEval_split i1BKap (V := i1BLeadLt 1) (L := [
    (1 / 2, .d0, i1BLeadLt1K0),
    (1 / 2, .d1, i1BLeadLt1K1),
    (1 / 4, .d2, i1BLeadLt1K2),
    (1 / 40, .d3, i1BLeadLt1K3)]) (by decide +kernel)]
  simp only [
    splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap, i1BConst,
    i1BLeadLt1K0_eval, i1BLeadLt1K1_eval, i1BLeadLt1K2_eval, i1BLeadLt1K3_eval]
  hpl_cert_simp
  ring

/-- **The power-divergent term of `WB3lt` with `log ^ 2` vanishes.** -/
theorem i1BLeadLt2_eq_zero : vEval i1BKap (i1BLeadLt 2) = 0 := by
  rw [vEval_split i1BKap (V := i1BLeadLt 2) (L := [
    (1 / 2, .d0, i1BLeadLt2K0),
    (1 / 4, .d2, i1BLeadLt2K2)]) (by decide +kernel)]
  simp only [
    splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap, i1BConst,
    i1BLeadLt2K0_eval, i1BLeadLt2K2_eval]
  hpl_cert_simp
  ring

end QED.ThreeLoopE

end
