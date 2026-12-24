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
# The power-divergent terms of `WB3gt` at `g = ∞` vanish

Three combinations of values at `1`, one for each power of the logarithm. They vanish as numbers,
not as words. Generated certificates, checked by the kernel with `QED.Polylog.HPL4.Cert4.check`.

## Main results

* `QED.ThreeLoopE.i1BLeadGt0_eq_zero`, `i1BLeadGt1_eq_zero`, `i1BLeadGt2_eq_zero`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- Chart `gt`, `log ^ 0`: the words with the constant `1` of weight 5, without denominators. -/
def i1BLeadGt0K0W5 : List (ℤ × List Letter4) := [
  (-91, [.zero, .zero, .zero, .zero, .one]), (104, [.zero, .zero, .zero, .zero, .qb]),
  (91, [.zero, .zero, .zero, .zero, .negOne]), (-36, [.zero, .zero, .zero, .one, .one]),
  (-12, [.zero, .zero, .zero, .one, .qb]), (70, [.zero, .zero, .zero, .one, .negOne]),
  (-12, [.zero, .zero, .zero, .qb, .one]), (12, [.zero, .zero, .zero, .qb, .negOne]),
  (70, [.zero, .zero, .zero, .negOne, .one]), (12, [.zero, .zero, .zero, .negOne, .qb]),
  (-50, [.zero, .zero, .zero, .negOne, .negOne]), (-53, [.zero, .zero, .one, .zero, .one]),
  (24, [.zero, .zero, .one, .zero, .qb]), (54, [.zero, .zero, .one, .zero, .negOne]),
  (-40, [.zero, .zero, .one, .one, .one]), (28, [.zero, .zero, .one, .one, .qb]),
  (15, [.zero, .zero, .one, .one, .negOne]), (28, [.zero, .zero, .one, .negOne, .one]),
  (-36, [.zero, .zero, .one, .negOne, .qb]), (-22, [.zero, .zero, .one, .negOne, .negOne]),
  (48, [.zero, .zero, .qb, .zero, .one]), (64, [.zero, .zero, .qb, .zero, .qb]),
  (-48, [.zero, .zero, .qb, .zero, .negOne]), (16, [.zero, .zero, .qb, .one, .one]),
  (64, [.zero, .zero, .qb, .one, .qb]), (-48, [.zero, .zero, .qb, .one, .negOne]),
  (-48, [.zero, .zero, .qb, .negOne, .one]), (-64, [.zero, .zero, .qb, .negOne, .qb]),
  (16, [.zero, .zero, .qb, .negOne, .negOne]), (61, [.zero, .zero, .negOne, .zero, .one]),
  (-24, [.zero, .zero, .negOne, .zero, .qb]), (-60, [.zero, .zero, .negOne, .zero, .negOne]),
  (21, [.zero, .zero, .negOne, .one, .one]), (-36, [.zero, .zero, .negOne, .one, .qb]),
  (-29, [.zero, .zero, .negOne, .one, .negOne]), (-16, [.zero, .zero, .negOne, .negOne, .one]),
  (28, [.zero, .zero, .negOne, .negOne, .qb]), (7, [.zero, .zero, .negOne, .negOne, .negOne]),
  (-13, [.zero, .one, .zero, .zero, .one]), (36, [.zero, .one, .zero, .zero, .qb]),
  (7, [.zero, .one, .zero, .zero, .negOne]), (1, [.zero, .one, .zero, .one, .one]),
  (8, [.zero, .one, .zero, .one, .qb]), (-2, [.zero, .one, .zero, .one, .negOne]),
  (-24, [.zero, .one, .zero, .negOne, .qb]), (1, [.zero, .one, .zero, .negOne, .negOne]),
  (20, [.zero, .one, .one, .zero, .qb]), (-4, [.zero, .one, .one, .zero, .negOne]),
  (6, [.zero, .one, .one, .one, .negOne]), (-4, [.zero, .one, .one, .qb, .one]),
  (4, [.zero, .one, .one, .qb, .negOne]), (4, [.zero, .one, .one, .negOne, .one]),
  (-8, [.zero, .one, .one, .negOne, .qb]), (4, [.zero, .one, .one, .negOne, .negOne]),
  (12, [.zero, .one, .negOne, .zero, .one]), (-12, [.zero, .one, .negOne, .zero, .qb]),
  (-12, [.zero, .one, .negOne, .zero, .negOne]), (10, [.zero, .one, .negOne, .one, .one]),
  (16, [.zero, .one, .negOne, .one, .qb]), (-4, [.zero, .one, .negOne, .one, .negOne]),
  (-4, [.zero, .one, .negOne, .qb, .one]), (4, [.zero, .one, .negOne, .qb, .negOne]),
  (4, [.zero, .one, .negOne, .negOne, .one]), (8, [.zero, .one, .negOne, .negOne, .qb]),
  (-2, [.zero, .one, .negOne, .negOne, .negOne]), (72, [.zero, .qb, .zero, .zero, .one]),
  (80, [.zero, .qb, .zero, .zero, .qb]), (-72, [.zero, .qb, .zero, .zero, .negOne]),
  (20, [.zero, .qb, .zero, .one, .one]), (32, [.zero, .qb, .zero, .one, .qb]),
  (-36, [.zero, .qb, .zero, .one, .negOne]), (-36, [.zero, .qb, .zero, .negOne, .one]),
  (-32, [.zero, .qb, .zero, .negOne, .qb]), (20, [.zero, .qb, .zero, .negOne, .negOne]),
  (8, [.zero, .qb, .one, .zero, .one]), (32, [.zero, .qb, .one, .zero, .qb]),
  (-24, [.zero, .qb, .one, .zero, .negOne]), (4, [.zero, .qb, .one, .one, .one]),
  (16, [.zero, .qb, .one, .one, .qb]), (-4, [.zero, .qb, .one, .one, .negOne]),
  (4, [.zero, .qb, .one, .negOne, .one]), (16, [.zero, .qb, .one, .negOne, .qb]),
  (-4, [.zero, .qb, .one, .negOne, .negOne]), (-24, [.zero, .qb, .negOne, .zero, .one]),
  (-32, [.zero, .qb, .negOne, .zero, .qb]), (8, [.zero, .qb, .negOne, .zero, .negOne]),
  (4, [.zero, .qb, .negOne, .one, .one]), (16, [.zero, .qb, .negOne, .one, .qb]),
  (-4, [.zero, .qb, .negOne, .one, .negOne]), (4, [.zero, .qb, .negOne, .negOne, .one]),
  (16, [.zero, .qb, .negOne, .negOne, .qb]), (-4, [.zero, .qb, .negOne, .negOne, .negOne]),
  (14, [.zero, .negOne, .zero, .zero, .one]), (-36, [.zero, .negOne, .zero, .zero, .qb]),
  (-20, [.zero, .negOne, .zero, .zero, .negOne]), (-19, [.zero, .negOne, .zero, .one, .one]),
  (-24, [.zero, .negOne, .zero, .one, .qb]), (3, [.zero, .negOne, .zero, .one, .negOne]),
  (5, [.zero, .negOne, .zero, .negOne, .one]), (8, [.zero, .negOne, .zero, .negOne, .qb]),
  (-9, [.zero, .negOne, .zero, .negOne, .negOne]), (10, [.zero, .negOne, .one, .zero, .one]),
  (-12, [.zero, .negOne, .one, .zero, .qb]), (-14, [.zero, .negOne, .one, .zero, .negOne]),
  (4, [.zero, .negOne, .one, .one, .one]), (-8, [.zero, .negOne, .one, .one, .qb]),
  (4, [.zero, .negOne, .one, .one, .negOne]), (-4, [.zero, .negOne, .one, .qb, .one]),
  (4, [.zero, .negOne, .one, .qb, .negOne]), (-4, [.zero, .negOne, .one, .negOne, .one]),
  (-16, [.zero, .negOne, .one, .negOne, .qb]), (4, [.zero, .negOne, .one, .negOne, .negOne]),
  (-3, [.zero, .negOne, .negOne, .zero, .one]), (20, [.zero, .negOne, .negOne, .zero, .qb]),
  (3, [.zero, .negOne, .negOne, .zero, .negOne]), (4, [.zero, .negOne, .negOne, .one, .one]),
  (8, [.zero, .negOne, .negOne, .one, .qb]), (-2, [.zero, .negOne, .negOne, .one, .negOne]),
  (-4, [.zero, .negOne, .negOne, .qb, .one]), (4, [.zero, .negOne, .negOne, .qb, .negOne]),
  (7, [.negOne, .zero, .zero, .zero, .one]), (-7, [.negOne, .zero, .zero, .zero, .negOne]),
  (-14, [.negOne, .zero, .zero, .one, .one]), (5, [.negOne, .zero, .zero, .one, .negOne]),
  (5, [.negOne, .zero, .zero, .negOne, .one]), (-8, [.negOne, .zero, .zero, .negOne, .negOne]),
  (-2, [.negOne, .zero, .one, .zero, .negOne]), (4, [.negOne, .zero, .one, .one, .negOne]),
  (4, [.negOne, .zero, .one, .negOne, .one]), (-5, [.negOne, .zero, .negOne, .zero, .one]),
  (3, [.negOne, .zero, .negOne, .zero, .negOne]), (4, [.negOne, .zero, .negOne, .one, .one]),
  (-3, [.negOne, .negOne, .zero, .zero, .one]), (3, [.negOne, .negOne, .zero, .zero, .negOne]),
  (2, [.negOne, .negOne, .zero, .one, .negOne]), (2, [.negOne, .negOne, .zero, .negOne, .one])]

/-- Rows of the certificate of `i1BLeadGt0K0W5`, part 0. -/
def i1BLeadGt0K0W5Rows0 : List Entry4 := [
  ⟨2379456, .mob [.negOne, .negOne, .qb, .negOne, .negOne], []⟩,
  ⟨1403, .sq [.zero, .zero, .zero, .zero, .negOne], []⟩,
  ⟨4997728, .mob [.negOne, .negOne, .negOne, .negOne, .qb], []⟩,
  ⟨1204304, .mob [.negOne, .negOne, .negOne, .qb, .negOne], []⟩,
  ⟨-657122, .sq [.zero, .zero, .zero, .one, .negOne], []⟩,
  ⟨-656600, .sq [.zero, .zero, .zero, .negOne, .one], []⟩,
  ⟨-295630, .sq [.zero, .zero, .one, .zero, .negOne], []⟩,
  ⟨-358852, .sq [.zero, .zero, .negOne, .zero, .one], []⟩,
  ⟨-101011, .sq [.zero, .one, .zero, .zero, .negOne], []⟩,
  ⟨-163849, .sq [.zero, .negOne, .zero, .zero, .one], []⟩,
  ⟨-74193, .sq [.negOne, .zero, .zero, .zero, .one], []⟩,
  ⟨2921616, .mob [.zero, .negOne, .negOne, .negOne, .qb], []⟩,
  ⟨-1329968, .mob [.zero, .negOne, .negOne, .qb, .negOne], []⟩,
  ⟨-4106992, .mob [.zero, .negOne, .qb, .negOne, .negOne], []⟩,
  ⟨-8229520, .mob [.zero, .qb, .negOne, .negOne, .negOne], []⟩,
  ⟨-5288560, .mob [.negOne, .zero, .negOne, .negOne, .qb], []⟩,
  ⟨-2970400, .mob [.negOne, .zero, .negOne, .qb, .negOne], []⟩,
  ⟨3718336, .mob [.negOne, .zero, .qb, .negOne, .negOne], []⟩,
  ⟨-50304, .mob [.negOne, .one, .negOne, .negOne, .qb], []⟩,
  ⟨-10743072, .mob [.negOne, .one, .negOne, .qb, .negOne], []⟩,
  ⟨3983264, .mob [.negOne, .one, .qb, .negOne, .negOne], []⟩,
  ⟨-5230016, .mob [.negOne, .negOne, .zero, .negOne, .qb], []⟩,
  ⟨-1379648, .mob [.negOne, .negOne, .zero, .qb, .negOne], []⟩,
  ⟨-670448, .mob [.negOne, .negOne, .one, .negOne, .qb], []⟩,
  ⟨-1946032, .mob [.negOne, .negOne, .one, .qb, .negOne], []⟩,
  ⟨-3892000, .mob [.negOne, .negOne, .negOne, .zero, .qb], []⟩,
  ⟨-678064, .mob [.negOne, .negOne, .negOne, .one, .qb], []⟩,
  ⟨-2238272, .mob [.zero, .negOne, .qb, .negOne, .one], []⟩,
  ⟨-5348224, .mob [.negOne, .zero, .qb, .one, .negOne], []⟩,
  ⟨-185632, .mob [.negOne, .one, .qb, .zero, .negOne], []⟩,
  ⟨-602156, .sq [.zero, .zero, .one, .one, .negOne], []⟩,
  ⟨-378734, .sq [.zero, .zero, .one, .negOne, .one], []⟩,
  ⟨-151844, .sq [.zero, .zero, .negOne, .one, .one], []⟩,
  ⟨-962744, .sq [.zero, .one, .zero, .one, .negOne], []⟩,
  ⟨-1045737, .sq [.zero, .one, .zero, .negOne, .one], []⟩,
  ⟨549880, .sq [.zero, .one, .one, .zero, .negOne], []⟩,
  ⟨-1540377, .sq [.zero, .one, .negOne, .zero, .one], []⟩,
  ⟨-591800, .sq [.zero, .negOne, .zero, .one, .one], []⟩,
  ⟨-1231914, .sq [.zero, .negOne, .one, .zero, .one], []⟩,
  ⟨-1033472, .sq [.negOne, .zero, .zero, .one, .one], []⟩,
  ⟨-1178178, .sq [.negOne, .zero, .one, .zero, .one], []⟩,
  ⟨389440, .sq [.negOne, .one, .zero, .zero, .one], []⟩,
  ⟨-12312832, .mob [.zero, .zero, .negOne, .negOne, .qb], []⟩,
  ⟨-7949888, .mob [.zero, .zero, .negOne, .qb, .negOne], []⟩,
  ⟨-3342640, .mob [.zero, .zero, .qb, .negOne, .negOne], []⟩,
  ⟨-15896128, .mob [.zero, .one, .negOne, .negOne, .qb], []⟩,
  ⟨-11489440, .mob [.zero, .one, .negOne, .qb, .negOne], []⟩,
  ⟨-8779280, .mob [.zero, .one, .qb, .negOne, .negOne], []⟩,
  ⟨-11354928, .mob [.zero, .negOne, .zero, .negOne, .qb], []⟩,
  ⟨-10682640, .mob [.zero, .negOne, .zero, .qb, .negOne], []⟩,
  ⟨-7671952, .mob [.zero, .negOne, .one, .negOne, .qb], []⟩,
  ⟨-4342160, .mob [.zero, .negOne, .one, .qb, .negOne], []⟩,
  ⟨804960, .mob [.zero, .negOne, .negOne, .zero, .qb], []⟩,
  ⟨-8415104, .mob [.zero, .negOne, .negOne, .one, .qb], []⟩,
  ⟨-6826688, .mob [.zero, .negOne, .negOne, .qb, .one], []⟩,
  ⟨-8489424, .mob [.zero, .negOne, .qb, .zero, .negOne], []⟩,
  ⟨-1551824, .mob [.zero, .negOne, .qb, .one, .negOne], []⟩,
  ⟨-5023136, .mob [.zero, .qb, .zero, .negOne, .negOne], []⟩,
  ⟨-4260736, .mob [.zero, .qb, .one, .negOne, .negOne], []⟩,
  ⟨-1583504, .mob [.zero, .qb, .negOne, .zero, .negOne], []⟩,
  ⟨-1071312, .mob [.zero, .qb, .negOne, .one, .negOne], []⟩,
  ⟨-12910752, .mob [.negOne, .zero, .zero, .negOne, .qb], []⟩,
  ⟨-12877344, .mob [.negOne, .zero, .zero, .qb, .negOne], []⟩,
  ⟨-10933792, .mob [.negOne, .zero, .one, .negOne, .qb], []⟩,
  ⟨-11892000, .mob [.negOne, .zero, .one, .qb, .negOne], []⟩,
  ⟨-157968, .mob [.negOne, .zero, .negOne, .zero, .qb], []⟩,
  ⟨-2032752, .mob [.negOne, .zero, .negOne, .one, .qb], []⟩,
  ⟨-13663408, .mob [.negOne, .zero, .qb, .zero, .negOne], []⟩,
  ⟨1814208, .mob [.negOne, .one, .zero, .negOne, .qb], []⟩,
  ⟨867200, .mob [.negOne, .one, .zero, .qb, .negOne], []⟩,
  ⟨-13159808, .mob [.negOne, .one, .one, .qb, .negOne], []⟩,
  ⟨-3767744, .mob [.negOne, .one, .negOne, .zero, .qb], []⟩,
  ⟨98752, .mob [.negOne, .negOne, .zero, .zero, .qb], []⟩,
  ⟨-3133184, .mob [.negOne, .negOne, .zero, .one, .qb], []⟩,
  ⟨-2638816, .mob [.negOne, .negOne, .one, .zero, .qb], []⟩,
  ⟨1187088, .sq [.negOne], [.zero, .zero, .zero, .one]⟩,
  ⟨3913120, .sq [.negOne], [.zero, .zero, .one, .one]⟩,
  ⟨-7156368, .sq [.negOne], [.zero, .zero, .one, .negOne]⟩,
  ⟨-6899728, .sq [.negOne], [.zero, .zero, .negOne, .one]⟩,
  ⟨5155328, .sq [.negOne], [.zero, .one, .zero, .one]⟩,
  ⟨-5479976, .sq [.negOne], [.zero, .one, .zero, .negOne]⟩,
  ⟨3899488, .sq [.negOne], [.zero, .one, .one, .one]⟩,
  ⟨-6204976, .sq [.negOne], [.zero, .one, .one, .negOne]⟩,
  ⟨-5897616, .sq [.negOne], [.zero, .one, .negOne, .one]⟩,
  ⟨-4349936, .sq [.negOne], [.zero, .one, .negOne, .negOne]⟩,
  ⟨-8932376, .sq [.negOne], [.zero, .negOne, .zero, .one]⟩,
  ⟨-418080, .sq [.negOne], [.zero, .negOne, .one, .one]⟩,
  ⟨1364960, .sq [.negOne], [.zero, .negOne, .one, .negOne]⟩,
  ⟨160144, .sq [.negOne], [.zero, .negOne, .negOne, .one]⟩,
  ⟨-346352, .sq [.negOne], [.negOne, .zero, .zero, .one]⟩,
  ⟨-5860560, .sq [.negOne], [.negOne, .zero, .zero, .negOne]⟩,
  ⟨3229888, .sq [.negOne], [.negOne, .zero, .one, .one]⟩,
  ⟨-4004624, .sq [.negOne], [.negOne, .zero, .one, .negOne]⟩,
  ⟨3303920, .sq [.negOne], [.negOne, .one, .zero, .one]⟩,
  ⟨2397488, .sq [.negOne], [.negOne, .one, .zero, .negOne]⟩,
  ⟨-204528, .sq [.zero, .negOne], [.zero, .zero, .one]⟩,
  ⟨442876, .sq [.zero, .zero, .negOne], [.zero, .one]⟩,
  ⟨1044, .sq [.zero, .zero, .zero, .negOne], [.negOne]⟩,
  ⟨142928, .mob [.negOne, .qb, .negOne], [.zero, .negOne]⟩,
  ⟨-302864, .sq [.zero, .negOne], [.zero, .one, .one]⟩,
  ⟨1918128, .sq [.zero, .negOne], [.zero, .one, .negOne]⟩,
  ⟨2053128, .sq [.zero, .negOne], [.zero, .negOne, .one]⟩,
  ⟨-1949744, .sq [.zero, .one, .one, .one, .negOne], []⟩,
  ⟨-1366072, .sq [.zero, .one, .one, .negOne, .one], []⟩,
  ⟨-717480, .sq [.zero, .one, .negOne, .one, .one], []⟩,
  ⟨-3544, .sq [.zero, .negOne, .one, .one, .one], []⟩,
  ⟨715880, .sq [.negOne, .one, .zero, .one, .one], []⟩,
  ⟨67288, .sq [.negOne, .one, .one, .zero, .one], []⟩,
  ⟨239960, .sq [.zero, .negOne], [.negOne, .zero, .one]⟩,
  ⟨404144, .sq [.zero, .negOne], [.negOne, .zero, .negOne]⟩,
  ⟨11709984, .mob [.zero, .zero, .zero, .negOne, .qb], []⟩,
  ⟨11677056, .mob [.zero, .zero, .zero, .qb, .negOne], []⟩,
  ⟨7421536, .mob [.zero, .zero, .one, .negOne, .qb], []⟩,
  ⟨5199648, .mob [.zero, .zero, .one, .qb, .negOne], []⟩,
  ⟨3906240, .mob [.zero, .zero, .negOne, .zero, .qb], []⟩,
  ⟨8472416, .mob [.zero, .zero, .negOne, .one, .qb], []⟩,
  ⟨5191456, .mob [.zero, .zero, .negOne, .qb, .one], []⟩,
  ⟨7506016, .mob [.zero, .zero, .qb, .zero, .negOne], []⟩,
  ⟨1776752, .mob [.zero, .zero, .qb, .one, .negOne], []⟩,
  ⟨2821488, .mob [.zero, .zero, .qb, .negOne, .one], []⟩,
  ⟨4464448, .mob [.zero, .one, .zero, .negOne, .qb], []⟩,
  ⟨5240736, .mob [.zero, .one, .zero, .qb, .negOne], []⟩,
  ⟨-3960160, .mob [.zero, .one, .one, .negOne, .qb], []⟩,
  ⟨1701920, .mob [.zero, .one, .one, .qb, .negOne], []⟩,
  ⟨2654208, .mob [.zero, .one, .negOne, .zero, .qb], []⟩,
  ⟨-3856384, .mob [.zero, .one, .negOne, .one, .qb], []⟩,
  ⟨-4003104, .mob [.zero, .one, .negOne, .qb, .one], []⟩,
  ⟨4119888, .mob [.zero, .one, .qb, .zero, .negOne], []⟩,
  ⟨1033792, .mob [.zero, .one, .qb, .one, .negOne], []⟩,
  ⟨-550768, .mob [.zero, .one, .qb, .negOne, .one], []⟩,
  ⟨14112, .mob [.zero, .negOne, .zero, .zero, .qb], []⟩,
  ⟨-515680, .mob [.zero, .negOne, .zero, .one, .qb], []⟩,
  ⟨2651808, .mob [.zero, .negOne, .one, .zero, .qb], []⟩,
  ⟨507136, .mob [.zero, .negOne, .one, .one, .qb], []⟩,
  ⟨3760832, .mob [.zero, .qb, .zero, .zero, .negOne], []⟩,
  ⟨-1053280, .mob [.zero, .qb, .zero, .one, .negOne], []⟩,
  ⟨-13152, .mob [.zero, .qb, .one, .zero, .negOne], []⟩,
  ⟨234112, .mob [.zero, .qb, .one, .one, .negOne], []⟩,
  ⟨16704, .mob [.negOne, .zero, .zero, .zero, .qb], []⟩,
  ⟨-295520, .mob [.negOne, .zero, .one, .zero, .qb], []⟩,
  ⟨-542400, .mob [.negOne, .one, .zero, .zero, .qb], []⟩,
  ⟨-6109184, .mob [.negOne, .one, .one, .zero, .qb], []⟩,
  ⟨-67460, .sq [.zero, .zero, .one, .negOne], [.negOne]⟩,
  ⟨-70244, .sq [.zero, .zero, .negOne, .one], [.negOne]⟩,
  ⟨-89120, .sq [.zero, .one, .zero, .negOne], [.negOne]⟩,
  ⟨-1527296, .sq [.zero, .negOne], [.negOne, .one, .one]⟩,
  ⟨-941936, .sq [.zero, .negOne], [.negOne, .one, .negOne]⟩,
  ⟨-659704, .sq [.zero, .negOne], [.negOne, .negOne, .one]⟩,
  ⟨-609128, .sq [.zero, .negOne], [.negOne, .negOne, .negOne]⟩,
  ⟨-67800, .sq [.zero, .zero, .negOne], [.negOne, .one]⟩,
  ⟨12344, .sq [.zero, .zero, .negOne], [.negOne, .negOne]⟩,
  ⟨-207396, .sq [.zero, .one, .negOne], [.zero, .one]⟩,
  ⟨101368, .sq [.zero, .negOne, .one], [.zero, .one]⟩,
  ⟨3289952, .sq [.negOne, .one], [.negOne, .one, .one]⟩,
  ⟨2575640, .sq [.negOne, .one], [.negOne, .one, .negOne]⟩,
  ⟨442848, .sq [.negOne, .one], [.negOne, .negOne, .one]⟩,
  ⟨458024, .sq [.negOne, .one], [.negOne, .negOne, .negOne]⟩,
  ⟨-2584912, .sq [.negOne, .one], [.zero, .one, .one]⟩,
  ⟨96096, .sq [.negOne, .one], [.zero, .one, .negOne]⟩,
  ⟨161680, .sq [.zero, .one, .one, .negOne], [.negOne]⟩,
  ⟨-110568, .sq [.zero, .negOne, .one, .one], [.negOne]⟩,
  ⟨-160984, .sq [.negOne, .zero, .one, .one], [.negOne]⟩,
  ⟨1933584, .mob [.zero, .zero, .qb, .one, .one], []⟩,
  ⟨-1700624, .mob [.zero, .one, .qb, .zero, .one], []⟩,
  ⟨-4176, .sq [.negOne, .one, .one, .one, .one], []⟩,
  ⟨-124664, .sq [.zero, .one, .negOne], [.negOne, .one]⟩,
  ⟨372136, .sq [.zero, .one, .negOne], [.negOne, .negOne]⟩,
  ⟨12944, .sq [.zero, .negOne, .one], [.negOne, .one]⟩,
  ⟨260464, .sq [.zero, .negOne, .one], [.negOne, .negOne]⟩,
  ⟨-8352, .mob [.zero, .zero, .zero, .zero, .qb], []⟩,
  ⟨1226528, .mob [.zero, .zero, .zero, .one, .qb], []⟩,
  ⟨1210304, .mob [.zero, .zero, .zero, .qb, .one], []⟩,
  ⟨672704, .mob [.zero, .zero, .one, .zero, .qb], []⟩,
  ⟨-2488000, .mob [.zero, .zero, .one, .one, .qb], []⟩,
  ⟨254560, .mob [.zero, .zero, .qb, .zero, .one], []⟩,
  ⟨271200, .mob [.zero, .one, .zero, .zero, .qb], []⟩,
  ⟨-233888, .mob [.zero, .one, .zero, .one, .qb], []⟩,
  ⟨3288448, .mob [.zero, .one, .one, .zero, .qb], []⟩,
  ⟨-176, .sq [.zero, .zero, .zero, .negOne, .negOne], []⟩,
  ⟨912, .sq [.zero, .zero, .negOne, .zero, .negOne], []⟩,
  ⟨1280, .sq [.zero, .negOne, .zero, .zero, .negOne], []⟩,
  ⟨517632, .mob [.negOne, .negOne, .negOne, .qa, .qa], []⟩,
  ⟨1105152, .mob [.negOne, .negOne, .qa, .negOne, .qa], []⟩,
  ⟨256000, .mob [.negOne, .negOne, .qa, .qa, .negOne], []⟩,
  ⟨1729152, .mob [.negOne, .qa, .negOne, .negOne, .qa], []⟩,
  ⟨208632, .sq [.zero, .zero, .one, .negOne, .negOne], []⟩,
  ⟨119952, .sq [.zero, .zero, .negOne, .one, .negOne], []⟩,
  ⟨26760, .sq [.zero, .zero, .negOne, .negOne, .one], []⟩,
  ⟨163936, .sq [.zero, .one, .zero, .negOne, .negOne], []⟩,
  ⟨118889, .sq [.zero, .one, .negOne, .zero, .negOne], []⟩,
  ⟨134313, .sq [.zero, .negOne, .zero, .one, .negOne], []⟩,
  ⟨175297, .sq [.zero, .negOne, .zero, .negOne, .one], []⟩,
  ⟨-13239, .sq [.zero, .negOne, .one, .zero, .negOne], []⟩,
  ⟨250152, .sq [.zero, .negOne, .negOne, .zero, .one], []⟩,
  ⟨178834, .sq [.negOne, .zero, .zero, .one, .negOne], []⟩,
  ⟨179530, .sq [.negOne, .zero, .zero, .negOne, .one], []⟩,
  ⟨-12791, .sq [.negOne, .zero, .one, .zero, .negOne], []⟩,
  ⟨251729, .sq [.negOne, .zero, .negOne, .zero, .one], []⟩,
  ⟨-174432, .sq [.negOne, .one, .zero, .zero, .negOne], []⟩,
  ⟨179208, .sq [.negOne, .negOne, .zero, .zero, .one], []⟩]

/-- Rows of the certificate of `i1BLeadGt0K0W5`, part 1. -/
def i1BLeadGt0K0W5Rows1 : List Entry4 := [
  ⟨2602176, .mob [.zero, .negOne, .negOne, .qa, .qa], []⟩,
  ⟨1174208, .mob [.zero, .negOne, .qa, .negOne, .qa], []⟩,
  ⟨-976512, .mob [.zero, .negOne, .qa, .qa, .negOne], []⟩,
  ⟨-224064, .mob [.zero, .qa, .negOne, .negOne, .qa], []⟩,
  ⟨7030912, .mob [.zero, .qa, .negOne, .qa, .one], []⟩,
  ⟨-5683200, .mob [.zero, .qa, .qa, .negOne, .negOne], []⟩,
  ⟨2878144, .mob [.negOne, .zero, .negOne, .qa, .qa], []⟩,
  ⟨1995744, .mob [.negOne, .zero, .qa, .negOne, .qa], []⟩,
  ⟨899584, .mob [.negOne, .zero, .qa, .qa, .negOne], []⟩,
  ⟨-5729792, .mob [.negOne, .one, .negOne, .qa, .qa], []⟩,
  ⟨-5297152, .mob [.negOne, .one, .qa, .negOne, .qa], []⟩,
  ⟨256000, .mob [.negOne, .one, .qa, .qa, .negOne], []⟩,
  ⟨2912448, .mob [.negOne, .negOne, .zero, .qa, .qa], []⟩,
  ⟨609280, .mob [.negOne, .negOne, .one, .qa, .qa], []⟩,
  ⟨2043744, .mob [.negOne, .negOne, .qa, .zero, .qa], []⟩,
  ⟨764160, .mob [.negOne, .negOne, .qa, .one, .qa], []⟩,
  ⟨971456, .mob [.negOne, .qa, .zero, .negOne, .qa], []⟩,
  ⟨-147840, .mob [.negOne, .qa, .zero, .qa, .negOne], []⟩,
  ⟨-5295232, .mob [.negOne, .qa, .one, .negOne, .qa], []⟩,
  ⟨809600, .mob [.negOne, .qa, .negOne, .zero, .qa], []⟩,
  ⟨1322496, .mob [.negOne, .qa, .negOne, .one, .qa], []⟩,
  ⟨6816928, .mob [.qa, .zero, .negOne, .one, .qa], []⟩,
  ⟨292800, .mob [.qa, .one, .negOne, .zero, .qa], []⟩,
  ⟨-55520, .mob [.qa, .negOne, .zero, .negOne, .qa], []⟩,
  ⟨-7566272, .mob [.negOne, .negOne, .negOne, .qb, .qb], []⟩,
  ⟨-4533088, .mob [.negOne, .negOne, .qb, .negOne, .qb], []⟩,
  ⟨-1245952, .mob [.negOne, .negOne, .qb, .qb, .negOne], []⟩,
  ⟨-3605600, .mob [.negOne, .qb, .negOne, .negOne, .qb], []⟩,
  ⟨-299328, .sq [.zero, .one, .one, .negOne, .negOne], []⟩,
  ⟨-136512, .sq [.zero, .one, .negOne, .one, .negOne], []⟩,
  ⟨27008, .sq [.zero, .one, .negOne, .negOne, .one], []⟩,
  ⟨1024, .sq [.zero, .negOne, .one, .one, .negOne], []⟩,
  ⟨132768, .sq [.zero, .negOne, .one, .negOne, .one], []⟩,
  ⟨240064, .sq [.zero, .negOne, .negOne, .one, .one], []⟩,
  ⟨134144, .sq [.negOne, .zero, .one, .negOne, .one], []⟩,
  ⟨218432, .sq [.negOne, .zero, .negOne, .one, .one], []⟩,
  ⟨9888, .sq [.negOne, .one, .zero, .one, .negOne], []⟩,
  ⟨-6160, .sq [.negOne, .one, .zero, .negOne, .one], []⟩,
  ⟨27776, .sq [.negOne, .one, .one, .zero, .negOne], []⟩,
  ⟨-29424, .sq [.negOne, .one, .negOne, .zero, .one], []⟩,
  ⟨194432, .sq [.negOne, .negOne, .zero, .one, .one], []⟩,
  ⟨-59680, .sq [.negOne, .negOne, .one, .zero, .one], []⟩,
  ⟨4078208, .mob [.zero, .zero, .negOne, .qa, .qa], []⟩,
  ⟨931968, .mob [.zero, .zero, .qa, .negOne, .qa], []⟩,
  ⟨-2361728, .mob [.zero, .zero, .qa, .qa, .negOne], []⟩,
  ⟨6137216, .mob [.zero, .one, .negOne, .qa, .qa], []⟩,
  ⟨5687680, .mob [.zero, .one, .qa, .negOne, .qa], []⟩,
  ⟨2380096, .mob [.zero, .one, .qa, .qa, .negOne], []⟩,
  ⟨2322048, .mob [.zero, .negOne, .zero, .qa, .qa], []⟩,
  ⟨5851648, .mob [.zero, .negOne, .one, .qa, .qa], []⟩,
  ⟨-68448, .mob [.zero, .negOne, .qa, .zero, .qa], []⟩,
  ⟨6134240, .mob [.zero, .negOne, .qa, .one, .qa], []⟩,
  ⟨5627008, .mob [.zero, .negOne, .qa, .qa, .one], []⟩,
  ⟨581568, .mob [.zero, .qa, .zero, .negOne, .qa], []⟩,
  ⟨-750464, .mob [.zero, .qa, .zero, .qa, .negOne], []⟩,
  ⟨6159648, .mob [.zero, .qa, .one, .negOne, .qa], []⟩,
  ⟨-892160, .mob [.zero, .qa, .one, .qa, .negOne], []⟩,
  ⟨-1013536, .mob [.zero, .qa, .negOne, .zero, .qa], []⟩,
  ⟨4656832, .mob [.zero, .qa, .negOne, .one, .qa], []⟩,
  ⟨5619200, .mob [.zero, .qa, .qa, .zero, .negOne], []⟩,
  ⟨335360, .mob [.zero, .qa, .qa, .one, .negOne], []⟩,
  ⟨346112, .mob [.negOne, .zero, .zero, .qa, .qa], []⟩,
  ⟨-109824, .mob [.negOne, .zero, .one, .qa, .qa], []⟩,
  ⟨330624, .mob [.negOne, .zero, .qa, .zero, .qa], []⟩,
  ⟨51968, .mob [.negOne, .zero, .qa, .one, .qa], []⟩,
  ⟨-33792, .mob [.negOne, .one, .zero, .qa, .qa], []⟩,
  ⟨-5638144, .mob [.negOne, .one, .one, .qa, .qa], []⟩,
  ⟨1155072, .mob [.negOne, .one, .qa, .zero, .qa], []⟩,
  ⟨-5638144, .mob [.negOne, .one, .qa, .one, .qa], []⟩,
  ⟨1012544, .mob [.negOne, .qa, .zero, .one, .qa], []⟩,
  ⟨871296, .mob [.negOne, .qa, .one, .zero, .qa], []⟩,
  ⟨-5638144, .mob [.negOne, .qa, .one, .one, .qa], []⟩,
  ⟨-40832, .mob [.qa, .zero, .zero, .negOne, .qa], []⟩,
  ⟨488544, .mob [.qa, .zero, .one, .negOne, .qa], []⟩,
  ⟨180640, .mob [.qa, .one, .zero, .negOne, .qa], []⟩,
  ⟨-822076, .sq [.zero, .zero, .negOne, .negOne], [.negOne]⟩,
  ⟨-391816, .sq [.zero, .negOne, .zero, .negOne], [.negOne]⟩,
  ⟨-348864, .sq [.negOne, .zero, .zero, .negOne], [.negOne]⟩,
  ⟨-1948400, .sq [.negOne], [.negOne, .negOne, .negOne, .qb]⟩,
  ⟨-368320, .sq [.negOne], [.negOne, .negOne, .qb, .negOne]⟩,
  ⟨1441472, .mob [.zero, .negOne, .negOne, .qb, .qb], []⟩,
  ⟨2617280, .mob [.zero, .negOne, .qb, .negOne, .qb], []⟩,
  ⟨3158656, .mob [.zero, .negOne, .qb, .qb, .negOne], []⟩,
  ⟨2928832, .mob [.zero, .qb, .negOne, .negOne, .qb], []⟩,
  ⟨2597248, .mob [.zero, .qb, .negOne, .qb, .negOne], []⟩,
  ⟨1747008, .mob [.zero, .qb, .qb, .negOne, .negOne], []⟩,
  ⟨3503104, .mob [.negOne, .zero, .negOne, .qb, .qb], []⟩,
  ⟨2240512, .mob [.negOne, .zero, .qb, .negOne, .qb], []⟩,
  ⟨931200, .mob [.negOne, .zero, .qb, .qb, .negOne], []⟩,
  ⟨62720, .mob [.negOne, .one, .negOne, .qb, .qb], []⟩,
  ⟨-1270272, .mob [.negOne, .one, .qb, .negOne, .qb], []⟩,
  ⟨-2518528, .mob [.negOne, .one, .qb, .qb, .negOne], []⟩,
  ⟨4069504, .mob [.negOne, .negOne, .zero, .qb, .qb], []⟩,
  ⟨-663360, .mob [.negOne, .negOne, .one, .qb, .qb], []⟩,
  ⟨899840, .mob [.negOne, .negOne, .qb, .zero, .qb], []⟩,
  ⟨-369568, .mob [.negOne, .negOne, .qb, .one, .qb], []⟩,
  ⟨696128, .mob [.negOne, .qb, .zero, .negOne, .qb], []⟩,
  ⟨808896, .mob [.negOne, .qb, .zero, .qb, .negOne], []⟩,
  ⟨-366272, .mob [.negOne, .qb, .one, .negOne, .qb], []⟩,
  ⟨777472, .mob [.negOne, .qb, .negOne, .zero, .qb], []⟩,
  ⟨-744160, .mob [.negOne, .qb, .negOne, .one, .qb], []⟩,
  ⟨1118752, .mob [.qb, .zero, .negOne, .negOne, .qb], []⟩,
  ⟨-809728, .mob [.qb, .one, .negOne, .negOne, .qb], []⟩,
  ⟨767040, .mob [.qb, .negOne, .zero, .negOne, .qb], []⟩,
  ⟨163536, .sq [.negOne], [.zero, .negOne, .negOne, .qb]⟩,
  ⟨299856, .sq [.negOne], [.zero, .negOne, .qb, .negOne]⟩,
  ⟨79056, .sq [.negOne], [.zero, .qb, .negOne, .negOne]⟩,
  ⟨346880, .sq [.negOne], [.negOne, .zero, .negOne, .qb]⟩,
  ⟨-55680, .sq [.negOne], [.negOne, .zero, .qb, .negOne]⟩,
  ⟨25152, .sq [.negOne], [.negOne, .one, .negOne, .qb]⟩,
  ⟨-654432, .sq [.negOne], [.negOne, .one, .qb, .negOne]⟩,
  ⟨755072, .sq [.negOne], [.negOne, .negOne, .zero, .qb]⟩,
  ⟨-146896, .sq [.negOne], [.negOne, .negOne, .one, .qb]⟩,
  ⟨86912, .mob [.negOne, .qa], [.negOne, .negOne, .qa]⟩,
  ⟨59088, .st [(1, .evenM)] [(1, .oddM), (3, .oddM)], []⟩,
  ⟨-183688, .st [(2, .oddM)] [(3, .oddM)], []⟩,
  ⟨265848, .sq [.zero, .negOne, .negOne], [.zero, .one]⟩,
  ⟨4218592, .sq [.negOne], [.zero, .zero, .negOne, .qb]⟩,
  ⟨4229728, .sq [.negOne], [.zero, .zero, .qb, .negOne]⟩,
  ⟨-205856, .sq [.negOne], [.zero, .one, .negOne, .qb]⟩,
  ⟨1039712, .sq [.negOne], [.zero, .one, .qb, .negOne]⟩,
  ⟨2586256, .sq [.negOne], [.zero, .negOne, .zero, .qb]⟩,
  ⟨31280, .sq [.negOne], [.zero, .negOne, .one, .qb]⟩,
  ⟨428048, .sq [.negOne], [.zero, .negOne, .qb, .one]⟩,
  ⟨2594000, .sq [.negOne], [.zero, .qb, .zero, .negOne]⟩,
  ⟨1021760, .sq [.negOne], [.zero, .qb, .one, .negOne]⟩,
  ⟨933520, .sq [.negOne], [.zero, .qb, .negOne, .one]⟩,
  ⟨991456, .sq [.negOne], [.negOne, .zero, .one, .qb]⟩,
  ⟨240736, .sq [.negOne], [.negOne, .zero, .qb, .one]⟩,
  ⟨13088, .sq [.negOne], [.negOne, .one, .qb, .one]⟩,
  ⟨-644160, .sq [.negOne], [.negOne, .qb, .zero, .one]⟩,
  ⟨-174208, .sq [.negOne], [.negOne, .qb, .one, .one]⟩,
  ⟨1433664, .sq [.negOne], [.qb, .zero, .zero, .negOne]⟩,
  ⟨277568, .sq [.negOne], [.qb, .zero, .one, .negOne]⟩,
  ⟨40432, .sq [.negOne], [.qb, .zero, .negOne, .one]⟩,
  ⟨-245504, .sq [.negOne], [.qb, .one, .zero, .negOne]⟩,
  ⟨-200384, .sq [.negOne], [.qb, .one, .one, .negOne]⟩,
  ⟨-187296, .sq [.negOne], [.qb, .one, .negOne, .one]⟩,
  ⟨-752064, .sq [.negOne], [.qb, .negOne, .zero, .one]⟩,
  ⟨-174208, .sq [.negOne], [.qb, .negOne, .one, .one]⟩,
  ⟨550296, .st [(1, .oddM)] [(4, .oddM)], []⟩,
  ⟨-135872, .sq [.negOne, .one, .one, .negOne, .one], []⟩,
  ⟨-409280, .sq [.negOne, .one, .negOne, .one, .one], []⟩,
  ⟨-816896, .sq [.negOne, .negOne, .one, .one, .one], []⟩,
  ⟨2962944, .mob [.zero, .zero, .one, .qa, .qa], []⟩,
  ⟨-2278976, .mob [.zero, .zero, .qa, .one, .qa], []⟩,
  ⟨-7684736, .mob [.zero, .zero, .qa, .qa, .one], []⟩,
  ⟨4344896, .mob [.zero, .one, .zero, .qa, .qa], []⟩,
  ⟨5666176, .mob [.zero, .one, .one, .qa, .qa], []⟩,
  ⟨785408, .mob [.zero, .one, .qa, .zero, .qa], []⟩,
  ⟨5666176, .mob [.zero, .one, .qa, .one, .qa], []⟩,
  ⟨3242304, .mob [.zero, .one, .qa, .qa, .one], []⟩,
  ⟨-3995168, .mob [.zero, .qa, .zero, .one, .qa], []⟩,
  ⟨-6379136, .mob [.zero, .qa, .zero, .qa, .one], []⟩,
  ⟨-1211616, .mob [.zero, .qa, .one, .zero, .qa], []⟩,
  ⟨5653376, .mob [.zero, .qa, .one, .one, .qa], []⟩,
  ⟨-5678976, .mob [.qa, .zero, .zero, .one, .qa], []⟩,
  ⟨-719664, .mob [.negOne, .qa], [.negOne, .zero, .qa]⟩,
  ⟨86912, .mob [.negOne, .qa], [.negOne, .one, .qa]⟩,
  ⟨97328, .st [(1, .evenM)] [(4, .oddP)], []⟩,
  ⟨638112, .st [(2, .evenM)] [(3, .oddP)], []⟩,
  ⟨-71664, .st [(2, .oddP)] [(3, .evenM)], []⟩,
  ⟨-355888, .st [(1, .oddM)] [(1, .evenM), (3, .oddM)], []⟩,
  ⟨553524, .st [(2, .evenM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨-163296, .sq [.zero, .one, .negOne, .negOne], [.negOne]⟩,
  ⟨-61544, .sq [.zero, .negOne, .one, .negOne], [.negOne]⟩,
  ⟨44664, .sq [.zero, .negOne, .negOne, .one], [.negOne]⟩,
  ⟨49664, .sq [.negOne, .one, .zero, .negOne], [.negOne]⟩,
  ⟨431756, .st [(1, .evenM)] [(2, .oddM), (2, .oddM)], []⟩,
  ⟨-195528, .st [(1, .evenM)] [(3, .oddM), (1, .oddM)], []⟩,
  ⟨-140928, .sq [.zero, .negOne], [.zero, .negOne, .qb]⟩,
  ⟨125376, .sq [.zero, .negOne], [.zero, .qb, .negOne]⟩,
  ⟨-15520, .sq [.zero, .negOne, .negOne], [.negOne, .one]⟩,
  ⟨275024, .sq [.zero, .negOne, .negOne], [.negOne, .negOne]⟩,
  ⟨-192476, .st [(2, .oddM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨-1073840, .mob [.negOne, .qa], [.zero, .negOne, .qa]⟩,
  ⟨-744240, .mob [.negOne, .qa], [.zero, .qa, .negOne]⟩,
  ⟨352384, .st [(1, .oddM)] [(1, .oddM), (3, .evenM)], []⟩,
  ⟨36216, .st [(1, .oddM)] [(3, .evenM), (1, .oddM)], []⟩,
  ⟨187464, .st [(2, .evenP)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨-189360, .st [(2, .oddP)] [(2, .evenM), (1, .evenM)], []⟩,
  ⟨-312124, .st [(1, .oddM)] [(2, .evenM), (2, .oddM)], []⟩,
  ⟨968000, .mob [.zero, .zero, .negOne, .qb, .qb], []⟩,
  ⟨-5312, .mob [.zero, .zero, .qb, .negOne, .qb], []⟩,
  ⟨-524480, .mob [.zero, .zero, .qb, .qb, .negOne], []⟩,
  ⟨36096, .mob [.zero, .one, .negOne, .qb, .qb], []⟩,
  ⟨1224704, .mob [.zero, .one, .qb, .negOne, .qb], []⟩,
  ⟨2189568, .mob [.zero, .one, .qb, .qb, .negOne], []⟩,
  ⟨792768, .mob [.zero, .negOne, .zero, .qb, .qb], []⟩,
  ⟨-1446080, .mob [.zero, .negOne, .one, .qb, .qb], []⟩,
  ⟨340864, .mob [.zero, .negOne, .qb, .zero, .qb], []⟩,
  ⟨-453632, .mob [.zero, .negOne, .qb, .one, .qb], []⟩,
  ⟨901888, .mob [.zero, .qb, .zero, .negOne, .qb], []⟩,
  ⟨645120, .mob [.zero, .qb, .zero, .qb, .negOne], []⟩,
  ⟨979648, .mob [.zero, .qb, .one, .negOne, .qb], []⟩,
  ⟨1449920, .mob [.zero, .qb, .one, .qb, .negOne], []⟩,
  ⟨-138624, .mob [.zero, .qb, .negOne, .zero, .qb], []⟩,
  ⟨244352, .mob [.zero, .qb, .qb, .zero, .negOne], []⟩,
  ⟨477120, .mob [.zero, .qb, .qb, .one, .negOne], []⟩,
  ⟨-1989568, .mob [.negOne, .zero, .zero, .qb, .qb], []⟩]

/-- Rows of the certificate of `i1BLeadGt0K0W5`, part 2. -/
def i1BLeadGt0K0W5Rows2 : List Entry4 := [
  ⟨-687232, .mob [.negOne, .zero, .qb, .zero, .qb], []⟩,
  ⟨-2430720, .mob [.negOne, .one, .zero, .qb, .qb], []⟩,
  ⟨-1153280, .mob [.negOne, .one, .qb, .zero, .qb], []⟩,
  ⟨-153856, .mob [.negOne, .qb, .one, .zero, .qb], []⟩,
  ⟨-86060, .st [(1, .oddM)] [(2, .oddM), (2, .evenM)], []⟩,
  ⟨-201560, .st [(1, .oddM)] [(3, .oddM), (1, .evenM)], []⟩,
  ⟨233260, .st [(2, .oddM)] [(2, .oddM), (1, .evenM)], []⟩,
  ⟨-1846656, .mob [.negOne, .qa], [.zero, .zero, .qa]⟩,
  ⟨-333312, .mob [.negOne, .qa], [.zero, .one, .qa]⟩,
  ⟨-143872, .sq [.zero, .negOne], [.negOne, .negOne, .qb]⟩,
  ⟨-79488, .sq [.zero, .negOne], [.negOne, .qb, .negOne]⟩,
  ⟨-20816, .st [(2, .oddP)] [(1, .evenM), (2, .evenM)], []⟩,
  ⟨388264, .st [(1, .evenM)] [(3, .oddP), (1, .evenM)], []⟩,
  ⟨507448, .st [(1, .oddM)] [(3, .evenP), (1, .oddM)], []⟩,
  ⟨-120608, .st [(1, .evenM), (1, .evenM)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨4544, .st [(1, .oddM), (1, .oddM)] [(1, .evenM), (2, .evenM)], []⟩,
  ⟨273792, .sq [.negOne, .one], [.qb, .one, .one]⟩,
  ⟨-402176, .sq [.negOne, .one], [.qb, .negOne, .one]⟩,
  ⟨100192, .sq [.negOne, .one, .one, .negOne], [.negOne]⟩,
  ⟨-464, .sq [.negOne, .negOne, .one, .one], [.negOne]⟩,
  ⟨-288320, .sq [.zero, .negOne], [.negOne, .one, .qb]⟩,
  ⟨-102104, .st [(2, .evenP)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨-41192, .st [(1, .oddM)] [(3, .oddP), (1, .oddM)], []⟩,
  ⟨-6544, .sq [.negOne, .one, .negOne], [.negOne, .one]⟩,
  ⟨334724, .st [(2, .evenM)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨697728, .sq [.zero, .zero, .negOne], [.negOne, .qb]⟩,
  ⟨12608, .st [(1, .oddM), (1, .oddM)] [(2, .evenM), (1, .evenM)], []⟩,
  ⟨-5824, .st [(1, .oddM), (1, .evenM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨-1984, .st [(1, .evenM), (1, .oddM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨-137792, .sq [.zero, .negOne], [.negOne, .qb, .one]⟩,
  ⟨309232, .st [(1, .evenM), (1, .oddM)] [(3, .oddM)], []⟩,
  ⟨-277156, .st [(2, .oddM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨1416352, .mob [.zero, .qa], [.zero, .qa, .one]⟩,
  ⟨-570080, .st [(1, .evenM), (1, .evenM)] [(3, .oddP)], []⟩,
  ⟨-134896, .st [(1, .oddM), (1, .oddM)] [(3, .evenP)], []⟩,
  ⟨151740, .st [(1, .evenM)] [(2, .oddP), (2, .evenM)], []⟩,
  ⟨70676, .st [(1, .oddM)] [(2, .evenP), (2, .oddM)], []⟩,
  ⟨-96964, .st [(2, .oddP)] [(2, .evenP), (1, .evenM)], []⟩,
  ⟨-800, .st [(1, .evenM), (1, .evenM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨-17280, .st [(1, .evenM), (1, .oddM)] [(2, .oddM), (1, .evenM)], []⟩,
  ⟨75200, .st [(1, .oddM), (1, .evenM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨-39392, .st [(1, .evenM), (1, .evenM)] [(1, .oddM), (1, .oddM)], [.negOne]⟩,
  ⟨-959808, .mob [.zero, .qa], [.qa, .zero, .one]⟩,
  ⟨-2115488, .mob [.zero, .qa], [.qa, .zero, .negOne]⟩,
  ⟨-165312, .mob [.zero, .qa], [.qa, .one, .negOne]⟩,
  ⟨1051936, .mob [.zero, .qa], [.qa, .negOne, .one]⟩,
  ⟨-133952, .sq [.negOne, .zero, .one], [.qb, .one]⟩,
  ⟨227604, .st [(2, .oddM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨95296, .st [(2, .oddM)] [(2, .oddM)], [.negOne]⟩,
  ⟨19696, .st [(1, .evenM), (1, .oddM)] [(1, .oddM), (1, .evenM)], [.negOne]⟩,
  ⟨-196116, .st [(1, .oddM)] [(2, .oddP), (2, .oddM)], []⟩,
  ⟨56916, .st [(2, .evenP)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨-72560, .st [(1, .oddM), (1, .oddM)] [(3, .evenM)], []⟩,
  ⟨324796, .st [(2, .evenM)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨-306044, .st [(2, .oddM)] [(2, .evenP), (1, .oddM)], []⟩,
  ⟨72372, .st [(2, .oddP)] [(2, .oddP), (1, .evenM)], []⟩,
  ⟨180688, .st [(2, .oddP)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨193468, .st [(2, .oddM)] [(2, .oddP), (1, .oddM)], []⟩,
  ⟨-48384, .st [(1, .evenM)] [(1, .oddM), (2, .oddM)], [.negOne]⟩,
  ⟨167008, .st [(1, .evenM)] [(1, .oddM), (1, .oddM)], [.negOne, .negOne]⟩,
  ⟨449232, .st [(1, .oddM), (1, .evenM)] [(3, .oddM)], []⟩,
  ⟨-2423872, .mob [.zero, .qa, .qa], [.zero, .one]⟩,
  ⟨287792, .st [(2, .oddP)] [(1, .oddM), (2, .oddM)], []⟩,
  ⟨704768, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .one, .one]⟩,
  ⟨710496, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .one, .negOne]⟩,
  ⟨-119616, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .negOne, .one]⟩,
  ⟨-113888, .st [(1, .oddM)] [(1, .oddM)], [.negOne, .negOne, .negOne]⟩,
  ⟨32352, .st [(1, .evenM)] [(1, .oddM), (1, .oddM)], [.negOne, .one]⟩,
  ⟨-5632, .mob [.zero, .zero, .zero, .qb, .qb], []⟩,
  ⟨-732160, .mob [.zero, .zero, .one, .qb, .qb], []⟩,
  ⟨-3584, .mob [.zero, .zero, .qb, .zero, .qb], []⟩,
  ⟨-1179648, .mob [.zero, .zero, .qb, .one, .qb], []⟩,
  ⟨-1186304, .mob [.zero, .zero, .qb, .qb, .one], []⟩,
  ⟨937472, .mob [.zero, .one, .zero, .qb, .qb], []⟩,
  ⟨-2394624, .mob [.zero, .one, .one, .qb, .qb], []⟩,
  ⟨223744, .mob [.zero, .one, .qb, .zero, .qb], []⟩,
  ⟨-1092096, .mob [.zero, .one, .qb, .one, .qb], []⟩,
  ⟨-708272, .st [(1, .oddM)] [(1, .oddM)], [.zero, .one, .one]⟩,
  ⟨-789904, .st [(1, .oddM)] [(1, .oddM)], [.zero, .one, .negOne]⟩,
  ⟨-754208, .st [(1, .oddM)] [(1, .oddM)], [.zero, .negOne, .one]⟩,
  ⟨37280, .st [(1, .evenM)] [(1, .oddM), (1, .oddM)], [.zero, .one]⟩,
  ⟨102112, .st [(1, .oddM)] [(1, .evenM), (2, .oddM)], [.negOne]⟩,
  ⟨66256, .st [(1, .evenM)] [(2, .oddP)], [.zero, .one]⟩,
  ⟨290664, .st [(1, .evenM)] [(2, .oddP)], [.zero, .negOne]⟩,
  ⟨-67328, .st [(1, .oddM)] [(1, .evenM), (1, .oddM)], [.negOne, .negOne]⟩,
  ⟨27872, .st [(2, .evenM)] [(2, .oddP)], [.negOne]⟩,
  ⟨-53504, .st [(1, .evenM), (1, .evenM)] [(2, .oddP)], [.negOne]⟩,
  ⟨-68768, .st [(1, .oddM), (1, .oddM)] [(2, .evenP)], [.negOne]⟩,
  ⟨10624, .st [(2, .evenP)] [(1, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨77728, .st [(1, .evenM), (1, .oddM)] [(1, .evenM), (2, .oddM)], []⟩,
  ⟨512, .st [(1, .oddM), (1, .oddM)] [(2, .oddM), (1, .oddM)], []⟩,
  ⟨44032, .st [(2, .evenP)] [(1, .evenM), (1, .evenM), (1, .oddP)], []⟩,
  ⟨9600, .st [(2, .evenP)] [(1, .oddM), (1, .oddM), (1, .evenP)], []⟩,
  ⟨-98160, .st [(1, .evenM), (1, .oddM)] [(2, .evenM), (1, .oddM)], []⟩,
  ⟨-8128, .st [(1, .oddM), (1, .evenM)] [(1, .oddM), (2, .evenM)], []⟩,
  ⟨27936, .st [(1, .evenM), (1, .oddM)] [(2, .oddM)], [.negOne]⟩,
  ⟨-34848, .st [(1, .oddM)] [(2, .evenM), (1, .oddM)], [.negOne]⟩,
  ⟨-281792, .st [(1, .evenM)] [(2, .oddP)], [.negOne, .one]⟩,
  ⟨5120, .st [(2, .oddP)] [(1, .oddM), (1, .oddM), (1, .evenP)], []⟩,
  ⟨3584, .st [(2, .oddP)] [(1, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨64096, .st [(1, .oddM)] [(2, .oddM), (1, .evenM)], [.negOne]⟩,
  ⟨103248, .st [(1, .oddM)] [(2, .evenP), (1, .oddM)], [.negOne]⟩,
  ⟨28592, .st [(1, .evenM)] [(2, .oddP), (1, .evenM)], [.negOne]⟩,
  ⟨71360, .st [(1, .oddM), (1, .oddM)] [(2, .evenM)], [.negOne]⟩,
  ⟨-229056, .mob [.qa, .negOne, .qb, .negOne, .qa], []⟩,
  ⟨-17184, .sq [.zero, .one, .negOne, .negOne, .negOne], []⟩,
  ⟨-18256, .sq [.zero, .negOne, .one, .negOne, .negOne], []⟩,
  ⟨-16800, .sq [.zero, .negOne, .negOne, .one, .negOne], []⟩,
  ⟨-12816, .sq [.zero, .negOne, .negOne, .negOne, .one], []⟩,
  ⟨-78736, .sq [.negOne, .zero, .one, .negOne, .negOne], []⟩,
  ⟨-43120, .sq [.negOne, .zero, .negOne, .one, .negOne], []⟩,
  ⟨-9040, .sq [.negOne, .zero, .negOne, .negOne, .one], []⟩,
  ⟨-3616, .sq [.negOne, .one, .negOne, .zero, .negOne], []⟩,
  ⟨-80512, .sq [.negOne, .negOne, .zero, .one, .negOne], []⟩,
  ⟨-7568, .sq [.negOne, .negOne, .zero, .negOne, .one], []⟩,
  ⟨-4704, .sq [.negOne, .negOne, .one, .zero, .negOne], []⟩,
  ⟨-8400, .sq [.negOne, .negOne, .negOne, .zero, .one], []⟩,
  ⟨-256000, .mob [.negOne, .negOne, .qa, .qa, .qb], []⟩,
  ⟨-256000, .mob [.negOne, .negOne, .qa, .qb, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .negOne, .qb, .qa, .qa], []⟩,
  ⟨-213504, .mob [.negOne, .qa, .negOne, .qa, .qb], []⟩,
  ⟨-213504, .mob [.negOne, .qa, .negOne, .qb, .qa], []⟩,
  ⟨-213504, .mob [.negOne, .qa, .qb, .negOne, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .qb, .negOne, .qa, .qa], []⟩,
  ⟨-213504, .mob [.negOne, .qb, .qa, .negOne, .qa], []⟩,
  ⟨-33792, .mob [.qa, .negOne, .qa, .negOne, .qb], []⟩,
  ⟨-4096, .mob [.qa, .qa, .negOne, .negOne, .qb], []⟩,
  ⟨1024, .sq [.negOne, .one, .one, .negOne, .negOne], []⟩,
  ⟨-3200, .sq [.negOne, .one, .negOne, .one, .negOne], []⟩,
  ⟨-10496, .sq [.negOne, .one, .negOne, .negOne, .one], []⟩,
  ⟨-8448, .sq [.negOne, .negOne, .one, .one, .negOne], []⟩,
  ⟨-29440, .sq [.negOne, .negOne, .one, .negOne, .one], []⟩,
  ⟨-56832, .sq [.negOne, .negOne, .negOne, .one, .one], []⟩,
  ⟨45312, .mob [.zero, .negOne, .qa, .qa, .qb], []⟩,
  ⟨45312, .mob [.zero, .negOne, .qa, .qb, .qa], []⟩,
  ⟨45312, .mob [.zero, .negOne, .qb, .qa, .qa], []⟩,
  ⟨-24960, .mob [.zero, .qa, .negOne, .qa, .qb], []⟩,
  ⟨-24960, .mob [.zero, .qa, .negOne, .qb, .qa], []⟩,
  ⟨194816, .mob [.zero, .qa, .qa, .negOne, .qb], []⟩,
  ⟨202496, .mob [.zero, .qa, .qa, .qb, .negOne], []⟩,
  ⟨-14848, .mob [.zero, .qa, .qb, .negOne, .qa], []⟩,
  ⟨101248, .mob [.zero, .qa, .qb, .qa, .negOne], []⟩,
  ⟨57856, .mob [.zero, .qb, .negOne, .qa, .qa], []⟩,
  ⟨-14848, .mob [.zero, .qb, .qa, .negOne, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .one, .qa, .qa, .qb], []⟩,
  ⟨-256000, .mob [.negOne, .one, .qa, .qb, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .one, .qb, .qa, .qa], []⟩,
  ⟨-213504, .mob [.negOne, .qa, .one, .qa, .qb], []⟩,
  ⟨-213504, .mob [.negOne, .qa, .one, .qb, .qa], []⟩,
  ⟨-2048, .mob [.negOne, .qa, .qb, .zero, .qa], []⟩,
  ⟨-213504, .mob [.negOne, .qa, .qb, .one, .qa], []⟩,
  ⟨-4096, .mob [.negOne, .qb, .zero, .qa, .qa], []⟩,
  ⟨-256000, .mob [.negOne, .qb, .one, .qa, .qa], []⟩,
  ⟨-2048, .mob [.negOne, .qb, .qa, .zero, .qa], []⟩,
  ⟨-213504, .mob [.negOne, .qb, .qa, .one, .qa], []⟩,
  ⟨-180992, .mob [.qa, .zero, .negOne, .qa, .qb], []⟩,
  ⟨-180992, .mob [.qa, .zero, .negOne, .qb, .qa], []⟩,
  ⟨-238976, .mob [.qa, .zero, .qa, .negOne, .qb], []⟩,
  ⟨-93952, .mob [.qa, .zero, .qb, .negOne, .qa], []⟩,
  ⟨-127488, .mob [.qa, .one, .negOne, .qa, .qb], []⟩,
  ⟨-127488, .mob [.qa, .one, .negOne, .qb, .qa], []⟩,
  ⟨-31744, .mob [.qa, .one, .qa, .negOne, .qb], []⟩,
  ⟨-292800, .mob [.qa, .one, .qb, .negOne, .qa], []⟩,
  ⟨-383360, .mob [.qa, .negOne, .zero, .qa, .qb], []⟩,
  ⟨-383360, .mob [.qa, .negOne, .zero, .qb, .qa], []⟩,
  ⟨27904, .mob [.qa, .negOne, .qa, .zero, .qb], []⟩,
  ⟨-69632, .mob [.qa, .negOne, .qa, .one, .qb], []⟩,
  ⟨-183808, .mob [.qa, .qa, .zero, .negOne, .qb], []⟩,
  ⟨-67584, .mob [.qa, .qa, .one, .negOne, .qb], []⟩,
  ⟨-33792, .mob [.qa, .qa, .negOne, .zero, .qb], []⟩,
  ⟨-67584, .mob [.qa, .qa, .negOne, .one, .qb], []⟩,
  ⟨28224, .sq [.zero, .negOne, .negOne, .negOne], [.negOne]⟩,
  ⟨-9408, .sq [.negOne, .negOne, .zero, .negOne], [.negOne]⟩,
  ⟨-75776, .sq [.negOne], [.negOne, .negOne, .qb, .qb]⟩,
  ⟨37888, .sq [.negOne], [.negOne, .qb, .negOne, .qb]⟩,
  ⟨-75776, .sq [.negOne], [.negOne, .qb, .qb, .negOne]⟩,
  ⟨33792, .sq [.negOne], [.qb, .negOne, .negOne, .qb]⟩,
  ⟨73216, .sq [.negOne], [.qb, .negOne, .qb, .negOne]⟩,
  ⟨-227328, .mob [.negOne, .qb, .qb, .qb, .negOne], []⟩,
  ⟨100352, .mob [.qb, .negOne, .qb, .negOne, .qb], []⟩,
  ⟨-46848, .sq [.negOne], [.zero, .negOne, .qb, .qb]⟩,
  ⟨-60544, .sq [.negOne], [.zero, .qb, .negOne, .qb]⟩,
  ⟨-98816, .sq [.negOne], [.zero, .qb, .qb, .negOne]⟩,
  ⟨37888, .sq [.negOne], [.negOne, .one, .qb, .qb]⟩,
  ⟨17408, .sq [.negOne], [.negOne, .qb, .zero, .qb]⟩,
  ⟨37888, .sq [.negOne], [.negOne, .qb, .one, .qb]⟩,
  ⟨37888, .sq [.negOne], [.negOne, .qb, .qb, .one]⟩,
  ⟨-539264, .sq [.negOne], [.qb, .zero, .negOne, .qb]⟩,
  ⟨44288, .sq [.negOne], [.qb, .zero, .qb, .negOne]⟩,
  ⟨4096, .sq [.negOne], [.qb, .one, .negOne, .qb]⟩,
  ⟨37888, .sq [.negOne], [.qb, .negOne, .one, .qb]⟩,
  ⟨27136, .sq [.negOne], [.qb, .negOne, .qb, .one]⟩,
  ⟨-37888, .sq [.negOne], [.qb, .qb, .one, .negOne]⟩,
  ⟨-454656, .mob [.negOne, .negOne, .qb, .qb, .qb], []⟩,
  ⟨101248, .mob [.zero, .qa, .qb, .qa, .one], []⟩,
  ⟨-112896, .mob [.qa, .zero, .qb, .one, .qa], []⟩,
  ⟨-165312, .mob [.qa, .one, .qb, .zero, .qa], []⟩,
  ⟨-128000, .sq [.negOne], [.negOne, .negOne, .qa, .qa]⟩,
  ⟨-106752, .sq [.negOne], [.negOne, .qa, .negOne, .qa]⟩,
  ⟨-5600, .st [(1, .evenM)] [(1, .oddM), (1, .oddP), (2, .oddM)], []⟩]

/-- Rows of the certificate of `i1BLeadGt0K0W5`, part 3. -/
def i1BLeadGt0K0W5Rows3 : List Entry4 := [
  ⟨-9664, .st [(1, .evenM)] [(1, .oddM), (2, .oddP), (1, .oddM)], []⟩,
  ⟨45312, .mob [.zero, .one, .qa, .qa, .qb], []⟩,
  ⟨45312, .mob [.zero, .one, .qa, .qb, .qa], []⟩,
  ⟨45312, .mob [.zero, .one, .qb, .qa, .qa], []⟩,
  ⟨9472, .mob [.zero, .qa, .zero, .qa, .qb], []⟩,
  ⟨9472, .mob [.zero, .qa, .zero, .qb, .qa], []⟩,
  ⟨-6016, .mob [.zero, .qa, .one, .qa, .qb], []⟩,
  ⟨-6016, .mob [.zero, .qa, .one, .qb, .qa], []⟩,
  ⟨18944, .mob [.zero, .qa, .qa, .zero, .qb], []⟩,
  ⟨232704, .mob [.zero, .qa, .qa, .one, .qb], []⟩,
  ⟨202496, .mob [.zero, .qa, .qa, .qb, .one], []⟩,
  ⟨-32768, .mob [.zero, .qa, .qb, .zero, .qa], []⟩,
  ⟨-48640, .mob [.zero, .qa, .qb, .one, .qa], []⟩,
  ⟨-65536, .mob [.zero, .qb, .zero, .qa, .qa], []⟩,
  ⟨-9728, .mob [.zero, .qb, .one, .qa, .qa], []⟩,
  ⟨-32768, .mob [.zero, .qb, .qa, .zero, .qa], []⟩,
  ⟨-48640, .mob [.zero, .qb, .qa, .one, .qa], []⟩,
  ⟨-180992, .mob [.qa, .zero, .one, .qa, .qb], []⟩,
  ⟨-180992, .mob [.qa, .zero, .one, .qb, .qa], []⟩,
  ⟨-6528, .mob [.qa, .zero, .qa, .one, .qb], []⟩,
  ⟨-255872, .mob [.qa, .one, .zero, .qa, .qb], []⟩,
  ⟨-255872, .mob [.qa, .one, .zero, .qb, .qa], []⟩,
  ⟨27904, .mob [.qa, .one, .qa, .zero, .qb], []⟩,
  ⟨-67584, .mob [.qa, .one, .qa, .one, .qb], []⟩,
  ⟨72192, .mob [.qa, .qa, .zero, .one, .qb], []⟩,
  ⟨-33792, .mob [.qa, .qa, .one, .zero, .qb], []⟩,
  ⟨-131072, .mob [.qa, .qa, .one, .one, .qb], []⟩,
  ⟨20608, .sq [.negOne], [.zero, .negOne, .qa, .qa]⟩,
  ⟨6336, .sq [.negOne], [.zero, .qa, .negOne, .qa]⟩,
  ⟨177152, .sq [.negOne], [.zero, .qa, .qa, .negOne]⟩,
  ⟨-2048, .sq [.negOne], [.negOne, .zero, .qa, .qa]⟩,
  ⟨-128000, .sq [.negOne], [.negOne, .one, .qa, .qa]⟩,
  ⟨-1024, .sq [.negOne], [.negOne, .qa, .zero, .qa]⟩,
  ⟨-106752, .sq [.negOne], [.negOne, .qa, .one, .qa]⟩,
  ⟨514816, .sq [.negOne], [.qa, .zero, .negOne, .qa]⟩,
  ⟨-63744, .sq [.negOne], [.qa, .one, .negOne, .qa]⟩,
  ⟨1691392, .sq [.negOne], [.zero, .zero, .qa, .qa]⟩,
  ⟨22656, .sq [.negOne], [.zero, .one, .qa, .qa]⟩,
  ⟨853376, .sq [.negOne], [.zero, .qa, .zero, .qa]⟩,
  ⟨-60736, .sq [.negOne], [.zero, .qa, .one, .qa]⟩,
  ⟨806272, .sq [.negOne], [.qa, .zero, .zero, .qa]⟩,
  ⟨21888, .st [(1, .oddM)] [(1, .oddM), (3, .evenP)], []⟩,
  ⟨33600, .sq [.negOne, .negOne, .negOne], [.zero, .one]⟩,
  ⟨-28416, .sq [.negOne, .negOne, .negOne], [.negOne, .one]⟩,
  ⟨3664, .st [(2, .oddM)] [(2, .oddM), (1, .evenP)], []⟩,
  ⟨-2144, .st [(1, .oddM)] [(1, .evenM), (2, .evenP), (1, .oddM)], []⟩,
  ⟨-217504, .st [(1, .oddM)] [(1, .oddM), (3, .oddP)], []⟩,
  ⟨-47872, .sq [.zero, .negOne, .negOne], [.negOne, .qb]⟩,
  ⟨7968, .st [(1, .oddM)] [(1, .evenM), (1, .evenP), (2, .oddM)], []⟩,
  ⟨434144, .st [(2, .evenM)] [(2, .evenM), (1, .oddP)], []⟩,
  ⟨3280, .st [(2, .oddM)] [(2, .oddM), (1, .oddP)], []⟩,
  ⟨8928, .st [(1, .oddM)] [(1, .evenM), (2, .oddP), (1, .oddM)], []⟩,
  ⟨-2048, .mob [.negOne, .qa], [.zero, .qa, .qb]⟩,
  ⟨-2048, .mob [.negOne, .qa], [.zero, .qb, .qa]⟩,
  ⟨58112, .sq [.zero, .negOne], [.negOne, .qb, .qb]⟩,
  ⟨216064, .st [(1, .oddM)] [(2, .oddM), (2, .evenP)], []⟩,
  ⟨215392, .st [(1, .oddM)] [(3, .oddM), (1, .evenP)], []⟩,
  ⟨2624, .st [(2, .oddP)] [(2, .evenM), (1, .evenP)], []⟩,
  ⟨-5600, .st [(1, .evenM)] [(1, .oddM), (1, .evenP), (2, .oddM)], []⟩,
  ⟨8272, .st [(1, .evenM)] [(1, .oddM), (2, .evenP), (1, .oddM)], []⟩,
  ⟨-2656, .st [(1, .evenM)] [(2, .oddM), (1, .oddP), (1, .oddM)], []⟩,
  ⟨1008, .st [(1, .oddM)] [(1, .evenM), (2, .oddM), (1, .evenM)], []⟩,
  ⟨7968, .st [(1, .oddM)] [(1, .evenM), (1, .oddP), (2, .oddM)], []⟩,
  ⟨-102400, .mob [.zero, .qb, .negOne, .qb, .qb], []⟩,
  ⟨-102400, .mob [.zero, .qb, .qb, .negOne, .qb], []⟩,
  ⟨151552, .mob [.negOne, .qb, .zero, .qb, .qb], []⟩,
  ⟨151552, .mob [.negOne, .qb, .qb, .zero, .qb], []⟩,
  ⟨37888, .sq [.negOne, .one], [.qb, .qb, .one]⟩,
  ⟨5856, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (2, .oddP)], []⟩,
  ⟨-2656, .st [(1, .evenM)] [(1, .oddM), (2, .oddM), (1, .oddP)], []⟩,
  ⟨768, .st [(2, .evenP)] [(2, .evenM), (1, .oddP)], []⟩,
  ⟨2240, .st [(2, .oddP)] [(2, .evenM), (1, .oddP)], []⟩,
  ⟨3232, .st [(1, .oddM), (1, .oddM)] [(1, .evenM), (2, .evenP)], []⟩,
  ⟨-442464, .sq [.zero, .negOne], [.qa, .zero, .qa]⟩,
  ⟨216160, .st [(1, .oddM)] [(3, .oddM), (1, .oddP)], []⟩,
  ⟨-8640, .st [(1, .evenM)] [(2, .oddP), (1, .oddM), (1, .oddM)], []⟩,
  ⟨-87072, .st [(1, .evenM)] [(1, .oddM), (2, .evenM), (1, .oddM)], []⟩,
  ⟨60480, .st [(1, .evenM)] [(1, .oddM), (2, .oddM), (1, .evenM)], []⟩,
  ⟨-46464, .sq [.zero, .negOne], [.qa, .qa, .negOne]⟩,
  ⟨-3520, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (2, .evenP)], []⟩,
  ⟨-2656, .st [(1, .evenM)] [(1, .oddM), (2, .oddM), (1, .evenP)], []⟩,
  ⟨-3792, .st [(1, .oddM)] [(1, .evenM), (1, .oddM), (2, .evenP)], []⟩,
  ⟨-2944, .st [(1, .oddM)] [(1, .oddM), (1, .evenP), (2, .evenM)], []⟩,
  ⟨-13888, .st [(1, .oddM)] [(1, .oddM), (2, .evenP), (1, .evenM)], []⟩,
  ⟨-1056, .st [(1, .oddM)] [(2, .evenM), (1, .evenP), (1, .oddM)], []⟩,
  ⟨2368, .st [(1, .oddM), (1, .oddM)] [(1, .evenM), (1, .evenM), (1, .evenM)], []⟩,
  ⟨-18528, .sq [.zero, .negOne], [.qa, .negOne, .qa]⟩,
  ⟨-1504, .st [(1, .evenM)] [(2, .evenP), (1, .oddM), (1, .oddM)], []⟩,
  ⟨-2656, .st [(1, .evenM)] [(2, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨-1840, .st [(1, .oddM)] [(1, .evenM), (1, .oddM), (2, .evenM)], []⟩,
  ⟨5120, .st [(1, .oddM)] [(1, .evenM), (2, .evenM), (1, .oddM)], []⟩,
  ⟨-2944, .st [(1, .oddM)] [(1, .oddM), (2, .evenM), (1, .evenM)], []⟩,
  ⟨-976, .st [(1, .oddM)] [(2, .evenM), (1, .oddM), (1, .evenM)], []⟩,
  ⟨-768, .st [(1, .evenM)] [(3, .oddP), (1, .oddP)], []⟩,
  ⟨-21888, .st [(1, .evenM)] [(1, .evenM), (1, .oddP), (2, .evenM)], []⟩,
  ⟨-2112, .st [(1, .evenM)] [(1, .evenM), (2, .evenM), (1, .oddP)], []⟩,
  ⟨-5216, .st [(1, .evenM)] [(1, .evenM), (2, .oddP), (1, .evenM)], []⟩,
  ⟨-2112, .st [(1, .evenM)] [(2, .evenM), (1, .evenM), (1, .oddP)], []⟩,
  ⟨-2944, .st [(1, .oddM)] [(1, .oddM), (1, .oddP), (2, .evenM)], []⟩,
  ⟨11072, .st [(1, .oddM)] [(1, .oddM), (2, .oddP), (1, .evenM)], []⟩,
  ⟨-1056, .st [(1, .oddM)] [(2, .evenM), (1, .oddP), (1, .oddM)], []⟩,
  ⟨-1184, .st [(1, .oddM)] [(1, .evenM), (1, .evenM), (1, .evenM), (1, .oddM)], []⟩,
  ⟨15008, .sq [.zero, .negOne], [.qa, .one, .qa]⟩,
  ⟨41088, .sq [.zero, .negOne], [.qa, .qa, .one]⟩,
  ⟨-2656, .st [(1, .evenM)] [(2, .oddM), (1, .evenP), (1, .oddM)], []⟩,
  ⟨-2656, .st [(1, .evenM)] [(2, .oddM), (1, .oddM), (1, .evenP)], []⟩,
  ⟨-59328, .st [(1, .evenM)] [(1, .evenM), (2, .oddM), (1, .oddM)], []⟩,
  ⟨-45552, .st [(1, .evenM)] [(1, .oddM), (1, .evenM), (2, .oddM)], []⟩,
  ⟨-1856, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (1, .evenM), (1, .evenM)], []⟩,
  ⟨-14464, .mob [.zero, .qa], [.qa, .zero, .qb]⟩,
  ⟨-33792, .mob [.zero, .qa], [.qa, .one, .qb]⟩,
  ⟨-928, .st [(1, .oddM)] [(2, .oddM), (1, .evenM), (1, .evenM)], []⟩,
  ⟨-128, .st [(1, .oddM), (1, .evenM)] [(1, .evenM), (1, .oddM), (1, .evenM)], []⟩,
  ⟨512, .st [(1, .evenM), (1, .evenM)] [(1, .oddM), (1, .oddM), (1, .oddP)], []⟩,
  ⟨256, .st [(1, .evenM)] [(2, .oddP), (1, .evenM), (1, .evenP)], []⟩,
  ⟨-512, .st [(1, .evenM)] [(1, .oddM), (1, .oddM), (1, .oddP), (1, .evenM)], []⟩]

/-- The certificate of `i1BLeadGt0K0W5`. -/
def i1BLeadGt0K0W5Cert : Cert4 where
  scale := 512
  rows :=
    i1BLeadGt0K0W5Rows0 ++ (i1BLeadGt0K0W5Rows1 ++ (i1BLeadGt0K0W5Rows2 ++ (i1BLeadGt0K0W5Rows3)))
  rest := [
  (-779808, [.zero, .zero, .zero, .zero, .one]),
  (-685221, [.zero, .zero, .zero, .zero, .negOne]),
  (-1763712, [.zero, .zero, .zero, .one, .one]), (221202, [.zero, .zero, .zero, .one, .negOne]),
  (223260, [.zero, .zero, .zero, .negOne, .one]),
  (-396168, [.zero, .zero, .zero, .negOne, .negOne]),
  (-1777712, [.zero, .zero, .one, .zero, .one]), (1079978, [.zero, .zero, .one, .zero, .negOne]),
  (8478784, [.zero, .zero, .one, .one, .one]), (11035652, [.zero, .zero, .one, .one, .negOne]),
  (11740474, [.zero, .zero, .one, .negOne, .one]),
  (273152, [.zero, .zero, .one, .negOne, .negOne]),
  (-1208552, [.zero, .zero, .negOne, .zero, .one]),
  (286708, [.zero, .zero, .negOne, .zero, .negOne]),
  (10504940, [.zero, .zero, .negOne, .one, .one]),
  (-1439424, [.zero, .zero, .negOne, .one, .negOne]),
  (-1212688, [.zero, .zero, .negOne, .negOne, .one]),
  (-4359196, [.zero, .zero, .negOne, .negOne, .negOne]),
  (-370864, [.zero, .one, .zero, .zero, .one]), (1909913, [.zero, .one, .zero, .zero, .negOne]),
  (4249632, [.zero, .one, .zero, .one, .one]), (7786896, [.zero, .one, .zero, .one, .negOne]),
  (7942299, [.zero, .one, .zero, .negOne, .one]),
  (-4011160, [.zero, .one, .zero, .negOne, .negOne]),
  (1416544, [.zero, .one, .one, .zero, .one]), (1661512, [.zero, .one, .one, .zero, .negOne]),
  (1952816, [.zero, .one, .one, .one, .negOne]), (-49448, [.zero, .one, .one, .negOne, .one]),
  (-12383872, [.zero, .one, .one, .negOne, .negOne]),
  (6430451, [.zero, .one, .negOne, .zero, .one]),
  (-407103, [.zero, .one, .negOne, .zero, .negOne]),
  (-3646792, [.zero, .one, .negOne, .one, .one]),
  (-13783592, [.zero, .one, .negOne, .one, .negOne]),
  (-13539264, [.zero, .one, .negOne, .negOne, .one]),
  (-14135304, [.zero, .one, .negOne, .negOne, .negOne]),
  (-609529, [.zero, .negOne, .zero, .zero, .one]),
  (485348, [.zero, .negOne, .zero, .zero, .negOne]),
  (7644328, [.zero, .negOne, .zero, .one, .one]),
  (-8786035, [.zero, .negOne, .zero, .one, .negOne]),
  (-8426563, [.zero, .negOne, .zero, .negOne, .one]),
  (-1076476, [.zero, .negOne, .zero, .negOne, .negOne]),
  (5274638, [.zero, .negOne, .one, .zero, .one]),
  (-2245071, [.zero, .negOne, .one, .zero, .negOne]),
  (-9295656, [.zero, .negOne, .one, .one, .one]),
  (-13615128, [.zero, .negOne, .one, .one, .negOne]),
  (-11627120, [.zero, .negOne, .one, .negOne, .one]),
  (-6608176, [.zero, .negOne, .one, .negOne, .negOne]),
  (-11143232, [.zero, .negOne, .negOne, .zero, .one]),
  (5994408, [.zero, .negOne, .negOne, .zero, .negOne]),
  (-12516528, [.zero, .negOne, .negOne, .one, .one]),
  (-7587032, [.zero, .negOne, .negOne, .one, .negOne]),
  (-3211056, [.zero, .negOne, .negOne, .negOne, .one]),
  (-3881536, [.zero, .negOne, .negOne, .negOne, .negOne]),
  (925887, [.negOne, .zero, .zero, .zero, .one]),
  (-193132, [.negOne, .zero, .zero, .zero, .negOne]),
  (5360480, [.negOne, .zero, .zero, .one, .one]),
  (-4488666, [.negOne, .zero, .zero, .one, .negOne]),
  (-4975362, [.negOne, .zero, .zero, .negOne, .one]),
  (-9857004, [.negOne, .zero, .zero, .negOne, .negOne]),
  (3947358, [.negOne, .zero, .one, .zero, .one]),
  (-5326175, [.negOne, .zero, .one, .zero, .negOne]),
  (-9310384, [.negOne, .zero, .one, .one, .one]),
  (-10034824, [.negOne, .zero, .one, .one, .negOne]),
  (-6718192, [.negOne, .zero, .one, .negOne, .one]),
  (-13095216, [.negOne, .zero, .one, .negOne, .negOne]),
  (-4904703, [.negOne, .zero, .negOne, .zero, .one]),
  (-1779808, [.negOne, .zero, .negOne, .zero, .negOne]),
  (-10522208, [.negOne, .zero, .negOne, .one, .one]),
  (-8118760, [.negOne, .zero, .negOne, .one, .negOne]),
  (-1552472, [.negOne, .zero, .negOne, .negOne, .one]),
  (9912328, [.negOne, .zero, .negOne, .negOne, .negOne]),
  (-2899008, [.negOne, .one, .zero, .zero, .one]),
  (2578504, [.negOne, .one, .zero, .zero, .negOne]),
  (-5360808, [.negOne, .one, .zero, .one, .one]),
  (-1449768, [.negOne, .one, .zero, .one, .negOne]),
  (-1070032, [.negOne, .one, .zero, .negOne, .one]),
  (-2890976, [.negOne, .one, .zero, .negOne, .negOne]),
  (-1613448, [.negOne, .one, .one, .zero, .one]),
  (-2637856, [.negOne, .one, .one, .zero, .negOne]), (4176, [.negOne, .one, .one, .one, .one]),
  (-8352, [.negOne, .one, .one, .one, .negOne]), (-341312, [.negOne, .one, .one, .negOne, .one]),
  (-3951840, [.negOne, .one, .one, .negOne, .negOne]),
  (-3827712, [.negOne, .one, .negOne, .zero, .one]),
  (-6060736, [.negOne, .one, .negOne, .zero, .negOne]),
  (-1012480, [.negOne, .one, .negOne, .one, .one]),
  (8958512, [.negOne, .one, .negOne, .one, .negOne]),
  (8463792, [.negOne, .one, .negOne, .negOne, .one]),
  (17151080, [.negOne, .one, .negOne, .negOne, .negOne]),
  (849384, [.negOne, .negOne, .zero, .zero, .one]),
  (8228440, [.negOne, .negOne, .zero, .zero, .negOne]),
  (-8239024, [.negOne, .negOne, .zero, .one, .one]),
  (195888, [.negOne, .negOne, .zero, .one, .negOne]),
  (-2925368, [.negOne, .negOne, .zero, .negOne, .one]),
  (6478560, [.negOne, .negOne, .zero, .negOne, .negOne]),
  (-4360352, [.negOne, .negOne, .one, .zero, .one]),
  (-6386904, [.negOne, .negOne, .one, .zero, .negOne]),
  (-2013408, [.negOne, .negOne, .one, .one, .one]),
  (17292592, [.negOne, .negOne, .one, .one, .negOne]),
  (16025376, [.negOne, .negOne, .one, .negOne, .one]),
  (34801616, [.negOne, .negOne, .one, .negOne, .negOne]),
  (3288272, [.negOne, .negOne, .negOne, .zero, .one]),
  (-41912, [.negOne, .negOne, .negOne, .zero, .negOne]),
  (22687984, [.negOne, .negOne, .negOne, .one, .one]),
  (29892280, [.negOne, .negOne, .negOne, .one, .negOne]),
  (9956160, [.negOne, .negOne, .negOne, .negOne, .one]),
  (18944992, [.negOne, .negOne, .negOne, .negOne, .negOne])]

/-- The value of `i1BLeadGt0K0W5`. -/
theorem i1BLeadGt0K0W5_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K0W5 =
    HplCertK.val
      [(7, ⟨-13, 1⟩), (15, ⟨1, 2⟩), (18, ⟨-1, 79⟩), (20, ⟨1, 3⟩)] :=
  Cert4.eval_eq i1BLeadGt0K0W5Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 0`: the words with the constant `1`, without denominators. -/
def i1BLeadGt0K0 : List (ℤ × List Letter4) := [
  (-7, [.zero, .zero, .zero, .one]), (7, [.zero, .zero, .zero, .negOne]),
  (14, [.zero, .zero, .one, .one]), (-5, [.zero, .zero, .one, .negOne]),
  (-5, [.zero, .zero, .negOne, .one]), (8, [.zero, .zero, .negOne, .negOne]),
  (2, [.zero, .one, .zero, .negOne]), (-4, [.zero, .one, .one, .negOne]),
  (-4, [.zero, .one, .negOne, .one]), (5, [.zero, .negOne, .zero, .one]),
  (-3, [.zero, .negOne, .zero, .negOne]), (-4, [.zero, .negOne, .one, .one]),
  (3, [.negOne, .zero, .zero, .one]), (-3, [.negOne, .zero, .zero, .negOne]),
  (-2, [.negOne, .zero, .one, .negOne]), (-2, [.negOne, .zero, .negOne, .one])]

/-- The certificate of `i1BLeadGt0K0`. -/
def i1BLeadGt0K0Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-7, [.zero, .zero, .zero, .one]), (7, [.zero, .zero, .zero, .negOne]),
  (14, [.zero, .zero, .one, .one]), (-5, [.zero, .zero, .one, .negOne]),
  (-5, [.zero, .zero, .negOne, .one]), (8, [.zero, .zero, .negOne, .negOne]),
  (2, [.zero, .one, .zero, .negOne]), (-4, [.zero, .one, .one, .negOne]),
  (-4, [.zero, .one, .negOne, .one]), (5, [.zero, .negOne, .zero, .one]),
  (-3, [.zero, .negOne, .zero, .negOne]), (-4, [.zero, .negOne, .one, .one]),
  (3, [.negOne, .zero, .zero, .one]), (-3, [.negOne, .zero, .zero, .negOne]),
  (-2, [.negOne, .zero, .one, .negOne]), (-2, [.negOne, .zero, .negOne, .one])]

/-- The value of `i1BLeadGt0K0`. -/
theorem i1BLeadGt0K0_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K0 =
    HplCertK.val
      [(9, ⟨1, 79⟩), (10, ⟨-1, 1⟩)] :=
  Cert4.eval_eq i1BLeadGt0K0Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 0`: the words with the constant `ζ(2)`, without denominators. -/
def i1BLeadGt0K1 : List (ℤ × List Letter4) := [
  (6, [.zero, .zero, .one]), (-6, [.zero, .zero, .negOne]), (-3, [.zero, .one]),
  (7, [.zero, .one, .one]), (-4, [.zero, .one, .negOne]), (3, [.zero, .negOne]),
  (-4, [.zero, .negOne, .one]), (1, [.zero, .negOne, .negOne]), (3, [.negOne, .zero, .one]),
  (-3, [.negOne, .zero, .negOne])]

/-- The certificate of `i1BLeadGt0K1`. -/
def i1BLeadGt0K1Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (6, [.zero, .zero, .one]), (-6, [.zero, .zero, .negOne]), (-3, [.zero, .one]),
  (7, [.zero, .one, .one]), (-4, [.zero, .one, .negOne]), (3, [.zero, .negOne]),
  (-4, [.zero, .negOne, .one]), (1, [.zero, .negOne, .negOne]), (3, [.negOne, .zero, .one]),
  (-3, [.negOne, .zero, .negOne])]

/-- The value of `i1BLeadGt0K1`. -/
theorem i1BLeadGt0K1_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K1 =
    HplCertK.val
      [(3, ⟨-1, 3⟩), (5, ⟨5, 0⟩), (6, ⟨1, 3⟩)] :=
  Cert4.eval_eq i1BLeadGt0K1Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 0`: the words with the constant `ζ(3)`, without denominators. -/
def i1BLeadGt0K2 : List (ℤ × List Letter4) := [
  (-8, [.zero, .one]), (8, [.zero, .negOne]), (1, [.negOne]), (-1, [.negOne, .negOne])]

/-- The certificate of `i1BLeadGt0K2`. -/
def i1BLeadGt0K2Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-8, [.zero, .one]), (8, [.zero, .negOne]), (1, [.negOne]), (-1, [.negOne, .negOne])]

/-- The value of `i1BLeadGt0K2`. -/
theorem i1BLeadGt0K2_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K2 =
    HplCertK.val
      [(2, ⟨1, 0⟩), (3, ⟨-2, 2⟩), (4, ⟨-1, 1⟩)] :=
  Cert4.eval_eq i1BLeadGt0K2Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 0`: the words with the constant `ζ(2)²`, without denominators. -/
def i1BLeadGt0K3 : List (ℤ × List Letter4) := [
  (21, []), (-21, [.negOne])]

/-- The certificate of `i1BLeadGt0K3`. -/
def i1BLeadGt0K3Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (21, []), (-21, [.negOne])]

/-- The value of `i1BLeadGt0K3`. -/
theorem i1BLeadGt0K3_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K3 =
    HplCertK.val
      [(1, ⟨21, 0⟩), (2, ⟨-21, 0⟩)] :=
  Cert4.eval_eq i1BLeadGt0K3Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 0`: the words with the constant `ζ(2) ζ(3)`, without denominators. -/
def i1BLeadGt0K4 : List (ℤ × List Letter4) := [
  (-5, [])]

/-- The certificate of `i1BLeadGt0K4`. -/
def i1BLeadGt0K4Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-5, [])]

/-- The value of `i1BLeadGt0K4`. -/
theorem i1BLeadGt0K4_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K4 =
    HplCertK.val
      [(1, ⟨-5, 0⟩)] :=
  Cert4.eval_eq i1BLeadGt0K4Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 0`: the words with the constant `ζ(5)`, without denominators. -/
def i1BLeadGt0K5 : List (ℤ × List Letter4) := [
  (13, [])]

/-- The certificate of `i1BLeadGt0K5`. -/
def i1BLeadGt0K5Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (13, [])]

/-- The value of `i1BLeadGt0K5`. -/
theorem i1BLeadGt0K5_eval : combEval (fun w => hpl4 w 1) i1BLeadGt0K5 =
    HplCertK.val
      [(1, ⟨13, 0⟩)] :=
  Cert4.eval_eq i1BLeadGt0K5Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 1`: the words with the constant `1`, without denominators. -/
def i1BLeadGt1K0 : List (ℤ × List Letter4) := [
  (-7, [.zero, .zero, .zero, .one]), (7, [.zero, .zero, .zero, .negOne]),
  (-3, [.zero, .zero, .one]), (14, [.zero, .zero, .one, .one]),
  (-5, [.zero, .zero, .one, .negOne]), (3, [.zero, .zero, .negOne]),
  (-5, [.zero, .zero, .negOne, .one]), (8, [.zero, .zero, .negOne, .negOne]),
  (2, [.zero, .one, .zero, .negOne]), (-4, [.zero, .one, .one, .negOne]),
  (2, [.zero, .one, .negOne]), (-4, [.zero, .one, .negOne, .one]),
  (5, [.zero, .negOne, .zero, .one]), (-3, [.zero, .negOne, .zero, .negOne]),
  (2, [.zero, .negOne, .one]), (-4, [.zero, .negOne, .one, .one]),
  (3, [.negOne, .zero, .zero, .one]), (-3, [.negOne, .zero, .zero, .negOne]),
  (-2, [.negOne, .zero, .one, .negOne]), (-2, [.negOne, .zero, .negOne, .one])]

/-- The certificate of `i1BLeadGt1K0`. -/
def i1BLeadGt1K0Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-7, [.zero, .zero, .zero, .one]), (7, [.zero, .zero, .zero, .negOne]),
  (-3, [.zero, .zero, .one]), (14, [.zero, .zero, .one, .one]),
  (-5, [.zero, .zero, .one, .negOne]), (3, [.zero, .zero, .negOne]),
  (-5, [.zero, .zero, .negOne, .one]), (8, [.zero, .zero, .negOne, .negOne]),
  (2, [.zero, .one, .zero, .negOne]), (-4, [.zero, .one, .one, .negOne]),
  (2, [.zero, .one, .negOne]), (-4, [.zero, .one, .negOne, .one]),
  (5, [.zero, .negOne, .zero, .one]), (-3, [.zero, .negOne, .zero, .negOne]),
  (2, [.zero, .negOne, .one]), (-4, [.zero, .negOne, .one, .one]),
  (3, [.negOne, .zero, .zero, .one]), (-3, [.negOne, .zero, .zero, .negOne]),
  (-2, [.negOne, .zero, .one, .negOne]), (-2, [.negOne, .zero, .negOne, .one])]

/-- The value of `i1BLeadGt1K0`. -/
theorem i1BLeadGt1K0_eval : combEval (fun w => hpl4 w 1) i1BLeadGt1K0 =
    HplCertK.val
      [(5, ⟨1, 1⟩), (9, ⟨1, 79⟩), (10, ⟨-1, 1⟩)] :=
  Cert4.eval_eq i1BLeadGt1K0Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 1`: the words with the constant `ζ(2)`, without denominators. -/
def i1BLeadGt1K1 : List (ℤ × List Letter4) := [
  (-3, [.zero, .one]), (3, [.zero, .negOne])]

/-- The certificate of `i1BLeadGt1K1`. -/
def i1BLeadGt1K1Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-3, [.zero, .one]), (3, [.zero, .negOne])]

/-- The value of `i1BLeadGt1K1`. -/
theorem i1BLeadGt1K1_eval : combEval (fun w => hpl4 w 1) i1BLeadGt1K1 =
    HplCertK.val
      [(3, ⟨-1, 3⟩)] :=
  Cert4.eval_eq i1BLeadGt1K1Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 1`: the words with the constant `ζ(3)`, without denominators. -/
def i1BLeadGt1K2 : List (ℤ × List Letter4) := [
  (-1, []), (1, [.negOne])]

/-- The certificate of `i1BLeadGt1K2`. -/
def i1BLeadGt1K2Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-1, []), (1, [.negOne])]

/-- The value of `i1BLeadGt1K2`. -/
theorem i1BLeadGt1K2_eval : combEval (fun w => hpl4 w 1) i1BLeadGt1K2 =
    HplCertK.val
      [(1, ⟨-1, 0⟩), (2, ⟨1, 0⟩)] :=
  Cert4.eval_eq i1BLeadGt1K2Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 1`: the words with the constant `ζ(2)²`, without denominators. -/
def i1BLeadGt1K3 : List (ℤ × List Letter4) := [
  (21, [])]

/-- The certificate of `i1BLeadGt1K3`. -/
def i1BLeadGt1K3Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (21, [])]

/-- The value of `i1BLeadGt1K3`. -/
theorem i1BLeadGt1K3_eval : combEval (fun w => hpl4 w 1) i1BLeadGt1K3 =
    HplCertK.val
      [(1, ⟨21, 0⟩)] :=
  Cert4.eval_eq i1BLeadGt1K3Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 2`: the words with the constant `1`, without denominators. -/
def i1BLeadGt2K0 : List (ℤ × List Letter4) := [
  (-3, [.zero, .zero, .one]), (3, [.zero, .zero, .negOne]), (2, [.zero, .one, .negOne]),
  (2, [.zero, .negOne, .one])]

/-- The certificate of `i1BLeadGt2K0`. -/
def i1BLeadGt2K0Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-3, [.zero, .zero, .one]), (3, [.zero, .zero, .negOne]), (2, [.zero, .one, .negOne]),
  (2, [.zero, .negOne, .one])]

/-- The value of `i1BLeadGt2K0`. -/
theorem i1BLeadGt2K0_eval : combEval (fun w => hpl4 w 1) i1BLeadGt2K0 =
    HplCertK.val
      [(5, ⟨1, 1⟩)] :=
  Cert4.eval_eq i1BLeadGt2K0Cert (by decide +kernel)

/-- Chart `gt`, `log ^ 2`: the words with the constant `ζ(3)`, without denominators. -/
def i1BLeadGt2K2 : List (ℤ × List Letter4) := [
  (-1, [])]

/-- The certificate of `i1BLeadGt2K2`. -/
def i1BLeadGt2K2Cert : Cert4 where
  scale := 1
  rows :=
    []
  rest := [
  (-1, [])]

/-- The value of `i1BLeadGt2K2`. -/
theorem i1BLeadGt2K2_eval : combEval (fun w => hpl4 w 1) i1BLeadGt2K2 =
    HplCertK.val
      [(1, ⟨-1, 0⟩)] :=
  Cert4.eval_eq i1BLeadGt2K2Cert (by decide +kernel)

/-- **The power-divergent term of `WB3gt` with `log ^ 0` vanishes.** -/
theorem i1BLeadGt0_eq_zero : vEval i1BKap (i1BLeadGt 0) = 0 := by
  rw [vEval_split i1BKap (V := i1BLeadGt 0) (L := [
    (1 / 2, .d0, i1BLeadGt0K0W5),
    (1 / 2, .d0, i1BLeadGt0K0),
    (1 / 2, .d1, i1BLeadGt0K1),
    (1 / 4, .d2, i1BLeadGt0K2),
    (1 / 40, .d3, i1BLeadGt0K3),
    (1 / 2, .d4, i1BLeadGt0K4),
    (1 / 4, .d5, i1BLeadGt0K5)]) (by decide +kernel)]
  simp only [
    splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap, i1BConst,
    i1BLeadGt0K0W5_eval, i1BLeadGt0K0_eval, i1BLeadGt0K1_eval, i1BLeadGt0K2_eval,
    i1BLeadGt0K3_eval, i1BLeadGt0K4_eval, i1BLeadGt0K5_eval]
  hpl_cert_simp
  ring

/-- **The power-divergent term of `WB3gt` with `log ^ 1` vanishes.** -/
theorem i1BLeadGt1_eq_zero : vEval i1BKap (i1BLeadGt 1) = 0 := by
  rw [vEval_split i1BKap (V := i1BLeadGt 1) (L := [
    (1 / 2, .d0, i1BLeadGt1K0),
    (1 / 2, .d1, i1BLeadGt1K1),
    (1 / 4, .d2, i1BLeadGt1K2),
    (1 / 40, .d3, i1BLeadGt1K3)]) (by decide +kernel)]
  simp only [
    splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap, i1BConst,
    i1BLeadGt1K0_eval, i1BLeadGt1K1_eval, i1BLeadGt1K2_eval, i1BLeadGt1K3_eval]
  hpl_cert_simp
  ring

/-- **The power-divergent term of `WB3gt` with `log ^ 2` vanishes.** -/
theorem i1BLeadGt2_eq_zero : vEval i1BKap (i1BLeadGt 2) = 0 := by
  rw [vEval_split i1BKap (V := i1BLeadGt 2) (L := [
    (1 / 2, .d0, i1BLeadGt2K0),
    (1 / 4, .d2, i1BLeadGt2K2)]) (by decide +kernel)]
  simp only [
    splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap, i1BConst,
    i1BLeadGt2K0_eval, i1BLeadGt2K2_eval]
  hpl_cert_simp
  ring

end QED.ThreeLoopE

end
