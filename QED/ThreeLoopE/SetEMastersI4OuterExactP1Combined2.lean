/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Combine

/-!
# Set (e), master I₄: combined high-sector weights
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Combined coefficients in the high sector. -/
def i4ExactP1Combined2 : List I4ExactP1Term := [
  (.constant 0, .pole .left, .logProduct .zero .one),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [0, 2]⟩,
  ], .pole .left, .logProduct .zero .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[2, 9, 12, 4], [0, 1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[1, 4, 4], [0, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .rational ⟨[6, 27, 36, 12], [0, 1, 1]⟩,
  ], .pole .left, .log .zero),
  (i4ExactFiniteListSum [
  .rational ⟨[-1, -4, -4], [0, 1, 1]⟩,
  ], .pole .left, .logProduct .right .one),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -14, -20, -8], [0, 1, 1]⟩,
  ], .pole .left, .logProduct .right .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[3, 14, 20, 8], [0, 1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[3, 14, 20, 8], [0, 1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .left, .log .right),
  (.constant 0, .pole .right, .logProduct .zero .one),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [2, 2]⟩,
  ], .pole .right, .logProduct .zero .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[1, 3, 0, -4], [0, 1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .rational ⟨[3, 9, 0, -12], [0, 1, 1]⟩,
  ], .pole .right, .log .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[1, 3, 0, -4], [0, 1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .rational ⟨[-3, -12, -12], [1, 1]⟩,
  ], .pole .right, .log .one),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-1, -4, -4], [2, 2]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2),
  .mul (.mul (.rational ⟨[-1, -4, -4], [0, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.rational ⟨[3, 12, 12], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[-2, -9, -12, -4], [0, 2, 2]⟩) (.pow (.logarithm ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[-3, -9, 0, 12], [0, 1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .right, .unit),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[2, 9, 12, 4], [0, 1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[1, 4, 4], [0, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .rational ⟨[3, 12, 12], [0, 1]⟩,
  ], .pole .left, .log .one),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-1, -3, 0, 4], [0, 2, 2]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2),
  .mul (.mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.logarithm ⟨[1, 1],
      [1, 2]⟩),
  .mul (.rational ⟨[-6, -27, -36, -12], [0, 1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[1, 4, 4], [0, 2]⟩) (.pow (.logarithm ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .left, .unit),
  (i4ExactFiniteListSum [
  .rational ⟨[-1, -4, -4], [0, 1, 1]⟩,
  ], .pole .right, .logProduct .left .one),
  (i4ExactFiniteListSum [
  .rational ⟨[-1, -2, 4, 8], [0, 1, 1]⟩,
  ], .pole .right, .logProduct .left .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[1, 2, -4, -8], [0, 1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[1, 2, -4, -8], [0, 1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .right, .log .left),
  (.constant 0, .poly false, .log .one),
  (.constant 0, .poly false, .log .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩) (.dilogarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.rational ⟨[3, 18, 36, 24], [0, 1, 2, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[3, 18, 36, 24], [0, 0, 1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .poly false, .unit),
  (.constant 0, .poly false, .logProduct .zero .one),
  (.constant 0, .poly false, .logProduct .right .one),
  (.constant 0, .poly false, .logProduct .left .one),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .pd),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .pds),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .pc),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .pcs),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .pz),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .pzs),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly false, .dilog .d),
  (.constant 0, .poly true, .logProduct .zero .one),
  (.constant 0, .poly true, .logProduct .right .one),
  (.constant 0, .poly true, .logProduct .left .one),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .pd),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .pds),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .pc),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .pcs),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .pz),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .pzs),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -24, -72, -96, -48], [0, 0, 1, 2, 1]⟩,
  ], .poly true, .dilog .d),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[3, 24, 72, 96, 48], [0, 0, 1, 2, 1]⟩) (.dilogarithm ⟨[1, 1], [1, 2]⟩),
  ], .poly true, .unit),
  (i4ExactFiniteListSum [
  .rational ⟨[-5, -20, -20], [1, 1]⟩,
  ], .pole .right, .logProduct .prod .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[5, 20, 20], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[5, 20, 20], [1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .right, .log .prod),
  (i4ExactFiniteListSum [
  .rational ⟨[2, 8, 8], [1, 1]⟩,
  ], .pole .right, .logProduct .right .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-2, -8, -8], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[-2, -8, -8], [1, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .right, .log .right),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [1, 1]⟩,
  ], .pole .right, .dilog .dc),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [1, 1]⟩,
  ], .pole .right, .dilog .dcs),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [1, 1]⟩,
  ], .pole .right, .dilog .dz),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [1, 1]⟩,
  ], .pole .right, .dilog .dzs),
  (.constant 0, .pole .right, .logProduct .right .one),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [1, 1]⟩,
  ], .pole .right, .dilog .pd),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [1, 1]⟩,
  ], .pole .right, .dilog .pds),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [1, 1]⟩,
  ], .pole .right, .dilog .pc),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [1, 1]⟩,
  ], .pole .right, .dilog .pcs),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [1, 1]⟩,
  ], .pole .right, .dilog .pz),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [1, 1]⟩,
  ], .pole .right, .dilog .pzs),
  (i4ExactFiniteListSum [
  .rational ⟨[1, 4, 4], [1, 1]⟩,
  ], .pole .right, .dilog .dp),
  (i4ExactFiniteListSum [
  .rational ⟨[-1, -4, -4], [1, 1]⟩,
  ], .pole .right, .dilog .dps),
  (i4ExactFiniteListSum [
  .rational ⟨[-1, -4, -4], [2, 2]⟩,
  ], .pole .right, .logProduct .one .one),
  (i4ExactFiniteListSum [
  .rational ⟨[2, 8, 8], [1, 1]⟩,
  ], .pole .right, .dilog .d),
  (i4ExactFiniteListSum [
  .rational ⟨[-2, -8, -8], [1, 1]⟩,
  ], .pole .right, .dilog .p),
  (i4ExactFiniteListSum [
  .rational ⟨[5, 20, 20], [0, 1]⟩,
  ], .pole .left, .logProduct .prod .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[-5, -20, -20], [0, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[-5, -20, -20], [0, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .left, .log .prod),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [0, 1]⟩,
  ], .pole .left, .dilog .dc),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [0, 1]⟩,
  ], .pole .left, .dilog .dcs),
  (i4ExactFiniteListSum [
  .rational ⟨[-2, -8, -8], [0, 1]⟩,
  ], .pole .left, .logProduct .left .zero),
  (i4ExactFiniteListSum [
  .mul (.rational ⟨[2, 8, 8], [0, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[2, 8, 8], [0, 1]⟩) (.logarithm ⟨[1, 1], [1, 2]⟩),
  ], .pole .left, .log .left),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [0, 1]⟩,
  ], .pole .left, .dilog .dz),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [0, 1]⟩,
  ], .pole .left, .dilog .dzs),
  (.constant 0, .pole .left, .logProduct .left .one),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [0, 1]⟩,
  ], .pole .left, .dilog .pd),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [0, 1]⟩,
  ], .pole .left, .dilog .pds),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [0, 1]⟩,
  ], .pole .left, .dilog .pc),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [0, 1]⟩,
  ], .pole .left, .dilog .pcs),
  (i4ExactFiniteListSum [
  .rational ⟨[-3, -12, -12], [0, 1]⟩,
  ], .pole .left, .dilog .pz),
  (i4ExactFiniteListSum [
  .rational ⟨[3, 12, 12], [0, 1]⟩,
  ], .pole .left, .dilog .pzs),
  (i4ExactFiniteListSum [
  .rational ⟨[-1, -4, -4], [0, 1]⟩,
  ], .pole .left, .dilog .dp),
  (i4ExactFiniteListSum [
  .rational ⟨[1, 4, 4], [0, 1]⟩,
  ], .pole .left, .dilog .dps),
  (i4ExactFiniteListSum [
  .rational ⟨[1, 4, 4], [0, 2]⟩,
  ], .pole .left, .logProduct .one .one),
  (i4ExactFiniteListSum [
  .rational ⟨[-2, -8, -8], [0, 1]⟩,
  ], .pole .left, .dilog .d),
  (i4ExactFiniteListSum [
  .rational ⟨[2, 8, 8], [0, 1]⟩,
  ], .pole .left, .dilog .p),
]

theorem i4_exact_p1_combined_2_check :
    i4ExactP1CoefficientListsEqual (i4ExactP1CombineAtoms (i4ExactP1Terms .high))
      i4ExactP1Combined2 = true := by
  decide +kernel

end QED.ThreeLoopE

end
