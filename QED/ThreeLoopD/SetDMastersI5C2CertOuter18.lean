/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertOuter17

/-!
# Rational outer word certificates

The evaluated primitive is collected in bounded rational
chunks, retaining each scalar monomial and pole word.
-/

public section

namespace QED.ThreeLoopD.I5C2Cert

/-- Collected rational word terms for group3. -/
@[expose] def group3 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(2, 73, 394), (2, 74, 394), (6, 8, 906), (12, 8, 3146), (2, 8, 2954), (2, 8, 3402), (2, 8,
     3178), (-2, 8, 1930), (-2, 8, 3274), (-2, 8, 3162), (2, 73, 458), (2, 74, 458), (6, 8, 970),
     (12, 8, 3658), (2, 8, 3018), (2, 8, 3914), (2, 8, 3690), (-2, 8, 1994), (-2, 8, 3786), (-2,
     8, 3674), (-2, 73, 396), (-2, 74, 396), (-6, 8, 908), (-12, 8, 3148), (-2, 8, 2956), (-2, 8,
     3404), (-2, 8, 3180), (2, 8, 1932), (2, 8, 3276), (2, 8, 3164), (-2, 73, 460), (-2, 74,
     460), (-6, 8, 972), (-12, 8, 3660), (-2, 8, 3020), (-2, 8, 3916), (-2, 8, 3692), (2, 8,
     1996), (2, 8, 3788), (2, 8, 3676)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem group3_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      (i5C2OuterRawGroup 3) = i5C2EvalOuterAt s G group3 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for group4. -/
@[expose] def group4 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(-4, 1, 393), (-4, 2, 393), (-12, 0, 905), (-24, 0, 3145), (-4, 0, 2953), (-4, 0, 3401),
     (-4, 0, 3177), (4, 0, 1929), (4, 0, 3273), (4, 0, 3161), (-4, 1, 457), (-4, 2, 457), (-12,
     0, 969), (-24, 0, 3657), (-4, 0, 3017), (-4, 0, 3913), (-4, 0, 3689), (4, 0, 1993), (4, 0,
     3785), (4, 0, 3673), (6, 1, 394), (6, 2, 394), (18, 0, 906), (36, 0, 3146), (6, 0, 2954),
     (6, 0, 3402), (6, 0, 3178), (-6, 0, 1930), (-6, 0, 3274), (-6, 0, 3162), (6, 1, 458), (6, 2,
     458), (18, 0, 970), (36, 0, 3658), (6, 0, 3018), (6, 0, 3914), (6, 0, 3690), (-6, 0, 1994),
     (-6, 0, 3786), (-6, 0, 3674), (-2, 73, 394), (-2, 74, 394), (-6, 8, 906), (-12, 8, 3146),
     (-2, 8, 2954), (-2, 8, 3402), (-2, 8, 3178), (2, 8, 1930), (2, 8, 3274), (2, 8, 3162), (-2,
     73, 458), (-2, 74, 458), (-6, 8, 970), (-12, 8, 3658), (-2, 8, 3018), (-2, 8, 3914), (-2, 8,
     3690), (2, 8, 1994), (2, 8, 3786), (2, 8, 3674), (6, 1, 396), (6, 2, 396), (18, 0, 908),
     (36, 0, 3148), (6, 0, 2956), (6, 0, 3404), (6, 0, 3180), (-6, 0, 1932), (-6, 0, 3276), (-6,
     0, 3164), (6, 1, 460), (6, 2, 460), (18, 0, 972), (36, 0, 3660), (6, 0, 3020), (6, 0, 3916),
     (6, 0, 3692), (-6, 0, 1996), (-6, 0, 3788), (-6, 0, 3676), (2, 73, 396), (2, 74, 396), (6,
     8, 908), (12, 8, 3148), (2, 8, 2956), (2, 8, 3404), (2, 8, 3180), (-2, 8, 1932), (-2, 8,
     3276), (-2, 8, 3164), (2, 73, 460), (2, 74, 460), (6, 8, 972), (12, 8, 3660), (2, 8, 3020),
     (2, 8, 3916), (2, 8, 3692), (-2, 8, 1996), (-2, 8, 3788), (-2, 8, 3676)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem group4_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      (i5C2OuterRawGroup 4) = i5C2EvalOuterAt s G group4 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

end QED.ThreeLoopD.I5C2Cert
