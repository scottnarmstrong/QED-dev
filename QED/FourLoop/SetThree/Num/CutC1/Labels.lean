/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutC1.Data
public import QED.FourLoop.SetThree.Num.CutC1.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3c` with the massive photon 1: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutC1

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨7, 2, [0, 3, 5, 6], [1, 4, 7, 8], [0, -1, 1], 1, [[0, 1, 0, 0, 0], [-1, -1, 0, 1, 0],
    [1, 0, 0, 0, 0]]⟩, by decide +kernel⟩ [508558735206, 508543006566, 508559783782, 508541962086,
    508558739302, 508543010662, 508558735191, 508543006551, 508559783767, 508558739287,
    508543010647, 508558734951, 508543006311, 508559783527, 508558739047, 508543010407,
    508558731111, 508543002471, 508559779687, 508558669671, 508542941031, 508559718247,
    508557686631, 508541957991, 508290299751, 504263767911, 508558735207, 508526229351,
    508274571111, 504248039271, 508543006567, 508291348327, 504264816487, 508559783783,
    508558673767, 508542945127, 508557690727, 508541962087, 508290303847, 504263772007,
    508558739303, 508526233447, 508274575207, 504248043367, 508543010663]),
  (.zer ⟨⟨7, 0, [1, 2, 6, 7], [3, 4, 5, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0,
    0, 1, 0, 0]]⟩, by decide +kernel⟩ [508826118006, 509094553462, 508826117991, 509094553447,
    509077775991, 508826117751, 509094553207, 508826113911, 509094549367, 508826052471,
    509094487927, 508825069431, 509093504887, 508809340791, 509077776247, 508557682551,
    504531150711, 508826118007, 504799586167, 509094553463]),
  (.zer ⟨⟨7, 2, [0, 1, 3, 4], [5, 6, 7, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1,
    0, 0, 0, 0]]⟩, by decide +kernel⟩ [508524201846, 508524197751, 504229295991, 508524263287,
    508524201847]),
  (.zer ⟨⟨7, 1, [0, 2, 3, 7], [1, 4, 5, 6, 8], [0, -1, 0], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0,
    0], [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩ [509061007207])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 7).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutC1
