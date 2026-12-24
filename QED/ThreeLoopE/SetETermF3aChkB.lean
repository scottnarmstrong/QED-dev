/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETermF3aData
public import QED.ThreeLoopE.SetETermF3aChkB0
public import QED.ThreeLoopE.SetETermF3aChkB1
public import QED.ThreeLoopE.SetETermF3aChkB2

/-!
# The leading part of the numerator of f3a along the block `B`

The sum of the three groups, and the check that four times it is the numerator of the term, and
the same for the term with a smaller block inside.
Generated.
-/

public section

namespace QED.ThreeLoopE.TermEq

open SetEGauss SetEF3a QED.ChainProof.SetDModel QED.Algebra.IBPCert.Sector

/-- The groups of powers of `d` with their leading parts. -/
@[expose] def f3aBGrp : List (List ℕ × DomPoly) :=
  [([0, 1], f3aBTopD0), ([2, 3], f3aBTopD1), ([4, 5], f3aBTopD2)]

/-- The packed leading part. -/
@[expose] noncomputable def f3aBTop : DomPoly := tree 40 (f3aBGrp.map Prod.snd)

/-- The packed leading part of `ab`. Generated. -/
@[expose] def f3aABTop : DomPoly :=
  [(3298534981664, 65536), (3298534981696, 65536), (38482907070496, -131072), (38482907070528,
  -163840), (73667279159328, 36864), (73667279159360, 102400), (108851651248160, 71680),
  (108851651248192, 53248), (144036023336992, -41984), (144036023337024, -77824),
  (179220395425824, -10752), (179220395425856, 10240), (214404767514656, 10496), (214404767514688,
  15872), (249589139603488, 128), (249589139603520, -5120), (284773511692320, -960),
  (284773511692352, -1024), (319957883781152, 32), (319957883781184, 512), (355142255869984, 32),
  (355142255870016, 16), (390326627958848, -16)]

theorem f3a_numB : lOK f3aBTab 4 f3aBTop f3aB.num = true := by decide +kernel

theorem f3a_numAB : lOK f3aABTab 4 f3aABTop f3aAB.num = true := by decide +kernel

end QED.ThreeLoopE.TermEq
