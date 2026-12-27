/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Moves

/-!
# The one-loop factors

The seven one-loop factors with a massless photon (`valN1...`) and with a massive photon
(`valM1...`), and the reductions of two labels for the derivatives of the masters.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num.CtRed

/-- The denominator of a reduction, as a list of factors. -/
def qN1S0 : List PolyXY := [fd 3, fd 4]

/-- A reduced combination. -/
def vN1S0 : CombL := [(150, [(0, 0, 8), (1, 0, -8)])]

/-- The labels of a check, as a tree. -/
def tN1S0 : T := .nd 133 (.nd 119 (.nd 118 (.nd 103 (.lf 103 0 0) (.lf 118 0 0)) (.lf 119 0 0))
  (.nd 120 (.lf 120 0 0) (.lf 133 0 0))) (.nd 135 (.nd 134 (.lf 134 0 0) (.lf 135 0 0)) (.nd 149
  (.lf 149 0 0) (.lf 150 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1S0_0 : List (Stp probOne) := [.mov mo0 [(118, ⟨5, 3, 1, 4847⟩), (134, ⟨3, 2, 1, 22⟩), (119,
  ⟨6, 2, 1, 1060⟩)], .mov mo1 [(118, ⟨5, 3, 1, 4847⟩), (134, ⟨3, 2, 1, 22⟩)], .zer zo0 [103]]

theorem chkN1S0 : checkC (P := probOne) 12 5 tN1S0 [(qN1S0, keys 0 (oneP (f1aS0Target ++
  ctF1aS0Rem))), ([fc (-1)], vN1S0)] (sN1S0_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1S0 : List PolyXY := [fc (-1), fd 3, fd 4]

/-- A reduced combination. -/
def vM1S0 : CombL := [(68719476841, [(0, 1, 32), (0, 2, 8)]), (68719476871, [(0, 0, -64), (0, 1,
  48), (0, 2, -8), (1, 0, 16), (1, 1, -28), (1, 2, 6), (2, 1, 4), (2, 2, -1)]), (68719476886, [(0,
  0, -40), (0, 1, 8), (1, 0, 8), (1, 1, -4)])]

/-- The labels of a check, as a tree. -/
def tM1S0 : T := .nd 68719476856 (.nd 68719476841 (.nd 68719476840 (.nd 68719476839 (.lf
  68719476839 0 0) (.lf 68719476840 0 0)) (.lf 68719476841 0 0)) (.nd 68719476855 (.nd 68719476854
  (.lf 68719476854 0 0) (.lf 68719476855 0 0)) (.lf 68719476856 0 0))) (.nd 68719476871 (.nd
  68719476870 (.nd 68719476869 (.lf 68719476869 0 0) (.lf 68719476870 0 0)) (.lf 68719476871 0 0))
  (.nd 68719476885 (.lf 68719476885 0 0) (.lf 68719476886 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1S0_0 : List (Stp probOne) := [.mov mo2 [(68719476854, ⟨5, 3, 1, 28977⟩), (68719476870, ⟨5,
  2, 2, 866769⟩), (68719476839, ⟨5, 3, 1, 4847⟩), (68719476840, ⟨5, 1, 2, 270⟩), (68719476855, ⟨6,
  3, 2, 52017858975⟩)], .mov mo3 [(68719476854, ⟨5, 3, 1, 28977⟩), (68719476870, ⟨5, 2, 2,
  866769⟩), (68719476855, ⟨7, 3, 2, 0x303880c263e⟩)]]

theorem chkM1S0 : checkC (P := probOne) 15 5 tM1S0 [(qM1S0, keys 1 (oneM (f1aS0Target ++
  ctF1aS0Rem))), ([fc (-1)], vM1S0)] (sM1S0_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1S1 : List PolyXY := [fd 3, fd 4]

/-- A reduced combination. -/
def vN1S1 : CombL := [(150, [(0, 0, -16), (1, 0, 24), (2, 0, -8)])]

/-- The labels of a check, as a tree. -/
def tN1S1 : T := .nd 135 (.nd 120 (.nd 119 (.lf 119 0 0) (.lf 120 0 0)) (.nd 134 (.lf 134 0 0)
  (.lf 135 0 0))) (.nd 149 (.nd 136 (.lf 136 0 0) (.lf 149 0 0)) (.nd 150 (.lf 150 0 0) (.lf 151 0
  0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1S1_0 : List (Stp probOne) := [.mov mo0 [(134, ⟨6, 3, 1, 198050⟩), (119, ⟨6, 2, 1, 1060⟩),
  (135, ⟨6, 2, 1, 3608⟩)], .mov mo1 [(134, ⟨6, 3, 1, 198050⟩)]]

theorem chkN1S1 : checkC (P := probOne) 14 5 tN1S1 [(qN1S1, keys 0 (oneP f1aS1Target)),
  ([fc (-1)], vN1S1)] (sN1S1_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1S1 : List PolyXY := [fc (-1), fd 3, fd 4]

/-- A reduced combination. -/
def vM1S1 : CombL := [(68719476841, [(0, 1, 32)]), (68719476871, [(0, 0, 32), (0, 1, -32), (1, 0,
  -40), (1, 1, 48), (2, 0, 8), (2, 1, -18), (3, 1, 2)]), (68719476886, [(0, 0, 32), (1, 0, -40),
  (2, 0, 8)])]

/-- The labels of a check, as a tree. -/
def tM1S1 : T := .nd 68719476856 (.nd 68719476841 (.nd 68719476840 (.lf 68719476840 0 0) (.lf
  68719476841 0 0)) (.nd 68719476855 (.lf 68719476855 0 0) (.lf 68719476856 0 0))) (.nd
  68719476871 (.nd 68719476870 (.lf 68719476870 0 0) (.lf 68719476871 0 0)) (.nd 68719476885 (.lf
  68719476885 0 0) (.lf 68719476886 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1S1_0 : List (Stp probOne) := [.mov mo2 [(68719476870, ⟨5, 3, 1, 9038⟩), (68719476840, ⟨5,
  1, 1, 8⟩), (68719476855, ⟨6, 2, 1, 3100⟩)], .mov mo3 [(68719476870, ⟨5, 3, 1, 9038⟩),
  (68719476855, ⟨7, 2, 1, 12344⟩)]]

theorem chkM1S1 : checkC (P := probOne) 14 5 tM1S1 [(qM1S1, keys 1 (oneM f1aS1Target)),
  ([fc (-1)], vM1S1)] (sM1S1_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1V0t : List PolyXY := [fd 3, fd 4]

/-- A reduced combination. -/
def vN1V0t : CombL := [(150, [(0, 0, 32), (1, 0, -32)])]

/-- The labels of a check, as a tree. -/
def tN1V0t : T := .nd 134 (.nd 119 (.nd 118 (.nd 103 (.lf 103 0 0) (.lf 118 0 0)) (.lf 119 0 0))
  (.nd 133 (.nd 120 (.lf 120 0 0) (.lf 133 0 0)) (.lf 134 0 0))) (.nd 149 (.nd 136 (.nd 135 (.lf
  135 0 0) (.lf 136 0 0)) (.lf 149 0 0)) (.nd 150 (.lf 150 0 0) (.lf 151 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1V0t_0 : List (Stp probOne) := [.mov mo0 [(118, ⟨7, 3, 1, 273980⟩), (134, ⟨7, 2, 1, 13368⟩),
  (119, ⟨8, 2, 1, 16528⟩), (135, ⟨8, 2, 1, 57440⟩)], .mov mo1 [(118, ⟨9, 4, 1, 15134208260⟩),
  (134, ⟨7, 2, 1, 13368⟩)], .zer zo0 [103]]

theorem chkN1V0t : checkC (P := probOne) 16 6 tN1V0t [(qN1V0t, keys 0 (oneP (f1aV0tTarget ++
  ctF1aV0tRem))), ([fc (-1)], vN1V0t)] (sN1V0t_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1V0t : List PolyXY := [fd 3, fd 4]

/-- A reduced combination. -/
def vM1V0t : CombL := [(68719476841, [(0, 1, -128), (0, 2, 32), (1, 2, -32)]), (68719476871, [(0,
  0, -128), (0, 1, 64), (0, 2, -32), (1, 0, 160), (1, 1, -112), (1, 2, 56), (2, 0, -32), (2, 1,
  56), (2, 2, -28), (3, 1, -8), (3, 2, 4)]), (68719476886, [(0, 0, -32), (0, 1, 32), (1, 0, 32),
  (1, 1, -48), (2, 1, 16)])]

/-- The labels of a check, as a tree. -/
def tM1V0t : T := .nd 68719476856 (.nd 68719476841 (.nd 68719476840 (.nd 68719476839 (.lf
  68719476839 0 0) (.lf 68719476840 0 0)) (.lf 68719476841 0 0)) (.nd 68719476855 (.nd 68719476854
  (.lf 68719476854 0 0) (.lf 68719476855 0 0)) (.lf 68719476856 0 0))) (.nd 68719476871 (.nd
  68719476870 (.nd 68719476869 (.lf 68719476869 0 0) (.lf 68719476870 0 0)) (.lf 68719476871 0 0))
  (.nd 68719476885 (.lf 68719476885 0 0) (.lf 68719476886 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1V0t_0 : List (Stp probOne) := [.mov mo2 [(68719476854, ⟨7, 3, 1, 273980⟩), (68719476870,
  ⟨5, 3, 2, 814228364⟩), (68719476839, ⟨7, 3, 1, 1839684⟩), (68719476840, ⟨7, 2, 2, 202382408⟩),
  (68719476855, ⟨8, 3, 2, 0x409080c05088⟩)], .mov mo3 [(68719476854, ⟨9, 4, 1, 15134208260⟩),
  (68719476870, ⟨5, 3, 2, 814228364⟩), (68719476855, ⟨9, 3, 2, 0x10120806014110⟩)]]

theorem chkM1V0t : checkC (P := probOne) 17 6 tM1V0t [(qM1V0t, keys 1 (oneM (f1aV0tTarget ++
  ctF1aV0tRem))), ([fc (-1)], vM1V0t)] (sM1V0t_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1V1t : List PolyXY := [fc (-1), fd 3, fd 4, fd 5]

/-- A reduced combination. -/
def vN1V1t : CombL := [(150, [(0, 0, -448), (1, 0, 704), (2, 0, -288), (3, 0, 32)])]

/-- The labels of a check, as a tree. -/
def tN1V1t : T := .nd 135 (.nd 120 (.nd 119 (.nd 105 (.lf 105 0 0) (.lf 119 0 0)) (.lf 120 0 0))
  (.nd 134 (.nd 121 (.lf 121 0 0) (.lf 134 0 0)) (.lf 135 0 0))) (.nd 149 (.nd 137 (.nd 136 (.lf
  136 0 0) (.lf 137 0 0)) (.lf 149 0 0)) (.nd 151 (.nd 150 (.lf 150 0 0) (.lf 151 0 0)) (.lf 152 0
  0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1V1t_0 : List (Stp probOne) := [.mov mo0 [(134, ⟨11, 4, 1, 0xd00902343f8⟩), (119, ⟨11, 4, 1,
  0x301701cc408⟩), (135, ⟨11, 4, 1, 0x141f0160420⟩), (120, ⟨13, 4, 1, 0x3805b01cc1020⟩), (136,
  ⟨13, 4, 1, 0x806f01a01040⟩)], .mov mo1 [(134, ⟨12, 5, 1, 0xe40170aa0788808⟩), (120, ⟨15, 5, 1,
  0x1300d580c4821203fe0⟩)], .zer zo0 [105]]

theorem chkN1V1t : checkC (P := probOne) 23 7 tN1V1t [(qN1V1t, keys 0 (oneP f1aV1tTarget)),
  ([fc (-1)], vN1V1t)] (sN1V1t_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1V1t : List PolyXY := [fc (-1), fd 3, fd 4, ft 0, ft 4]

/-- A reduced combination. -/
def vM1V1t : CombL := [(68719476841, [(0, 1, -1536), (0, 2, 512), (0, 3, -128), (1, 1, 512), (1,
  2, -640), (1, 3, 256), (2, 2, 128), (2, 3, -64)]), (68719476871, [(0, 0, 3072), (0, 1, -2560),
  (0, 2, 896), (0, 3, 128), (1, 0, -1792), (1, 1, 1664), (1, 2, -608), (1, 3, -352), (2, 0, 256),
  (2, 1, -256), (2, 2, -96), (2, 3, 272), (3, 2, 112), (3, 3, -80), (4, 2, -16), (4, 3, 8)]),
  (68719476886, [(0, 0, 1536), (0, 1, -1024), (0, 2, -128), (1, 0, -512), (1, 1, 768), (1, 2,
  320), (2, 1, -128), (2, 2, -192), (3, 2, 32)])]

/-- The labels of a check, as a tree. -/
def tM1V1t : T := .nd 68719476870 (.nd 68719476855 (.nd 68719476841 (.nd 68719476840 (.lf
  68719476840 0 0) (.lf 68719476841 0 0)) (.lf 68719476855 0 0)) (.nd 68719476856 (.lf 68719476856
  0 0) (.lf 68719476870 0 0))) (.nd 68719476885 (.nd 68719476872 (.nd 68719476871 (.lf 68719476871
  0 0) (.lf 68719476872 0 0)) (.lf 68719476885 0 0)) (.nd 68719476886 (.lf 68719476886 0 0) (.lf
  68719476887 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1V1t_0 : List (Stp probOne) := [.mov mo2 [(68719476870, ⟨11, 3, 3,
  0x28090100340260880d82403e8⟩), (68719476840, ⟨10, 3, 3, 0x38060200602a07822070210⟩),
  (68719476855, ⟨11, 3, 3, 0x400801001005007c1201e0408⟩), (68719476871, ⟨11, 4, 4,
  0x80100200400e0090220400201a01a8410980cc2243f8⟩)], .mov mo3 [(68719476870, ⟨12, 4, 3,
  0x680880800800d803209607e06a09507a0808⟩), (68719476855, ⟨12, 4, 3,
  0x200b80780800a005009207e0780920780810⟩), (68719476871, ⟨12, 4, 4,
  0x800800800800e00480880800200d006a08209806608907f0⟩)]]

theorem chkM1V1t : checkC (P := probOne) 22 6 tM1V1t [(qM1V1t, keys 1 (oneM f1aV1tTarget)),
  ([fc (-1)], vM1V1t)] (sM1V1t_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1V0p : List PolyXY := [fc (-1), fd 3]

/-- A reduced combination. -/
def vN1V0p : CombL := [(150, [(0, 0, -320), (1, 0, 544), (2, 0, -256), (3, 0, 32)])]

/-- The labels of a check, as a tree. -/
def tN1V0p : T := .nd 133 (.nd 119 (.nd 118 (.nd 103 (.lf 103 0 0) (.lf 118 0 0)) (.lf 119 0 0))
  (.nd 120 (.lf 120 0 0) (.lf 133 0 0))) (.nd 135 (.nd 134 (.lf 134 0 0) (.lf 135 0 0)) (.nd 149
  (.lf 149 0 0) (.lf 150 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1V0p_0 : List (Stp probOne) := [.mov mo0 [(118, ⟨6, 4, 1, 8424732⟩), (134, ⟨9, 4, 1,
  45128777976⟩), (119, ⟨7, 3, 1, 538672⟩)], .mov mo1 [(118, ⟨8, 5, 1, 550709256324⟩), (134, ⟨9, 4,
  1, 45128777976⟩)], .zer zo0 [103]]

theorem chkN1V0p : checkC (P := probOne) 17 7 tN1V0p [(qN1V0p, keys 0 (oneP (f1aV0pTarget ++
  ctF1aV0pRem))), ([fc (-1)], vN1V0p)] (sN1V0p_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1V0p : List PolyXY := [fd 3, fd 4]

/-- A reduced combination. -/
def vM1V0p : CombL := [(68719476841, [(0, 1, -256), (1, 1, 384), (1, 2, 64), (2, 1, -128), (2, 2,
  -96), (3, 2, 32)]), (68719476871, [(0, 0, 512), (0, 1, 1024), (1, 0, -896), (1, 1, -2304), (1,
  2, -64), (2, 0, 448), (2, 1, 1792), (2, 2, 144), (3, 0, -64), (3, 1, -576), (3, 2, -112), (4, 1,
  64), (4, 2, 36), (5, 2, -4)]), (68719476886, [(0, 0, -1024), (1, 0, 2112), (1, 1, 64), (2, 0,
  -1440), (2, 1, -128), (3, 0, 384), (3, 1, 80), (4, 0, -32), (4, 1, -16)])]

/-- The labels of a check, as a tree. -/
def tM1V0p : T := .nd 68719476856 (.nd 68719476841 (.nd 68719476840 (.nd 68719476839 (.lf
  68719476839 0 0) (.lf 68719476840 0 0)) (.lf 68719476841 0 0)) (.nd 68719476855 (.nd 68719476854
  (.lf 68719476854 0 0) (.lf 68719476855 0 0)) (.lf 68719476856 0 0))) (.nd 68719476871 (.nd
  68719476870 (.nd 68719476869 (.lf 68719476869 0 0) (.lf 68719476870 0 0)) (.lf 68719476871 0 0))
  (.nd 68719476885 (.lf 68719476885 0 0) (.lf 68719476886 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1V0p_0 : List (Stp probOne) := [.mov mo2 [(68719476854, ⟨8, 5, 1, 550307912836⟩),
  (68719476870, ⟨11, 5, 2, 0x2801f0ad0e82044007e1081f6404⟩), (68719476839, ⟨8, 5, 1,
  553515525244⟩), (68719476840, ⟨8, 4, 2, 0xc020a08080709878⟩), (68719476855, ⟨9, 5, 2,
  0x101e0484420100c018280f8⟩)], .mov mo3 [(68719476854, ⟨10, 6, 1, 0x800e0e612c8c1fc⟩),
  (68719476870, ⟨11, 5, 2, 0x2801f0ad0e82044007e1081f6404⟩), (68719476855, ⟨10, 5, 2,
  0x403c04822080200c00c0a01f0⟩)]]

theorem chkM1V0p : checkC (P := probOne) 21 8 tM1V0p [(qM1V0p, keys 1 (oneM (f1aV0pTarget ++
  ctF1aV0pRem))), ([fc (-1)], vM1V0p)] (sM1V0p_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1V1p : List PolyXY := []

/-- A reduced combination. -/
def vN1V1p : CombL := [(150, [(0, 0, 384), (1, 0, -640), (2, 0, 288), (3, 0, -32)])]

/-- The labels of a check, as a tree. -/
def tN1V1p : T := .nd 134 (.nd 120 (.nd 119 (.lf 119 0 0) (.lf 120 0 0)) (.lf 134 0 0)) (.nd 149
  (.nd 135 (.lf 135 0 0) (.lf 149 0 0)) (.lf 150 0 0))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1V1p_0 : List (Stp probOne) := [.mov mo0 [(134, ⟨6, 3, 1, 134168⟩), (119, ⟨6, 3, 1,
  132136⟩)], .mov mo1 [(134, ⟨7, 4, 1, 136055880⟩)]]

theorem chkN1V1p : checkC (P := probOne) 16 6 tN1V1p [(qN1V1p, keys 0 (oneP f1aV1pTarget)),
  ([fc (-1)], vN1V1p)] (sN1V1p_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1V1p : List PolyXY := [fc (-1), fd 4, ft 4]

/-- A reduced combination. -/
def vM1V1p : CombL := [(68719476841, [(0, 1, -1536), (1, 1, 2304), (1, 2, 128), (2, 1, -768), (2,
  2, -192), (3, 2, 64)]), (68719476871, [(0, 0, 3072), (0, 1, 3072), (1, 0, -5376), (1, 1, -6912),
  (1, 2, -128), (2, 0, 2688), (2, 1, 5376), (2, 2, 288), (3, 0, -384), (3, 1, -1728), (3, 2,
  -224), (4, 1, 192), (4, 2, 72), (5, 2, -8)]), (68719476886, [(0, 0, -4608), (1, 0, 9472), (1, 1,
  128), (2, 0, -6400), (2, 1, -256), (3, 0, 1664), (3, 1, 160), (4, 0, -128), (4, 1, -32)])]

/-- The labels of a check, as a tree. -/
def tM1V1p : T := .nd 68719476870 (.nd 68719476855 (.nd 68719476841 (.nd 68719476840 (.lf
  68719476840 0 0) (.lf 68719476841 0 0)) (.lf 68719476855 0 0)) (.nd 68719476856 (.lf 68719476856
  0 0) (.lf 68719476870 0 0))) (.nd 68719476885 (.nd 68719476872 (.nd 68719476871 (.lf 68719476871
  0 0) (.lf 68719476872 0 0)) (.lf 68719476885 0 0)) (.nd 68719476886 (.lf 68719476886 0 0) (.lf
  68719476887 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1V1p_0 : List (Stp probOne) := [.mov mo2 [(68719476870, ⟨10, 4, 2, 0x20340801e08026068218⟩),
  (68719476840, ⟨11, 4, 2, 0xb0070260400800f82183f0⟩), (68719476855, ⟨10, 4, 2,
  0x8030050220801c08c1f8⟩), (68719476871, ⟨12, 5, 3,
  0x800800800800800b003c09e07c08008007808a07c0808⟩)], .mov mo3 [(68719476870, ⟨11, 5, 2,
  0x140340d00b82104009c0c022c3f8⟩), (68719476855, ⟨13, 5, 2,
  0x1401a8056043020010008403c820e0ff0⟩), (68719476871, ⟨13, 5, 3,
  0x40020010008004002c007809e03e020010007804501f01010⟩)]]

theorem chkM1V1p : checkC (P := probOne) 23 7 tM1V1p [(qM1V1p, keys 1 (oneM f1aV1pTarget)),
  ([fc (-1)], vM1V1p)] (sM1V1p_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1V2p : List PolyXY := [fd 3, fd 4, fd 5]

/-- A reduced combination. -/
def vN1V2p : CombL := [(150, [(0, 0, 51072), (1, 0, -137728), (2, 0, 145952), (3, 0, -80256), (4,
  0, 24992), (5, 0, -4432), (6, 0, 416), (7, 0, -16)])]

/-- The labels of a check, as a tree. -/
def tN1V2p : T := .nd 136 (.nd 121 (.nd 119 (.nd 105 (.lf 105 0 0) (.lf 119 0 0)) (.nd 120 (.lf
  120 0 0) (.lf 121 0 0))) (.nd 135 (.nd 134 (.lf 134 0 0) (.lf 135 0 0)) (.lf 136 0 0))) (.nd 151
  (.nd 149 (.nd 137 (.lf 137 0 0) (.lf 149 0 0)) (.nd 150 (.lf 150 0 0) (.lf 151 0 0))) (.nd 165
  (.nd 152 (.lf 152 0 0) (.lf 165 0 0)) (.lf 166 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1V2p_0 : List (Stp probOne) := [.mov mo0 [(134, ⟨11, 6, 1, 0x200180f40882343f8⟩), (150, ⟨16,
  7, 1, 0xad001940dbe056808a107ec08010⟩), (119, ⟨11, 6, 1, 0x2006800c1781cc408⟩), (135, ⟨14, 5, 1,
  0x1340d1814408b81fc0⟩), (120, ⟨14, 6, 1, 0x5c034403f025f07c02010⟩), (136, ⟨15, 6, 1,
  0x1880624047c12a81f104020⟩)], .mov mo1 [(134, ⟨13, 7, 1, 0x4001381a504c047d1f71004⟩), (150, ⟨16,
  6, 1, 0xad002840c120690083e07fc0⟩), (120, ⟨16, 7, 1, 0x5300ee401a80adf0751081507ff0⟩)], .zer zo0
  [105]]

theorem chkN1V2p : checkC (P := probOne) 25 9 tN1V2p [(qN1V2p, keys 0 (oneP f1aV2pTarget)),
  ([fc (-1)], vN1V2p)] (sN1V2p_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1V2p : List PolyXY := [fc (-1), fd 3, fd 4, ft 0, ft 4, ft 4]

/-- A reduced combination. -/
def vM1V2p : CombL := [(68719476841, [(0, 1, -6144), (0, 2, 24576), (0, 3, 2304), (1, 1, 11264),
  (1, 2, -53248), (1, 3, -5504), (1, 4, -128), (2, 1, -6144), (2, 2, 39936), (2, 3, 4864), (2, 4,
  256), (3, 1, 1024), (3, 2, -12800), (3, 3, -2112), (3, 4, -160), (4, 2, 1536), (4, 3, 512), (4,
  4, 32), (5, 3, -64)]), (68719476871, [(0, 0, 12288), (0, 1, -98304), (0, 2, -41472), (0, 3,
  -3840), (1, 0, -25600), (1, 1, 236544), (1, 2, 117120), (1, 3, 11456), (1, 4, 128), (2, 0,
  17920), (2, 1, -210176), (2, 2, -130880), (2, 3, -13696), (2, 4, -352), (3, 0, -5120), (3, 1,
  88448), (3, 2, 75584), (3, 3, 8656), (3, 4, 368), (4, 0, 512), (4, 1, -17920), (4, 2, -24160),
  (4, 3, -3232), (4, 4, -184), (5, 1, 1408), (5, 2, 4096), (5, 3, 760), (5, 4, 44), (6, 2, -288),
  (6, 3, -112), (6, 4, -4), (7, 3, 8)]), (68719476886, [(0, 0, 6144), (0, 1, 116736), (0, 2,
  -5376), (1, 0, -11264), (1, 1, -306688), (1, 2, 13952), (1, 3, -128), (2, 0, 6144), (2, 1,
  309504), (2, 2, -13952), (2, 3, 320), (3, 0, -1024), (3, 1, -155648), (3, 2, 6976), (3, 3,
  -288), (4, 1, 41216), (4, 2, -1792), (4, 3, 112), (5, 1, -5376), (5, 2, 192), (5, 3, -16), (6,
  1, 256)])]

/-- The labels of a check, as a tree. -/
def tM1V2p : T := .nd 68719476872 (.nd 68719476856 (.nd 68719476841 (.nd 68719476840 (.lf
  68719476840 0 0) (.lf 68719476841 0 0)) (.nd 68719476855 (.lf 68719476855 0 0) (.lf 68719476856
  0 0))) (.nd 68719476870 (.nd 68719476857 (.lf 68719476857 0 0) (.lf 68719476870 0 0)) (.nd
  68719476871 (.lf 68719476871 0 0) (.lf 68719476872 0 0)))) (.nd 68719476887 (.nd 68719476885
  (.nd 68719476873 (.lf 68719476873 0 0) (.lf 68719476885 0 0)) (.nd 68719476886 (.lf 68719476886
  0 0) (.lf 68719476887 0 0))) (.nd 68719476901 (.nd 68719476888 (.lf 68719476888 0 0) (.lf
  68719476901 0 0)) (.nd 68719476902 (.lf 68719476902 0 0) (.lf 68719476903 0 0))))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1V2p_0 : List (Stp probOne) := [.mov mo2 [(68719476870, ⟨15, 6, 4,
  0x74012c01d00410080010002c000400e200be0210040008480fa81fe03ff08080ffc20003f6081c0fe620084000⟩),
  (68719476886, ⟨16, 6, 4,
  0x80008000800080008000800080005000cc0054008b007f00800098005a0096007a80808080007d0084c07d4080b07ff0⟩),
  (68719476840, ⟨15, 6, 4,
  0x8c00d4023003f0080010001400740032013201f4040007b811581da042107f01004200040207f8100a1ffc4000⟩),
  (68719476855, ⟨13, 5, 4, 0x80040020010008004003000600a003e02000c00a8038020810008403d82080ff8⟩),
  (68719476871, ⟨16, 7, 5,
  0x80008000800080008000800080008c00670091807b008080800080005000fc000e00b080764080c080007b8087e078d084807e3880607ff8800080c07ed080b07fd480048000⟩),
  (68719476856, ⟨16, 6, 4,
  0x800080008000800080008000c8000200cf006b00820080006e0093807f407a4082407fc0800083007b4082c07f508010⟩),
  (68719476872, ⟨16, 6, 5,
  0x800080008000800080008000800080008000800080008000c8000200cf006b00820080006e0093807f407a4082407fc0800083007b4082c07f508010⟩),
  (68719476887, ⟨18, 6, 5,
  0x80002000080002000080002000038003f8003100254007e0020000a400134009480202007e40201007b802078084901ef4081401ff808000203007ed0202c07fd420010⟩)],
  .mov mo3 [(68719476870, ⟨16, 6, 4,
  0x7a008b007a0081008000800098003800c400648084c07fc0824084a0764085707ee0801080007ea082107ee8803c7ffc⟩),
  (68719476855, ⟨17, 7, 4,
  0x74004c801ba010a007f8040002000160000c00740014e0112807f40400021200e8408c303cc020820ff40800840001ff0101207f9040121fff10000⟩),
  (68719476871, ⟨19, 7, 5,
  0x100002000040000800010000200004000056001a30010d004ae007c4010080200003fa0090900ccd023e803db8080a00fff01fb80400c0818c0fda0201503ffc0800010000200c03fda0802c0ffea2000440000⟩),
  (68719476872, ⟨17, 6, 5,
  0x200010000800040002000100008000400020001000080004000320000400cf0035802080100006e0049c01fd00f48082403fe02000106007b4041601fd410020⟩)]]

theorem chkM1V2p : checkC (P := probOne) 30 9 tM1V2p [(qM1V2p, keys 1 (oneM f1aV2pTarget)),
  ([fc (-1)], vM1V2p)] (sM1V2p_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1J40 : List PolyXY := [fc (-6), ft 0]

/-- A reduced combination. -/
def vM1J40 : CombL := [(68719476841, [(0, 0, -6), (1, 0, 1)])]

/-- The reduction of a label. -/
def eM1J40 : List (List PolyXY × CombL) := [(qM1J40,
  [(68719476842, fc 1)]), ([fc (-1)], vM1J40)]

/-- The labels of a check, as a tree. -/
def tM1J40 : T := .nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476842 0 0)

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1J40_0 : List (Stp probOne) := [.mov mo2 [(68719476841, ⟨2, 1, 1, 1⟩)]]

theorem chkM1J40 : checkC (P := probOne) 8 3 tM1J40 eM1J40 (sM1J40_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1J22 : List PolyXY := [fd 4, ft 0, ft 4]

/-- A reduced combination. -/
def vM1J22 : CombL := [(68719476841, [(0, 1, 4)]), (68719476871, [(0, 0, 24), (0, 1, -16), (1, 0,
  -14), (1, 1, 8), (2, 0, 2), (2, 1, -1)]), (68719476886, [(0, 0, 12), (1, 0, -4)])]

/-- The reduction of a label. -/
def eM1J22 : List (List PolyXY × CombL) := [(qM1J22,
  [(68719476872, fc 1)]), ([fc (-1)], vM1J22)]

/-- The labels of a check, as a tree. -/
def tM1J22 : T := .nd 68719476870 (.nd 68719476855 (.nd 68719476841 (.nd 68719476840 (.lf
  68719476840 0 0) (.lf 68719476841 0 0)) (.lf 68719476855 0 0)) (.nd 68719476856 (.lf 68719476856
  0 0) (.lf 68719476870 0 0))) (.nd 68719476885 (.nd 68719476872 (.nd 68719476871 (.lf 68719476871
  0 0) (.lf 68719476872 0 0)) (.lf 68719476885 0 0)) (.nd 68719476886 (.lf 68719476886 0 0) (.lf
  68719476887 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1J22_0 : List (Stp probOne) := [.mov mo2 [(68719476870, ⟨2, 1, 1, 3⟩), (68719476840, ⟨2, 1,
  1, 1⟩), (68719476871, ⟨5, 2, 2, 801169⟩)], .mov mo3 [(68719476870, ⟨2, 1, 1, 3⟩), (68719476855,
  ⟨4, 2, 1, 199⟩), (68719476871, ⟨4, 2, 2, 34889⟩)]]

theorem chkM1J22 : checkC (P := probOne) 13 4 tM1J22 eM1J22 (sM1J22_0) = true := by decide +kernel

/-- The labels of a reduced factor. -/
def wN1S0 : LabList := [([(0, 0, 8), (1, 0, -8)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1S0 : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zN1S0 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1S0 : T := .lf 150 0 0

theorem redN1S0 : checkI 9 2 uN1S0 (([], vN1S0) :: (fc (-1) :: [], keys 0 wN1S0) :: flatC zN1S0) =
  true := by decide +kernel

/-- The reduced factor. -/
theorem valN1S0 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1S0 *
  LabList.val probOne d t 0 (oneP (f1aS0Target ++ ctF1aS0Rem)) = LabList.val probOne d t 0 wN1S0
  := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1S0) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP (f1aS0Target ++ ctF1aS0Rem))
    (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1S0
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1S0) h redN1S0 (q := qN1S0) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1S0 : LabList := [([(0, 1, -32), (0, 2, -8)], [3, 0]), ([(0, 0, 64), (0, 1, -48), (0, 2, 8),
  (1, 0, -16), (1, 1, 28), (1, 2, -6), (2, 1, -4), (2, 2, 1)], [1, 2]), ([(0, 0, 40), (0, 1, -8),
  (1, 0, -8), (1, 1, 4)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1S0 : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zM1S0 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1S0 : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1S0 : checkI 12 3 uM1S0 (([], vM1S0) :: (fc (-1) :: [fc (-1)], keys 1 wM1S0) :: flatC
  zM1S0) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1S0 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1S0 *
  LabList.val probOne d t 1 (oneM (f1aS0Target ++ ctF1aS0Rem)) = LabList.val probOne d t 1 wM1S0
  := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1S0) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM (f1aS0Target ++ ctF1aS0Rem))
    (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1S0
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1S0) h redM1S0 (q := qM1S0) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wN1S1 : LabList := [([(0, 0, -16), (1, 0, 24), (2, 0, -8)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1S1 : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zN1S1 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1S1 : T := .lf 150 0 0

theorem redN1S1 : checkI 10 3 uN1S1 (([], vN1S1) :: (fc (-1) :: [], keys 0 wN1S1) :: flatC zN1S1)
  = true := by decide +kernel

/-- The reduced factor. -/
theorem valN1S1 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1S1 *
  LabList.val probOne d t 0 (oneP f1aS1Target) = LabList.val probOne d t 0 wN1S1 := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1S1) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP f1aS1Target) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1S1
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1S1) h redN1S1 (q := qN1S1) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1S1 : LabList := [([(0, 1, -32)], [3, 0]), ([(0, 0, -32), (0, 1, 32), (1, 0, 40), (1, 1,
  -48), (2, 0, -8), (2, 1, 18), (3, 1, -2)], [1, 2]), ([(0, 0, -32), (1, 0, 40), (2, 0, -8)], [0,
  3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1S1 : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zM1S1 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1S1 : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1S1 : checkI 12 4 uM1S1 (([], vM1S1) :: (fc (-1) :: [fc (-1)], keys 1 wM1S1) :: flatC
  zM1S1) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1S1 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1S1 *
  LabList.val probOne d t 1 (oneM f1aS1Target) = LabList.val probOne d t 1 wM1S1 := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1S1) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM f1aS1Target) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1S1
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1S1) h redM1S1 (q := qM1S1) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wN1V0t : LabList := [([(0, 0, 32), (1, 0, -32)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1V0t : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zN1V0t : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1V0t : T := .lf 150 0 0

theorem redN1V0t : checkI 11 2 uN1V0t (([], vN1V0t) :: (fc (-1) :: [], keys 0 wN1V0t) :: flatC
  zN1V0t) = true := by decide +kernel

/-- The reduced factor. -/
theorem valN1V0t {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1V0t
  * LabList.val probOne d t 0 (oneP (f1aV0tTarget ++ ctF1aV0tRem)) = LabList.val probOne d t 0
  wN1V0t := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1V0t) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP (f1aV0tTarget ++ ctF1aV0tRem))
    (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1V0t
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1V0t) h redN1V0t (q := qN1V0t) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1V0t : LabList := [([(0, 1, -128), (0, 2, 32), (1, 2, -32)], [3, 0]), ([(0, 0, -128), (0, 1,
  64), (0, 2, -32), (1, 0, 160), (1, 1, -112), (1, 2, 56), (2, 0, -32), (2, 1, 56), (2, 2, -28),
  (3, 1, -8), (3, 2, 4)], [1, 2]), ([(0, 0, -32), (0, 1, 32), (1, 0, 32), (1, 1, -48), (2, 1,
  16)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1V0t : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zM1V0t : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1V0t : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1V0t : checkI 14 4 uM1V0t (([], vM1V0t) :: (fc (-1) :: [], keys 1 wM1V0t) :: flatC
  zM1V0t) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1V0t {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1V0t
  * LabList.val probOne d t 1 (oneM (f1aV0tTarget ++ ctF1aV0tRem)) = LabList.val probOne d t 1
  wM1V0t := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1V0t) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM (f1aV0tTarget ++ ctF1aV0tRem))
    (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1V0t
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1V0t) h redM1V0t (q := qM1V0t) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wN1V1t : LabList := [([(0, 0, 448), (1, 0, -704), (2, 0, 288), (3, 0, -32)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1V1t : List PolyXY := [fd 3, fd 4, fd 5]

/-- The relations used in an elimination, with their factors. -/
def zN1V1t : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1V1t : T := .lf 150 0 0

theorem redN1V1t : checkI 15 4 uN1V1t (([], vN1V1t) :: (fc (-1) :: [fc (-1)], keys 0 wN1V1t) ::
  flatC zN1V1t) = true := by decide +kernel

/-- The reduced factor. -/
theorem valN1V1t {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1V1t
  * LabList.val probOne d t 0 (oneP f1aV1tTarget) = LabList.val probOne d t 0 wN1V1t := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1V1t) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP f1aV1tTarget) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1V1t
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1V1t) h redN1V1t (q := qN1V1t) (W' := 100) (D' := 7) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1V1t : LabList := [([(0, 1, 1536), (0, 2, -512), (0, 3, 128), (1, 1, -512), (1, 2, 640), (1,
  3, -256), (2, 2, -128), (2, 3, 64)], [3, 0]), ([(0, 0, -3072), (0, 1, 2560), (0, 2, -896), (0,
  3, -128), (1, 0, 1792), (1, 1, -1664), (1, 2, 608), (1, 3, 352), (2, 0, -256), (2, 1, 256), (2,
  2, 96), (2, 3, -272), (3, 2, -112), (3, 3, 80), (4, 2, 16), (4, 3, -8)], [1, 2]), ([(0, 0,
  -1536), (0, 1, 1024), (0, 2, 128), (1, 0, 512), (1, 1, -768), (1, 2, -320), (2, 1, 128), (2, 2,
  192), (3, 2, -32)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1V1t : List PolyXY := [fd 3, fd 4, ft 0, ft 4]

/-- The relations used in an elimination, with their factors. -/
def zM1V1t : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1V1t : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1V1t : checkI 18 5 uM1V1t (([], vM1V1t) :: (fc (-1) :: [fc (-1)], keys 1 wM1V1t) ::
  flatC zM1V1t) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1V1t {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1V1t
  * LabList.val probOne d t 1 (oneM f1aV1tTarget) = LabList.val probOne d t 1 wM1V1t := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1V1t) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM f1aV1tTarget) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1V1t
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1V1t) h redM1V1t (q := qM1V1t) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wN1V0p : LabList := [([(0, 0, 320), (1, 0, -544), (2, 0, 256), (3, 0, -32)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1V0p : List PolyXY := [fd 3]

/-- The relations used in an elimination, with their factors. -/
def zN1V0p : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1V0p : T := .lf 150 0 0

theorem redN1V0p : checkI 15 4 uN1V0p (([], vN1V0p) :: (fc (-1) :: [fc (-1)], keys 0 wN1V0p) ::
  flatC zN1V0p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valN1V0p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1V0p
  * LabList.val probOne d t 0 (oneP (f1aV0pTarget ++ ctF1aV0pRem)) = LabList.val probOne d t 0
  wN1V0p := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1V0p) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP (f1aV0pTarget ++ ctF1aV0pRem))
    (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1V0p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1V0p) h redN1V0p (q := qN1V0p) (W' := 100) (D' := 5) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1V0p : LabList := [([(0, 1, -256), (1, 1, 384), (1, 2, 64), (2, 1, -128), (2, 2, -96), (3,
  2, 32)], [3, 0]), ([(0, 0, 512), (0, 1, 1024), (1, 0, -896), (1, 1, -2304), (1, 2, -64), (2, 0,
  448), (2, 1, 1792), (2, 2, 144), (3, 0, -64), (3, 1, -576), (3, 2, -112), (4, 1, 64), (4, 2,
  36), (5, 2, -4)], [1, 2]), ([(0, 0, -1024), (1, 0, 2112), (1, 1, 64), (2, 0, -1440), (2, 1,
  -128), (3, 0, 384), (3, 1, 80), (4, 0, -32), (4, 1, -16)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1V0p : List PolyXY := [fd 3, fd 4]

/-- The relations used in an elimination, with their factors. -/
def zM1V0p : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1V0p : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1V0p : checkI 17 6 uM1V0p (([], vM1V0p) :: (fc (-1) :: [], keys 1 wM1V0p) :: flatC
  zM1V0p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1V0p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1V0p
  * LabList.val probOne d t 1 (oneM (f1aV0pTarget ++ ctF1aV0pRem)) = LabList.val probOne d t 1
  wM1V0p := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1V0p) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM (f1aV0pTarget ++ ctF1aV0pRem))
    (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1V0p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1V0p) h redM1V0p (q := qM1V0p) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wN1V1p : LabList := [([(0, 0, 384), (1, 0, -640), (2, 0, 288), (3, 0, -32)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1V1p : List PolyXY := []

/-- The relations used in an elimination, with their factors. -/
def zN1V1p : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1V1p : T := .lf 150 0 0

theorem redN1V1p : checkI 15 4 uN1V1p (([], vN1V1p) :: (fc (-1) :: [], keys 0 wN1V1p) :: flatC
  zN1V1p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valN1V1p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1V1p
  * LabList.val probOne d t 0 (oneP f1aV1pTarget) = LabList.val probOne d t 0 wN1V1p := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1V1p) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP f1aV1pTarget) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1V1p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1V1p) h redN1V1p (q := qN1V1p) (W' := 100) (D' := 4) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1V1p : LabList := [([(0, 1, 1536), (1, 1, -2304), (1, 2, -128), (2, 1, 768), (2, 2, 192),
  (3, 2, -64)], [3, 0]), ([(0, 0, -3072), (0, 1, -3072), (1, 0, 5376), (1, 1, 6912), (1, 2, 128),
  (2, 0, -2688), (2, 1, -5376), (2, 2, -288), (3, 0, 384), (3, 1, 1728), (3, 2, 224), (4, 1,
  -192), (4, 2, -72), (5, 2, 8)], [1, 2]), ([(0, 0, 4608), (1, 0, -9472), (1, 1, -128), (2, 0,
  6400), (2, 1, 256), (3, 0, -1664), (3, 1, -160), (4, 0, 128), (4, 1, 32)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1V1p : List PolyXY := [fd 4, ft 4]

/-- The relations used in an elimination, with their factors. -/
def zM1V1p : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1V1p : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1V1p : checkI 19 6 uM1V1p (([], vM1V1p) :: (fc (-1) :: [fc (-1)], keys 1 wM1V1p) ::
  flatC zM1V1p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1V1p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1V1p
  * LabList.val probOne d t 1 (oneM f1aV1pTarget) = LabList.val probOne d t 1 wM1V1p := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1V1p) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM f1aV1pTarget) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1V1p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1V1p) h redM1V1p (q := qM1V1p) (W' := 100) (D' := 5) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wN1V2p : LabList := [([(0, 0, 51072), (1, 0, -137728), (2, 0, 145952), (3, 0, -80256), (4, 0,
  24992), (5, 0, -4432), (6, 0, 416), (7, 0, -16)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dN1V2p : List PolyXY := [fd 3, fd 4, fd 5]

/-- The relations used in an elimination, with their factors. -/
def zN1V2p : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uN1V2p : T := .lf 150 0 0

theorem redN1V2p : checkI 23 8 uN1V2p (([], vN1V2p) :: (fc (-1) :: [], keys 0 wN1V2p) :: flatC
  zN1V2p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valN1V2p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dN1V2p
  * LabList.val probOne d t 0 (oneP f1aV2pTarget) = LabList.val probOne d t 0 wN1V2p := by
  rw [val_keys (P := probOne) (k := 0) rfl (by decide) (l := wN1V2p) (by decide +kernel), val_keys
    (P := probOne) (k := 0) rfl (by decide) (l := oneP f1aV2pTarget) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkN1V2p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zN1V2p) h redN1V2p (q := qN1V2p) (W' := 100) (D' := 7) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

/-- The labels of a reduced factor. -/
def wM1V2p : LabList := [([(0, 1, 6144), (0, 2, -24576), (0, 3, -2304), (1, 1, -11264), (1, 2,
  53248), (1, 3, 5504), (1, 4, 128), (2, 1, 6144), (2, 2, -39936), (2, 3, -4864), (2, 4, -256),
  (3, 1, -1024), (3, 2, 12800), (3, 3, 2112), (3, 4, 160), (4, 2, -1536), (4, 3, -512), (4, 4,
  -32), (5, 3, 64)], [3, 0]), ([(0, 0, -12288), (0, 1, 98304), (0, 2, 41472), (0, 3, 3840), (1, 0,
  25600), (1, 1, -236544), (1, 2, -117120), (1, 3, -11456), (1, 4, -128), (2, 0, -17920), (2, 1,
  210176), (2, 2, 130880), (2, 3, 13696), (2, 4, 352), (3, 0, 5120), (3, 1, -88448), (3, 2,
  -75584), (3, 3, -8656), (3, 4, -368), (4, 0, -512), (4, 1, 17920), (4, 2, 24160), (4, 3, 3232),
  (4, 4, 184), (5, 1, -1408), (5, 2, -4096), (5, 3, -760), (5, 4, -44), (6, 2, 288), (6, 3, 112),
  (6, 4, 4), (7, 3, -8)], [1, 2]), ([(0, 0, -6144), (0, 1, -116736), (0, 2, 5376), (1, 0, 11264),
  (1, 1, 306688), (1, 2, -13952), (1, 3, 128), (2, 0, -6144), (2, 1, -309504), (2, 2, 13952), (2,
  3, -320), (3, 0, 1024), (3, 1, 155648), (3, 2, -6976), (3, 3, 288), (4, 1, -41216), (4, 2,
  1792), (4, 3, -112), (5, 1, 5376), (5, 2, -192), (5, 3, 16), (6, 1, -256)], [0, 3])]

/-- The denominator of a reduction, as a list of factors. -/
def dM1V2p : List PolyXY := [fd 3, fd 4, ft 0, ft 4, ft 4]

/-- The relations used in an elimination, with their factors. -/
def zM1V2p : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def uM1V2p : T := .nd 68719476871 (.nd 68719476841 (.lf 68719476841 0 0) (.lf 68719476871 0 0))
  (.lf 68719476886 0 0)

theorem redM1V2p : checkI 25 8 uM1V2p (([], vM1V2p) :: (fc (-1) :: [fc (-1)], keys 1 wM1V2p) ::
  flatC zM1V2p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valM1V2p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dM1V2p
  * LabList.val probOne d t 1 (oneM f1aV2pTarget) = LabList.val probOne d t 1 wM1V2p := by
  rw [val_keys (P := probOne) (k := 1) rfl (by decide) (l := wM1V2p) (by decide +kernel), val_keys
    (P := probOne) (k := 1) rfl (by decide) (l := oneM f1aV2pTarget) (by decide +kernel)]
  have h1 := checkC_sound (goodOne h) chkM1V2p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zM1V2p) h redM1V2p (q := qM1V2p) (W' := 100) (D' := 6) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_nil _

end QED.FourLoop.SetThree.Num.CtRed
