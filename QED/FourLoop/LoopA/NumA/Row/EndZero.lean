/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndLeg

/-!
# The end of the row at `0`: numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The further row 0 at `0`. -/
def zeroRow0 : Further := ([0, 1], [(28, [1])])

/-- The further row 1 at `0`. -/
def zeroRow1 : Further :=
  ([0, 0, 0, 32, -16, 2], [(26, [0, -8]), (28, [0, -32, 24, -4]), (40, [16, 32, -8]), (41, [-8,
    -4, 2]), (43, [64, -48, 8]), (51, [16, -10, 1]), (54, [0, 4]), (55, [-64, 48, -8])])

/-- The factor and the multipliers for the derivative in the further row 1 at `0`. -/
def zeroDer1 : Further := ([0, 0, 32, -16, 2], [(28, [1])])

/-- The further row 2 at `0`. -/
def zeroRow2 : Further := ([1], [(6, [1])])

/-- The further row 3 at `0`. -/
def zeroRow3 : Further :=
  ([0, 0, 0, 48, -36, 6], [(6, [0, 0, -48, 24]), (24, [0, 0, 24, -12]), (25, [0, 0, -24, 12]),
    (26, [0, 48, -24]), (28, [0, -96, 120, -48, 6]), (30, [0, 0, -24, 12]), (40, [-96, 240, -144,
    24]), (41, [48, -48, 24, -6]), (43, [-384, 480, -192, 24]), (44, [0, -48, 12]), (48, [0, 0,
    96, -48]), (50, [0, 0, -40, 18, -2]), (51, [-96, 156, -72, 9]), (52, [0, 0, 30, -6]), (54, [0,
    -24, 4, 4]), (55, [384, -480, 192, -24])])

/-- The factor and the multipliers for the derivative in the further row 3 at `0`. -/
def zeroDer3 : Further := ([0, 0, 0, 48, -36, 6], [(6, [1])])

/-- The further row 4 at `0`. -/
def zeroRow4 : Further := ([0, 1], [(38, [1])])

/-- The further row 5 at `0`. -/
def zeroRow5 : Further :=
  ([0, 0, 0, 48, -24, 3], [(6, [0, 0, 0, -3]), (24, [0, -24, 18]), (25, [0, 0, -6]), (26, [0,
    24]), (28, [0, -48, 36, -6]), (29, [0, 0, -6]), (30, [0, 36, -9]), (38, [0, -72, 42, -6]),
    (40, [-48, 96, -24]), (41, [24, -36, 6]), (43, [-192, 144, -24]), (48, [0, -96, 24]), (50, [0,
    32, -16, 2]), (51, [-48, 54, -9]), (52, [0, -24, 6]), (54, [0, -20, 2]), (55, [192, -144,
    24])])

/-- The factor and the multipliers for the derivative in the further row 5 at `0`. -/
def zeroDer5 : Further := ([0, 0, 48, -24, 3], [(38, [1])])

/-- The further row 6 at `0`. -/
def zeroRow6 : Further := ([0, 1], [(22, [1])])

/-- The further row 7 at `0`. -/
def zeroRow7 : Further :=
  ([0, 0, 0, 384, -480, 216, -42, 3], [(3, [0, 192, -192, 60, -6]), (6, [0, 0, 96, -96, 30, -3]),
    (12, [0, 96, -96, 30, -3]), (15, [0, 96, -96, 30, -3]), (16, [0, 96, -96, 30, -3]), (22, [0,
    -192, 288, -156, 36, -3]), (24, [0, -384, 384, -120, 12]), (25, [0, 192, -192, 60, -6]), (26,
    [0, 192, -96]), (27, [0, 0, -48, 36, -6]), (28, [0, -384, 672, -384, 84, -6]), (29, [0, 192,
    -240, 96, -12]), (30, [0, 0, 96, -72, 12]), (34, [1536, -1536, 480, -48]), (35, [0, 192, -96,
    -12, 6]), (36, [0, 1024, -1024, 320, -32]), (37, [0, -96, 96, -30, 3]), (38, [0, -384, 480,
    -216, 42, -3]), (40, [-384, 1152, -912, 264, -24]), (41, [192, -480, 312, -72, 6]), (43,
    [-1536, 4224, -3072, 816, -72]), (44, [0, -128, 64, -8]), (48, [0, 0, -768, 576, -96]), (49,
    [0, 0, 4608, -3744, 792, -36]), (50, [0, -128, -104, 194, -63, 2]), (51, [-384, 1392, -1068,
    240, -3]), (52, [-768, 384, 324, -162, 6]), (53, [0, 4096, -6016, 2456, -260, 12]), (54, [0,
    -512, 544, -190, 23]), (55, [1536, -4224, 2496, -384])])

/-- The factor and the multipliers for the derivative in the further row 7 at `0`. -/
def zeroDer7 : Further := ([0, 0, 384, -480, 216, -42, 3], [(22, [1])])

/-- The further row 8 at `0`. -/
def zeroRow8 : Further := ([0, 1], [(17, [1])])

/-- The further row 9 at `0`. -/
def zeroRow9 : Further :=
  ([0, 0, 0, -192, 192, -60, 6], [(12, [0, 48, -36, 6]), (15, [0, -48, 36, -6]), (16, [0, -48, 36,
    -6]), (17, [0, 96, -120, 48, -6]), (29, [0, 0, 24, -12]), (30, [0, 0, -48, 24]), (34, [-1152,
    1344, -504, 60]), (36, [0, -768, 640, -144, 8]), (37, [0, 48, -36, 6]), (44, [0, 0, -8, 2]),
    (47, [0, 384, -288, 48]), (48, [0, 0, 192, -96]), (50, [0, 224, -120, 4, -1]), (51, [0, -288,
    168, -12]), (52, [576, -240, -12, -3]), (53, [0, -3072, 1984, -240, 8]), (54, [0, -32, 12,
    2])])

/-- The factor and the multipliers for the derivative in the further row 9 at `0`. -/
def zeroDer9 : Further := ([0, 0, -192, 192, -60, 6], [(17, [1])])

/-- The further row 10 at `0`. -/
def zeroRow10 : Further := ([0, 1], [(0, [1])])

/-- The further row 11 at `0`. -/
def zeroRow11 : Further :=
  ([0, 0, -4, 1], [(0, [4, -1]), (2, [-4, 1]), (3, [-4, 1]), (6, [0, -2]), (15, [-4, 1]), (16,
    [-4, 1]), (17, [-4, 1]), (22, [-4, 1]), (24, [8]), (25, [-4]), (29, [-4]), (37, [4, -1]), (38,
    [8, -2])])

/-- The factor and the multipliers for the derivative in the further row 11 at `0`. -/
def zeroDer11 : Further := ([0, -4, 1], [(0, [1])])

/-- The further row 12 at `0`. -/
def zeroRow12 : Further := ([0, 1], [(14, [1])])

/-- The further row 13 at `0`. -/
def zeroRow13 : Further :=
  ([0, 0, 0, 768, -960, 432, -84, 6], [(12, [0, -192, 192, -60, 6]), (14, [0, -384, 576, -312, 72,
    -6]), (15, [0, 192, -192, 60, -6]), (19, [0, 192, -192, 60, -6]), (26, [0, -384, 384, -96]),
    (27, [0, 0, -96, 72, -12]), (28, [0, 768, -960, 480, -120, 12]), (34, [6144, -7680, 3456,
    -672, 48]), (35, [0, 768, -576, 96]), (36, [0, 4096, -4096, 1280, -128]), (37, [0, -192, 192,
    -60, 6]), (40, [768, -1920, 1440, -432, 48]), (41, [-384, 768, -528, 144, -12]), (43, [3072,
    -768, -1152, 480, -48]), (44, [0, 256, -224, 64, -6]), (47, [0, -1536, 1536, -480, 48]), (48,
    [0, 0, -768, 576, -96]), (49, [0, 0, 9216, -7488, 1584, -72]), (50, [0, -1536, 1264, -188,
    -18, -5]), (51, [768, 672, -936, 144, 30]), (52, [-3072, 1920, 120, -132, -15]), (53, [0,
    16384, -18688, 6320, -584, 24]), (54, [0, -448, 560, -236, 34]), (55, [-3072, 768, 0, 384,
    -96])])

/-- The factor and the multipliers for the derivative in the further row 13 at `0`. -/
def zeroDer13 : Further := ([0, 0, 768, -960, 432, -84, 6], [(14, [1])])

/-- The further row 14 at `0`. -/
def zeroRow14 : Further := ([0, 1], [(1, [1])])

/-- The further row 15 at `0`. -/
def zeroRow15 : Further :=
  ([0, 0, 1], [(1, [-1]), (4, [1]), (12, [-1]), (14, [2]), (15, [1]), (19, [1]), (37, [-1])])

/-- The factor and the multipliers for the derivative in the further row 15 at `0`. -/
def zeroDer15 : Further := ([0, 1], [(1, [1])])

/-- The further row 16 at `0`. -/
def zeroRow16 : Further := ([1], [(9, [1])])

/-- The further row 17 at `0`. -/
def zeroRow17 : Further :=
  ([0, 0, 0, 768, -960, 432, -84, 6], [(9, [0, 0, -384, 576, -312, 72, -6]), (26, [0, 0, -480,
    432, -120, 12]), (27, [0, 0, 96, -72, 12]), (28, [0, 0, -192, 144, -24]), (29, [0, 0, 96, -72,
    12]), (30, [0, 0, 0, -72, 54, -9]), (34, [-3072, 2688, -576, -24, 12]), (35, [0, -768, 768,
    -240, 24]), (36, [0, -2048, 1792, -384, -16, 8]), (40, [0, -960, 960, -288, 24]), (41, [0,
    480, -432, 120, -12]), (43, [0, -3840, 3648, -1056, 96]), (44, [0, 256, -96, 0, 2]), (48, [0,
    0, 1536, -1152, 192]), (49, [0, 0, -9216, 7488, -1584, 72]), (50, [0, 768, -464, -68, 64]),
    (51, [0, -1728, 1536, -312, -12]), (52, [1536, -960, -456, 252, -3]), (53, [0, -8192, 11008,
    -4080, 344, -16]), (54, [0, 896, -816, 232, -24]), (55, [0, 3840, -2496, 192, 48])])

/-- The factor and the multipliers for the derivative in the further row 17 at `0`. -/
def zeroDer17 : Further := ([0, 0, 0, 768, -960, 432, -84, 6], [(9, [1])])

/-- The further row 18 at `0`. -/
def zeroRow18 : Further := ([1], [(11, [1])])

/-- The further row 19 at `0`. -/
def zeroRow19 : Further :=
  ([0, 0, 0, -192, 192, -60, 6], [(11, [0, 0, 96, -24]), (12, [0, 0, 24, -6]), (15, [0, 0, -72,
    18]), (16, [0, 0, -72, 18]), (29, [0, 0, 24, -24, 6]), (30, [0, 0, 0, -6, -3]), (34, [-384,
    384, -264, 96, -12]), (35, [0, 96]), (36, [0, -256, 128, -80, 16]), (37, [0, 0, 24, -6]), (40,
    [0, -192, 144, -24]), (41, [0, 96, -72, 12]), (44, [0, -64, 24, -2]), (47, [0, 384, -192, 72,
    -12]), (48, [0, 0, 192, -192, 48]), (50, [0, 32, 24, 6]), (51, [0, -192, 60, -18]), (52, [192,
    48, 48, -3]), (53, [0, -1024, -64, -56, 4]), (54, [0, -112, 84, -24, 3])])

/-- The factor and the multipliers for the derivative in the further row 19 at `0`. -/
def zeroDer19 : Further := ([0, 0, 0, -192, 192, -60, 6], [(11, [1])])

/-- The further row 20 at `0`. -/
def zeroRow20 : Further := ([1], [(20, [1])])

/-- The further row 21 at `0`. -/
def zeroRow21 : Further :=
  ([0, 0, 0, 768, -960, 432, -84, 6], [(20, [0, 0, -384, 576, -312, 72, -6]), (26, [0, 0, 96,
    -192, 96, -12]), (27, [0, 0, 96, -72, 12]), (28, [0, 0, 192, -432, 288, -72, 6]), (34, [-4608,
    5760, -2592, 504, -36]), (35, [0, -384, 192, 24, -12]), (36, [0, -3072, 2816, -704, 16, 8]),
    (40, [0, 960, -1632, 1008, -264, 24]), (41, [0, -480, 768, -408, 84, -6]), (43, [0, -2304,
    1344, 192, -192, 24]), (44, [0, 0, 128, -64, 8]), (47, [0, 1536, -1536, 480, -48]), (48, [0,
    0, 768, -576, 96]), (49, [0, 0, -9216, 7488, -1584, 72]), (50, [0, 896, -624, 132, -66, 30,
    -2]), (51, [0, -960, 336, 324, -144, 9]), (52, [2304, -1536, -24, -36, 72, -6]), (53, [0,
    -12288, 14336, -4784, 376, -16]), (54, [0, 448, -736, 448, -116, 10]), (55, [0, 2304, -192,
    -1056, 336, -24])])

/-- The factor and the multipliers for the derivative in the further row 21 at `0`. -/
def zeroDer21 : Further := ([0, 0, 0, 768, -960, 432, -84, 6], [(20, [1])])

/-- The further row 22 at `0`. -/
def zeroRow22 : Further := ([0, 1], [(33, [1])])

/-- The further row 23 at `0`. -/
def zeroRow23 : Further :=
  ([0, 0, 0, -4, 1], [(40, [4]), (41, [-2]), (43, [16, -12, 2]), (48, [0, -8, 3]), (51, [4, -1]),
    (55, [-16, 12, -2])])

/-- The factor and the multipliers for the derivative in the further row 23 at `0`. -/
def zeroDer23 : Further := ([0, 0, -4, 1], [(33, [1])])

/-- The further row 24 at `0`. -/
def zeroRow24 : Further := ([1], [(23, [1]), (45, [-1])])

/-- The further row 25 at `0`. -/
def zeroRow25 : Further :=
  ([0, 0, 24, -18, 3], [(34, [-48, 36, -6]), (35, [0, -12, 6]), (36, [0, -32, 24, -4]), (44, [0,
    -32, 8]), (50, [0, -12, 0, -1]), (51, [0, -12, 6]), (52, [24, 24, -6]), (53, [0, -128, 72,
    -4]), (54, [0, 38, -19])])

/-- The factor and the multipliers for the derivative in the further row 25 at `0`. -/
def zeroDer25 : Further := ([0, 0, 24, -18, 3], [(23, [1]), (45, [0, 0, -24, 18, -3])])

/-- The further row 26 at `0`. -/
def zeroRow26 : Further := ([1], [(8, [1]), (7, [-1])])

/-- The further row 27 at `0`. -/
def zeroRow27 : Further := ([0, 1], [(22, [-1])])

/-- The factor and the multipliers for the derivative in the further row 27 at `0`. -/
def zeroDer27 : Further := ([0, 1], [(7, [0, -1]), (8, [1])])

/-- The further row 28 at `0`. -/
def zeroRow28 : Further := ([1], [(13, [1]), (7, [-1])])

/-- The further row 29 at `0`. -/
def zeroRow29 : Further := ([0, 1], [(14, [-1])])

/-- The factor and the multipliers for the derivative in the further row 29 at `0`. -/
def zeroDer29 : Further := ([0, 1], [(7, [0, -1]), (13, [1])])

/-- The further row 30 at `0`. -/
def zeroRow30 : Further := ([1], [(10, [1]), (21, [-1])])

/-- The further row 31 at `0`. -/
def zeroRow31 : Further := ([0, 1], [(17, [-1])])

/-- The factor and the multipliers for the derivative in the further row 31 at `0`. -/
def zeroDer31 : Further := ([0, 1], [(10, [1]), (21, [0, -1])])

/-- The further rows at `0`. -/
def zeroRows : List Further :=
  [zeroRow0, zeroRow1, zeroRow2, zeroRow3, zeroRow4, zeroRow5, zeroRow6, zeroRow7, zeroRow8,
    zeroRow9, zeroRow10, zeroRow11, zeroRow12, zeroRow13, zeroRow14, zeroRow15, zeroRow16,
    zeroRow17, zeroRow18, zeroRow19, zeroRow20, zeroRow21, zeroRow22, zeroRow23, zeroRow24,
    zeroRow25, zeroRow26, zeroRow27, zeroRow28, zeroRow29, zeroRow30, zeroRow31]

/-- The sizes of the functions at `0`, as a list. -/
def zeroSizes : List Size :=
  [.bd 3 4, .bd 3 4, .bd 3 4, .bd (-1) 4, .bd 3 4, .bd 3 4, .bd (-1) 4, .bd (-1) 4, .bd (-1) 4,
    .bd (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd 3 4, .bd (-1) 4, .bd (-1) 4,
    .bd 1 4, .bd 3 4, .bd (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd 1 4, .bd (-1) 4, .bd (-1) 4, .bd
    (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd 3 4, .bd (-1) 4, .bd (-1) 4, .bd 3 4, .bd 3 4, .bd 3 4,
    .bd 3 4, .bd (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd 1 4, .bd (-1) 4, .bd 3 4, .bd 3 4, .bd (-1)
    4, .bd 3 4, .bd 3 4, .bd (-1) 4, .bd (-1) 4, .bd 1 4, .bd (-1) 4, .bd (-1) 4, .bd (-1) 4, .bd
    3 4, .bd 3 4, .bd (-1) 4, .bd (-1) 4, .bd 3 4, .lim 0, .bd 0 1]

/-- The sizes of the functions at `0`. -/
def zeroSize (j : ℕ) : Size := zeroSizes.getD j (.bd 0 1)

/-- The sizes of the further rows at `0`, as a list. -/
def zeroRowSizes : List Size :=
  [.bd (-1) 4, .bd (-5) 4, .bd (-1) 4, .bd (-5) 4, .bd (-3) 4, .bd (-7) 4, .bd (-3) 4, .bd (-7) 4,
    .bd (-3) 4, .bd (-7) 4, .bd (-1) 4, .bd (-5) 4, .bd (-1) 4, .bd (-5) 4, .bd (-1) 4, .bd (-5)
    4, .bd (-1) 4, .bd (-5) 4, .bd (-1) 4, .bd (-5) 4, .bd (-1) 4, .bd (-5) 4, .bd (-1) 4, .bd
    (-5) 4, .bd 1 4, .bd (-3) 4, .bd 1 4, .bd (-3) 4, .bd 1 4, .bd (-3) 4, .bd 1 4, .bd (-3) 4]

/-- The sizes of the further rows at `0`. -/
def zeroRowSize (e : ℕ) : Size := zeroRowSizes.getD e (.bd 0 1)

/-- The weights of the further rows at `0`, for the block 0 of the leg. -/
def zeroEnd0 : EndData :=
  ⟨96, [(0, []), (1, [[-0xba5da121ef5dc25b79f296dd905a60db7903360b0e26811f7cda53db3865c3a49320],
    [0xf557fb13a4d4e90e7202f1e8b5b1ef1d5978194cc6c70cf20873c349c652f8cb4c0],
    [0x10baef234f6d4be26364d984ccd6b91da7d59568e70b0266fb965b3e3c718c0a8800]]), (0, []), (0, []),
    (0, []), (0, []), (0, []), (1,
    [[-0x748ab95ad36ac2db2d1dc2f291febe7fdcc1eabb94016d00b5a68e73d93bfda6244],
    [0x601b915242f424f885e116b9cffff9bf633410930497bafc1dd7ccfb5aa09027d8],
    [0x3b7c35d2e1849c087dd85abbbbdf03f7aa13da588ad1cfa70cc1446b8193b90900]]), (0, []), (1,
    [[-0x1f3a5b12112e69cd71a2bbe950f20afa55b2875953979694e3ef9e1950a205543778],
    [-0x1f2399cf688e903e8fd09f03ef0d3693d76ff512fe6a15c2361f966476bbf249fb0],
    [-0x76f86ba5c3093810fbb0b57777be07ef5427b4b115a39f4e198288d70327721200]]), (0, []), (2,
    [[0x15525b8f8fae07cd81ab1c5ca16d4cc6ed627aa7a130d9231b104a969ee27a3161b40],
    [0x722004423ec565a017e364bc47a21fa4346111f93916b7ed8cc4efe911cca12af880],
    [0xb274a178a48dd41979891033339d0be6fe3b8f09a0756ef52643cd4284bb2b1b000]]), (0, []), (1,
    [[-0x4c20a3ca7d764ea354804e11c4d7c348a51efa85eb580edc0c268a4ad12af1f7c],
    [-0x1ace3c7ee499dfaa529a0de05d08fd95a94180439e73a41824fe0d954b51176efd8],
    [-0x3b7c35d2e1849c087dd85abbbbdf03f7aa13da588ad1cfa70cc1446b8193b90900]]), (0, []), (2,
    [[-0x25d81bf62e2bdd8793e5f6fd23875ba33d01bc2fa3dba14396ec20aed849eaece0300],
    [-0xa6ea09bf945590fc93460cfe61d7c38112641d9f407bac9e976ceeffb20484231e00],
    [0x2c9d285e292375065e62440ccce742f9bf8ee3c2681d5bbd4990f350a12ecac6c000]]), (0, []), (1,
    [[-0x4806d17ae5f8f18692fdc7bc72cd560e30b7f7de7e8fd722521f1e88aa3dad3e659],
    [-0x4f244e78312e3e16bbd420aaddb816920fa6ea38b224beedbb872f6bb7dd94abe2],
    [-0x2c9d285e292375065e62440ccce742f9bf8ee3c2681d5bbd4990f350a12ecac6c0]]), (0, []), (0, []),
    (0, []), (0, []), (0, []), (1,
    [[0x14adfad6c1f48bda03f3c0ac1926c544393f2642a2f2068c3c2433d4c1246c2336c0]]), (2,
    [[0x30d5354cfc173184099b4617d533cb5f572ffcbcd4958382dabb5bac9cc0b38c96400]]), (0, []), (2,
    [[0x1806b640b48de7ac5fb24c1e5c2888341471d3b76a0e913791cb1e5e7c33a188e0000]]), (0, []), (2,
    [[0x3d129bf64971819f0e4fd67057c874d0a02ec41955bcebb80a6ab23fe73a33aae0000]]), (0, []), (2,
    [[0x10daa762c87be350900a9d8d984393719c4e48972edde5d28ee5639497ecad6f00000]]), (0, [])], [(56,
    0xb9bbedc8964e5bcc890ce2a8bb37657972fc1b2cb399ffe3f63e9a6e2b58a2f04c4b)]⟩

/-- The weights of the further rows at `0`, for the block 1 of the leg. -/
def zeroEnd1 : EndData :=
  ⟨2, [(0, []), (1, [[-0x1fa0a817a5659098dad32195192f95bad574bad5f4aba1315e6acf7a7159909dc00]]),
    (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2,
    [[-0xabbbfb45c524b7a5e7da64603541d020736d0393edbc525ded1cf01f9a2b1b66000]]), (0, []), (0, []),
    (0, []), (2, [[-0x1120f2c5073128c1d141920ffb78959c35b85c187641b1e1d39f85fefa46011b8000]]), (0,
    []), (1, [[0x206c5f45e3ac470712cb68f221e46916bd3c860059851f8146c0cf8e036a4ab09f],
    [0x341ed0083e433d5d605d1ad09ace7d45843822d5b1ae6eb48f5e294faae3d9880]]), (0, []), (1,
    [[0x781a8502dcb61afa749a60856777353e55dde7dd1130638f87d7a3d91cf1f74c88],
    [0x4699b08335e4b7ec5ca85a32cfab655456c9986fb2b261d9d6072b233a75de2200]]), (0, []), (0, []),
    (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])], []⟩

/-- The data of all blocks of the leg. -/
def zeroEnds : List EndData := [zeroEnd0, zeroEnd1]

end

end QED.FourLoop.LoopA.NumA.Row
