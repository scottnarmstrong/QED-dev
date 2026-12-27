/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 287

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6273 : RowSum cellPiece66 8580 8613 0x20fffffffffffffffffffffcddf78
    0x21000000000000000000000699607 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1285 62)
    (hints := (join 320
        [0x7a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a,
        0x800007e0007c0007b0007b0007b0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a, 0x85]))
        (by decide +kernel)

theorem rowBound6274 : RowSum cellPiece66 8613 8646 0x20fffffffffffffffffffffd58aca
    0x21000000000000000000000714159 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 704 41)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x3400032000300002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e, 0x39]))
        (by decide +kernel)

theorem rowBound6275 : RowSum cellPiece66 8646 8679 0x20fffffffffffffffffffffce0ed6
    0x2100000000000000000000069c565 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1285 62)
    (hints := (join 320
        [0x7a000790007900079000790007900079000790007900079000790007900079000790007900079,
        0x800007d0007c0007b0007b0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a, 0x84]))
        (by decide +kernel)

theorem rowBound6276 : RowSum cellPiece66 8679 8712 0x20fffffffffffffffffffffd5aac5
    0x21000000000000000000000716154 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 728 42)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x340003200031000300002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e, 0x39]))
        (by decide +kernel)

theorem rowBound6277 : RowSum cellPiece66 8712 8745 0x20fffffffffffffffffffffce3dca
    0x2100000000000000000000069f459 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1308 63)
    (hints := (join 320
        [0x79000790007900079000790007900079000790007900079000790007900079000790007900079,
        0x7f0007d0007b0007b0007a0007a0007a000790007900079000790007900079000790007900079, 0x84]))
        (by decide +kernel)

theorem rowBound6278 : RowSum cellPiece66 8745 8778 0x20fffffffffffffffffffffd5ca03
    0x21000000000000000000000718092 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 42)
    (hints := (join 320
        [0x2f0002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x3500033000310003000030000300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f, 0x3a]))
        (by decide +kernel)

theorem rowBound6279 : RowSum cellPiece66 8778 8811 0x20fffffffffffffffffffffce6c5b
    0x210000000000000000000006a22ea :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1308 63)
    (hints := (join 320
        [0x79000790007800078000780007800078000780007800078000780007800078000780007800078,
        0x7f0007c0007b0007a0007a0007900079000790007900079000790007900079000790007900079, 0x83]))
        (by decide +kernel)

theorem rowBound6280 : RowSum cellPiece66 8811 8844 0x20fffffffffffffffffffffd5e885
    0x21000000000000000000000719f14 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 42)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x350003300032000310003000030000300002f0002f0002f0002f0002f0002f0002f0002f0002f, 0x3a]))
        (by decide +kernel)

theorem rowBound6281 : RowSum cellPiece66 8844 8877 0x20fffffffffffffffffffffce9a8c
    0x210000000000000000000006a511b :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1307 63)
    (hints := (join 320
        [0x78000780007800078000780007800078000780007800078000780007800078000780007800078,
        0x7e0007c0007b0007a000790007900079000780007800078000780007800078000780007800078, 0x83]))
        (by decide +kernel)

theorem rowBound6282 : RowSum cellPiece66 8877 8910 0x20fffffffffffffffffffffd6064c
    0x2100000000000000000000071bcdb :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 730 42)
    (hints := (join 320
        [0x3000030000300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x36000340003200031000310003000030000300003000030000300003000030000300003000030, 0x3b]))
        (by decide +kernel)

theorem rowBound6283 : RowSum cellPiece66 8910 8943 0x20fffffffffffffffffffffcec861
    0x210000000000000000000006a7ef0 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1282 62)
    (hints := (join 320
        [0x78000780007800077000770007700077000770007700077000770007700077000770007700077,
        0x7e0007c0007a00079000790007800078000780007800078000780007800078000780007800078, 0x83]))
        (by decide +kernel)

theorem rowBound6284 : RowSum cellPiece66 8943 8976 0x20fffffffffffffffffffffd62358
    0x2100000000000000000000071d9e7 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 731 42)
    (hints := (join 320
        [0x30000300003000030000300003000030000300003000030000300003000030000300003000030,
        0x36000340003300032000310003100031000300003000030000300003000030000300003000030, 0x3b]))
        (by decide +kernel)

theorem rowBound6285 : RowSum cellPiece66 8976 9009 0x20fffffffffffffffffffffcef5de
    0x210000000000000000000006aac6d :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1281 62)
    (hints := (join 320
        [0x77000770007700077000770007700077000770007700077000770007700077000770007700077,
        0x7d0007b0007a00079000780007800078000770007700077000770007700077000770007700077, 0x82]))
        (by decide +kernel)

theorem rowBound6286 : RowSum cellPiece66 9009 9042 0x20fffffffffffffffffffffd63fa8
    0x2100000000000000000000071f637 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 731 42)
    (hints := (join 320
        [0x31000310003000030000300003000030000300003000030000300003000030000300003000030,
        0x37000350003300032000320003100031000310003100031000310003100031000310003100031, 0x3c]))
        (by decide +kernel)

theorem rowBound6287 : RowSum cellPiece66 9042 9075 0x20fffffffffffffffffffffcf2304
    0x210000000000000000000006ad993 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1233 60)
    (hints := (join 320
        [0x77000770007700076000760007600076000760007600076000760007600076000760007600076,
        0x7d0007b0007900078000780007700077000770007700077000770007700077000770007700077, 0x82]))
        (by decide +kernel)

theorem rowBound6288 : RowSum cellPiece66 9075 9108 0x20fffffffffffffffffffffd65b3e
    0x210000000000000000000007211cd :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 732 42)
    (hints := (join 320
        [0x31000310003100031000310003100031000310003100031000310003100031000310003100031,
        0x37000350003400033000320003200032000310003100031000310003100031000310003100031, 0x3c]))
        (by decide +kernel)

theorem rowBound6289 : RowSum cellPiece66 9108 9141 0x20fffffffffffffffffffffcf4fd5
    0x210000000000000000000006b0664 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1232 60)
    (hints := (join 320
        [0x76000760007600076000760007600076000760007600076000760007600076000760007600076,
        0x7c0007a0007900078000770007700077000760007600076000760007600076000760007600076, 0x81]))
        (by decide +kernel)

theorem rowBound6290 : RowSum cellPiece66 9141 9174 0x20fffffffffffffffffffffd6761a
    0x21000000000000000000000722ca9 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 733 42)
    (hints := (join 320
        [0x32000320003100031000310003100031000310003100031000310003100031000310003100031,
        0x38000350003400033000330003200032000320003200032000320003200032000320003200032, 0x3c]))
        (by decide +kernel)

theorem rowBound6291 : RowSum cellPiece66 9174 9207 0x20fffffffffffffffffffffcf7c52
    0x210000000000000000000006b32e1 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1231 60)
    (hints := (join 320
        [0x76000760007600076000750007500075000750007500075000750007500075000750007500075,
        0x7c0007a0007800077000770007600076000760007600076000760007600076000760007600076, 0x81]))
        (by decide +kernel)

theorem rowBound6292 : RowSum cellPiece66 9207 9240 0x20fffffffffffffffffffffd6903b
    0x210000000000000000000007246ca :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 734 42)
    (hints := (join 320
        [0x32000320003200032000320003200032000320003200032000320003200032000320003200032,
        0x38000360003400034000330003300033000320003200032000320003200032000320003200032, 0x3d]))
        (by decide +kernel)

theorem fileBound287 : RowSum cellPiece66 8580 9240 0x293ffffffffffffffffffffc6f935f
    0x29400000000000000000000899d68b :=
  ((((rowBound6273.join rowBound6274).join (rowBound6275.join (rowBound6276.join
      rowBound6277))).join ((rowBound6278.join rowBound6279).join (rowBound6280.join
      (rowBound6281.join rowBound6282)))).join (((rowBound6283.join rowBound6284).join
      (rowBound6285.join (rowBound6286.join rowBound6287))).join ((rowBound6288.join
      rowBound6289).join (rowBound6290.join (rowBound6291.join rowBound6292))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
