/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 318

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6866 : RowSum cellPiece68 12992 13024 0x1ffffffffffffffffffffffb49d2c
    0x200000000000000000000004b9bc7 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1107 56)
    (hints := (join 320
        [0x60000600006000060000600006000060000600006000060000600006000060000600006000060,
        0x6b000660006400063000620006100061000610006100061000610006100061000610006100060]))
        (by decide +kernel)

theorem rowBound6867 : RowSum cellPiece68 13024 13056 0x1ffffffffffffffffffffffb49e2d
    0x200000000000000000000004b9cc8 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 995 52)
    (hints := (join 320
        [0x54000540005400054000540005400054000540005400054000540005400054000540005400054,
        0x5f0005a0005800057000560005500055000550005500055000550005500055000550005500054]))
        (by decide +kernel)

theorem rowBound6868 : RowSum cellPiece68 13056 13088 0x1ffffffffffffffffffffffb49d3c
    0x200000000000000000000004b9bd7 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1106 56)
    (hints := (join 320
        [0x600006000060000600006000060000600005f0005f0005f0005f0005f0005f0005f0005f0005f,
        0x6b000660006400062000610006100061000600006000060000600006000060000600006000060]))
        (by decide +kernel)

theorem rowBound6869 : RowSum cellPiece68 13088 13120 0x1ffffffffffffffffffffffb49e25
    0x200000000000000000000004b9cc0 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 996 52)
    (hints := (join 320
        [0x55000550005500055000550005500055000550005500055000550005500055000550005500055,
        0x600005b0005900057000560005600056000550005500055000550005500055000550005500055]))
        (by decide +kernel)

theorem rowBound6870 : RowSum cellPiece68 13120 13152 0x1ffffffffffffffffffffffb49d4c
    0x200000000000000000000004b9be7 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1106 56)
    (hints := (join 320
        [0x5f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f,
        0x6a000650006300061000610006000060000600005f0005f0005f0005f0005f0005f0005f0005f]))
        (by decide +kernel)

theorem rowBound6871 : RowSum cellPiece68 13152 13184 0x1ffffffffffffffffffffffb49e1c
    0x200000000000000000000004b9cb7 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 997 52)
    (hints := (join 320
        [0x56000550005500055000550005500055000550005500055000550005500055000550005500055,
        0x600005c0005900058000570005700056000560005600056000560005600056000560005600056]))
        (by decide +kernel)

theorem rowBound6872 : RowSum cellPiece68 13184 13216 0x1ffffffffffffffffffffffb49d5b
    0x200000000000000000000004b9bf6 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1081 55)
    (hints := (join 320
        [0x5f0005f0005f0005f0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e,
        0x6900065000620006100060000600005f0005f0005f0005f0005f0005f0005f0005f0005f0005f]))
        (by decide +kernel)

theorem rowBound6873 : RowSum cellPiece68 13216 13248 0x1ffffffffffffffffffffffb49e13
    0x200000000000000000000004b9cae :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 997 52)
    (hints := (join 320
        [0x56000560005600056000560005600056000560005600056000560005600056000560005600056,
        0x610005c0005a00058000570005700057000570005600056000560005600056000560005600056]))
        (by decide +kernel)

theorem rowBound6874 : RowSum cellPiece68 13248 13280 0x1ffffffffffffffffffffffb49d6b
    0x200000000000000000000004b9c06 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1080 55)
    (hints := (join 320
        [0x5e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e,
        0x690006400062000600005f0005f0005f0005f0005e0005e0005e0005e0005e0005e0005e0005e]))
        (by decide +kernel)

theorem rowBound6875 : RowSum cellPiece68 13280 13312 0x1ffffffffffffffffffffffb49e0a
    0x200000000000000000000004b9ca5 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1046 54)
    (hints := (join 320
        [0x57000570005700057000560005600056000560005600056000560005600056000560005600056,
        0x610005d0005a00059000580005800057000570005700057000570005700057000570005700057]))
        (by decide +kernel)

theorem rowBound6876 : RowSum cellPiece68 13312 13344 0x1ffffffffffffffffffffffb49d79
    0x200000000000000000000004b9c14 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1079 55)
    (hints := (join 320
        [0x5e0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d,
        0x680006400061000600005f0005f0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e]))
        (by decide +kernel)

theorem rowBound6877 : RowSum cellPiece68 13344 13376 0x1ffffffffffffffffffffffb49e00
    0x200000000000000000000004b9c9b :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1071 55)
    (hints := (join 320
        [0x57000570005700057000570005700057000570005700057000570005700057000570005700057,
        0x620005d0005b0005a000590005800058000580005700057000570005700057000570005700057]))
        (by decide +kernel)

theorem rowBound6878 : RowSum cellPiece68 13376 13408 0x1ffffffffffffffffffffffb49d87
    0x200000000000000000000004b9c22 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1078 55)
    (hints := (join 320
        [0x5d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d,
        0x6800063000610005f0005e0005e0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d]))
        (by decide +kernel)

theorem rowBound6879 : RowSum cellPiece68 13408 13440 0x1ffffffffffffffffffffffb49df6
    0x200000000000000000000004b9c91 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1071 55)
    (hints := (join 320
        [0x58000580005800058000580005800058000570005700057000570005700057000570005700057,
        0x630005e0005c0005a000590005900059000580005800058000580005800058000580005800058]))
        (by decide +kernel)

theorem rowBound6880 : RowSum cellPiece68 13440 13472 0x1ffffffffffffffffffffffb49d95
    0x200000000000000000000004b9c30 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1078 55)
    (hints := (join 320
        [0x5c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c,
        0x6700062000600005f0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005c]))
        (by decide +kernel)

theorem rowBound6881 : RowSum cellPiece68 13472 13504 0x1ffffffffffffffffffffffb49deb
    0x200000000000000000000004b9c86 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1072 55)
    (hints := (join 320
        [0x58000580005800058000580005800058000580005800058000580005800058000580005800058,
        0x630005e0005c0005b0005a0005900059000590005900059000590005900059000590005900058]))
        (by decide +kernel)

theorem rowBound6882 : RowSum cellPiece68 13504 13536 0x1ffffffffffffffffffffffb49da3
    0x200000000000000000000004b9c3e :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1077 55)
    (hints := (join 320
        [0x5c0005c0005c0005c0005c0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b0005b,
        0x6700062000600005e0005d0005d0005d0005c0005c0005c0005c0005c0005c0005c0005c0005c]))
        (by decide +kernel)

theorem rowBound6883 : RowSum cellPiece68 13536 13568 0x1ffffffffffffffffffffffb49de0
    0x200000000000000000000004b9c7b :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1049 54)
    (hints := (join 320
        [0x59000590005900059000590005900059000590005900059000590005900059000590005900059,
        0x640005f0005d0005b0005a0005a0005a000590005900059000590005900059000590005900059]))
        (by decide +kernel)

theorem rowBound6884 : RowSum cellPiece68 13568 13600 0x1ffffffffffffffffffffffb49db0
    0x200000000000000000000004b9c4b :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1052 54)
    (hints := (join 320
        [0x5b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b,
        0x66000610005f0005e0005d0005c0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b]))
        (by decide +kernel)

theorem rowBound6885 : RowSum cellPiece68 13600 13632 0x1ffffffffffffffffffffffb49dd5
    0x200000000000000000000004b9c70 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1050 54)
    (hints := (join 320
        [0x5a000590005900059000590005900059000590005900059000590005900059000590005900059,
        0x64000600005d0005c0005b0005b0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a]))
        (by decide +kernel)

theorem rowBound6886 : RowSum cellPiece68 13632 13664 0x1ffffffffffffffffffffffb49dbc
    0x200000000000000000000004b9c57 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1052 54)
    (hints := (join 320
        [0x5b0005b0005b0005b0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a,
        0x65000610005e0005d0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b]))
        (by decide +kernel)

theorem fileBound318 : RowSum cellPiece68 12992 13664 0x29fffffffffffffffffffff9d0f03f
    0x2a000000000000000000000633d2f6 :=
  ((((rowBound6866.join rowBound6867).join (rowBound6868.join (rowBound6869.join
      rowBound6870))).join ((rowBound6871.join rowBound6872).join (rowBound6873.join
      (rowBound6874.join rowBound6875)))).join (((rowBound6876.join rowBound6877).join
      (rowBound6878.join (rowBound6879.join rowBound6880))).join ((rowBound6881.join
      (rowBound6882.join rowBound6883)).join (rowBound6884.join (rowBound6885.join
      rowBound6886))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
