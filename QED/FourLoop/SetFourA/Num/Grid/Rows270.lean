/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 64, part 270

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5956 : RowSum cellPiece64 12546 12580 0x2200000000000000000003bbb1dea
    0x2200000000000000000003c61b80b :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 933 48)
    (hints := (join 320
        [0x49000490004900049000490004900049000490004900049000490004900049000490004900049,
        0x4d0004c0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004900049,
        0x5400050])) (by decide +kernel)

theorem rowBound5957 : RowSum cellPiece64 12580 12614 0x2200000000000000000003a317e41
    0x2200000000000000000003ad81862 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 990 50)
    (hints := (join 320
        [0x51000510005100051000510005100051000510005000050000500005000050000500005000050,
        0x55000530005200052000520005100051000510005100051000510005100051000510005100051,
        0x5c00057])) (by decide +kernel)

theorem rowBound5958 : RowSum cellPiece64 12614 12648 0x2200000000000000000003ba5b66f
    0x2200000000000000000003c4c5090 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 933 48)
    (hints := (join 320
        [0x4a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x4e0004c0004b0004b0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x5500050])) (by decide +kernel)

theorem rowBound5959 : RowSum cellPiece64 12648 12682 0x2200000000000000000003a541f6b
    0x2200000000000000000003afab98c :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 990 50)
    (hints := (join 320
        [0x50000500005000050000500005000050000500005000050000500005000050000500005000050,
        0x54000530005200051000510005100051000510005100051000510005100050000500005000050,
        0x5b00057])) (by decide +kernel)

theorem rowBound5960 : RowSum cellPiece64 12682 12716 0x2200000000000000000003b8f3f02
    0x2200000000000000000003c35d923 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 934 48)
    (hints := (join 320
        [0x4a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x4f0004d0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004a,
        0x5600051])) (by decide +kernel)

theorem rowBound5961 : RowSum cellPiece64 12716 12750 0x2200000000000000000003a75c80b
    0x2200000000000000000003b1c622c :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 989 50)
    (hints := (join 320
        [0x5000050000500005000050000500004f0004f0004f0004f0004f0004f0004f0004f0004f0004f,
        0x54000520005100051000510005000050000500005000050000500005000050000500005000050,
        0x5b00056])) (by decide +kernel)

theorem rowBound5962 : RowSum cellPiece64 12750 12784 0x2200000000000000000003b77b97c
    0x2200000000000000000003c1e539d :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 935 48)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x4f0004e0004d0004c0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x5600051])) (by decide +kernel)

theorem rowBound5963 : RowSum cellPiece64 12784 12818 0x2200000000000000000003a967614
    0x2200000000000000000003b3d1035 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 964 49)
    (hints := (join 320
        [0x4f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f,
        0x530005200051000500005000050000500004f0004f0004f0004f0004f0004f0004f0004f0004f,
        0x5a00056])) (by decide +kernel)

theorem rowBound5964 : RowSum cellPiece64 12818 12852 0x2200000000000000000003b5f27bb
    0x2200000000000000000003c05c1dc :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 935 48)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x500004e0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x5700052])) (by decide +kernel)

theorem rowBound5965 : RowSum cellPiece64 12852 12886 0x2200000000000000000003ab62781
    0x2200000000000000000003b5cc1a2 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 964 49)
    (hints := (join 320
        [0x4f0004f0004f0004f0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e,
        0x53000510005000050000500004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f,
        0x5a00055])) (by decide +kernel)

theorem rowBound5966 : RowSum cellPiece64 12886 12920 0x2200000000000000000003b458ba3
    0x2200000000000000000003bec25c4 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 960 49)
    (hints := (join 320
        [0x4c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x500004f0004e0004d0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x5700052])) (by decide +kernel)

theorem rowBound5967 : RowSum cellPiece64 12920 12954 0x2200000000000000000003ad4da4f
    0x2200000000000000000003b7b7470 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 963 49)
    (hints := (join 320
        [0x4e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e,
        0x5200051000500004f0004f0004f0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e,
        0x5900054])) (by decide +kernel)

theorem rowBound5968 : RowSum cellPiece64 12954 12988 0x2200000000000000000003b2ae71c
    0x2200000000000000000003bd1813d :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 961 49)
    (hints := (join 320
        [0x4d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x510004f0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x5800053])) (by decide +kernel)

theorem rowBound5969 : RowSum cellPiece64 12988 13022 0x2200000000000000000003af28c7e
    0x2200000000000000000003b99269f :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 962 49)
    (hints := (join 320
        [0x4e0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x52000500004f0004f0004f0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e,
        0x5900054])) (by decide +kernel)

theorem rowBound5970 : RowSum cellPiece64 13022 13056 0x2200000000000000000003b0f3c15
    0x2200000000000000000003bb5d636 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 961 49)
    (hints := (join 320
        [0x4d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x51000500004f0004e0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x5800053])) (by decide +kernel)

theorem fileBound270 : RowSum cellPiece64 12546 13056 0x1fe000000000000000000375560d7f
    0x1fe00000000000000000037f19156e :=
  (((rowBound5956.join (rowBound5957.join rowBound5958)).join ((rowBound5959.join rowBound5960).join
      (rowBound5961.join rowBound5962))).join (((rowBound5963.join rowBound5964).join
      (rowBound5965.join rowBound5966)).join ((rowBound5967.join rowBound5968).join
      (rowBound5969.join rowBound5970)))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
