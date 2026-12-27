/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 41, part 102

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2647 : RowSum cellPiece41 537 559 0x1600000011368b8cafca8242dc9fd
    0x1600000011368b8cafca824cd7e7c :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 646 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000270002700027])) (by decide +kernel)

theorem rowBound2648 : RowSum cellPiece41 559 580 0x15000000000eb818bdd0c7b822f8e
    0x15000000000eb818bdd0c7c1aa1a9 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 662 28)
    (hints := (join 320
        [0x35000350003500035000350003400034000340003400034000340003400034000340003400034,
        0x3500035000350003500035])) (by decide +kernel)

theorem rowBound2649 : RowSum cellPiece41 580 602 0x16000000000841356115026e50688
    0x1600000000084135611502784bb07 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 713 30)
    (hints := (join 320 [0x0,
        0x35000350003500035000350003500035000350003500035000350000000000000000000000000,
        0x410003c0003a0003800037000360003600036000360003500035])) (by decide +kernel)

theorem rowBound2650 : RowSum cellPiece41 602 623 0x15000000240d0096df3355aa66da2
    0x15000000240d0096df3355b3edfbd :=
  rowCheck_sound constants112_valid (E := rowFormat 176 394 595 27)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2700027000270002700026])) (by decide +kernel)

theorem rowBound2651 : RowSum cellPiece41 623 645 0x16000000133a046935f604a811390
    0x16000000133a046935f604b20c80f :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 646 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000270002700027])) (by decide +kernel)

theorem rowBound2652 : RowSum cellPiece41 645 666 0x15000000001cd83ef5deaa52891f9
    0x15000000001cd83ef5deaa5c10414 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 660 28)
    (hints := (join 320
        [0x33000330003300033000330003300033000330003300033000330003300033000330003300033,
        0x3400034000340003400033])) (by decide +kernel)

theorem rowBound2653 : RowSum cellPiece41 666 688 0x160000000010296c87f26d147312b
    0x160000000010296c87f26d1e6e5aa :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 711 30)
    (hints := (join 320 [0x0,
        0x34000340003400034000340003400034000340003400034000340000000000000000000000000,
        0x400003b000390003700036000350003500035000340003400034])) (by decide +kernel)

theorem rowBound2654 : RowSum cellPiece41 688 709 0x15000000276c2d168bc9a9a2b0024
    0x15000000276c2d168bc9a9ac3723f :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x27000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2655 : RowSum cellPiece41 709 731 0x160000001508c5a4828efb0d12a62
    0x160000001508c5a4828efb170dee1 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000270002700027])) (by decide +kernel)

theorem rowBound2656 : RowSum cellPiece41 731 752 0x150000000033d993aef1f9efbf1a8
    0x150000000033d993aef1f9f9463c3 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 659 28)
    (hints := (join 320
        [0x32000320003200032000320003200032000320003200032000320003200032000320003200032,
        0x3300033000330003200032])) (by decide +kernel)

theorem rowBound2657 : RowSum cellPiece41 752 774 0x16000000001d05aab2dad9bafc38e
    0x16000000001d05aab2dad9c4f780d :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 710 30)
    (hints := (join 320 [0x0,
        0x33000330003300033000330003300033000330003300033000330000000000000000000000000,
        0x3f0003a000380003600035000340003400034000330003300033])) (by decide +kernel)

theorem rowBound2658 : RowSum cellPiece41 774 795 0x150000002a5f41517400efb98e9ef
    0x150000002a5f41517400efc315c0a :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x27000270002700026000260002600026000260002600026000260002600026000260002600026,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2659 : RowSum cellPiece41 795 817 0x16000000169e8f7646ee966365464
    0x16000000169e8f7646ee966d608e3 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000280002700027])) (by decide +kernel)

theorem rowBound2660 : RowSum cellPiece41 817 838 0x1500000000570f1f16661cdd31932
    0x1500000000570f1f16661ce6b8b4d :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 658 28)
    (hints := (join 320
        [0x31000310003100031000310003100031000310003100031000310003100031000310003100031,
        0x3200032000320003200032])) (by decide +kernel)

theorem rowBound2661 : RowSum cellPiece41 838 860 0x160000000030ace9cb7000a78affd
    0x160000000030ace9cb7000b18647c :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 661 28)
    (hints := (join 320 [0x0,
        0x32000320003200032000320003200032000320003200032000320000000000000000000000000,
        0x3e00039000370003500034000330003300033000320003200032])) (by decide +kernel)

theorem rowBound2662 : RowSum cellPiece41 860 881 0x150000002cdfe4e2c1fb2c9e1568b
    0x150000002cdfe4e2c1fb2ca79c8a6 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x27000270002700027000270002700027000260002600026000260002600026000260002600026,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2663 : RowSum cellPiece41 881 903 0x1600000017f7f9f2a60d79c5d2b63
    0x1600000017f7f9f2a60d79cfcdfe2 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000280002700027])) (by decide +kernel)

theorem rowBound2664 : RowSum cellPiece41 903 924 0x15000000008a4daa91e26bb88c40d
    0x15000000008a4daa91e26bc213628 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 632 28)
    (hints := (join 320
        [0x31000310003100031000310003100031000310003100031000310003000030000300003000030,
        0x3100031000310003100031])) (by decide +kernel)

theorem rowBound2665 : RowSum cellPiece41 924 946 0x16000000004d3badb942fead27f52
    0x16000000004d3badb942feb7233d1 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 660 28)
    (hints := (join 320 [0x0,
        0x31000310003100031000310003100031000310003100031000310000000000000000000000000,
        0x3d00038000360003400033000320003200032000320003100031])) (by decide +kernel)

theorem rowBound2666 : RowSum cellPiece41 946 967 0x150000002ee977986edc23b063021
    0x150000002ee977986edc23b9ea23c :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2667 : RowSum cellPiece41 967 989 0x1600000019128183f3a49fd4e97ef
    0x1600000019128183f3a49fdee4c6e :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002b00029000280002800028000280002700027])) (by decide +kernel)

theorem rowBound2668 : RowSum cellPiece41 989 1010 0x1500000000d1d635020d3dd0b1a4d
    0x1500000000d1d635020d3dda38c68 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 631 28)
    (hints := (join 320
        [0x30000300003000030000300003000030000300003000030000300003000030000300003000030,
        0x3000030000300003000030])) (by decide +kernel)

theorem rowBound2669 : RowSum cellPiece41 1010 1032 0x160000000075074168c784e37de65
    0x160000000075074168c784ed792e4 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 659 28)
    (hints := (join 320 [0x0,
        0x30000300003000030000300003000030000300003000030000300000000000000000000000000,
        0x3c00037000350003400033000320003100031000310003100030])) (by decide +kernel)

theorem rowBound2670 : RowSum cellPiece41 1032 1053 0x1500000030792182153df36faf213
    0x1500000030792182153df3793642e :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2671 : RowSum cellPiece41 1053 1075 0x1600000019ec8fb4f46323f46cb24
    0x1600000019ec8fb4f46323fe67fa3 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002b00029000290002800028000280002800027])) (by decide +kernel)

theorem fileBound102 : RowSum cellPiece41 537 1075 0x21a000001a064da47f8ba888626eed
    0x21a000001a064da47f8ba897a3f2a4 :=
  ((((rowBound2647.join (rowBound2648.join rowBound2649)).join (rowBound2650.join (rowBound2651.join
      rowBound2652))).join ((rowBound2653.join (rowBound2654.join rowBound2655)).join
      (rowBound2656.join (rowBound2657.join rowBound2658)))).join (((rowBound2659.join
      (rowBound2660.join rowBound2661)).join (rowBound2662.join (rowBound2663.join
      rowBound2664))).join ((rowBound2665.join (rowBound2666.join rowBound2667)).join
      ((rowBound2668.join rowBound2669).join (rowBound2670.join rowBound2671))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
