/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 3, part 15

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound342 : RowSum cellPiece3 0 44 0x2bfffffffffffffffffffff943506
    0x2c0000000000000000000006bcf4f :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x1c120240e01c120240e018130240e018130240e01c130280e01c130280e0201302c0e020140300e,
        0x1c1001c0f01c1001c0f01c1001c0f01c1101c0f01c1101c0f01c1101c0f01c1101c0f018120240e,
        0x1c0f01c0f0200f01c0f01c1001c0f01c1001c0f01c1001c0f01c1001c0f])) (by decide +kernel)

theorem rowBound343 : RowSum cellPiece3 44 88 0x2bfffffffffffffffffffff9432dc
    0x2c0000000000000000000006bcd25 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2f0002e0002f0002e0002f0002e0002f0002e0002f0002e0002f0002e0002f0002e0002f0002e,
        0x2e0002e0002e0002e0002e0002e0002e0002e0002f0002e0002f0002e0002f0002e0002f0002e,
        0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e])) (by decide +kernel)

theorem rowBound344 : RowSum cellPiece3 88 132 0x2bfffffffffffffffffffff9437df
    0x2c0000000000000000000006bd228 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x141201c0e018120200e014130200e014130200e018130200e018130240e01c130240e01c1402c0e,
        0x18100180f018100180f018100180f014110180f018110180f018110180f018110180f0141201c0e,
        0x180f0180f0180f0180f014100180f018100180f018100180f018100180f])) (by decide +kernel)

theorem rowBound345 : RowSum cellPiece3 132 176 0x2bfffffffffffffffffffff9432dc
    0x2c0000000000000000000006bcd25 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x28000260002800026000280002600028000260002800026000280002600028000260002800026,
        0x27000270002700027000270002700027000270002700027000280002600028000260002800026,
        0x270002700027000270002700027000270002700027000270002700027])) (by decide +kernel)

theorem rowBound346 : RowSum cellPiece3 176 220 0x2bfffffffffffffffffffff943aa7
    0x2c0000000000000000000006bd4f0 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x141201c0e0141201c0e0101301c0e0141301c0e014130200e014130200e018130240e018140280e,
        0x14100140f014100140f018100140f014110140f014110140f014110180f014110180f010120180f,
        0x180f0180f0180f0140f014100140f014100140f014100140f014100140f])) (by decide +kernel)

theorem rowBound347 : RowSum cellPiece3 220 264 0x2bfffffffffffffffffffff9432dc
    0x2c0000000000000000000006bcd25 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x24000230002400023000240002300024000230002400022000240002200024000220002400022,
        0x23000230002300023000230002300023000230002400023000240002300024000230002400023,
        0x230002300023000230002300023000230002300023000230002300023])) (by decide +kernel)

theorem rowBound348 : RowSum cellPiece3 264 308 0x2bfffffffffffffffffffff943d53
    0x2c0000000000000000000006bd79c :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x10120180e0141201c0e0101301c0e0101301c0e0141301c0e014130200e018130200e018140280e,
        0x14100140f014100140f014100140f010110140f010110140f014110140f014110140f010120140f,
        0x140f0140f0140f0140f010100140f010100140f014100140f014100140f])) (by decide +kernel)

theorem rowBound349 : RowSum cellPiece3 308 352 0x2bfffffffffffffffffffff9432dc
    0x2c0000000000000000000006bcd25 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x21000200002100020000220002000022000200002200020000220002000022000200002200020,
        0x20000200002000020000210002000021000200002100020000210002000021000200002100020,
        0x200002000020000200002000020000200002000020000200002000020])) (by decide +kernel)

theorem rowBound350 : RowSum cellPiece3 352 396 0x2bfffffffffffffffffffff943fda
    0x2c0000000000000000000006bda23 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x10120180e010120180e00c130180e0101301c0e0101301c0e0141301c0e014130200e018140240e,
        0x10100140f014100140f014100140f010110140f010110140f010110140f010110140f010120140f,
        0x140f0140f0140f0140f010100140f010100140f010100140f010100140f])) (by decide +kernel)

theorem rowBound351 : RowSum cellPiece3 396 440 0x2bfffffffffffffffffffff9432dc
    0x2c0000000000000000000006bcd25 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1f0001e0001f0001e000200001e000200001e000200001e000200001e000200001e000200001e,
        0x1e0001e0001e0001e0001f0001e0001f0001e0001f0001e0001f0001e0001f0001e0001f0001e,
        0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e])) (by decide +kernel)

theorem rowBound352 : RowSum cellPiece3 440 484 0x2bfffffffffffffffffffff944233
    0x2c0000000000000000000006bdc7c :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x10120180e010120180e00c130180e010130180e0101301c0e0101301c0e014130200e014140240e,
        0x10100100f010100100f010100100f010110100f010110100f010110100f010110140f00c120140f,
        0x140f0100f0140f0100f010100100f010100100f010100100f010100100f])) (by decide +kernel)

theorem rowBound353 : RowSum cellPiece3 484 528 0x2bfffffffffffffffffffff9432dd
    0x2c0000000000000000000006bcd26 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1e0001c0001e0001c0001e0001c0001e0001c0001e0001c0001e0001c0001e0001c0001e0001c,
        0x1d0001c0001d0001c0001d0001c0001d0001c0001d0001c0001d0001c0001e0001c0001e0001c,
        0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d])) (by decide +kernel)

theorem rowBound354 : RowSum cellPiece3 528 572 0x2bfffffffffffffffffffff944457
    0x2c0000000000000000000006bdea0 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0xc120140f010120180e00c130180e00c130180e0101301c0e0101301c0e014130200e014140240e,
        0x10100100f010100100f010100100f00c110100f010110100f010110100f010110100f00c120100f,
        0x100f0100f0100f0100f00c100100f010100100f010100100f010100100f])) (by decide +kernel)

theorem rowBound355 : RowSum cellPiece3 572 616 0x2bfffffffffffffffffffff9432df
    0x2c0000000000000000000006bcd28 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1c0001b0001d0001b0001d0001b0001d0001b0001d0001b0001d0001b0001d0001b0001d0001b,
        0x1c0001b0001b0001b0001c0001b0001c0001b0001c0001b0001c0001b0001c0001b0001c0001b,
        0x1b0001b0001b0001b0001b0001b0001b0001b0001c0001b0001c0001b])) (by decide +kernel)

theorem rowBound356 : RowSum cellPiece3 616 660 0x2bfffffffffffffffffffff944640
    0x2c0000000000000000000006be089 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0xc120100f010120180e00c130180e00c130180e010130180e0101301c0e0141301c0e014140240e,
        0x10100100f010100100f010100100f00c110100f00c110100f010110100f010110100f00c120100f,
        0x100f0100f0100f0100f00c100100f00c100100f010100100f010100100f])) (by decide +kernel)

theorem rowBound357 : RowSum cellPiece3 660 704 0x2bfffffffffffffffffffff9432e2
    0x2c0000000000000000000006bcd2b :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1b0001a0001b0001a0001b0001a0001c0001a0001c0001a0001c0001a0001c0001a0001c0001a,
        0x1a0001a0001a0001a0001b0001a0001b0001a0001b0001a0001b0001a0001b0001a0001b0001a,
        0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a])) (by decide +kernel)

theorem rowBound358 : RowSum cellPiece3 704 748 0x2bfffffffffffffffffffff9447e7
    0x2c0000000000000000000006be230 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0xc120100f00c120100f00c130180e00c130180e00c130180e0101301c0e0141301c0e014140200e,
        0x10100100f010100100f010100100f00c110100f00c110100f00c110100f010110100f00c120100f,
        0x100f0100f0100f0100f00c100100f00c100100f00c100100f00c100100f])) (by decide +kernel)

theorem fileBound15 : RowSum cellPiece3 0 748 0x2ebffffffffffffffffffff8d7d054
    0x2ec000000000000000000007290f2d :=
  ((((rowBound342.join rowBound343).join (rowBound344.join rowBound345)).join ((rowBound346.join
      rowBound347).join (rowBound348.join rowBound349))).join (((rowBound350.join rowBound351).join
      (rowBound352.join rowBound353)).join ((rowBound354.join rowBound355).join (rowBound356.join
      (rowBound357.join rowBound358))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
