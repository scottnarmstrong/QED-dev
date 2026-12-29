/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Host1.Program
public import QED.FourLoop.GroupV.OtherFive.Host1.Notes
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 1

`sum_termLabels`: **the terms on the host 1 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host1
noncomputable section

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0426) ::
  (1, note0382) ::
  (2, note0433) ::
  (3, note0419) ::
  (4, note0789) ::
  (5, note0812) ::
  (6, note0485) ::
  (7, note0438) ::
  (8, note0448) ::
  (9, note0384) ::
  (10, note0471) ::
  (11, note0422) ::
  (12, note0819) ::
  (13, note0815) ::
  (14, note0507) ::
  (15, note0439) ::
  (16, note0392) ::
  (17, note0421) ::
  (18, note0814) ::
  (19, note0445) ::
  (20, note0393) ::
  (21, note0423) ::
  (22, note0816) ::
  (23, note0511) ::
  ([(24, note205_0)] ++
  ([(25, note206_0)] ++
  ([(26, note208_0)] ++
  ([(27, note209_0)] ++
  ([(28, note210_0)] ++
  ([(29, note211_0)] ++
  ([(30, note212_0)] ++
  ([(31, note213_0)] ++
  ([(32, note214_0)] ++
  ([(33, note215_0)] ++
  ([(34, note216_0)] ++
  ([(35, note217_0)] ++
  ([(36, note221_0)] ++
  ([(37, note222_0), (38, note222_1), (39, note222_2), (40, note222_3), (41, note222_4)] ++
  ([(42, note224_0)] ++
  ([(43, note225_0), (44, note225_1), (45, note225_2), (46, note225_3)] ++
  ([(47, note226_0), (48, note226_1)] ++
  ([(49, note227_0)] ++
  ([(50, note228_0), (51, note228_1), (52, note228_2)] ++
  ([(53, note229_0), (54, note229_1), (55, note229_2)] ++
  ([(56, note230_0)] ++
  ([(57, note231_0), (58, note231_1)] ++
  ([(59, note232_0), (60, note232_1), (61, note232_2), (62, note232_3)] ++
  ([(63, note233_0)] ++
  ([(64, note235_0), (65, note235_1), (66, note235_2), (67, note235_3), (68, note235_4)] ++
  ([(69, note236_0)] ++
  ([(70, note237_0), (71, note237_1), (72, note237_2), (73, note237_3), (74, note237_4)] ++
  ([(75, note239_0)] ++
  ([(76, note240_0), (77, note240_1), (78, note240_2), (79, note240_3)] ++
  ([(80, note241_0), (81, note241_1)] ++
  ([(82, note242_0)] ++
  ([(83, note243_0), (84, note243_1), (85, note243_2)] ++
  ([(86, note244_0), (87, note244_1), (88, note244_2)] ++
  ([(89, note245_0)] ++
  ([(90, note246_0), (91, note246_1)] ++
  ([(92, note247_0), (93, note247_1), (94, note247_2), (95, note247_3)] ++
  ([(96, note248_0)] ++
  ([(97, note250_0), (98, note250_1), (99, note250_2), (100, note250_3), (101, note250_4)] ++
      []))))))))))))))))))))))))))))))))))))))
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 102).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 18 157206 places targetChunks1 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (102 :: List.range 102) sum.parts 103
    (sources ++ [(102, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_group group205_ok <|
  ok_group group206_ok <|
  ok_group group208_ok <|
  ok_group group209_ok <|
  ok_group group210_ok <|
  ok_group group211_ok <|
  ok_group group212_ok <|
  ok_group group213_ok <|
  ok_group group214_ok <|
  ok_group group215_ok <|
  ok_group group216_ok <|
  ok_group group217_ok <|
  ok_group group221_ok <|
  ok_group group222_ok <|
  ok_group group224_ok <|
  ok_group group225_ok <|
  ok_group group226_ok <|
  ok_group group227_ok <|
  ok_group group228_ok <|
  ok_group group229_ok <|
  ok_group group230_ok <|
  ok_group group231_ok <|
  ok_group group232_ok <|
  ok_group group233_ok <|
  ok_group group235_ok <|
  ok_group group236_ok <|
  ok_group group237_ok <|
  ok_group group239_ok <|
  ok_group group240_ok <|
  ok_group group241_ok <|
  ok_group group242_ok <|
  ok_group group243_ok <|
  ok_group group244_ok <|
  ok_group group245_ok <|
  ok_group group246_ok <|
  ok_group group247_ok <|
  ok_group group248_ok <|
  ok_group group250_ok <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 1) (hostDots 1) d small)) :=
  says_word (source0426 d) <|
  says_word (source0382 d) <|
  says_word (source0433 d) <|
  says_word (source0419 d) <|
  says_word (source0789 d) <|
  says_word (source0812 d) <|
  says_word (source0485 d) <|
  says_word (source0438 d) <|
  says_word (source0448 d) <|
  says_word (source0384 d) <|
  says_word (source0471 d) <|
  says_word (source0422 d) <|
  says_word (source0819 d) <|
  says_word (source0815 d) <|
  says_word (source0507 d) <|
  says_word (source0439 d) <|
  says_word (source0392 d) <|
  says_word (source0421 d) <|
  says_word (source0814 d) <|
  says_word (source0445 d) <|
  says_word (source0393 d) <|
  says_word (source0423 d) <|
  says_word (source0816 d) <|
  says_word (source0511 d) <|
  says_group (gs' := [(24, note205_0)]) (vs := [FactorRuns.line205_0])
    (by decide +kernel) (.cons (source205_0 d) <| .nil) <|
  says_group (gs' := [(25, note206_0)]) (vs := [FactorRuns.line206_0])
    (by decide +kernel) (.cons (source206_0 d) <| .nil) <|
  says_group (gs' := [(26, note208_0)]) (vs := [FactorRuns.line208_0])
    (by decide +kernel) (.cons (source208_0 d) <| .nil) <|
  says_group (gs' := [(27, note209_0)]) (vs := [FactorRuns.line209_0])
    (by decide +kernel) (.cons (source209_0 d) <| .nil) <|
  says_group (gs' := [(28, note210_0)]) (vs := [FactorRuns.line210_0])
    (by decide +kernel) (.cons (source210_0 d) <| .nil) <|
  says_group (gs' := [(29, note211_0)]) (vs := [FactorRuns.line211_0])
    (by decide +kernel) (.cons (source211_0 d) <| .nil) <|
  says_group (gs' := [(30, note212_0)]) (vs := [FactorRuns.line212_0])
    (by decide +kernel) (.cons (source212_0 d) <| .nil) <|
  says_group (gs' := [(31, note213_0)]) (vs := [FactorRuns.line213_0])
    (by decide +kernel) (.cons (source213_0 d) <| .nil) <|
  says_group (gs' := [(32, note214_0)]) (vs := [FactorRuns.line214_0])
    (by decide +kernel) (.cons (source214_0 d) <| .nil) <|
  says_group (gs' := [(33, note215_0)]) (vs := [FactorRuns.line215_0])
    (by decide +kernel) (.cons (source215_0 d) <| .nil) <|
  says_group (gs' := [(34, note216_0)]) (vs := [FactorRuns.line216_0])
    (by decide +kernel) (.cons (source216_0 d) <| .nil) <|
  says_group (gs' := [(35, note217_0)]) (vs := [FactorRuns.line217_0])
    (by decide +kernel) (.cons (source217_0 d) <| .nil) <|
  says_group (gs' := [(36, note221_0)]) (vs := [FactorRuns.line221_0])
    (by decide +kernel) (.cons (source221_0 d) <| .nil) <|
  says_group (gs' := [(37, note222_0), (38, note222_1), (39, note222_2), (40, note222_3), (41,
      note222_4)]) (vs := [FactorRuns.line222_0, FactorRuns.line222_1, FactorRuns.line222_2,
      FactorRuns.line222_3, FactorRuns.line222_4])
    (by decide +kernel) (.cons (source222_0 d) <| .cons (source222_1 d) <| .cons (source222_2 d) <|
        .cons (source222_3 d) <| .cons (source222_4 d) <| .nil) <|
  says_group (gs' := [(42, note224_0)]) (vs := [FactorRuns.line224_0])
    (by decide +kernel) (.cons (source224_0 d) <| .nil) <|
  says_group (gs' := [(43, note225_0), (44, note225_1), (45, note225_2), (46, note225_3)]) (vs :=
      [FactorRuns.line225_0, FactorRuns.line225_1, FactorRuns.line225_2, FactorRuns.line225_3])
    (by decide +kernel) (.cons (source225_0 d) <| .cons (source225_1 d) <| .cons (source225_2 d) <|
        .cons (source225_3 d) <| .nil) <|
  says_group (gs' := [(47, note226_0), (48, note226_1)]) (vs := [FactorRuns.line226_0,
      FactorRuns.line226_1])
    (by decide +kernel) (.cons (source226_0 d) <| .cons (source226_1 d) <| .nil) <|
  says_group (gs' := [(49, note227_0)]) (vs := [FactorRuns.line227_0])
    (by decide +kernel) (.cons (source227_0 d) <| .nil) <|
  says_group (gs' := [(50, note228_0), (51, note228_1), (52, note228_2)]) (vs :=
      [FactorRuns.line228_0, FactorRuns.line228_1, FactorRuns.line228_2])
    (by decide +kernel) (.cons (source228_0 d) <| .cons (source228_1 d) <| .cons (source228_2 d) <|
        .nil) <|
  says_group (gs' := [(53, note229_0), (54, note229_1), (55, note229_2)]) (vs :=
      [FactorRuns.line229_0, FactorRuns.line229_1, FactorRuns.line229_2])
    (by decide +kernel) (.cons (source229_0 d) <| .cons (source229_1 d) <| .cons (source229_2 d) <|
        .nil) <|
  says_group (gs' := [(56, note230_0)]) (vs := [FactorRuns.line230_0])
    (by decide +kernel) (.cons (source230_0 d) <| .nil) <|
  says_group (gs' := [(57, note231_0), (58, note231_1)]) (vs := [FactorRuns.line231_0,
      FactorRuns.line231_1])
    (by decide +kernel) (.cons (source231_0 d) <| .cons (source231_1 d) <| .nil) <|
  says_group (gs' := [(59, note232_0), (60, note232_1), (61, note232_2), (62, note232_3)]) (vs :=
      [FactorRuns.line232_0, FactorRuns.line232_1, FactorRuns.line232_2, FactorRuns.line232_3])
    (by decide +kernel) (.cons (source232_0 d) <| .cons (source232_1 d) <| .cons (source232_2 d) <|
        .cons (source232_3 d) <| .nil) <|
  says_group (gs' := [(63, note233_0)]) (vs := [FactorRuns.line233_0])
    (by decide +kernel) (.cons (source233_0 d) <| .nil) <|
  says_group (gs' := [(64, note235_0), (65, note235_1), (66, note235_2), (67, note235_3), (68,
      note235_4)]) (vs := [FactorRuns.line235_0, FactorRuns.line235_1, FactorRuns.line235_2,
      FactorRuns.line235_3, FactorRuns.line235_4])
    (by decide +kernel) (.cons (source235_0 d) <| .cons (source235_1 d) <| .cons (source235_2 d) <|
        .cons (source235_3 d) <| .cons (source235_4 d) <| .nil) <|
  says_group (gs' := [(69, note236_0)]) (vs := [FactorRuns.line236_0])
    (by decide +kernel) (.cons (source236_0 d) <| .nil) <|
  says_group (gs' := [(70, note237_0), (71, note237_1), (72, note237_2), (73, note237_3), (74,
      note237_4)]) (vs := [FactorRuns.line237_0, FactorRuns.line237_1, FactorRuns.line237_2,
      FactorRuns.line237_3, FactorRuns.line237_4])
    (by decide +kernel) (.cons (source237_0 d) <| .cons (source237_1 d) <| .cons (source237_2 d) <|
        .cons (source237_3 d) <| .cons (source237_4 d) <| .nil) <|
  says_group (gs' := [(75, note239_0)]) (vs := [FactorRuns.line239_0])
    (by decide +kernel) (.cons (source239_0 d) <| .nil) <|
  says_group (gs' := [(76, note240_0), (77, note240_1), (78, note240_2), (79, note240_3)]) (vs :=
      [FactorRuns.line240_0, FactorRuns.line240_1, FactorRuns.line240_2, FactorRuns.line240_3])
    (by decide +kernel) (.cons (source240_0 d) <| .cons (source240_1 d) <| .cons (source240_2 d) <|
        .cons (source240_3 d) <| .nil) <|
  says_group (gs' := [(80, note241_0), (81, note241_1)]) (vs := [FactorRuns.line241_0,
      FactorRuns.line241_1])
    (by decide +kernel) (.cons (source241_0 d) <| .cons (source241_1 d) <| .nil) <|
  says_group (gs' := [(82, note242_0)]) (vs := [FactorRuns.line242_0])
    (by decide +kernel) (.cons (source242_0 d) <| .nil) <|
  says_group (gs' := [(83, note243_0), (84, note243_1), (85, note243_2)]) (vs :=
      [FactorRuns.line243_0, FactorRuns.line243_1, FactorRuns.line243_2])
    (by decide +kernel) (.cons (source243_0 d) <| .cons (source243_1 d) <| .cons (source243_2 d) <|
        .nil) <|
  says_group (gs' := [(86, note244_0), (87, note244_1), (88, note244_2)]) (vs :=
      [FactorRuns.line244_0, FactorRuns.line244_1, FactorRuns.line244_2])
    (by decide +kernel) (.cons (source244_0 d) <| .cons (source244_1 d) <| .cons (source244_2 d) <|
        .nil) <|
  says_group (gs' := [(89, note245_0)]) (vs := [FactorRuns.line245_0])
    (by decide +kernel) (.cons (source245_0 d) <| .nil) <|
  says_group (gs' := [(90, note246_0), (91, note246_1)]) (vs := [FactorRuns.line246_0,
      FactorRuns.line246_1])
    (by decide +kernel) (.cons (source246_0 d) <| .cons (source246_1 d) <| .nil) <|
  says_group (gs' := [(92, note247_0), (93, note247_1), (94, note247_2), (95, note247_3)]) (vs :=
      [FactorRuns.line247_0, FactorRuns.line247_1, FactorRuns.line247_2, FactorRuns.line247_3])
    (by decide +kernel) (.cons (source247_0 d) <| .cons (source247_1 d) <| .cons (source247_2 d) <|
        .cons (source247_3 d) <| .nil) <|
  says_group (gs' := [(96, note248_0)]) (vs := [FactorRuns.line248_0])
    (by decide +kernel) (.cons (source248_0 d) <| .nil) <|
  says_group (gs' := [(97, note250_0), (98, note250_1), (99, note250_2), (100, note250_3), (101,
      note250_4)]) (vs := [FactorRuns.line250_0, FactorRuns.line250_1, FactorRuns.line250_2,
      FactorRuns.line250_3, FactorRuns.line250_4])
    (by decide +kernel) (.cons (source250_0 d) <| .cons (source250_1 d) <| .cons (source250_2 d) <|
        .cons (source250_3 d) <| .cons (source250_4 d) <| .nil) <| says_nil
/-- **The terms on the host 1 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 1).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 1 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 102) rfl rows_ok (e :=
      103) rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host1
