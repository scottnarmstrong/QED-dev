/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Host2.Program
public import QED.FourLoop.GroupV.OtherFive.Host2.Notes
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 2

`sum_termLabels`: **the terms on the host 2 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host2
noncomputable section

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0427) ::
  (1, note0386) ::
  (2, note0430) ::
  (3, note0395) ::
  (4, note0553) ::
  (5, note0504) ::
  (6, note0559) ::
  (7, note0539) ::
  (8, note0449) ::
  (9, note0387) ::
  (10, note0459) ::
  (11, note0407) ::
  (12, note0579) ::
  (13, note0505) ::
  (14, note0607) ::
  (15, note0540) ::
  (16, note0394) ::
  (17, note0406) ::
  (18, note0575) ::
  (19, note0610) ::
  (20, note0396) ::
  (21, note0408) ::
  (22, note0583) ::
  (23, note0613) ::
  ([(24, note252_0)] ++
  ([(25, note253_0)] ++
  ([(26, note254_0)] ++
  ([(27, note255_0)] ++
  ([(28, note257_0)] ++
  ([(29, note258_0)] ++
  ([(30, note259_0)] ++
  ([(31, note260_0)] ++
  ([(32, note261_0)] ++
  ([(33, note262_0)] ++
  ([(34, note263_0)] ++
  ([(35, note264_0)] ++
  ([(36, note265_0)] ++
  ([(37, note266_0)] ++
  ([(38, note267_0)] ++
  ([(39, note268_0)] ++
  ([(40, note269_0)] ++
  ([(41, note270_0)] ++
  ([(42, note271_0)] ++
  ([(43, note272_0)] ++
  ([(44, note273_0)] ++
  ([(45, note274_0)] ++
  ([(46, note275_0)] ++
  ([(47, note276_0)] ++
  ([(48, note280_0)] ++
  ([(49, note281_0), (50, note281_1), (51, note281_2), (52, note281_3), (53, note281_4)] ++
  ([(54, note283_0)] ++
  ([(55, note284_0), (56, note284_1), (57, note284_2), (58, note284_3)] ++
  ([(59, note285_0), (60, note285_1)] ++
  ([(61, note286_0)] ++
  ([(62, note287_0), (63, note287_1), (64, note287_2)] ++
  ([(65, note288_0), (66, note288_1), (67, note288_2)] ++
  ([(68, note289_0)] ++
  ([(69, note290_0), (70, note290_1)] ++
  ([(71, note291_0), (72, note291_1), (73, note291_2), (74, note291_3)] ++
  ([(75, note292_0)] ++
  ([(76, note294_0), (77, note294_1), (78, note294_2), (79, note294_3), (80, note294_4)] ++
  ([(81, note295_0)] ++
  ([(82, note296_0), (83, note296_1), (84, note296_2), (85, note296_3), (86, note296_4)] ++
  ([(87, note298_0)] ++
  ([(88, note299_0), (89, note299_1), (90, note299_2), (91, note299_3)] ++
  ([(92, note300_0), (93, note300_1)] ++
  ([(94, note301_0)] ++
  ([(95, note302_0), (96, note302_1), (97, note302_2)] ++
  ([(98, note303_0), (99, note303_1), (100, note303_2)] ++
  ([(101, note304_0)] ++
  ([(102, note305_0), (103, note305_1)] ++
  ([(104, note306_0), (105, note306_1), (106, note306_2), (107, note306_3)] ++
  ([(108, note307_0)] ++
  ([(109, note309_0), (110, note309_1), (111, note309_2), (112, note309_3), (113, note309_4)] ++
  ([(114, note310_0)] ++
  ([(115, note311_0), (116, note311_1), (117, note311_2), (118, note311_3), (119, note311_4)] ++
  ([(120, note313_0)] ++
  ([(121, note314_0), (122, note314_1), (123, note314_2), (124, note314_3)] ++
  ([(125, note315_0), (126, note315_1)] ++
  ([(127, note316_0)] ++
  ([(128, note317_0), (129, note317_1), (130, note317_2)] ++
  ([(131, note318_0), (132, note318_1), (133, note318_2)] ++
  ([(134, note319_0)] ++
  ([(135, note320_0), (136, note320_1)] ++
  ([(137, note321_0), (138, note321_1), (139, note321_2), (140, note321_3)] ++
  ([(141, note322_0)] ++
  ([(142, note324_0), (143, note324_1), (144, note324_2), (145, note324_3), (146, note324_4)] ++
  ([(147, note325_0)] ++
  ([(148, note326_0), (149, note326_1), (150, note326_2), (151, note326_3), (152, note326_4)] ++
  ([(153, note328_0)] ++
  ([(154, note329_0), (155, note329_1), (156, note329_2), (157, note329_3)] ++
  ([(158, note330_0), (159, note330_1)] ++
  ([(160, note331_0)] ++
  ([(161, note332_0), (162, note332_1), (163, note332_2)] ++
  ([(164, note333_0), (165, note333_1), (166, note333_2)] ++
  ([(167, note334_0)] ++
  ([(168, note335_0), (169, note335_1)] ++
  ([(170, note336_0), (171, note336_1), (172, note336_2), (173, note336_3)] ++
  ([(174, note337_0)] ++
  ([(175, note339_0), (176, note339_1), (177, note339_2), (178, note339_3), (179, note339_4)] ++
      []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 180).all fun j => okReg 32768 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 122424 places targetChunks2 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (180 :: List.range 180) sum.parts 181
    (sources ++ [(180, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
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
  ok_group group252_ok <|
  ok_group group253_ok <|
  ok_group group254_ok <|
  ok_group group255_ok <|
  ok_group group257_ok <|
  ok_group group258_ok <|
  ok_group group259_ok <|
  ok_group group260_ok <|
  ok_group group261_ok <|
  ok_group group262_ok <|
  ok_group group263_ok <|
  ok_group group264_ok <|
  ok_group group265_ok <|
  ok_group group266_ok <|
  ok_group group267_ok <|
  ok_group group268_ok <|
  ok_group group269_ok <|
  ok_group group270_ok <|
  ok_group group271_ok <|
  ok_group group272_ok <|
  ok_group group273_ok <|
  ok_group group274_ok <|
  ok_group group275_ok <|
  ok_group group276_ok <|
  ok_group group280_ok <|
  ok_group group281_ok <|
  ok_group group283_ok <|
  ok_group group284_ok <|
  ok_group group285_ok <|
  ok_group group286_ok <|
  ok_group group287_ok <|
  ok_group group288_ok <|
  ok_group group289_ok <|
  ok_group group290_ok <|
  ok_group group291_ok <|
  ok_group group292_ok <|
  ok_group group294_ok <|
  ok_group group295_ok <|
  ok_group group296_ok <|
  ok_group group298_ok <|
  ok_group group299_ok <|
  ok_group group300_ok <|
  ok_group group301_ok <|
  ok_group group302_ok <|
  ok_group group303_ok <|
  ok_group group304_ok <|
  ok_group group305_ok <|
  ok_group group306_ok <|
  ok_group group307_ok <|
  ok_group group309_ok <|
  ok_group group310_ok <|
  ok_group group311_ok <|
  ok_group group313_ok <|
  ok_group group314_ok <|
  ok_group group315_ok <|
  ok_group group316_ok <|
  ok_group group317_ok <|
  ok_group group318_ok <|
  ok_group group319_ok <|
  ok_group group320_ok <|
  ok_group group321_ok <|
  ok_group group322_ok <|
  ok_group group324_ok <|
  ok_group group325_ok <|
  ok_group group326_ok <|
  ok_group group328_ok <|
  ok_group group329_ok <|
  ok_group group330_ok <|
  ok_group group331_ok <|
  ok_group group332_ok <|
  ok_group group333_ok <|
  ok_group group334_ok <|
  ok_group group335_ok <|
  ok_group group336_ok <|
  ok_group group337_ok <|
  ok_group group339_ok <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 2) (hostDots 2) d small)) :=
  says_word (source0427 d) <|
  says_word (source0386 d) <|
  says_word (source0430 d) <|
  says_word (source0395 d) <|
  says_word (source0553 d) <|
  says_word (source0504 d) <|
  says_word (source0559 d) <|
  says_word (source0539 d) <|
  says_word (source0449 d) <|
  says_word (source0387 d) <|
  says_word (source0459 d) <|
  says_word (source0407 d) <|
  says_word (source0579 d) <|
  says_word (source0505 d) <|
  says_word (source0607 d) <|
  says_word (source0540 d) <|
  says_word (source0394 d) <|
  says_word (source0406 d) <|
  says_word (source0575 d) <|
  says_word (source0610 d) <|
  says_word (source0396 d) <|
  says_word (source0408 d) <|
  says_word (source0583 d) <|
  says_word (source0613 d) <|
  says_group (gs' := [(24, note252_0)]) (vs := [FactorRuns.line252_0])
    (by decide +kernel) (.cons (source252_0 d) <| .nil) <|
  says_group (gs' := [(25, note253_0)]) (vs := [FactorRuns.line253_0])
    (by decide +kernel) (.cons (source253_0 d) <| .nil) <|
  says_group (gs' := [(26, note254_0)]) (vs := [FactorRuns.line254_0])
    (by decide +kernel) (.cons (source254_0 d) <| .nil) <|
  says_group (gs' := [(27, note255_0)]) (vs := [FactorRuns.line255_0])
    (by decide +kernel) (.cons (source255_0 d) <| .nil) <|
  says_group (gs' := [(28, note257_0)]) (vs := [FactorRuns.line257_0])
    (by decide +kernel) (.cons (source257_0 d) <| .nil) <|
  says_group (gs' := [(29, note258_0)]) (vs := [FactorRuns.line258_0])
    (by decide +kernel) (.cons (source258_0 d) <| .nil) <|
  says_group (gs' := [(30, note259_0)]) (vs := [FactorRuns.line259_0])
    (by decide +kernel) (.cons (source259_0 d) <| .nil) <|
  says_group (gs' := [(31, note260_0)]) (vs := [FactorRuns.line260_0])
    (by decide +kernel) (.cons (source260_0 d) <| .nil) <|
  says_group (gs' := [(32, note261_0)]) (vs := [FactorRuns.line261_0])
    (by decide +kernel) (.cons (source261_0 d) <| .nil) <|
  says_group (gs' := [(33, note262_0)]) (vs := [FactorRuns.line262_0])
    (by decide +kernel) (.cons (source262_0 d) <| .nil) <|
  says_group (gs' := [(34, note263_0)]) (vs := [FactorRuns.line263_0])
    (by decide +kernel) (.cons (source263_0 d) <| .nil) <|
  says_group (gs' := [(35, note264_0)]) (vs := [FactorRuns.line264_0])
    (by decide +kernel) (.cons (source264_0 d) <| .nil) <|
  says_group (gs' := [(36, note265_0)]) (vs := [FactorRuns.line265_0])
    (by decide +kernel) (.cons (source265_0 d) <| .nil) <|
  says_group (gs' := [(37, note266_0)]) (vs := [FactorRuns.line266_0])
    (by decide +kernel) (.cons (source266_0 d) <| .nil) <|
  says_group (gs' := [(38, note267_0)]) (vs := [FactorRuns.line267_0])
    (by decide +kernel) (.cons (source267_0 d) <| .nil) <|
  says_group (gs' := [(39, note268_0)]) (vs := [FactorRuns.line268_0])
    (by decide +kernel) (.cons (source268_0 d) <| .nil) <|
  says_group (gs' := [(40, note269_0)]) (vs := [FactorRuns.line269_0])
    (by decide +kernel) (.cons (source269_0 d) <| .nil) <|
  says_group (gs' := [(41, note270_0)]) (vs := [FactorRuns.line270_0])
    (by decide +kernel) (.cons (source270_0 d) <| .nil) <|
  says_group (gs' := [(42, note271_0)]) (vs := [FactorRuns.line271_0])
    (by decide +kernel) (.cons (source271_0 d) <| .nil) <|
  says_group (gs' := [(43, note272_0)]) (vs := [FactorRuns.line272_0])
    (by decide +kernel) (.cons (source272_0 d) <| .nil) <|
  says_group (gs' := [(44, note273_0)]) (vs := [FactorRuns.line273_0])
    (by decide +kernel) (.cons (source273_0 d) <| .nil) <|
  says_group (gs' := [(45, note274_0)]) (vs := [FactorRuns.line274_0])
    (by decide +kernel) (.cons (source274_0 d) <| .nil) <|
  says_group (gs' := [(46, note275_0)]) (vs := [FactorRuns.line275_0])
    (by decide +kernel) (.cons (source275_0 d) <| .nil) <|
  says_group (gs' := [(47, note276_0)]) (vs := [FactorRuns.line276_0])
    (by decide +kernel) (.cons (source276_0 d) <| .nil) <|
  says_group (gs' := [(48, note280_0)]) (vs := [FactorRuns.line280_0])
    (by decide +kernel) (.cons (source280_0 d) <| .nil) <|
  says_group (gs' := [(49, note281_0), (50, note281_1), (51, note281_2), (52, note281_3), (53,
      note281_4)]) (vs := [FactorRuns.line281_0, FactorRuns.line281_1, FactorRuns.line281_2,
      FactorRuns.line281_3, FactorRuns.line281_4])
    (by decide +kernel) (.cons (source281_0 d) <| .cons (source281_1 d) <| .cons (source281_2 d) <|
        .cons (source281_3 d) <| .cons (source281_4 d) <| .nil) <|
  says_group (gs' := [(54, note283_0)]) (vs := [FactorRuns.line283_0])
    (by decide +kernel) (.cons (source283_0 d) <| .nil) <|
  says_group (gs' := [(55, note284_0), (56, note284_1), (57, note284_2), (58, note284_3)]) (vs :=
      [FactorRuns.line284_0, FactorRuns.line284_1, FactorRuns.line284_2, FactorRuns.line284_3])
    (by decide +kernel) (.cons (source284_0 d) <| .cons (source284_1 d) <| .cons (source284_2 d) <|
        .cons (source284_3 d) <| .nil) <|
  says_group (gs' := [(59, note285_0), (60, note285_1)]) (vs := [FactorRuns.line285_0,
      FactorRuns.line285_1])
    (by decide +kernel) (.cons (source285_0 d) <| .cons (source285_1 d) <| .nil) <|
  says_group (gs' := [(61, note286_0)]) (vs := [FactorRuns.line286_0])
    (by decide +kernel) (.cons (source286_0 d) <| .nil) <|
  says_group (gs' := [(62, note287_0), (63, note287_1), (64, note287_2)]) (vs :=
      [FactorRuns.line287_0, FactorRuns.line287_1, FactorRuns.line287_2])
    (by decide +kernel) (.cons (source287_0 d) <| .cons (source287_1 d) <| .cons (source287_2 d) <|
        .nil) <|
  says_group (gs' := [(65, note288_0), (66, note288_1), (67, note288_2)]) (vs :=
      [FactorRuns.line288_0, FactorRuns.line288_1, FactorRuns.line288_2])
    (by decide +kernel) (.cons (source288_0 d) <| .cons (source288_1 d) <| .cons (source288_2 d) <|
        .nil) <|
  says_group (gs' := [(68, note289_0)]) (vs := [FactorRuns.line289_0])
    (by decide +kernel) (.cons (source289_0 d) <| .nil) <|
  says_group (gs' := [(69, note290_0), (70, note290_1)]) (vs := [FactorRuns.line290_0,
      FactorRuns.line290_1])
    (by decide +kernel) (.cons (source290_0 d) <| .cons (source290_1 d) <| .nil) <|
  says_group (gs' := [(71, note291_0), (72, note291_1), (73, note291_2), (74, note291_3)]) (vs :=
      [FactorRuns.line291_0, FactorRuns.line291_1, FactorRuns.line291_2, FactorRuns.line291_3])
    (by decide +kernel) (.cons (source291_0 d) <| .cons (source291_1 d) <| .cons (source291_2 d) <|
        .cons (source291_3 d) <| .nil) <|
  says_group (gs' := [(75, note292_0)]) (vs := [FactorRuns.line292_0])
    (by decide +kernel) (.cons (source292_0 d) <| .nil) <|
  says_group (gs' := [(76, note294_0), (77, note294_1), (78, note294_2), (79, note294_3), (80,
      note294_4)]) (vs := [FactorRuns.line294_0, FactorRuns.line294_1, FactorRuns.line294_2,
      FactorRuns.line294_3, FactorRuns.line294_4])
    (by decide +kernel) (.cons (source294_0 d) <| .cons (source294_1 d) <| .cons (source294_2 d) <|
        .cons (source294_3 d) <| .cons (source294_4 d) <| .nil) <|
  says_group (gs' := [(81, note295_0)]) (vs := [FactorRuns.line295_0])
    (by decide +kernel) (.cons (source295_0 d) <| .nil) <|
  says_group (gs' := [(82, note296_0), (83, note296_1), (84, note296_2), (85, note296_3), (86,
      note296_4)]) (vs := [FactorRuns.line296_0, FactorRuns.line296_1, FactorRuns.line296_2,
      FactorRuns.line296_3, FactorRuns.line296_4])
    (by decide +kernel) (.cons (source296_0 d) <| .cons (source296_1 d) <| .cons (source296_2 d) <|
        .cons (source296_3 d) <| .cons (source296_4 d) <| .nil) <|
  says_group (gs' := [(87, note298_0)]) (vs := [FactorRuns.line298_0])
    (by decide +kernel) (.cons (source298_0 d) <| .nil) <|
  says_group (gs' := [(88, note299_0), (89, note299_1), (90, note299_2), (91, note299_3)]) (vs :=
      [FactorRuns.line299_0, FactorRuns.line299_1, FactorRuns.line299_2, FactorRuns.line299_3])
    (by decide +kernel) (.cons (source299_0 d) <| .cons (source299_1 d) <| .cons (source299_2 d) <|
        .cons (source299_3 d) <| .nil) <|
  says_group (gs' := [(92, note300_0), (93, note300_1)]) (vs := [FactorRuns.line300_0,
      FactorRuns.line300_1])
    (by decide +kernel) (.cons (source300_0 d) <| .cons (source300_1 d) <| .nil) <|
  says_group (gs' := [(94, note301_0)]) (vs := [FactorRuns.line301_0])
    (by decide +kernel) (.cons (source301_0 d) <| .nil) <|
  says_group (gs' := [(95, note302_0), (96, note302_1), (97, note302_2)]) (vs :=
      [FactorRuns.line302_0, FactorRuns.line302_1, FactorRuns.line302_2])
    (by decide +kernel) (.cons (source302_0 d) <| .cons (source302_1 d) <| .cons (source302_2 d) <|
        .nil) <|
  says_group (gs' := [(98, note303_0), (99, note303_1), (100, note303_2)]) (vs :=
      [FactorRuns.line303_0, FactorRuns.line303_1, FactorRuns.line303_2])
    (by decide +kernel) (.cons (source303_0 d) <| .cons (source303_1 d) <| .cons (source303_2 d) <|
        .nil) <|
  says_group (gs' := [(101, note304_0)]) (vs := [FactorRuns.line304_0])
    (by decide +kernel) (.cons (source304_0 d) <| .nil) <|
  says_group (gs' := [(102, note305_0), (103, note305_1)]) (vs := [FactorRuns.line305_0,
      FactorRuns.line305_1])
    (by decide +kernel) (.cons (source305_0 d) <| .cons (source305_1 d) <| .nil) <|
  says_group (gs' := [(104, note306_0), (105, note306_1), (106, note306_2), (107, note306_3)])
      (vs := [FactorRuns.line306_0, FactorRuns.line306_1, FactorRuns.line306_2,
      FactorRuns.line306_3])
    (by decide +kernel) (.cons (source306_0 d) <| .cons (source306_1 d) <| .cons (source306_2 d) <|
        .cons (source306_3 d) <| .nil) <|
  says_group (gs' := [(108, note307_0)]) (vs := [FactorRuns.line307_0])
    (by decide +kernel) (.cons (source307_0 d) <| .nil) <|
  says_group (gs' := [(109, note309_0), (110, note309_1), (111, note309_2), (112, note309_3), (113,
      note309_4)]) (vs := [FactorRuns.line309_0, FactorRuns.line309_1, FactorRuns.line309_2,
      FactorRuns.line309_3, FactorRuns.line309_4])
    (by decide +kernel) (.cons (source309_0 d) <| .cons (source309_1 d) <| .cons (source309_2 d) <|
        .cons (source309_3 d) <| .cons (source309_4 d) <| .nil) <|
  says_group (gs' := [(114, note310_0)]) (vs := [FactorRuns.line310_0])
    (by decide +kernel) (.cons (source310_0 d) <| .nil) <|
  says_group (gs' := [(115, note311_0), (116, note311_1), (117, note311_2), (118, note311_3), (119,
      note311_4)]) (vs := [FactorRuns.line311_0, FactorRuns.line311_1, FactorRuns.line311_2,
      FactorRuns.line311_3, FactorRuns.line311_4])
    (by decide +kernel) (.cons (source311_0 d) <| .cons (source311_1 d) <| .cons (source311_2 d) <|
        .cons (source311_3 d) <| .cons (source311_4 d) <| .nil) <|
  says_group (gs' := [(120, note313_0)]) (vs := [FactorRuns.line313_0])
    (by decide +kernel) (.cons (source313_0 d) <| .nil) <|
  says_group (gs' := [(121, note314_0), (122, note314_1), (123, note314_2), (124, note314_3)])
      (vs := [FactorRuns.line314_0, FactorRuns.line314_1, FactorRuns.line314_2,
      FactorRuns.line314_3])
    (by decide +kernel) (.cons (source314_0 d) <| .cons (source314_1 d) <| .cons (source314_2 d) <|
        .cons (source314_3 d) <| .nil) <|
  says_group (gs' := [(125, note315_0), (126, note315_1)]) (vs := [FactorRuns.line315_0,
      FactorRuns.line315_1])
    (by decide +kernel) (.cons (source315_0 d) <| .cons (source315_1 d) <| .nil) <|
  says_group (gs' := [(127, note316_0)]) (vs := [FactorRuns.line316_0])
    (by decide +kernel) (.cons (source316_0 d) <| .nil) <|
  says_group (gs' := [(128, note317_0), (129, note317_1), (130, note317_2)]) (vs :=
      [FactorRuns.line317_0, FactorRuns.line317_1, FactorRuns.line317_2])
    (by decide +kernel) (.cons (source317_0 d) <| .cons (source317_1 d) <| .cons (source317_2 d) <|
        .nil) <|
  says_group (gs' := [(131, note318_0), (132, note318_1), (133, note318_2)]) (vs :=
      [FactorRuns.line318_0, FactorRuns.line318_1, FactorRuns.line318_2])
    (by decide +kernel) (.cons (source318_0 d) <| .cons (source318_1 d) <| .cons (source318_2 d) <|
        .nil) <|
  says_group (gs' := [(134, note319_0)]) (vs := [FactorRuns.line319_0])
    (by decide +kernel) (.cons (source319_0 d) <| .nil) <|
  says_group (gs' := [(135, note320_0), (136, note320_1)]) (vs := [FactorRuns.line320_0,
      FactorRuns.line320_1])
    (by decide +kernel) (.cons (source320_0 d) <| .cons (source320_1 d) <| .nil) <|
  says_group (gs' := [(137, note321_0), (138, note321_1), (139, note321_2), (140, note321_3)])
      (vs := [FactorRuns.line321_0, FactorRuns.line321_1, FactorRuns.line321_2,
      FactorRuns.line321_3])
    (by decide +kernel) (.cons (source321_0 d) <| .cons (source321_1 d) <| .cons (source321_2 d) <|
        .cons (source321_3 d) <| .nil) <|
  says_group (gs' := [(141, note322_0)]) (vs := [FactorRuns.line322_0])
    (by decide +kernel) (.cons (source322_0 d) <| .nil) <|
  says_group (gs' := [(142, note324_0), (143, note324_1), (144, note324_2), (145, note324_3), (146,
      note324_4)]) (vs := [FactorRuns.line324_0, FactorRuns.line324_1, FactorRuns.line324_2,
      FactorRuns.line324_3, FactorRuns.line324_4])
    (by decide +kernel) (.cons (source324_0 d) <| .cons (source324_1 d) <| .cons (source324_2 d) <|
        .cons (source324_3 d) <| .cons (source324_4 d) <| .nil) <|
  says_group (gs' := [(147, note325_0)]) (vs := [FactorRuns.line325_0])
    (by decide +kernel) (.cons (source325_0 d) <| .nil) <|
  says_group (gs' := [(148, note326_0), (149, note326_1), (150, note326_2), (151, note326_3), (152,
      note326_4)]) (vs := [FactorRuns.line326_0, FactorRuns.line326_1, FactorRuns.line326_2,
      FactorRuns.line326_3, FactorRuns.line326_4])
    (by decide +kernel) (.cons (source326_0 d) <| .cons (source326_1 d) <| .cons (source326_2 d) <|
        .cons (source326_3 d) <| .cons (source326_4 d) <| .nil) <|
  says_group (gs' := [(153, note328_0)]) (vs := [FactorRuns.line328_0])
    (by decide +kernel) (.cons (source328_0 d) <| .nil) <|
  says_group (gs' := [(154, note329_0), (155, note329_1), (156, note329_2), (157, note329_3)])
      (vs := [FactorRuns.line329_0, FactorRuns.line329_1, FactorRuns.line329_2,
      FactorRuns.line329_3])
    (by decide +kernel) (.cons (source329_0 d) <| .cons (source329_1 d) <| .cons (source329_2 d) <|
        .cons (source329_3 d) <| .nil) <|
  says_group (gs' := [(158, note330_0), (159, note330_1)]) (vs := [FactorRuns.line330_0,
      FactorRuns.line330_1])
    (by decide +kernel) (.cons (source330_0 d) <| .cons (source330_1 d) <| .nil) <|
  says_group (gs' := [(160, note331_0)]) (vs := [FactorRuns.line331_0])
    (by decide +kernel) (.cons (source331_0 d) <| .nil) <|
  says_group (gs' := [(161, note332_0), (162, note332_1), (163, note332_2)]) (vs :=
      [FactorRuns.line332_0, FactorRuns.line332_1, FactorRuns.line332_2])
    (by decide +kernel) (.cons (source332_0 d) <| .cons (source332_1 d) <| .cons (source332_2 d) <|
        .nil) <|
  says_group (gs' := [(164, note333_0), (165, note333_1), (166, note333_2)]) (vs :=
      [FactorRuns.line333_0, FactorRuns.line333_1, FactorRuns.line333_2])
    (by decide +kernel) (.cons (source333_0 d) <| .cons (source333_1 d) <| .cons (source333_2 d) <|
        .nil) <|
  says_group (gs' := [(167, note334_0)]) (vs := [FactorRuns.line334_0])
    (by decide +kernel) (.cons (source334_0 d) <| .nil) <|
  says_group (gs' := [(168, note335_0), (169, note335_1)]) (vs := [FactorRuns.line335_0,
      FactorRuns.line335_1])
    (by decide +kernel) (.cons (source335_0 d) <| .cons (source335_1 d) <| .nil) <|
  says_group (gs' := [(170, note336_0), (171, note336_1), (172, note336_2), (173, note336_3)])
      (vs := [FactorRuns.line336_0, FactorRuns.line336_1, FactorRuns.line336_2,
      FactorRuns.line336_3])
    (by decide +kernel) (.cons (source336_0 d) <| .cons (source336_1 d) <| .cons (source336_2 d) <|
        .cons (source336_3 d) <| .nil) <|
  says_group (gs' := [(174, note337_0)]) (vs := [FactorRuns.line337_0])
    (by decide +kernel) (.cons (source337_0 d) <| .nil) <|
  says_group (gs' := [(175, note339_0), (176, note339_1), (177, note339_2), (178, note339_3), (179,
      note339_4)]) (vs := [FactorRuns.line339_0, FactorRuns.line339_1, FactorRuns.line339_2,
      FactorRuns.line339_3, FactorRuns.line339_4])
    (by decide +kernel) (.cons (source339_0 d) <| .cons (source339_1 d) <| .cons (source339_2 d) <|
        .cons (source339_3 d) <| .cons (source339_4 d) <| .nil) <| says_nil
/-- **The terms on the host 2 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 2).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 2 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 180) rfl rows_ok (e :=
      181) rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host2
