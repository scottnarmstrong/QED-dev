/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Host0.Program
public import QED.FourLoop.GroupV.OtherFive.Host0.Notes
public import QED.FourLoop.GroupV.OtherFive.Target
public import QED.FourLoop.GroupV.TraceLabels.HostSumFast

/-!
# The sum over the host 0

`sum_termLabels`: **the terms on the host 0 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host0
noncomputable section

/-- The registers with their shifts and factors, in the order of the blocks from the place 120 on.
    -/
noncomputable def sources2 : Sources :=
  ([(239, note147_0), (240, note147_1), (241, note147_2), (242, note147_3)] ++
  ([(243, note149_0), (244, note149_1), (245, note149_2), (246, note149_3), (247, note149_4)] ++
  ([(248, note152_0)] ++
  ([(249, note155_0)] ++
  ([(250, note156_0)] ++
  ([(251, note157_0), (252, note157_1), (253, note157_2)] ++
  ([(254, note158_0)] ++
  ([(255, note159_0)] ++
  ([(256, note160_0), (257, note160_1)] ++
  ([(258, note161_0), (259, note161_1)] ++
  ([(260, note162_0)] ++
  ([(261, note163_0)] ++
  ([(262, note164_0), (263, note164_1), (264, note164_2)] ++
  ([(265, note165_0)] ++
  ([(266, note166_0)] ++
  ([(267, note167_0)] ++
  ([(268, note168_0)] ++
  ([(269, note169_0)] ++
  ([(270, note170_0)] ++
  ([(271, note171_0)] ++
  ([(272, note172_0)] ++
  ([(273, note173_0)] ++
  ([(274, note174_0)] ++
  ([(275, note175_0)] ++
  ([(276, note176_0), (277, note176_1), (278, note176_2)] ++
  ([(279, note177_0)] ++
  ([(280, note178_0)] ++
  ([(281, note179_0), (282, note179_1)] ++
  ([(283, note180_0), (284, note180_1)] ++
  ([(285, note181_0)] ++
  ([(286, note182_0)] ++
  ([(287, note183_0), (288, note183_1), (289, note183_2)] ++
  ([(290, note184_0)] ++
  ([(291, note185_0)] ++
  ([(292, note186_0)] ++
  ([(293, note187_0)] ++
  ([(294, note188_0)] ++
  ([(295, note189_0)] ++
  ([(296, note190_0)] ++
  ([(297, note191_0)] ++
  ([(298, note192_0)] ++
  ([(299, note193_0)] ++
  ([(300, note197_0)] ++
  ([(301, note198_0)] ++
  ([(302, note199_0)] ++
  ([(303, note200_0)] ++
  ([(304, note201_0)] ++
  ([(305, note202_0)] ++ []))))))))))))))))))))))))))))))))))))))))))))))))
/-- The registers with their shifts and factors, in the order of the blocks from the place 60 on. -/
noncomputable def sources1 : Sources :=
  ([(76, note57_0)] ++
  ([(77, note58_0)] ++
  ([(78, note59_0)] ++
  ([(79, note60_0)] ++
  ([(80, note61_0)] ++
  ([(81, note62_0)] ++
  ([(82, note63_0)] ++
  ([(83, note64_0)] ++
  ([(84, note65_0)] ++
  ([(85, note66_0)] ++
  ([(86, note67_0)] ++
  ([(87, note68_0)] ++
  ([(88, note69_0)] ++
  ([(89, note70_0)] ++
  ([(90, note71_0)] ++
  ([(91, note72_0)] ++
  ([(92, note73_0)] ++
  ([(93, note74_0)] ++
  ([(94, note77_0)] ++
  ([(95, note79_0)] ++
  ([(96, note80_0), (97, note80_1), (98, note80_2)] ++
  ([(99, note81_0), (100, note81_1), (101, note81_2), (102, note81_3), (103, note81_4), (104,
      note81_5)] ++
  ([(105, note85_0), (106, note85_1)] ++
  ([(107, note86_0), (108, note86_1), (109, note86_2)] ++
  ([(110, note87_0), (111, note87_1)] ++
  ([(112, note88_0), (113, note88_1), (114, note88_2), (115, note88_3)] ++
  ([(116, note89_0), (117, note89_1), (118, note89_2)] ++
  ([(119, note92_0), (120, note92_1), (121, note92_2)] ++
  ([(122, note94_0), (123, note94_1), (124, note94_2), (125, note94_3), (126, note94_4), (127,
      note94_5)] ++
  ([(128, note95_0), (129, note95_1), (130, note95_2), (131, note95_3), (132, note95_4)] ++
  ([(133, note97_0), (134, note97_1), (135, note97_2), (136, note97_3)] ++
  ([(137, note98_0), (138, note98_1)] ++
  ([(139, note101_0), (140, note101_1)] ++
  ([(141, note102_0), (142, note102_1), (143, note102_2), (144, note102_3)] ++
  ([(145, note104_0), (146, note104_1), (147, note104_2), (148, note104_3), (149, note104_4)] ++
  ([(150, note105_0), (151, note105_1), (152, note105_2), (153, note105_3), (154, note105_4)] ++
  ([(155, note107_0), (156, note107_1), (157, note107_2), (158, note107_3)] ++
  ([(159, note108_0), (160, note108_1)] ++
  ([(161, note111_0), (162, note111_1)] ++
  ([(163, note112_0), (164, note112_1), (165, note112_2), (166, note112_3)] ++
  ([(167, note114_0), (168, note114_1), (169, note114_2), (170, note114_3), (171, note114_4)] ++
  ([(172, note115_0), (173, note115_1), (174, note115_2)] ++
  ([(175, note116_0), (176, note116_1), (177, note116_2), (178, note116_3), (179, note116_4), (180,
      note116_5)] ++
  ([(181, note120_0), (182, note120_1)] ++
  ([(183, note121_0), (184, note121_1), (185, note121_2)] ++
  ([(186, note122_0), (187, note122_1)] ++
  ([(188, note123_0), (189, note123_1), (190, note123_2), (191, note123_3)] ++
  ([(192, note124_0), (193, note124_1), (194, note124_2)] ++
  ([(195, note127_0), (196, note127_1), (197, note127_2)] ++
  ([(198, note129_0), (199, note129_1), (200, note129_2), (201, note129_3), (202, note129_4), (203,
      note129_5)] ++
  ([(204, note130_0), (205, note130_1), (206, note130_2), (207, note130_3), (208, note130_4)] ++
  ([(209, note132_0), (210, note132_1), (211, note132_2), (212, note132_3)] ++
  ([(213, note133_0), (214, note133_1)] ++
  ([(215, note136_0), (216, note136_1)] ++
  ([(217, note137_0), (218, note137_1), (219, note137_2), (220, note137_3)] ++
  ([(221, note139_0), (222, note139_1), (223, note139_2), (224, note139_3), (225, note139_4)] ++
  ([(226, note140_0), (227, note140_1), (228, note140_2), (229, note140_3), (230, note140_4)] ++
  ([(231, note142_0), (232, note142_1), (233, note142_2), (234, note142_3)] ++
  ([(235, note143_0), (236, note143_1)] ++
  ([(237, note146_0), (238, note146_1)] ++
      sources2))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0424) ::
  (1, note0425) ::
  (2, note0378) ::
  (3, note0551) ::
  (4, note0440) ::
  (5, note0441) ::
  (6, note0379) ::
  (7, note0571) ::
  (8, note0383) ::
  (9, note0385) ::
  (10, note0567) ::
  ([(11, note3_0)] ++
  ([(12, note4_0)] ++
  ([(13, note6_0)] ++
  ([(14, note7_0)] ++
  ([(15, note10_0)] ++
  ([(16, note11_0), (17, note11_1), (18, note11_2)] ++
  ([(19, note12_0)] ++
  ([(20, note13_0), (21, note13_1), (22, note13_2)] ++
  ([(23, note16_0)] ++
  ([(24, note17_0)] ++
  ([(25, note18_0)] ++
  ([(26, note19_0)] ++
  ([(27, note20_0)] ++
  ([(28, note21_0)] ++
  ([(29, note22_0)] ++
  ([(30, note23_0)] ++
  ([(31, note24_0), (32, note24_1), (33, note24_2)] ++
  ([(34, note25_0)] ++
  ([(35, note26_0)] ++
  ([(36, note27_0), (37, note27_1)] ++
  ([(38, note28_0), (39, note28_1)] ++
  ([(40, note29_0)] ++
  ([(41, note30_0)] ++
  ([(42, note31_0), (43, note31_1), (44, note31_2)] ++
  ([(45, note32_0)] ++
  ([(46, note33_0)] ++
  ([(47, note34_0)] ++
  ([(48, note35_0)] ++
  ([(49, note36_0)] ++
  ([(50, note37_0)] ++
  ([(51, note38_0)] ++
  ([(52, note39_0)] ++
  ([(53, note40_0)] ++
  ([(54, note41_0)] ++
  ([(55, note42_0)] ++
  ([(56, note43_0), (57, note43_1), (58, note43_2)] ++
  ([(59, note44_0)] ++
  ([(60, note45_0)] ++
  ([(61, note46_0), (62, note46_1)] ++
  ([(63, note47_0), (64, note47_1)] ++
  ([(65, note48_0)] ++
  ([(66, note49_0)] ++
  ([(67, note50_0), (68, note50_1), (69, note50_2)] ++
  ([(70, note51_0)] ++
  ([(71, note52_0)] ++
  ([(72, note53_0)] ++
  ([(73, note54_0)] ++
  ([(74, note55_0)] ++
  ([(75, note56_0)] ++ sources1)))))))))))))))))))))))))))))))))))))))))))))))))
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 306).all fun j => okReg 32768 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 122891 places targetChunks0 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (306 :: List.range 306) sum.parts 307
    (sources ++ [(306, [(0, [-((4 : ℕ) : ℤ)])])]) = true := okHost_of_fast (by decide +kernel)
/-- The blocks from the place 120 on pass their tests. -/
theorem blocks_ok2 : blocks2.all (Block.ok small) = true :=
  ok_group group147_ok <|
  ok_group group149_ok <|
  ok_group group152_ok <|
  ok_group group155_ok <|
  ok_group group156_ok <|
  ok_group group157_ok <|
  ok_group group158_ok <|
  ok_group group159_ok <|
  ok_group group160_ok <|
  ok_group group161_ok <|
  ok_group group162_ok <|
  ok_group group163_ok <|
  ok_group group164_ok <|
  ok_group group165_ok <|
  ok_group group166_ok <|
  ok_group group167_ok <|
  ok_group group168_ok <|
  ok_group group169_ok <|
  ok_group group170_ok <|
  ok_group group171_ok <|
  ok_group group172_ok <|
  ok_group group173_ok <|
  ok_group group174_ok <|
  ok_group group175_ok <|
  ok_group group176_ok <|
  ok_group group177_ok <|
  ok_group group178_ok <|
  ok_group group179_ok <|
  ok_group group180_ok <|
  ok_group group181_ok <|
  ok_group group182_ok <|
  ok_group group183_ok <|
  ok_group group184_ok <|
  ok_group group185_ok <|
  ok_group group186_ok <|
  ok_group group187_ok <|
  ok_group group188_ok <|
  ok_group group189_ok <|
  ok_group group190_ok <|
  ok_group group191_ok <|
  ok_group group192_ok <|
  ok_group group193_ok <|
  ok_group group197_ok <|
  ok_group group198_ok <|
  ok_group group199_ok <|
  ok_group group200_ok <|
  ok_group group201_ok <|
  ok_group group202_ok <| ok_nil
/-- The blocks from the place 60 on pass their tests. -/
theorem blocks_ok1 : blocks1.all (Block.ok small) = true :=
  ok_group group57_ok <|
  ok_group group58_ok <|
  ok_group group59_ok <|
  ok_group group60_ok <|
  ok_group group61_ok <|
  ok_group group62_ok <|
  ok_group group63_ok <|
  ok_group group64_ok <|
  ok_group group65_ok <|
  ok_group group66_ok <|
  ok_group group67_ok <|
  ok_group group68_ok <|
  ok_group group69_ok <|
  ok_group group70_ok <|
  ok_group group71_ok <|
  ok_group group72_ok <|
  ok_group group73_ok <|
  ok_group group74_ok <|
  ok_group group77_ok <|
  ok_group group79_ok <|
  ok_group group80_ok <|
  ok_group group81_ok <|
  ok_group group85_ok <|
  ok_group group86_ok <|
  ok_group group87_ok <|
  ok_group group88_ok <|
  ok_group group89_ok <|
  ok_group group92_ok <|
  ok_group group94_ok <|
  ok_group group95_ok <|
  ok_group group97_ok <|
  ok_group group98_ok <|
  ok_group group101_ok <|
  ok_group group102_ok <|
  ok_group group104_ok <|
  ok_group group105_ok <|
  ok_group group107_ok <|
  ok_group group108_ok <|
  ok_group group111_ok <|
  ok_group group112_ok <|
  ok_group group114_ok <|
  ok_group group115_ok <|
  ok_group group116_ok <|
  ok_group group120_ok <|
  ok_group group121_ok <|
  ok_group group122_ok <|
  ok_group group123_ok <|
  ok_group group124_ok <|
  ok_group group127_ok <|
  ok_group group129_ok <|
  ok_group group130_ok <|
  ok_group group132_ok <|
  ok_group group133_ok <|
  ok_group group136_ok <|
  ok_group group137_ok <|
  ok_group group139_ok <|
  ok_group group140_ok <|
  ok_group group142_ok <|
  ok_group group143_ok <|
  ok_group group146_ok <| blocks_ok2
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
  ok_group group3_ok <|
  ok_group group4_ok <|
  ok_group group6_ok <|
  ok_group group7_ok <|
  ok_group group10_ok <|
  ok_group group11_ok <|
  ok_group group12_ok <|
  ok_group group13_ok <|
  ok_group group16_ok <|
  ok_group group17_ok <|
  ok_group group18_ok <|
  ok_group group19_ok <|
  ok_group group20_ok <|
  ok_group group21_ok <|
  ok_group group22_ok <|
  ok_group group23_ok <|
  ok_group group24_ok <|
  ok_group group25_ok <|
  ok_group group26_ok <|
  ok_group group27_ok <|
  ok_group group28_ok <|
  ok_group group29_ok <|
  ok_group group30_ok <|
  ok_group group31_ok <|
  ok_group group32_ok <|
  ok_group group33_ok <|
  ok_group group34_ok <|
  ok_group group35_ok <|
  ok_group group36_ok <|
  ok_group group37_ok <|
  ok_group group38_ok <|
  ok_group group39_ok <|
  ok_group group40_ok <|
  ok_group group41_ok <|
  ok_group group42_ok <|
  ok_group group43_ok <|
  ok_group group44_ok <|
  ok_group group45_ok <|
  ok_group group46_ok <|
  ok_group group47_ok <|
  ok_group group48_ok <|
  ok_group group49_ok <|
  ok_group group50_ok <|
  ok_group group51_ok <|
  ok_group group52_ok <|
  ok_group group53_ok <|
  ok_group group54_ok <|
  ok_group group55_ok <|
  ok_group group56_ok <| blocks_ok1
/-- What the sources from the place 120 on stand for: a word, or a line of a long factor with the
    small products. -/
theorem sources_says2 (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources2
    (blocks2.flatMap (Block.values (hostPhotons 0) (hostDots 0) d small)) :=
  says_group (gs' := [(239, note147_0), (240, note147_1), (241, note147_2), (242, note147_3)])
      (vs := [FactorRuns.line147_0, FactorRuns.line147_1, FactorRuns.line147_2,
      FactorRuns.line147_3])
    (by decide +kernel) (.cons (source147_0 d) <| .cons (source147_1 d) <| .cons (source147_2 d) <|
        .cons (source147_3 d) <| .nil) <|
  says_group (gs' := [(243, note149_0), (244, note149_1), (245, note149_2), (246, note149_3), (247,
      note149_4)]) (vs := [FactorRuns.line149_0, FactorRuns.line149_1, FactorRuns.line149_2,
      FactorRuns.line149_3, FactorRuns.line149_4])
    (by decide +kernel) (.cons (source149_0 d) <| .cons (source149_1 d) <| .cons (source149_2 d) <|
        .cons (source149_3 d) <| .cons (source149_4 d) <| .nil) <|
  says_group (gs' := [(248, note152_0)]) (vs := [FactorRuns.line152_0])
    (by decide +kernel) (.cons (source152_0 d) <| .nil) <|
  says_group (gs' := [(249, note155_0)]) (vs := [FactorRuns.line155_0])
    (by decide +kernel) (.cons (source155_0 d) <| .nil) <|
  says_group (gs' := [(250, note156_0)]) (vs := [FactorRuns.line156_0])
    (by decide +kernel) (.cons (source156_0 d) <| .nil) <|
  says_group (gs' := [(251, note157_0), (252, note157_1), (253, note157_2)]) (vs :=
      [FactorRuns.line157_0, FactorRuns.line157_1, FactorRuns.line157_2])
    (by decide +kernel) (.cons (source157_0 d) <| .cons (source157_1 d) <| .cons (source157_2 d) <|
        .nil) <|
  says_group (gs' := [(254, note158_0)]) (vs := [FactorRuns.line158_0])
    (by decide +kernel) (.cons (source158_0 d) <| .nil) <|
  says_group (gs' := [(255, note159_0)]) (vs := [FactorRuns.line159_0])
    (by decide +kernel) (.cons (source159_0 d) <| .nil) <|
  says_group (gs' := [(256, note160_0), (257, note160_1)]) (vs := [FactorRuns.line160_0,
      FactorRuns.line160_1])
    (by decide +kernel) (.cons (source160_0 d) <| .cons (source160_1 d) <| .nil) <|
  says_group (gs' := [(258, note161_0), (259, note161_1)]) (vs := [FactorRuns.line161_0,
      FactorRuns.line161_1])
    (by decide +kernel) (.cons (source161_0 d) <| .cons (source161_1 d) <| .nil) <|
  says_group (gs' := [(260, note162_0)]) (vs := [FactorRuns.line162_0])
    (by decide +kernel) (.cons (source162_0 d) <| .nil) <|
  says_group (gs' := [(261, note163_0)]) (vs := [FactorRuns.line163_0])
    (by decide +kernel) (.cons (source163_0 d) <| .nil) <|
  says_group (gs' := [(262, note164_0), (263, note164_1), (264, note164_2)]) (vs :=
      [FactorRuns.line164_0, FactorRuns.line164_1, FactorRuns.line164_2])
    (by decide +kernel) (.cons (source164_0 d) <| .cons (source164_1 d) <| .cons (source164_2 d) <|
        .nil) <|
  says_group (gs' := [(265, note165_0)]) (vs := [FactorRuns.line165_0])
    (by decide +kernel) (.cons (source165_0 d) <| .nil) <|
  says_group (gs' := [(266, note166_0)]) (vs := [FactorRuns.line166_0])
    (by decide +kernel) (.cons (source166_0 d) <| .nil) <|
  says_group (gs' := [(267, note167_0)]) (vs := [FactorRuns.line167_0])
    (by decide +kernel) (.cons (source167_0 d) <| .nil) <|
  says_group (gs' := [(268, note168_0)]) (vs := [FactorRuns.line168_0])
    (by decide +kernel) (.cons (source168_0 d) <| .nil) <|
  says_group (gs' := [(269, note169_0)]) (vs := [FactorRuns.line169_0])
    (by decide +kernel) (.cons (source169_0 d) <| .nil) <|
  says_group (gs' := [(270, note170_0)]) (vs := [FactorRuns.line170_0])
    (by decide +kernel) (.cons (source170_0 d) <| .nil) <|
  says_group (gs' := [(271, note171_0)]) (vs := [FactorRuns.line171_0])
    (by decide +kernel) (.cons (source171_0 d) <| .nil) <|
  says_group (gs' := [(272, note172_0)]) (vs := [FactorRuns.line172_0])
    (by decide +kernel) (.cons (source172_0 d) <| .nil) <|
  says_group (gs' := [(273, note173_0)]) (vs := [FactorRuns.line173_0])
    (by decide +kernel) (.cons (source173_0 d) <| .nil) <|
  says_group (gs' := [(274, note174_0)]) (vs := [FactorRuns.line174_0])
    (by decide +kernel) (.cons (source174_0 d) <| .nil) <|
  says_group (gs' := [(275, note175_0)]) (vs := [FactorRuns.line175_0])
    (by decide +kernel) (.cons (source175_0 d) <| .nil) <|
  says_group (gs' := [(276, note176_0), (277, note176_1), (278, note176_2)]) (vs :=
      [FactorRuns.line176_0, FactorRuns.line176_1, FactorRuns.line176_2])
    (by decide +kernel) (.cons (source176_0 d) <| .cons (source176_1 d) <| .cons (source176_2 d) <|
        .nil) <|
  says_group (gs' := [(279, note177_0)]) (vs := [FactorRuns.line177_0])
    (by decide +kernel) (.cons (source177_0 d) <| .nil) <|
  says_group (gs' := [(280, note178_0)]) (vs := [FactorRuns.line178_0])
    (by decide +kernel) (.cons (source178_0 d) <| .nil) <|
  says_group (gs' := [(281, note179_0), (282, note179_1)]) (vs := [FactorRuns.line179_0,
      FactorRuns.line179_1])
    (by decide +kernel) (.cons (source179_0 d) <| .cons (source179_1 d) <| .nil) <|
  says_group (gs' := [(283, note180_0), (284, note180_1)]) (vs := [FactorRuns.line180_0,
      FactorRuns.line180_1])
    (by decide +kernel) (.cons (source180_0 d) <| .cons (source180_1 d) <| .nil) <|
  says_group (gs' := [(285, note181_0)]) (vs := [FactorRuns.line181_0])
    (by decide +kernel) (.cons (source181_0 d) <| .nil) <|
  says_group (gs' := [(286, note182_0)]) (vs := [FactorRuns.line182_0])
    (by decide +kernel) (.cons (source182_0 d) <| .nil) <|
  says_group (gs' := [(287, note183_0), (288, note183_1), (289, note183_2)]) (vs :=
      [FactorRuns.line183_0, FactorRuns.line183_1, FactorRuns.line183_2])
    (by decide +kernel) (.cons (source183_0 d) <| .cons (source183_1 d) <| .cons (source183_2 d) <|
        .nil) <|
  says_group (gs' := [(290, note184_0)]) (vs := [FactorRuns.line184_0])
    (by decide +kernel) (.cons (source184_0 d) <| .nil) <|
  says_group (gs' := [(291, note185_0)]) (vs := [FactorRuns.line185_0])
    (by decide +kernel) (.cons (source185_0 d) <| .nil) <|
  says_group (gs' := [(292, note186_0)]) (vs := [FactorRuns.line186_0])
    (by decide +kernel) (.cons (source186_0 d) <| .nil) <|
  says_group (gs' := [(293, note187_0)]) (vs := [FactorRuns.line187_0])
    (by decide +kernel) (.cons (source187_0 d) <| .nil) <|
  says_group (gs' := [(294, note188_0)]) (vs := [FactorRuns.line188_0])
    (by decide +kernel) (.cons (source188_0 d) <| .nil) <|
  says_group (gs' := [(295, note189_0)]) (vs := [FactorRuns.line189_0])
    (by decide +kernel) (.cons (source189_0 d) <| .nil) <|
  says_group (gs' := [(296, note190_0)]) (vs := [FactorRuns.line190_0])
    (by decide +kernel) (.cons (source190_0 d) <| .nil) <|
  says_group (gs' := [(297, note191_0)]) (vs := [FactorRuns.line191_0])
    (by decide +kernel) (.cons (source191_0 d) <| .nil) <|
  says_group (gs' := [(298, note192_0)]) (vs := [FactorRuns.line192_0])
    (by decide +kernel) (.cons (source192_0 d) <| .nil) <|
  says_group (gs' := [(299, note193_0)]) (vs := [FactorRuns.line193_0])
    (by decide +kernel) (.cons (source193_0 d) <| .nil) <|
  says_group (gs' := [(300, note197_0)]) (vs := [FactorRuns.line197_0])
    (by decide +kernel) (.cons (source197_0 d) <| .nil) <|
  says_group (gs' := [(301, note198_0)]) (vs := [FactorRuns.line198_0])
    (by decide +kernel) (.cons (source198_0 d) <| .nil) <|
  says_group (gs' := [(302, note199_0)]) (vs := [FactorRuns.line199_0])
    (by decide +kernel) (.cons (source199_0 d) <| .nil) <|
  says_group (gs' := [(303, note200_0)]) (vs := [FactorRuns.line200_0])
    (by decide +kernel) (.cons (source200_0 d) <| .nil) <|
  says_group (gs' := [(304, note201_0)]) (vs := [FactorRuns.line201_0])
    (by decide +kernel) (.cons (source201_0 d) <| .nil) <|
  says_group (gs' := [(305, note202_0)]) (vs := [FactorRuns.line202_0])
    (by decide +kernel) (.cons (source202_0 d) <| .nil) <| says_nil
/-- What the sources from the place 60 on stand for: a word, or a line of a long factor with the
    small products. -/
theorem sources_says1 (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources1
    (blocks1.flatMap (Block.values (hostPhotons 0) (hostDots 0) d small)) :=
  says_group (gs' := [(76, note57_0)]) (vs := [FactorRuns.line57_0])
    (by decide +kernel) (.cons (source57_0 d) <| .nil) <|
  says_group (gs' := [(77, note58_0)]) (vs := [FactorRuns.line58_0])
    (by decide +kernel) (.cons (source58_0 d) <| .nil) <|
  says_group (gs' := [(78, note59_0)]) (vs := [FactorRuns.line59_0])
    (by decide +kernel) (.cons (source59_0 d) <| .nil) <|
  says_group (gs' := [(79, note60_0)]) (vs := [FactorRuns.line60_0])
    (by decide +kernel) (.cons (source60_0 d) <| .nil) <|
  says_group (gs' := [(80, note61_0)]) (vs := [FactorRuns.line61_0])
    (by decide +kernel) (.cons (source61_0 d) <| .nil) <|
  says_group (gs' := [(81, note62_0)]) (vs := [FactorRuns.line62_0])
    (by decide +kernel) (.cons (source62_0 d) <| .nil) <|
  says_group (gs' := [(82, note63_0)]) (vs := [FactorRuns.line63_0])
    (by decide +kernel) (.cons (source63_0 d) <| .nil) <|
  says_group (gs' := [(83, note64_0)]) (vs := [FactorRuns.line64_0])
    (by decide +kernel) (.cons (source64_0 d) <| .nil) <|
  says_group (gs' := [(84, note65_0)]) (vs := [FactorRuns.line65_0])
    (by decide +kernel) (.cons (source65_0 d) <| .nil) <|
  says_group (gs' := [(85, note66_0)]) (vs := [FactorRuns.line66_0])
    (by decide +kernel) (.cons (source66_0 d) <| .nil) <|
  says_group (gs' := [(86, note67_0)]) (vs := [FactorRuns.line67_0])
    (by decide +kernel) (.cons (source67_0 d) <| .nil) <|
  says_group (gs' := [(87, note68_0)]) (vs := [FactorRuns.line68_0])
    (by decide +kernel) (.cons (source68_0 d) <| .nil) <|
  says_group (gs' := [(88, note69_0)]) (vs := [FactorRuns.line69_0])
    (by decide +kernel) (.cons (source69_0 d) <| .nil) <|
  says_group (gs' := [(89, note70_0)]) (vs := [FactorRuns.line70_0])
    (by decide +kernel) (.cons (source70_0 d) <| .nil) <|
  says_group (gs' := [(90, note71_0)]) (vs := [FactorRuns.line71_0])
    (by decide +kernel) (.cons (source71_0 d) <| .nil) <|
  says_group (gs' := [(91, note72_0)]) (vs := [FactorRuns.line72_0])
    (by decide +kernel) (.cons (source72_0 d) <| .nil) <|
  says_group (gs' := [(92, note73_0)]) (vs := [FactorRuns.line73_0])
    (by decide +kernel) (.cons (source73_0 d) <| .nil) <|
  says_group (gs' := [(93, note74_0)]) (vs := [FactorRuns.line74_0])
    (by decide +kernel) (.cons (source74_0 d) <| .nil) <|
  says_group (gs' := [(94, note77_0)]) (vs := [FactorRuns.line77_0])
    (by decide +kernel) (.cons (source77_0 d) <| .nil) <|
  says_group (gs' := [(95, note79_0)]) (vs := [FactorRuns.line79_0])
    (by decide +kernel) (.cons (source79_0 d) <| .nil) <|
  says_group (gs' := [(96, note80_0), (97, note80_1), (98, note80_2)]) (vs := [FactorRuns.line80_0,
      FactorRuns.line80_1, FactorRuns.line80_2])
    (by decide +kernel) (.cons (source80_0 d) <| .cons (source80_1 d) <| .cons (source80_2 d) <|
        .nil) <|
  says_group (gs' := [(99, note81_0), (100, note81_1), (101, note81_2), (102, note81_3), (103,
      note81_4), (104, note81_5)]) (vs := [FactorRuns.line81_0, FactorRuns.line81_1,
      FactorRuns.line81_2, FactorRuns.line81_3, FactorRuns.line81_4, FactorRuns.line81_5])
    (by decide +kernel) (.cons (source81_0 d) <| .cons (source81_1 d) <| .cons (source81_2 d) <|
        .cons (source81_3 d) <| .cons (source81_4 d) <| .cons (source81_5 d) <| .nil) <|
  says_group (gs' := [(105, note85_0), (106, note85_1)]) (vs := [FactorRuns.line85_0,
      FactorRuns.line85_1])
    (by decide +kernel) (.cons (source85_0 d) <| .cons (source85_1 d) <| .nil) <|
  says_group (gs' := [(107, note86_0), (108, note86_1), (109, note86_2)]) (vs :=
      [FactorRuns.line86_0, FactorRuns.line86_1, FactorRuns.line86_2])
    (by decide +kernel) (.cons (source86_0 d) <| .cons (source86_1 d) <| .cons (source86_2 d) <|
        .nil) <|
  says_group (gs' := [(110, note87_0), (111, note87_1)]) (vs := [FactorRuns.line87_0,
      FactorRuns.line87_1])
    (by decide +kernel) (.cons (source87_0 d) <| .cons (source87_1 d) <| .nil) <|
  says_group (gs' := [(112, note88_0), (113, note88_1), (114, note88_2), (115, note88_3)]) (vs :=
      [FactorRuns.line88_0, FactorRuns.line88_1, FactorRuns.line88_2, FactorRuns.line88_3])
    (by decide +kernel) (.cons (source88_0 d) <| .cons (source88_1 d) <| .cons (source88_2 d) <|
        .cons (source88_3 d) <| .nil) <|
  says_group (gs' := [(116, note89_0), (117, note89_1), (118, note89_2)]) (vs :=
      [FactorRuns.line89_0, FactorRuns.line89_1, FactorRuns.line89_2])
    (by decide +kernel) (.cons (source89_0 d) <| .cons (source89_1 d) <| .cons (source89_2 d) <|
        .nil) <|
  says_group (gs' := [(119, note92_0), (120, note92_1), (121, note92_2)]) (vs :=
      [FactorRuns.line92_0, FactorRuns.line92_1, FactorRuns.line92_2])
    (by decide +kernel) (.cons (source92_0 d) <| .cons (source92_1 d) <| .cons (source92_2 d) <|
        .nil) <|
  says_group (gs' := [(122, note94_0), (123, note94_1), (124, note94_2), (125, note94_3), (126,
      note94_4), (127, note94_5)]) (vs := [FactorRuns.line94_0, FactorRuns.line94_1,
      FactorRuns.line94_2, FactorRuns.line94_3, FactorRuns.line94_4, FactorRuns.line94_5])
    (by decide +kernel) (.cons (source94_0 d) <| .cons (source94_1 d) <| .cons (source94_2 d) <|
        .cons (source94_3 d) <| .cons (source94_4 d) <| .cons (source94_5 d) <| .nil) <|
  says_group (gs' := [(128, note95_0), (129, note95_1), (130, note95_2), (131, note95_3), (132,
      note95_4)]) (vs := [FactorRuns.line95_0, FactorRuns.line95_1, FactorRuns.line95_2,
      FactorRuns.line95_3, FactorRuns.line95_4])
    (by decide +kernel) (.cons (source95_0 d) <| .cons (source95_1 d) <| .cons (source95_2 d) <|
        .cons (source95_3 d) <| .cons (source95_4 d) <| .nil) <|
  says_group (gs' := [(133, note97_0), (134, note97_1), (135, note97_2), (136, note97_3)]) (vs :=
      [FactorRuns.line97_0, FactorRuns.line97_1, FactorRuns.line97_2, FactorRuns.line97_3])
    (by decide +kernel) (.cons (source97_0 d) <| .cons (source97_1 d) <| .cons (source97_2 d) <|
        .cons (source97_3 d) <| .nil) <|
  says_group (gs' := [(137, note98_0), (138, note98_1)]) (vs := [FactorRuns.line98_0,
      FactorRuns.line98_1])
    (by decide +kernel) (.cons (source98_0 d) <| .cons (source98_1 d) <| .nil) <|
  says_group (gs' := [(139, note101_0), (140, note101_1)]) (vs := [FactorRuns.line101_0,
      FactorRuns.line101_1])
    (by decide +kernel) (.cons (source101_0 d) <| .cons (source101_1 d) <| .nil) <|
  says_group (gs' := [(141, note102_0), (142, note102_1), (143, note102_2), (144, note102_3)])
      (vs := [FactorRuns.line102_0, FactorRuns.line102_1, FactorRuns.line102_2,
      FactorRuns.line102_3])
    (by decide +kernel) (.cons (source102_0 d) <| .cons (source102_1 d) <| .cons (source102_2 d) <|
        .cons (source102_3 d) <| .nil) <|
  says_group (gs' := [(145, note104_0), (146, note104_1), (147, note104_2), (148, note104_3), (149,
      note104_4)]) (vs := [FactorRuns.line104_0, FactorRuns.line104_1, FactorRuns.line104_2,
      FactorRuns.line104_3, FactorRuns.line104_4])
    (by decide +kernel) (.cons (source104_0 d) <| .cons (source104_1 d) <| .cons (source104_2 d) <|
        .cons (source104_3 d) <| .cons (source104_4 d) <| .nil) <|
  says_group (gs' := [(150, note105_0), (151, note105_1), (152, note105_2), (153, note105_3), (154,
      note105_4)]) (vs := [FactorRuns.line105_0, FactorRuns.line105_1, FactorRuns.line105_2,
      FactorRuns.line105_3, FactorRuns.line105_4])
    (by decide +kernel) (.cons (source105_0 d) <| .cons (source105_1 d) <| .cons (source105_2 d) <|
        .cons (source105_3 d) <| .cons (source105_4 d) <| .nil) <|
  says_group (gs' := [(155, note107_0), (156, note107_1), (157, note107_2), (158, note107_3)])
      (vs := [FactorRuns.line107_0, FactorRuns.line107_1, FactorRuns.line107_2,
      FactorRuns.line107_3])
    (by decide +kernel) (.cons (source107_0 d) <| .cons (source107_1 d) <| .cons (source107_2 d) <|
        .cons (source107_3 d) <| .nil) <|
  says_group (gs' := [(159, note108_0), (160, note108_1)]) (vs := [FactorRuns.line108_0,
      FactorRuns.line108_1])
    (by decide +kernel) (.cons (source108_0 d) <| .cons (source108_1 d) <| .nil) <|
  says_group (gs' := [(161, note111_0), (162, note111_1)]) (vs := [FactorRuns.line111_0,
      FactorRuns.line111_1])
    (by decide +kernel) (.cons (source111_0 d) <| .cons (source111_1 d) <| .nil) <|
  says_group (gs' := [(163, note112_0), (164, note112_1), (165, note112_2), (166, note112_3)])
      (vs := [FactorRuns.line112_0, FactorRuns.line112_1, FactorRuns.line112_2,
      FactorRuns.line112_3])
    (by decide +kernel) (.cons (source112_0 d) <| .cons (source112_1 d) <| .cons (source112_2 d) <|
        .cons (source112_3 d) <| .nil) <|
  says_group (gs' := [(167, note114_0), (168, note114_1), (169, note114_2), (170, note114_3), (171,
      note114_4)]) (vs := [FactorRuns.line114_0, FactorRuns.line114_1, FactorRuns.line114_2,
      FactorRuns.line114_3, FactorRuns.line114_4])
    (by decide +kernel) (.cons (source114_0 d) <| .cons (source114_1 d) <| .cons (source114_2 d) <|
        .cons (source114_3 d) <| .cons (source114_4 d) <| .nil) <|
  says_group (gs' := [(172, note115_0), (173, note115_1), (174, note115_2)]) (vs :=
      [FactorRuns.line115_0, FactorRuns.line115_1, FactorRuns.line115_2])
    (by decide +kernel) (.cons (source115_0 d) <| .cons (source115_1 d) <| .cons (source115_2 d) <|
        .nil) <|
  says_group (gs' := [(175, note116_0), (176, note116_1), (177, note116_2), (178, note116_3), (179,
      note116_4), (180, note116_5)]) (vs := [FactorRuns.line116_0, FactorRuns.line116_1,
      FactorRuns.line116_2, FactorRuns.line116_3, FactorRuns.line116_4, FactorRuns.line116_5])
    (by decide +kernel) (.cons (source116_0 d) <| .cons (source116_1 d) <| .cons (source116_2 d) <|
        .cons (source116_3 d) <| .cons (source116_4 d) <| .cons (source116_5 d) <| .nil) <|
  says_group (gs' := [(181, note120_0), (182, note120_1)]) (vs := [FactorRuns.line120_0,
      FactorRuns.line120_1])
    (by decide +kernel) (.cons (source120_0 d) <| .cons (source120_1 d) <| .nil) <|
  says_group (gs' := [(183, note121_0), (184, note121_1), (185, note121_2)]) (vs :=
      [FactorRuns.line121_0, FactorRuns.line121_1, FactorRuns.line121_2])
    (by decide +kernel) (.cons (source121_0 d) <| .cons (source121_1 d) <| .cons (source121_2 d) <|
        .nil) <|
  says_group (gs' := [(186, note122_0), (187, note122_1)]) (vs := [FactorRuns.line122_0,
      FactorRuns.line122_1])
    (by decide +kernel) (.cons (source122_0 d) <| .cons (source122_1 d) <| .nil) <|
  says_group (gs' := [(188, note123_0), (189, note123_1), (190, note123_2), (191, note123_3)])
      (vs := [FactorRuns.line123_0, FactorRuns.line123_1, FactorRuns.line123_2,
      FactorRuns.line123_3])
    (by decide +kernel) (.cons (source123_0 d) <| .cons (source123_1 d) <| .cons (source123_2 d) <|
        .cons (source123_3 d) <| .nil) <|
  says_group (gs' := [(192, note124_0), (193, note124_1), (194, note124_2)]) (vs :=
      [FactorRuns.line124_0, FactorRuns.line124_1, FactorRuns.line124_2])
    (by decide +kernel) (.cons (source124_0 d) <| .cons (source124_1 d) <| .cons (source124_2 d) <|
        .nil) <|
  says_group (gs' := [(195, note127_0), (196, note127_1), (197, note127_2)]) (vs :=
      [FactorRuns.line127_0, FactorRuns.line127_1, FactorRuns.line127_2])
    (by decide +kernel) (.cons (source127_0 d) <| .cons (source127_1 d) <| .cons (source127_2 d) <|
        .nil) <|
  says_group (gs' := [(198, note129_0), (199, note129_1), (200, note129_2), (201, note129_3), (202,
      note129_4), (203, note129_5)]) (vs := [FactorRuns.line129_0, FactorRuns.line129_1,
      FactorRuns.line129_2, FactorRuns.line129_3, FactorRuns.line129_4, FactorRuns.line129_5])
    (by decide +kernel) (.cons (source129_0 d) <| .cons (source129_1 d) <| .cons (source129_2 d) <|
        .cons (source129_3 d) <| .cons (source129_4 d) <| .cons (source129_5 d) <| .nil) <|
  says_group (gs' := [(204, note130_0), (205, note130_1), (206, note130_2), (207, note130_3), (208,
      note130_4)]) (vs := [FactorRuns.line130_0, FactorRuns.line130_1, FactorRuns.line130_2,
      FactorRuns.line130_3, FactorRuns.line130_4])
    (by decide +kernel) (.cons (source130_0 d) <| .cons (source130_1 d) <| .cons (source130_2 d) <|
        .cons (source130_3 d) <| .cons (source130_4 d) <| .nil) <|
  says_group (gs' := [(209, note132_0), (210, note132_1), (211, note132_2), (212, note132_3)])
      (vs := [FactorRuns.line132_0, FactorRuns.line132_1, FactorRuns.line132_2,
      FactorRuns.line132_3])
    (by decide +kernel) (.cons (source132_0 d) <| .cons (source132_1 d) <| .cons (source132_2 d) <|
        .cons (source132_3 d) <| .nil) <|
  says_group (gs' := [(213, note133_0), (214, note133_1)]) (vs := [FactorRuns.line133_0,
      FactorRuns.line133_1])
    (by decide +kernel) (.cons (source133_0 d) <| .cons (source133_1 d) <| .nil) <|
  says_group (gs' := [(215, note136_0), (216, note136_1)]) (vs := [FactorRuns.line136_0,
      FactorRuns.line136_1])
    (by decide +kernel) (.cons (source136_0 d) <| .cons (source136_1 d) <| .nil) <|
  says_group (gs' := [(217, note137_0), (218, note137_1), (219, note137_2), (220, note137_3)])
      (vs := [FactorRuns.line137_0, FactorRuns.line137_1, FactorRuns.line137_2,
      FactorRuns.line137_3])
    (by decide +kernel) (.cons (source137_0 d) <| .cons (source137_1 d) <| .cons (source137_2 d) <|
        .cons (source137_3 d) <| .nil) <|
  says_group (gs' := [(221, note139_0), (222, note139_1), (223, note139_2), (224, note139_3), (225,
      note139_4)]) (vs := [FactorRuns.line139_0, FactorRuns.line139_1, FactorRuns.line139_2,
      FactorRuns.line139_3, FactorRuns.line139_4])
    (by decide +kernel) (.cons (source139_0 d) <| .cons (source139_1 d) <| .cons (source139_2 d) <|
        .cons (source139_3 d) <| .cons (source139_4 d) <| .nil) <|
  says_group (gs' := [(226, note140_0), (227, note140_1), (228, note140_2), (229, note140_3), (230,
      note140_4)]) (vs := [FactorRuns.line140_0, FactorRuns.line140_1, FactorRuns.line140_2,
      FactorRuns.line140_3, FactorRuns.line140_4])
    (by decide +kernel) (.cons (source140_0 d) <| .cons (source140_1 d) <| .cons (source140_2 d) <|
        .cons (source140_3 d) <| .cons (source140_4 d) <| .nil) <|
  says_group (gs' := [(231, note142_0), (232, note142_1), (233, note142_2), (234, note142_3)])
      (vs := [FactorRuns.line142_0, FactorRuns.line142_1, FactorRuns.line142_2,
      FactorRuns.line142_3])
    (by decide +kernel) (.cons (source142_0 d) <| .cons (source142_1 d) <| .cons (source142_2 d) <|
        .cons (source142_3 d) <| .nil) <|
  says_group (gs' := [(235, note143_0), (236, note143_1)]) (vs := [FactorRuns.line143_0,
      FactorRuns.line143_1])
    (by decide +kernel) (.cons (source143_0 d) <| .cons (source143_1 d) <| .nil) <|
  says_group (gs' := [(237, note146_0), (238, note146_1)]) (vs := [FactorRuns.line146_0,
      FactorRuns.line146_1])
    (by decide +kernel) (.cons (source146_0 d) <| .cons (source146_1 d) <| .nil) <| sources_says2 d
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 0) (hostDots 0) d small)) :=
  says_word (source0424 d) <|
  says_word (source0425 d) <|
  says_word (source0378 d) <|
  says_word (source0551 d) <|
  says_word (source0440 d) <|
  says_word (source0441 d) <|
  says_word (source0379 d) <|
  says_word (source0571 d) <|
  says_word (source0383 d) <|
  says_word (source0385 d) <|
  says_word (source0567 d) <|
  says_group (gs' := [(11, note3_0)]) (vs := [FactorRuns.line3_0])
    (by decide +kernel) (.cons (source3_0 d) <| .nil) <|
  says_group (gs' := [(12, note4_0)]) (vs := [FactorRuns.line4_0])
    (by decide +kernel) (.cons (source4_0 d) <| .nil) <|
  says_group (gs' := [(13, note6_0)]) (vs := [FactorRuns.line6_0])
    (by decide +kernel) (.cons (source6_0 d) <| .nil) <|
  says_group (gs' := [(14, note7_0)]) (vs := [FactorRuns.line7_0])
    (by decide +kernel) (.cons (source7_0 d) <| .nil) <|
  says_group (gs' := [(15, note10_0)]) (vs := [FactorRuns.line10_0])
    (by decide +kernel) (.cons (source10_0 d) <| .nil) <|
  says_group (gs' := [(16, note11_0), (17, note11_1), (18, note11_2)]) (vs := [FactorRuns.line11_0,
      FactorRuns.line11_1, FactorRuns.line11_2])
    (by decide +kernel) (.cons (source11_0 d) <| .cons (source11_1 d) <| .cons (source11_2 d) <|
        .nil) <|
  says_group (gs' := [(19, note12_0)]) (vs := [FactorRuns.line12_0])
    (by decide +kernel) (.cons (source12_0 d) <| .nil) <|
  says_group (gs' := [(20, note13_0), (21, note13_1), (22, note13_2)]) (vs := [FactorRuns.line13_0,
      FactorRuns.line13_1, FactorRuns.line13_2])
    (by decide +kernel) (.cons (source13_0 d) <| .cons (source13_1 d) <| .cons (source13_2 d) <|
        .nil) <|
  says_group (gs' := [(23, note16_0)]) (vs := [FactorRuns.line16_0])
    (by decide +kernel) (.cons (source16_0 d) <| .nil) <|
  says_group (gs' := [(24, note17_0)]) (vs := [FactorRuns.line17_0])
    (by decide +kernel) (.cons (source17_0 d) <| .nil) <|
  says_group (gs' := [(25, note18_0)]) (vs := [FactorRuns.line18_0])
    (by decide +kernel) (.cons (source18_0 d) <| .nil) <|
  says_group (gs' := [(26, note19_0)]) (vs := [FactorRuns.line19_0])
    (by decide +kernel) (.cons (source19_0 d) <| .nil) <|
  says_group (gs' := [(27, note20_0)]) (vs := [FactorRuns.line20_0])
    (by decide +kernel) (.cons (source20_0 d) <| .nil) <|
  says_group (gs' := [(28, note21_0)]) (vs := [FactorRuns.line21_0])
    (by decide +kernel) (.cons (source21_0 d) <| .nil) <|
  says_group (gs' := [(29, note22_0)]) (vs := [FactorRuns.line22_0])
    (by decide +kernel) (.cons (source22_0 d) <| .nil) <|
  says_group (gs' := [(30, note23_0)]) (vs := [FactorRuns.line23_0])
    (by decide +kernel) (.cons (source23_0 d) <| .nil) <|
  says_group (gs' := [(31, note24_0), (32, note24_1), (33, note24_2)]) (vs := [FactorRuns.line24_0,
      FactorRuns.line24_1, FactorRuns.line24_2])
    (by decide +kernel) (.cons (source24_0 d) <| .cons (source24_1 d) <| .cons (source24_2 d) <|
        .nil) <|
  says_group (gs' := [(34, note25_0)]) (vs := [FactorRuns.line25_0])
    (by decide +kernel) (.cons (source25_0 d) <| .nil) <|
  says_group (gs' := [(35, note26_0)]) (vs := [FactorRuns.line26_0])
    (by decide +kernel) (.cons (source26_0 d) <| .nil) <|
  says_group (gs' := [(36, note27_0), (37, note27_1)]) (vs := [FactorRuns.line27_0,
      FactorRuns.line27_1])
    (by decide +kernel) (.cons (source27_0 d) <| .cons (source27_1 d) <| .nil) <|
  says_group (gs' := [(38, note28_0), (39, note28_1)]) (vs := [FactorRuns.line28_0,
      FactorRuns.line28_1])
    (by decide +kernel) (.cons (source28_0 d) <| .cons (source28_1 d) <| .nil) <|
  says_group (gs' := [(40, note29_0)]) (vs := [FactorRuns.line29_0])
    (by decide +kernel) (.cons (source29_0 d) <| .nil) <|
  says_group (gs' := [(41, note30_0)]) (vs := [FactorRuns.line30_0])
    (by decide +kernel) (.cons (source30_0 d) <| .nil) <|
  says_group (gs' := [(42, note31_0), (43, note31_1), (44, note31_2)]) (vs := [FactorRuns.line31_0,
      FactorRuns.line31_1, FactorRuns.line31_2])
    (by decide +kernel) (.cons (source31_0 d) <| .cons (source31_1 d) <| .cons (source31_2 d) <|
        .nil) <|
  says_group (gs' := [(45, note32_0)]) (vs := [FactorRuns.line32_0])
    (by decide +kernel) (.cons (source32_0 d) <| .nil) <|
  says_group (gs' := [(46, note33_0)]) (vs := [FactorRuns.line33_0])
    (by decide +kernel) (.cons (source33_0 d) <| .nil) <|
  says_group (gs' := [(47, note34_0)]) (vs := [FactorRuns.line34_0])
    (by decide +kernel) (.cons (source34_0 d) <| .nil) <|
  says_group (gs' := [(48, note35_0)]) (vs := [FactorRuns.line35_0])
    (by decide +kernel) (.cons (source35_0 d) <| .nil) <|
  says_group (gs' := [(49, note36_0)]) (vs := [FactorRuns.line36_0])
    (by decide +kernel) (.cons (source36_0 d) <| .nil) <|
  says_group (gs' := [(50, note37_0)]) (vs := [FactorRuns.line37_0])
    (by decide +kernel) (.cons (source37_0 d) <| .nil) <|
  says_group (gs' := [(51, note38_0)]) (vs := [FactorRuns.line38_0])
    (by decide +kernel) (.cons (source38_0 d) <| .nil) <|
  says_group (gs' := [(52, note39_0)]) (vs := [FactorRuns.line39_0])
    (by decide +kernel) (.cons (source39_0 d) <| .nil) <|
  says_group (gs' := [(53, note40_0)]) (vs := [FactorRuns.line40_0])
    (by decide +kernel) (.cons (source40_0 d) <| .nil) <|
  says_group (gs' := [(54, note41_0)]) (vs := [FactorRuns.line41_0])
    (by decide +kernel) (.cons (source41_0 d) <| .nil) <|
  says_group (gs' := [(55, note42_0)]) (vs := [FactorRuns.line42_0])
    (by decide +kernel) (.cons (source42_0 d) <| .nil) <|
  says_group (gs' := [(56, note43_0), (57, note43_1), (58, note43_2)]) (vs := [FactorRuns.line43_0,
      FactorRuns.line43_1, FactorRuns.line43_2])
    (by decide +kernel) (.cons (source43_0 d) <| .cons (source43_1 d) <| .cons (source43_2 d) <|
        .nil) <|
  says_group (gs' := [(59, note44_0)]) (vs := [FactorRuns.line44_0])
    (by decide +kernel) (.cons (source44_0 d) <| .nil) <|
  says_group (gs' := [(60, note45_0)]) (vs := [FactorRuns.line45_0])
    (by decide +kernel) (.cons (source45_0 d) <| .nil) <|
  says_group (gs' := [(61, note46_0), (62, note46_1)]) (vs := [FactorRuns.line46_0,
      FactorRuns.line46_1])
    (by decide +kernel) (.cons (source46_0 d) <| .cons (source46_1 d) <| .nil) <|
  says_group (gs' := [(63, note47_0), (64, note47_1)]) (vs := [FactorRuns.line47_0,
      FactorRuns.line47_1])
    (by decide +kernel) (.cons (source47_0 d) <| .cons (source47_1 d) <| .nil) <|
  says_group (gs' := [(65, note48_0)]) (vs := [FactorRuns.line48_0])
    (by decide +kernel) (.cons (source48_0 d) <| .nil) <|
  says_group (gs' := [(66, note49_0)]) (vs := [FactorRuns.line49_0])
    (by decide +kernel) (.cons (source49_0 d) <| .nil) <|
  says_group (gs' := [(67, note50_0), (68, note50_1), (69, note50_2)]) (vs := [FactorRuns.line50_0,
      FactorRuns.line50_1, FactorRuns.line50_2])
    (by decide +kernel) (.cons (source50_0 d) <| .cons (source50_1 d) <| .cons (source50_2 d) <|
        .nil) <|
  says_group (gs' := [(70, note51_0)]) (vs := [FactorRuns.line51_0])
    (by decide +kernel) (.cons (source51_0 d) <| .nil) <|
  says_group (gs' := [(71, note52_0)]) (vs := [FactorRuns.line52_0])
    (by decide +kernel) (.cons (source52_0 d) <| .nil) <|
  says_group (gs' := [(72, note53_0)]) (vs := [FactorRuns.line53_0])
    (by decide +kernel) (.cons (source53_0 d) <| .nil) <|
  says_group (gs' := [(73, note54_0)]) (vs := [FactorRuns.line54_0])
    (by decide +kernel) (.cons (source54_0 d) <| .nil) <|
  says_group (gs' := [(74, note55_0)]) (vs := [FactorRuns.line55_0])
    (by decide +kernel) (.cons (source55_0 d) <| .nil) <|
  says_group (gs' := [(75, note56_0)]) (vs := [FactorRuns.line56_0])
    (by decide +kernel) (.cons (source56_0 d) <| .nil) <| sources_says1 d
/-- **The terms on the host 0 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 0).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 0 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 306) rfl rows_ok (e :=
      307) rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host0
