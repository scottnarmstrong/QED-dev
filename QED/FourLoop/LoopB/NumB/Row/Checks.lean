/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTableTag
public import QED.FourLoop.Passage.RowLegLowTag
public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopB.NumB.Functions
public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopB.NumB.Row.Matrix
public import QED.FourLoop.LoopB.NumB.Row.Leg05
public import QED.FourLoop.LoopB.NumB.Row.MatrixOk
public import QED.FourLoop.LoopB.NumB.Row.Res00_0
public import QED.FourLoop.LoopB.NumB.Row.Res00_1
public import QED.FourLoop.LoopB.NumB.Row.Leg01
public import QED.FourLoop.LoopB.NumB.Row.Leg02
public import QED.FourLoop.LoopB.NumB.Row.Leg03
public import QED.FourLoop.LoopB.NumB.Row.Leg04
public import QED.FourLoop.LoopB.NumB.Row.Res05_0
public import QED.FourLoop.LoopB.NumB.Row.Res05_1
public import QED.FourLoop.LoopB.NumB.Row.Leg00

/-!
# The checks of the row
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-! ### The decay of the functions at infinity -/

/-- The decay of the functions. -/
abbrev decay : List (ℕ × ℕ) := QED.FourLoop.LoopB.NumB.decay

/-! ### The first coefficients of a block of the last leg -/

theorem start0_tag : withColsT 1 cs (fun S =>
    Block.startTestT b5_0 S 512 (Stored.decOf decay) 154 4 first0) = true := by
  decide +kernel

theorem start0 : withCols 1 cs (fun S =>
    Block.startTest b5_0 S 512 (Stored.decOf decay) 154 4 first0) = true :=
  startTest_of_tag (B := b5_0) (cs := cs) (m₁ := 512) (dec := Stored.decOf decay) (j₀ := 154)
    (m := 4) (v := first0) start0_tag

/-! ### The first coefficients of a block of the last leg -/

theorem start1_tag : withColsT 1 cs (fun S =>
    Block.startTestT b5_1 S 512 (Stored.decOf decay) 154 4 first1) = true := by
  decide +kernel

theorem start1 : withCols 1 cs (fun S =>
    Block.startTest b5_1 S 512 (Stored.decOf decay) 154 4 first1) = true :=
  startTest_of_tag (B := b5_1) (cs := cs) (m₁ := 512) (dec := Stored.decOf decay) (j₀ := 154)
    (m := 4) (v := first1) start1_tag

/-! ### The leg 0 -/

theorem res0 : Stored.FinChecks N cs leg0 :=
  ⟨_, _, sum_ok, by
  simpa [leg0] using ⟨res0_0, res0_1⟩⟩

/-! ### The test of a block of the leg 1 -/

theorem res1_0_tag : withColsT 1 cs (fun S => b1_0.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res1_0 : withCols 1 cs (fun S => b1_0.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b1_0) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res1_0_tag

/-! ### The leg 1 -/

theorem res1 : Stored.FinChecks N cs leg1 :=
  ⟨_, _, sum_ok, by
  simpa [leg1] using res1_0⟩

/-! ### The test of a block of the leg 2 -/

theorem res2_0_tag : withColsT 1 cs (fun S => b2_0.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res2_0 : withCols 1 cs (fun S => b2_0.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b2_0) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res2_0_tag

/-! ### The test of a block of the leg 2 -/

theorem res2_1_tag : withColsT 1 cs (fun S => b2_1.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res2_1 : withCols 1 cs (fun S => b2_1.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b2_1) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res2_1_tag

/-! ### The leg 2 -/

theorem res2 : Stored.FinChecks N cs leg2 :=
  ⟨_, _, sum_ok, by
  simpa [leg2] using ⟨res2_0, res2_1⟩⟩

/-! ### The test of a block of the leg 3 -/

theorem res3_0_tag : withColsT 1 cs (fun S => b3_0.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res3_0 : withCols 1 cs (fun S => b3_0.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b3_0) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res3_0_tag

/-! ### The test of a block of the leg 3 -/

theorem res3_1_tag : withColsT 1 cs (fun S => b3_1.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res3_1 : withCols 1 cs (fun S => b3_1.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b3_1) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res3_1_tag

/-! ### The leg 3 -/

theorem res3 : Stored.FinChecks N cs leg3 :=
  ⟨_, _, sum_ok, by
  simpa [leg3] using ⟨res3_0, res3_1⟩⟩

/-! ### The test of a block of the leg 4 -/

theorem res4_0_tag : withColsT 1 cs (fun S => b4_0.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res4_0 : withCols 1 cs (fun S => b4_0.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b4_0) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res4_0_tag

/-! ### The leg 4 -/

theorem res4 : Stored.FinChecks N cs leg4 :=
  ⟨_, _, sum_ok, by
  simpa [leg4] using res4_0⟩

/-! ### The leg 5 -/

theorem res5 : Stored.FarChecks N cs legFar :=
  ⟨_, _, sum_ok, by
  simpa [legFar] using ⟨res5_0, res5_1⟩⟩

/-! ### The joint of the legs 0 and 1 -/

/-- The differences of the two rows. -/
def hs0 : List (ℕ × ℕ) :=
  [(0, 156), (0, 39), (0, 0), (0, 39), (0, 50), (0, 0), (0, 237), (0, 140), (0, 3), (0, 570745),
   (0, 172), (0, 6), (0, 76), (0, 54753), (0, 234), (0, 7), (0, 42), (0, 217), (0, 13), (0, 42225),
   (0, 14568), (0, 55899), (0, 403466), (0, 16895), (0, 0), (0, 15274), (0, 48), (0, 406),
   (0, 8242), (0, 25), (0, 501), (0, 3638), (0, 0), (0, 54975), (0, 55), (0, 0), (0, 560),
   (0, 1419), (0, 1829), (0, 204423), (0, 193), (0, 43766), (0, 56114), (0, 197706), (0, 294872),
   (0, 117450), (0, 43955), (0, 88288), (0, 21887), (0, 188150), (0, 0), (0, 15227), (0, 27332),
   (0, 0), (0, 297), (0, 1616196), (0, 4892), (0, 29954), (0, 3819), (0, 3685), (0, 29739),
   (0, 146215), (0, 110603), (0, 4593), (0, 60996), (0, 23033), (0, 1109), (0, 73146), (0, 15928),
   (0, 21284), (0, 222367), (0, 77194), (0, 14035), (0, 88328), (0, 41550), (0, 45659),
   (0, 108401), (0, 104442), (0, 114), (0, 10573), (0, 17717), (0, 484841), (0, 302432),
   (0, 424693), (0, 17043), (0, 26919), (0, 3690), (0, 127866), (0, 194510), (0, 37240),
   (0, 14434), (0, 18290), (0, 49092), (0, 298433), (0, 731), (0, 360984), (0, 53381), (0, 65921),
   (0, 123936), (0, 14382), (0, 68109), (0, 355785), (0, 399549), (0, 146008), (0, 921),
   (0, 197877), (0, 3601), (0, 829543), (0, 171796), (0, 148841), (0, 1056215), (0, 114712),
   (0, 41545), (0, 6222), (0, 414767), (0, 29417), (0, 234153), (0, 767229), (0, 65535),
   (0, 112957), (0, 541785), (0, 236522), (0, 371627), (0, 57757), (0, 425524), (0, 103634),
   (0, 476031), (0, 1795851), (0, 393438), (0, 34786), (0, 40465), (0, 33715), (0, 5101698),
   (0, 571129), (0, 245126), (0, 178578), (0, 1031769), (0, 279939), (0, 112502), (0, 24216),
   (0, 97338), (0, 356056), (0, 190781), (0, 62849), (0, 51675), (0, 404412), (0, 528716),
   (0, 194490), (0, 1410924), (0, 130914), (0, 866866), (0, 187177), (0, 151982), (0, 633),
   (0, 202063)]

theorem joint0_test : jointTest 1 cs 4 248 13 10 0
    (finEnds leg0 leg1) hs0 = true := by
  decide +kernel

/-! ### The joint of the legs 1 and 2 -/

/-- The differences of the two rows. -/
def hs1 : List (ℕ × ℕ) :=
  [(0, 1679), (0, 21), (0, 0), (0, 21), (0, 5), (0, 0), (0, 1787), (0, 1774), (0, 172),
   (0, 259084), (0, 740), (0, 31), (0, 66), (0, 128390), (0, 1681), (0, 7), (0, 232), (0, 3834),
   (0, 5), (0, 138203), (0, 37172), (0, 236522), (0, 233936), (0, 118986), (0, 0), (0, 11),
   (0, 504), (0, 8325), (0, 5204), (0, 11), (0, 8016), (0, 23525), (0, 330), (0, 51520), (0, 891),
   (0, 303), (0, 16851), (0, 16765), (0, 90401), (0, 64678), (0, 1430), (0, 1840), (0, 112869),
   (0, 93114), (0, 23697), (0, 19422), (0, 40839), (0, 2302831), (0, 31412), (0, 10580), (0, 0),
   (0, 67280), (0, 99049), (0, 432), (0, 2816), (0, 461518), (0, 54085), (0, 3718), (0, 45897),
   (0, 100804), (0, 14720), (0, 1439967), (0, 1486700), (0, 26349), (0, 215168), (0, 107499),
   (0, 57577), (0, 43491), (0, 108493), (0, 199023), (0, 59846), (0, 370449), (0, 88088),
   (0, 24952), (0, 488058), (0, 137386), (0, 2314001), (0, 106403), (0, 1716), (0, 78803),
   (0, 26015), (0, 37446), (0, 153518), (0, 1128518), (0, 378902), (0, 9386), (0, 23492),
   (0, 320137), (0, 174519), (0, 90393), (0, 60120), (0, 68699), (0, 39805), (0, 310194),
   (0, 56180), (0, 234922), (0, 48097), (0, 284293), (0, 56594), (0, 41896), (0, 28622),
   (0, 1697237), (0, 641947), (0, 796737), (0, 144536), (0, 606313), (0, 23282), (0, 2202273),
   (0, 817209), (0, 2005569), (0, 50275), (0, 83636), (0, 19367), (0, 237024), (0, 97575),
   (0, 210549), (0, 837746), (0, 5964799), (0, 295076), (0, 1288299), (0, 115603), (0, 177400),
   (0, 31382), (0, 1870150), (0, 487780), (0, 8047), (0, 5153819), (0, 2785053), (0, 2674273),
   (0, 1758974), (0, 16102), (0, 348076), (0, 12684545), (0, 1284646), (0, 153466), (0, 40703),
   (0, 2989831), (0, 62862), (0, 608868), (0, 301504), (0, 843787), (0, 508354), (0, 410776),
   (0, 102966), (0, 346426), (0, 404359), (0, 367856), (0, 796005), (0, 7561515), (0, 656925),
   (0, 7069841), (0, 2328029), (0, 3019910), (0, 689875), (0, 12665880)]

theorem joint1_test : jointTest 1 cs 4 248 11 5 0
    (finEnds leg1 leg2) hs1 = true := by
  decide +kernel

/-! ### The joint of the legs 3 and 4 -/

/-- The differences of the two rows. -/
def hs3 : List (ℕ × ℕ) :=
  [(0, 14), (0, 3), (0, 0), (0, 3), (0, 0), (0, 0), (0, 0), (0, 39), (0, 6), (0, 50094), (0, 66),
   (0, 22), (0, 55), (0, 95832), (0, 44), (0, 2), (0, 1), (0, 242), (0, 4), (0, 95832), (0, 10296),
   (0, 37026), (0, 51282), (0, 263538), (0, 0), (0, 396), (0, 968), (0, 1452), (0, 13068), (0, 2),
   (0, 847), (0, 2440), (0, 121), (0, 59895), (0, 1331), (0, 0), (0, 18876), (0, 11979),
   (0, 311454), (0, 60984), (0, 0), (0, 39204), (0, 4796), (0, 4356), (0, 7623), (0, 5445),
   (0, 6408), (0, 351384), (0, 2607), (0, 1863), (0, 0), (0, 13068), (0, 2211), (0, 66), (0, 22),
   (0, 679536), (0, 26136), (0, 4356), (0, 11182), (0, 7079), (0, 1006236), (0, 118404),
   (0, 1006236), (0, 2513), (0, 45254), (0, 5660), (0, 4598), (0, 19602), (0, 5448), (0, 8514),
   (0, 52272), (0, 431244), (0, 22330), (0, 3267), (0, 65340), (0, 935), (0, 106722), (0, 130680),
   (0, 11), (0, 0), (0, 792), (0, 4010), (0, 13068), (0, 958320), (0, 47575), (0, 1560), (0, 2475),
   (0, 20691), (0, 17424), (0, 2994), (0, 3278), (0, 32065), (0, 3388), (0, 106722), (0, 3960),
   (0, 37026), (0, 15433), (0, 39886), (0, 69696), (0, 3328), (0, 121968), (0, 235224), (0, 47916),
   (0, 67172), (0, 18612), (0, 118404), (0, 2438), (0, 142808), (0, 87120), (0, 313830), (0, 4356),
   (0, 8712), (0, 12661), (0, 17864), (0, 6732), (0, 3993), (0, 254826), (0, 848601), (0, 16033),
   (0, 138600), (0, 19602), (0, 56628), (0, 17969), (0, 1198791), (0, 243936), (0, 24354),
   (0, 543510), (0, 649044), (0, 326799), (0, 96377), (0, 567), (0, 10989), (0, 4216438),
   (0, 259380), (0, 7975), (0, 16335), (0, 58641), (0, 22022), (0, 81664), (0, 48535), (0, 7920),
   (0, 67964), (0, 8646), (0, 59202), (0, 891), (0, 13398), (0, 4356), (0, 266112), (0, 365904),
   (0, 41421), (0, 379269), (0, 864842), (0, 94661), (0, 15246), (0, 948233)]

theorem joint3_test : jointTest 1 cs 4 248 11 2 0
    (finEnds leg3 leg4) hs3 = true := by
  decide +kernel

/-! ### The joint of the legs 4 and 5 -/

/-- The differences of the two rows. -/
def hs4 : List (ℕ × ℕ) :=
  [(0, 84297), (0, 283989), (0, 0), (0, 283989), (0, 65520), (0, 0), (0, 335724), (0, 527360),
   (0, 332485), (0, 2470514), (0, 252120), (0, 655362), (0, 174732), (0, 718848), (0, 151050),
   (0, 152917), (0, 228399), (0, 7776), (0, 137899), (0, 479232), (0, 168449), (0, 3199568),
   (0, 2378501), (0, 5504256), (0, 0), (0, 43793), (0, 1751184), (0, 5528304), (0, 3348000),
   (0, 48469), (0, 3773880), (0, 198996), (0, 2359296), (0, 9408384), (0, 3965436), (0, 1179649),
   (0, 447265), (0, 46657), (0, 1218528), (0, 6054912), (0, 354478), (0, 674549), (0, 15481),
   (0, 11952841), (0, 7366753), (0, 2617951), (0, 188479), (0, 96515492), (0, 385006), (0, 448092),
   (0, 0), (0, 8822475), (0, 454436), (0, 43540), (0, 168476), (0, 16727731), (0, 29952),
   (0, 1600128), (0, 33825), (0, 874671), (0, 2217544), (0, 44990824), (0, 5309399), (0, 74445),
   (0, 69967), (0, 179671), (0, 5730648), (0, 398000), (0, 430830), (0, 210693), (0, 2022088),
   (0, 6904469), (0, 318767), (0, 9439085), (0, 373323), (0, 225962), (0, 88578389), (0, 2979108),
   (0, 216873), (0, 3318336), (0, 104590), (0, 255668), (0, 3263617), (0, 53410097), (0, 1195277),
   (0, 4242), (0, 427882), (0, 6376730), (0, 31276371), (0, 195509), (0, 223914), (0, 2242432),
   (0, 13107584), (0, 22249948), (0, 209240), (0, 4256310), (0, 1810473), (0, 703329),
   (0, 19641122), (0, 301340), (0, 5634760), (0, 966146), (0, 5543668), (0, 926145), (0, 439642),
   (0, 7470469), (0, 458618), (0, 1019495), (0, 23719243), (0, 460693), (0, 11453760),
   (0, 2202432), (0, 4382772), (0, 3507015), (0, 37908495), (0, 7407578), (0, 6157389),
   (0, 5513942), (0, 262438), (0, 5856157), (0, 4377463), (0, 2028303), (0, 7249708),
   (0, 10179515), (0, 36809176), (0, 770984), (0, 27333191), (0, 15419921), (0, 555522),
   (0, 13959058), (0, 142401), (0, 2193890), (0, 10551646), (0, 17546156), (0, 155964),
   (0, 25283202), (0, 11873194), (0, 1009781), (0, 730367), (0, 2558780), (0, 17912065),
   (0, 47727412), (0, 197713), (0, 10973245), (0, 401129), (0, 685707), (0, 4148732), (0, 7552497),
   (0, 60538966), (0, 247300), (0, 1924183), (0, 9490824), (0, 12303939), (0, 28670843),
   (0, 21774424661)]

theorem joint4_test : jointTest 1 cs 4 248 9 1 8
    (farEnds leg4 (legFar.map Prod.fst)) hs4 = true := by
  decide +kernel

end

end QED.FourLoop.LoopB.NumB.Row
