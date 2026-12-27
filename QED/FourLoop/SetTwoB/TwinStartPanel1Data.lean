/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel1Sol7
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[12, 20]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel1

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, (join 352 [
    0x100000510080005bf804002db1c0200cf98a01024d76c00842f0c00044bfe300023145200010df700000])⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, 0x8000028804000284a02001131001004140a808094af20040cb54400209a784001032460000⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, 0x400000510200004530100018a7408004b0900400808a002007572001002cb0000⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, 0x8000028804000284a02001131001004140a808094af20040cb54400209a784001032460000⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, 0x3ffffebc01fffedd540fff9313c07fea2cf503fd88b3a01fd9dcf400ff09b6000⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, 0x40000051020000489010001b264080056e5004009cd200200974a001003cf0000⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, 0x80000798040007db8020037d760100dcd7000820ce100042edab0002253b400010cb200000⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, 0x400000f3020000d9b010005172c080104af00401d67600201c5de00100b6d0000⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x2000003cc100002ec688000e5f98400233f3a2002b19e81001505400⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, 0x400000510200003f1210001418a0800356f884004da9f020039e7c010010fe000⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, 0x3ffffd9301fffdc6300fff2722c07fd42e9003fb0af6001fb3c96000fe1a10000⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x1fffffa4e0ffffbc4a07ffebecb83ffd081901ffc7f8400ffe5a2000⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, 0x7ffffaf003fffac4201ffdad5e00ff6d268807ea349a003e0e664001e74f74000f796e0000⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, (join 352 [
    0x1000014400800187800400cee500203e7690010bc8c200096c3080005b793800032f1b000015b6800000])⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, 0x8000051004000531c02002499001008f74b008151d9c0041ddff80021781f800107ef40000⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, 0x3fffffd781ffffdae00ffff1cc487ffd18e343ffaa66281ffabb1900ffdd57800⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, 0x4000005102000045d21000191f108004d424040085d7802007bca801002fbc000⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, 0x400001950200015fd810007fa2808018bee00402b43000202867400100fbe0000⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x2000001e6100001677080006abc04000fe8802001309801000924000⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, 0x3fffff5e01ffff75a00fffceb1807ff69ee003fefeec001ff151c000ffa6a0000⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x1fffffc340ffffd33a87fff2c1643ffe08b881ffda87500ffee19800⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, 0x4000005102000045d21000191f108004d424040085d7802007bca801002fbc000⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, 0x400001950200015fd810007fa2808018bee00402b43000202867400100fbe0000⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x2000001e6100001677080006abc04000fe8802001309801000924000⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, 0x3fffff5e01ffff75a00fffceb1807ff69ee003fefeec001ff151c000ffa6a0000⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, 0x3fffffe1a1ffffe4ca0ffff5cb1e7ffdf2d573ffc45b681ffc5f2f00ffe85ce80⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x20000003cd000002b5980000c6b440001c8e6600020e8a90000f2fd0⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, 0x3fffffc341ffffcdd98fffeebb2c7ffcd3c003ffac15601ffb61d600ffe4f5800⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, 0x4000003cc200003ada10001781a08004f8720400968b802009762001003f39000⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x20000016c9000010d948000500d04000bee602000e472010006db000⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x1ffffff5e0fffff90a07fffe14183fffbbea01fffb47c00fffde7c00⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x1ffffff5e0fffff90a07fffe14183fffbbea01fffb47c00fffde7c00⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, 0x7ffffd7803fffd71401ffee44a00ffbbaa7007f61efc003f249a8001f56d98000fc8240000⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, 0x3ffffebc01fffedd540fff9313c07fea2cf503fd88b3a01fd9dcf400ff09b6000⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, 0x8000028804000289b020011799010042f30c0809a1d70040d52160020a3ece001036150000⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, 0x80000798040007db8020037d760100dcd7000820ce100042edab0002253b400010cb200000⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, 0x400000f3020000d9b010005172c080104af00401d67600201c5de00100b6d0000⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x2000003cc100002ec688000e5f98400233f3a2002b19e81001505400⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, 0x400000510200003f1210001418a0800356f884004da9f020039e7c010010fe000⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, 0x800002880400025dd02000ef73010033b2d408068ddb00407c03a00204e41a001013e70000⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x1fffffa4e0ffffbc4a07ffebecb83ffd081901ffc7f8400ffe5a2000⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, 0x7ffffaf003fffac4201ffdad5e00ff6d268807ea349a003e0e664001e74f74000f796e0000⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, (join 352 [
    0x1000014400800187800400cee500203e7690010bc8c200096c3080005b793800032f1b000015b6800000])⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, 0x80000798040007b66020035ca00100d0b558081e688e0042a953c00221297c0010b13a0000⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, 0x3fffffd781ffffdae00ffff1cc487ffd18e343ffaa66281ffabb1900ffdd57800⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, 0x4000005102000045d21000191f108004d424040085d7802007bca801002fbc000⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, 0x400001950200015fd810007fa2808018bee00402b43000202867400100fbe0000⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x2000001e6100001677080006abc04000fe8802001309801000924000⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x1fffffc340ffffd33a87fff2c1643ffe08b881ffda87500ffee19800⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, 0x4000005102000045d21000191f108004d424040085d7802007bca801002fbc000⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, 0x400001950200015fd810007fa2808018bee00402b43000202867400100fbe0000⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x2000001e6100001677080006abc04000fe8802001309801000924000⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, 0x800000f3040000f1bc200067302100187f3508037e06a8404c83ae0203a389c01012fbc400⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, 0x3fffffe1a1ffffe4ca0ffff5cb1e7ffdf2d573ffc45b681ffc5f2f00ffe85ce80⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, 0x3fffffc341ffffcdd98fffeebb2c7ffcd3c003ffac15601ffb61d600ffe4f5800⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, 0x4000003cc200003ada10001781a08004f8720400968b802009762001003f39000⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x20000016c9000010d948000500d04000bee602000e472010006db000⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x1ffffff5e0fffff90a07fffe14183fffbbea01fffb47c00fffde7c00⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x1ffffff5e0fffff90a07fffe14183fffbbea01fffb47c00fffde7c00⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, 0x3fffff5e01ffff75a00fffceb1807ff69ee003fefeec001ff151c000ffa6a0000⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, 0x800002880400027a8020010a6a01003e2bc00808b4e00040bb43000208bca000102cb00000⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, (join 352 [
    0x100001440080016fe00400b6c7002033e628010935db00090bc3000052ff8c0002c5148000137dc00000])⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, 0x800002880400029580200121c201004698c0080a54e00040e87700020b5c2000103cf00000⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, 0x4000005102000042a8100016e3008004320004006ecc0020061880010023c0000⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, 0x4000005102000042a8100016e3008004320004006ecc0020061880010023c0000⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, 0x8000028804000273c0200104ee01003c4f5008085e7e0040b2710002084198001029e50000⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, 0x800002880400028ec020011bb601004455900809e1040040db6580020a9268001037dc0000⟩

/-- The equation of index 0. -/
def eqn0 : Row :=
  ⟨1, nil, []⟩

/-- The equation of index 1. -/
def eqn1 : Row :=
  ⟨41, nil, [nil, co1_1]⟩

/-- The equation of index 2. -/
def eqn2 : Row :=
  ⟨41, nil, [nil, co2_1]⟩

/-- The equation of index 3. -/
def eqn3 : Row :=
  ⟨41, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨41, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

/-- The equation of index 5. -/
def eqn5 : Row :=
  ⟨40, nil, [co5_0, nil, nil, nil, co5_4, co5_5, co5_6]⟩

/-- The equation of index 6. -/
def eqn6 : Row :=
  ⟨41, nil, [co6_0, nil, nil, nil, co6_4, co6_5, co6_6]⟩

/-- The equation of index 7. -/
def eqn7 : Row :=
  ⟨41, nil, [co7_0, nil, nil, nil, co7_4, co7_5, co7_6, co7_7]⟩

/-- The equation of index 8. -/
def eqn8 : Row :=
  ⟨41, nil, [co8_0, nil, nil, nil, co8_4, co8_5, co8_6, nil, co8_8]⟩

/-- The equation of index 9. -/
def eqn9 : Row :=
  ⟨41, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

/-- The equation of index 10. -/
def eqn10 : Row :=
  ⟨41, nil, [nil, nil, nil, co10_3, co10_4, nil, nil, nil, nil, nil, co10_10, co10_11, co10_12]⟩

/-- The equation of index 11. -/
def eqn11 : Row :=
  ⟨40, nil, [nil, nil, nil, co11_3, nil, co11_5, nil, nil, nil, nil, co11_10, co11_11, co11_12]⟩

/-- The equation of index 12. -/
def eqn12 : Row :=
  ⟨41, nil, [nil, nil, nil, co12_3, nil, nil, co12_6, nil, nil, nil, co12_10, co12_11, co12_12]⟩

/-- The equation of index 13. -/
def eqn13 : Row :=
  ⟨41, nil, [nil, nil, nil, co13_3, nil, nil, nil, co13_7, nil, nil, co13_10, co13_11, co13_12,
    co13_13]⟩

/-- The equation of index 14. -/
def eqn14 : Row :=
  ⟨41, nil, [nil, nil, nil, co14_3, nil, nil, nil, nil, co14_8, nil, co14_10, co14_11, co14_12,
    nil, co14_14]⟩

/-- The equation of index 15. -/
def eqn15 : Row :=
  ⟨41, nil, [nil, nil, co15_2, co15_3, nil, nil, nil, nil, nil, co15_9, co15_10, co15_11, co15_12,
    co15_13, co15_14, co15_15]⟩

/-- The equation of index 16. -/
def eqn16 : Row :=
  ⟨41, nil, [co16_0]⟩

/-- The equation of index 17. -/
def eqn17 : Row :=
  ⟨40, nil, [co17_0]⟩

/-- The equation of index 18. -/
def eqn18 : Row :=
  ⟨40, nil, [co18_0]⟩

/-- The equation of index 19. -/
def eqn19 : Row :=
  ⟨41, nil, [co19_0]⟩

/-- The equation of index 20. -/
def eqn20 : Row :=
  ⟨40, nil, [nil, co20_1]⟩

/-- The equation of index 21. -/
def eqn21 : Row :=
  ⟨40, nil, [nil, nil, co21_2]⟩

/-- The equation of index 22. -/
def eqn22 : Row :=
  ⟨41, nil, [nil, nil, co22_2]⟩

/-- The equation of index 23. -/
def eqn23 : Row :=
  ⟨40, nil, [nil, nil, co23_2]⟩

/-- The equation of index 24. -/
def eqn24 : Row :=
  ⟨40, nil, [nil, nil, nil, co24_3]⟩

/-- The equation of index 25. -/
def eqn25 : Row :=
  ⟨40, nil, [nil, nil, nil, co25_3]⟩

/-- The equation of index 26. -/
def eqn26 : Row :=
  ⟨40, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, co33_5]⟩

/-- The equation of index 34. -/
def eqn34 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, co34_6]⟩

/-- The equation of index 35. -/
def eqn35 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, co35_6]⟩

/-- The equation of index 36. -/
def eqn36 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, co36_6]⟩

/-- The equation of index 37. -/
def eqn37 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

/-- The equation of index 41. -/
def eqn41 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co41_10]⟩

/-- The equation of index 42. -/
def eqn42 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co42_10]⟩

/-- The equation of index 43. -/
def eqn43 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co43_10]⟩

/-- The equation of index 44. -/
def eqn44 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co44_10]⟩

/-- The equation of index 45. -/
def eqn45 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co45_11]⟩

/-- The equation of index 46. -/
def eqn46 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

/-- The equation of index 54. -/
def eqn54 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co54_14]⟩

/-- The equation of index 55. -/
def eqn55 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co55_15]⟩

/-- The equations. -/
def eqs : List Row :=
  [eqn0, eqn1, eqn2, eqn3, eqn4, eqn5, eqn6, eqn7, eqn8, eqn9, eqn10, eqn11, eqn12, eqn13, eqn14,
    eqn15, eqn16, eqn17, eqn18, eqn19, eqn20, eqn21, eqn22, eqn23, eqn24, eqn25, eqn26, eqn27,
    eqn28, eqn29, eqn30, eqn31, eqn32, eqn33, eqn34, eqn35, eqn36, eqn37, eqn38, eqn39, eqn40,
    eqn41, eqn42, eqn43, eqn44, eqn45, eqn46, eqn47, eqn48, eqn49, eqn50, eqn51, eqn52, eqn53,
    eqn54, eqn55]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [9, 20, 26, 55, 23, 8, 153, 52, 15, 33, 1078, 138, 9203, 589, 849, 251, 3, 2, 2, 3, 4, 7, 6, 5,
    14, 11, 16, 6, 5, 5, 7, 2, 2, 3, 33, 31, 44, 14, 10, 109, 274, 210, 3555, 194, 305, 25, 39,
    1656, 2601, 150, 7, 106, 216, 10, 153, 64]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel1

end
