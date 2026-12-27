/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol7
public import QED.FourLoop.SetTwoB.TwinStartPanel5Sol8
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[2, 8/3]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel5

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, (join 352 [
    0x10000000188000005104000078002000656041003497670810bdaeb0431a3523024c6c908c12d814c4b8])⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, 0x80000000c40000023a200002df31000211a28800e063044035beb5e2066a50c910472a7378⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, 0x4000000122000002e210000322f88001d43f0400925aee20152920210106c4208⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, 0x80000000c40000023a200002df31000211a28800e063044035beb5e2066a50c910472a7378⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, 0x3ffffffb81fffff2260fffedb2f07ff2b12f03fa7142701ec4623fe0e423c6d70⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, 0x400000012200000372100004867880034467040159f6ae204b9ffd2106802f788⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, 0x8000000244000007c220000bb4d1000a05ca880538a76c41a1ee2062474bb20f1502cf4238⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, 0x400000036200000a5610000d93688009cd3504040de40a20e2dff76113808e698⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x2000000a2100001cb008001fb9f04010fa430204558db210692ffdc0⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, 0x4000000122000001dd1000008dc07fff675e83ff8b25321fe4715f90fdd9432b0⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, 0x3ffffff761ffffe3560fffda48687fe708f503f75411ca1e8506f760e71a9bd98⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x1ffffff0d0ffffd9df87ffdae9483feea4f1c1fc2173b10facf0bd18⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, 0x7ffffffe83fffffad81ffff83e60fff9619007fc9083983eee2f5781d185177a0cbfe843c0⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, (join 352 [
    0x1000000008800000220400003ef8200042a381002c04e308126fa8e044b62f9f82a8db8c8819cbd5c208])⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, 0x800000018400000504200007536100060da1080306ef8840e691d2c22506e8e2127011cd30⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, 0x3fffffff71fffffe230ffffd62347ffdfdf683ff1da1e11fcafe8e30fb1679f6c⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, 0x4000000122000002fd10000365a0800219468400b7c822201f5f6991020d88410⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, 0x40000005a200000f661000121cf8800ba981040439173620c91da3610eb6507c8⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x200000051100000c7f88000cf16840070479c201ea2dc5103144c618⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, 0x3ffffffdc1fffffa3c0ffff9ba107ffc578203fedb4a241fd5adbfc0fdf277bf0⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x1ffffff5e0ffffe75207ffe6d3703ff29e4501fc7757b60fab8a1a20⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, 0x4000000122000002fd10000365a0800219468400b7c822201f5f6991020d88410⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, 0x40000005a200000f661000121cf8800ba981040439173620c91da3610eb6507c8⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x200000051100000c7f88000cf16840070479c201ea2dc5103144c618⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, 0x3ffffffdc1fffffa3c0ffff9ba107ffc578203fedb4a241fd5adbfc0fdf277bf0⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, 0x3fffffff95fffffeb54ffffe407f7ffeae3263ff6b56e4dfdc804894fc90823c9⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x20000000a30000015d5800013f414000951dca00204215b001f36b39⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, 0x3fffffff29fffffe20cffffe3b547fff239563ffcd523c9ffcefa9dd00448c350⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, 0x40000000da00000352900004f3f28003e061c401b1c9aea061a66fe9087d8865e⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x20000003cd0000095fa80009b50e4005435b52016fa253d024f39492⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x1ffffffe50fffffce387fffd88083fff07dbc1ffd6d1a90ffddb9e58⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x1ffffffe50fffffce387fffd88083fff07dbc1ffd6d1a90ffddb9e58⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, 0x7fffffff43fffffda21ffffcc490fffd89fe87fee5151c3fb7f5ec61f6f08b330f97fd0878⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, 0x3ffffffb81fffff2260fffedb2f07ff2b12f03fa7142701ec4623fe0e423c6d70⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, 0x80000000c40000024c200003165100025a0a080114a974404b5e20c20b24509b10af2d6b00⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, 0x8000000244000007c220000bb4d1000a05ca880538a76c41a1ee2062474bb20f1502cf4238⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, 0x400000036200000a5610000d93688009cd3504040de40a20e2dff76113808e698⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x2000000a2100001cb008001fb9f04010fa430204558db210692ffdc0⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, 0x4000000122000001dd1000008dc07fff675e83ff8b25321fe4715f90fdd9432b0⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, 0x80000000c4000001b02000011490ffffb62907ff50f2543faaffd281eebac03f0eb8d43110⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x1ffffff0d0ffffd9df87ffdae9483feea4f1c1fc2173b10facf0bd18⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, 0x7ffffffe83fffffad81ffff83e60fff9619007fc9083983eee2f5781d185177a0cbfe843c0⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, (join 352 [
    0x1000000008800000220400003ef8200042a381002c04e308126fa8e044b62f9f82a8db8c8819cbd5c208])⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, 0x80000002440000073e20000a329100081f438803e7528c411c5088a22b7139ab12b73c40a8⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, 0x3fffffff71fffffe230ffffd62347ffdfdf683ff1da1e11fcafe8e30fb1679f6c⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, 0x4000000122000002fd10000365a0800219468400b7c822201f5f6991020d88410⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, 0x40000005a200000f661000121cf8800ba981040439173620c91da3610eb6507c8⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x200000051100000c7f88000cf16840070479c201ea2dc5103144c618⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x1ffffff5e0ffffe75207ffe6d3703ff29e4501fc7757b60fab8a1a20⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, 0x4000000122000002fd10000365a0800219468400b7c822201f5f6991020d88410⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, 0x40000005a200000f661000121cf8800ba981040439173620c91da3610eb6507c8⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x200000051100000c7f88000cf16840070479c201ea2dc5103144c618⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, 0x800000004c000000d5e0000115630000c9b97800569d19c0151fa87602910ca2701cd44cf5⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, 0x3fffffff95fffffeb54ffffe407f7ffeae3263ff6b56e4dfdc804894fc90823c9⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, 0x3fffffff29fffffe20cffffe3b547fff239563ffcd523c9ffcefa9dd00448c350⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, 0x40000000da00000352900004f3f28003e061c401b1c9aea061a66fe9087d8865e⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x20000003cd0000095fa80009b50e4005435b52016fa253d024f39492⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x1ffffffe50fffffce387fffd88083fff07dbc1ffd6d1a90ffddb9e58⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x1ffffffe50fffffce387fffd88083fff07dbc1ffd6d1a90ffddb9e58⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, 0x3ffffffdc1fffffa3c0ffff9ba107ffc578203fedb4a241fd5adbfc0fdf277bf0⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, 0x80000000c40000021620000282f10001ad438800a5db24402373582203c52cc5102651ef68⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, (join 352 [
    0x10000000088000001b0400002800200021cac1001187cd0805948f904108bc61021979858410f2b196e8])⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, 0x80000000c40000027620000384f10002d68b8801609e244064dea2220f5cc9e510f2b196e8⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, 0x4000000122000002761000024e588001256104004a971e2008e34a610060cefe8⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, 0x4000000122000002761000024e588001256104004a971e2008e34a610060cefe8⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, 0x80000000c4000001fe20000251710001807988009063e4401e25a9a20326972d101fa7dc08⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, 0x80000000c40000025e2000033b710002760188011aeae440480a13a2090f74cd106802f788⟩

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
  ⟨40, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨42, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

/-- The equation of index 5. -/
def eqn5 : Row :=
  ⟨41, nil, [co5_0, nil, nil, nil, co5_4, co5_5, co5_6]⟩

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
  ⟨42, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

/-- The equation of index 10. -/
def eqn10 : Row :=
  ⟨42, nil, [nil, nil, nil, co10_3, co10_4, nil, nil, nil, nil, nil, co10_10, co10_11, co10_12]⟩

/-- The equation of index 11. -/
def eqn11 : Row :=
  ⟨42, nil, [nil, nil, nil, co11_3, nil, co11_5, nil, nil, nil, nil, co11_10, co11_11, co11_12]⟩

/-- The equation of index 12. -/
def eqn12 : Row :=
  ⟨42, nil, [nil, nil, nil, co12_3, nil, nil, co12_6, nil, nil, nil, co12_10, co12_11, co12_12]⟩

/-- The equation of index 13. -/
def eqn13 : Row :=
  ⟨42, nil, [nil, nil, nil, co13_3, nil, nil, nil, co13_7, nil, nil, co13_10, co13_11, co13_12,
    co13_13]⟩

/-- The equation of index 14. -/
def eqn14 : Row :=
  ⟨42, nil, [nil, nil, nil, co14_3, nil, nil, nil, nil, co14_8, nil, co14_10, co14_11, co14_12,
    nil, co14_14]⟩

/-- The equation of index 15. -/
def eqn15 : Row :=
  ⟨42, nil, [nil, nil, co15_2, co15_3, nil, nil, nil, nil, nil, co15_9, co15_10, co15_11, co15_12,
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
  ⟨42, nil, [co19_0]⟩

/-- The equation of index 20. -/
def eqn20 : Row :=
  ⟨41, nil, [nil, co20_1]⟩

/-- The equation of index 21. -/
def eqn21 : Row :=
  ⟨41, nil, [nil, nil, co21_2]⟩

/-- The equation of index 22. -/
def eqn22 : Row :=
  ⟨41, nil, [nil, nil, co22_2]⟩

/-- The equation of index 23. -/
def eqn23 : Row :=
  ⟨41, nil, [nil, nil, co23_2]⟩

/-- The equation of index 24. -/
def eqn24 : Row :=
  ⟨40, nil, [nil, nil, nil, co24_3]⟩

/-- The equation of index 25. -/
def eqn25 : Row :=
  ⟨40, nil, [nil, nil, nil, co25_3]⟩

/-- The equation of index 26. -/
def eqn26 : Row :=
  ⟨42, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, co33_5]⟩

/-- The equation of index 34. -/
def eqn34 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, co34_6]⟩

/-- The equation of index 35. -/
def eqn35 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, co35_6]⟩

/-- The equation of index 36. -/
def eqn36 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, co36_6]⟩

/-- The equation of index 37. -/
def eqn37 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

/-- The equation of index 41. -/
def eqn41 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co41_10]⟩

/-- The equation of index 42. -/
def eqn42 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co42_10]⟩

/-- The equation of index 43. -/
def eqn43 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co43_10]⟩

/-- The equation of index 44. -/
def eqn44 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co44_10]⟩

/-- The equation of index 45. -/
def eqn45 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co45_11]⟩

/-- The equation of index 46. -/
def eqn46 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

/-- The equation of index 54. -/
def eqn54 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co54_14]⟩

/-- The equation of index 55. -/
def eqn55 : Row :=
  ⟨42, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co55_15]⟩

/-- The equations. -/
def eqs : List Row :=
  [eqn0, eqn1, eqn2, eqn3, eqn4, eqn5, eqn6, eqn7, eqn8, eqn9, eqn10, eqn11, eqn12, eqn13, eqn14,
    eqn15, eqn16, eqn17, eqn18, eqn19, eqn20, eqn21, eqn22, eqn23, eqn24, eqn25, eqn26, eqn27,
    eqn28, eqn29, eqn30, eqn31, eqn32, eqn33, eqn34, eqn35, eqn36, eqn37, eqn38, eqn39, eqn40,
    eqn41, eqn42, eqn43, eqn44, eqn45, eqn46, eqn47, eqn48, eqn49, eqn50, eqn51, eqn52, eqn53,
    eqn54, eqn55]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [8, 19, 19, 20, 157, 44, 287, 62, 30, 25, 5320, 1355, 9859, 976, 1022, 599, 3, 2, 2, 3, 3, 4, 3,
    3, 6, 5, 7, 12, 5, 4, 33, 2, 2, 10, 13, 13, 60, 8, 5, 40, 524, 285, 3221, 256, 1101, 50, 281,
    1308, 2760, 135, 10, 61, 123, 8, 60, 80]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel5

end
