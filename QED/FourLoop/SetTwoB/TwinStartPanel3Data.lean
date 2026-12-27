/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol7
public import QED.FourLoop.SetTwoB.TwinStartPanel3Sol8
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[4, 20/3]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel3

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, 0x1000003008000438040029940200ea2a0103363c00872cc00049ea900027b8a000129580000⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, 0x8000018040001da02000fc001004aaa8080d42e0041674c00214d6c001081f0000⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, 0x4000009020000990100044340801047004022ce00202706001011b8000⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, 0x8000018040001da02000fc001004aaa8080d42e0041674c00214d6c001081f0000⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, 0x3ffffdc01fffd51c0ffea70c07fa249f03f1831601ecbf3c00f5575000⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, 0x4000009020000ab0100055a4080172b0040390600204b4e00102958000⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, 0x8000048040006180200391201012b880083b67000471af00027914000137200000⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, 0x400001b020002010100100ec08045810040ab120020e1ea00107c08000⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x2000014410001576880090048401dceaa203090a8101f02000⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, 0x4000009020000786100024120800400983ffe96501ff3a2400ff5aa000⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, 0x3ffffbb01fffa9900ffd3dec07f442f003e496a001debf2000efa28000⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x1ffffe1a0fffe24207ff480283fdcf0301fcb65c00fe0fe000⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, 0x7ffffd003fffbf201ffda1a00ff3980807d8b86003b500c001b053c000dbd30000⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, 0x1000004008000680040049d00201deb00107936000939d80005fa180003cf500001b7c00000⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, 0x8000030040003fc020024900100bbcb0082462400443de8002464280011f020000⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, 0x3fffffb81ffffa600fffd0c487ff2a61c3fddb3181fd0b4300fe4de400⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, 0x40000090200009c6100047790801191c04026f880202dd380101626000⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, 0x400002d0200031c8100173880805d720040d4e80021029c001081f0000⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x200000a2100009cf08003e040400c7f8020146880100d4a000⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, 0x3ffffee01fffece00fff779807fdf72003fba64001fb1f4000fdc90000⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x1ffffebc0fffec8a87ff861ac3fe7b4b81fd8e7700fe715400⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, 0x40000090200009c6100047790801191c04026f880202dd380101626000⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, 0x400002d0200031c8100173880805d720040d4e80021029c001081f0000⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x200000a2100009cf08003e040400c7f8020146880100d4a000⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, 0x3ffffee01fffece00fff779807fdf72003fba64001fb1f4000fdc90000⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, 0x3fffffca1ffffbfe0fffdf79e7ff702253fe931ac1fe0ad000fedef680⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x200000145000012098000690c400136286001c819900103230⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, 0x3fffff941ffff9688fffd4c8c7ff696403fedece01fee52200ff95b000⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, 0x4000006c2000097e1000550208018e760404113002059dc001032f1000⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x200000799000075b48002e83040095fa0200f4e601009f7800⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x1fffffca0ffffd4207fff16483ffd8c401ffcc1c00ffe56c00⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x1fffffca0ffffd4207fff16483ffd8c401ffcc1c00ffe56c00⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, 0x7ffffe803fffe1401ffef0e00ffaccf007f0b44003e5318001e6488000f5aa0000⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, 0x3ffffdc01fffd51c0ffea70c07fa249f03f1831601ecbf3c00f5575000⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, 0x8000018040001e30200106b01005004c080eb590041a052002198ba0010ab48000⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, 0x8000048040006180200391201012b880083b67000471af00027914000137200000⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, 0x400001b020002010100100ec08045810040ab120020e1ea00107c08000⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x2000014410001576880090048401dceaa203090a8101f02000⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, 0x4000009020000786100024120800400983ffe96501ff3a2400ff5aa000⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, 0x80000180400019502000a5901001e894080185d003fb0b6001f395e000f7c18000⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x1ffffe1a0fffe24207ff480283fdcf0301fcb65c00fe0fe000⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, 0x7ffffd003fffbf201ffda1a00ff3980807d8b86003b500c001b053c000dbd30000⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, 0x1000004008000680040049d00201deb00107936000939d80005fa180003cf500001b7c00000⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, 0x8000048040005d6020034500101067580831a520045a5340025b19400127210000⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, 0x3fffffb81ffffa600fffd0c487ff2a61c3fddb3181fd0b4300fe4de400⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, 0x40000090200009c6100047790801191c04026f880202dd380101626000⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, 0x400002d0200031c8100173880805d720040d4e80021029c001081f0000⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x200000a2100009cf08003e040400c7f8020146880100d4a000⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x1ffffebc0fffec8a87ff861ac3fe7b4b81fd8e7700fe715400⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, 0x40000090200009c6100047790801191c04026f880202dd380101626000⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, 0x400002d0200031c8100173880805d720040d4e80021029c001081f0000⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x200000a2100009cf08003e040400c7f8020146880100d4a000⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, 0x8000009040000b1c20005eb61001c2bd080507af840893040208046c0103263400⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, 0x3fffffca1ffffbfe0fffdf79e7ff702253fe931ac1fe0ad000fedef680⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, 0x3fffff941ffff9688fffd4c8c7ff696403fedece01fee52200ff95b000⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, 0x4000006c2000097e1000550208018e760404113002059dc001032f1000⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x200000799000075b48002e83040095fa0200f4e601009f7800⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x1fffffca0ffffd4207fff16483ffd8c401ffcc1c00ffe56c00⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x1fffffca0ffffd4207fff16483ffd8c401ffcc1c00ffe56c00⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, 0x3ffffee01fffece00fff779807fdf72003fba64001fb1f4000fdc90000⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, 0x8000018040001c802000e8e010042240080b3a0004121b00020ff6000105e80000⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, 0x10000040080005a004003770020138380104485000899100004d38c0002a4b8000137200000⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, 0x8000018040001f8020011d601005a54008113a00041f8f00021ffe00010dc80000⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, 0x40000090200008b8100038d00800c600040180c0020187800100a20000⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, 0x40000090200008b8100038d00800c600040180c0020187800100a20000⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, 0x8000018040001bc02000dda01003dad0080a46a004104b80020e268001052b0000⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, 0x8000018040001ec020010f2010053310080f4bc0041ace800219b780010a560000⟩

/-- The equation of index 0. -/
def eqn0 : Row :=
  ⟨1, nil, []⟩

/-- The equation of index 1. -/
def eqn1 : Row :=
  ⟨38, nil, [nil, co1_1]⟩

/-- The equation of index 2. -/
def eqn2 : Row :=
  ⟨38, nil, [nil, co2_1]⟩

/-- The equation of index 3. -/
def eqn3 : Row :=
  ⟨37, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨38, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

/-- The equation of index 5. -/
def eqn5 : Row :=
  ⟨38, nil, [co5_0, nil, nil, nil, co5_4, co5_5, co5_6]⟩

/-- The equation of index 6. -/
def eqn6 : Row :=
  ⟨38, nil, [co6_0, nil, nil, nil, co6_4, co6_5, co6_6]⟩

/-- The equation of index 7. -/
def eqn7 : Row :=
  ⟨38, nil, [co7_0, nil, nil, nil, co7_4, co7_5, co7_6, co7_7]⟩

/-- The equation of index 8. -/
def eqn8 : Row :=
  ⟨38, nil, [co8_0, nil, nil, nil, co8_4, co8_5, co8_6, nil, co8_8]⟩

/-- The equation of index 9. -/
def eqn9 : Row :=
  ⟨38, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

/-- The equation of index 10. -/
def eqn10 : Row :=
  ⟨38, nil, [nil, nil, nil, co10_3, co10_4, nil, nil, nil, nil, nil, co10_10, co10_11, co10_12]⟩

/-- The equation of index 11. -/
def eqn11 : Row :=
  ⟨39, nil, [nil, nil, nil, co11_3, nil, co11_5, nil, nil, nil, nil, co11_10, co11_11, co11_12]⟩

/-- The equation of index 12. -/
def eqn12 : Row :=
  ⟨38, nil, [nil, nil, nil, co12_3, nil, nil, co12_6, nil, nil, nil, co12_10, co12_11, co12_12]⟩

/-- The equation of index 13. -/
def eqn13 : Row :=
  ⟨38, nil, [nil, nil, nil, co13_3, nil, nil, nil, co13_7, nil, nil, co13_10, co13_11, co13_12,
    co13_13]⟩

/-- The equation of index 14. -/
def eqn14 : Row :=
  ⟨38, nil, [nil, nil, nil, co14_3, nil, nil, nil, nil, co14_8, nil, co14_10, co14_11, co14_12,
    nil, co14_14]⟩

/-- The equation of index 15. -/
def eqn15 : Row :=
  ⟨38, nil, [nil, nil, co15_2, co15_3, nil, nil, nil, nil, nil, co15_9, co15_10, co15_11, co15_12,
    co15_13, co15_14, co15_15]⟩

/-- The equation of index 16. -/
def eqn16 : Row :=
  ⟨38, nil, [co16_0]⟩

/-- The equation of index 17. -/
def eqn17 : Row :=
  ⟨38, nil, [co17_0]⟩

/-- The equation of index 18. -/
def eqn18 : Row :=
  ⟨37, nil, [co18_0]⟩

/-- The equation of index 19. -/
def eqn19 : Row :=
  ⟨38, nil, [co19_0]⟩

/-- The equation of index 20. -/
def eqn20 : Row :=
  ⟨38, nil, [nil, co20_1]⟩

/-- The equation of index 21. -/
def eqn21 : Row :=
  ⟨38, nil, [nil, nil, co21_2]⟩

/-- The equation of index 22. -/
def eqn22 : Row :=
  ⟨38, nil, [nil, nil, co22_2]⟩

/-- The equation of index 23. -/
def eqn23 : Row :=
  ⟨38, nil, [nil, nil, co23_2]⟩

/-- The equation of index 24. -/
def eqn24 : Row :=
  ⟨38, nil, [nil, nil, nil, co24_3]⟩

/-- The equation of index 25. -/
def eqn25 : Row :=
  ⟨37, nil, [nil, nil, nil, co25_3]⟩

/-- The equation of index 26. -/
def eqn26 : Row :=
  ⟨38, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, co33_5]⟩

/-- The equation of index 34. -/
def eqn34 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, co34_6]⟩

/-- The equation of index 35. -/
def eqn35 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, co35_6]⟩

/-- The equation of index 36. -/
def eqn36 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, co36_6]⟩

/-- The equation of index 37. -/
def eqn37 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

/-- The equation of index 41. -/
def eqn41 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co41_10]⟩

/-- The equation of index 42. -/
def eqn42 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co42_10]⟩

/-- The equation of index 43. -/
def eqn43 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co43_10]⟩

/-- The equation of index 44. -/
def eqn44 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co44_10]⟩

/-- The equation of index 45. -/
def eqn45 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co45_11]⟩

/-- The equation of index 46. -/
def eqn46 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

/-- The equation of index 54. -/
def eqn54 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co54_14]⟩

/-- The equation of index 55. -/
def eqn55 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co55_15]⟩

/-- The equations. -/
def eqs : List Row :=
  [eqn0, eqn1, eqn2, eqn3, eqn4, eqn5, eqn6, eqn7, eqn8, eqn9, eqn10, eqn11, eqn12, eqn13, eqn14,
    eqn15, eqn16, eqn17, eqn18, eqn19, eqn20, eqn21, eqn22, eqn23, eqn24, eqn25, eqn26, eqn27,
    eqn28, eqn29, eqn30, eqn31, eqn32, eqn33, eqn34, eqn35, eqn36, eqn37, eqn38, eqn39, eqn40,
    eqn41, eqn42, eqn43, eqn44, eqn45, eqn46, eqn47, eqn48, eqn49, eqn50, eqn51, eqn52, eqn53,
    eqn54, eqn55]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [8, 35, 34, 41, 37, 10, 116, 61, 44, 44, 6245, 1325, 20543, 1597, 1456, 942, 3, 2, 2, 3, 5, 7,
    5, 5, 11, 9, 13, 10, 7, 6, 11, 2, 2, 3, 26, 24, 34, 14, 9, 82, 1094, 595, 6734, 533, 1580,
    104, 336, 2734, 5770, 280, 18, 126, 255, 16, 123, 165]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel3

end
