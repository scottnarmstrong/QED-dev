/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol7
public import QED.FourLoop.SetTwoB.TwinStartPanel4Sol8
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[8/3, 4]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel4

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, 0x2000000608000063020002cc40800b8ef0201d9970082f9439022e48fbc098a2c7502571520a0⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, 0x800000182000015c0800088682001dd780803e30e8204bc3fc0830eda9820caaa300⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, 0x2000000908000070820002517080068df0200a36770807fc9082025ffe90⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, 0x800000182000015c0800088682001dd780803e30e8204bc3fc0830eda9820caaa300⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, 0x1fffffdc07fffdf3c1fff34e707fd513481facebce07a9ddc7c1db6ce2f0⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, 0x200000090800008282000324f0800a923020144f270814d6fa8208b55010⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, 0x800000482000049e080020f8820084c7e08144901821de202a09853581828586cba0⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, 0x2000001b080001878200096ed0801fb690203ced75083e84ef821a1ff030⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x80000144200010b7880056bf8200dbf990810e7ac4207f57cf8⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, 0x200000090800004fe20000c9a87fff96641ffb5fa807f96581e1fd104148⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, 0x1fffffbb07fffbcf81ffe5dad07fac75901f709315078330b781d4ffb030⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x7ffffe1a1fffe96087ff968ec1ff109e707ef88b7a1f9035d88⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, 0x7fffffd01ffffcee07ffea2201ffa82da07f29f9501ec5c3420701288c01a8eadf60⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, 0x2000000408000050020002ba00800d9680202a4a680853ddc00266c3a400c67de880348fa7b40⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, 0x8000003020000300080014d9020051888080c0e25021119e7008d5297f0245aa8080⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, 0x1ffffffb87ffffba41fffe37d07ff9acfc1ff32d2087f2132801f9d336f0⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, 0x2000000908000073e20002791880074ebc200c1b18080a658462038ffdd8⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, 0x2000002d0800025202000d09508027cd202044bb87083e6d0c0216f54770⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x800000a22000076f8800242642005ade308073adba2038ffdd8⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, 0x1fffffee07ffff1f01fffb5d207ff2e4201feb931207f006df01fb4002e0⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x7ffffebc1ffff14987ffb95cc1ff5139a07f26a8981f9966a48⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, 0x2000000908000073e20002791880074ebc200c1b18080a658462038ffdd8⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, 0x2000002d0800025202000d09508027cd202044bb87083e6d0c0216f54770⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x800000a22000076f8800242642005ade308073adba2038ffdd8⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, 0x1fffffee07ffff1f01fffb5d207ff2e4201feb931207f006df01fb4002e0⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, 0x1ffffffca7ffffcf11fffecb9c7ffbcf111ff78f1067f6c39d61fbcea7f4⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x80000014600000d4a80003a0fa0008154c8008bb2c600349d6a⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, 0x1ffffff947ffffb4e9fffe9f1a7ffc984d1ffb9a1187fd7df149ffa84efa⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, 0x20000006c80000798200034f8c800c145820189824481a3565020b3096c4⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x80000079a0000593a8001b1cb2004426a48056c24ba02abfe62⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x7fffffca1ffffe0c87fff86ec1fff144707ff29aca1ffb9d8c8⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x7fffffca1ffffe0c87fff86ec1fff144707ff29aca1ffb9d8c8⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, 0x7fffffe81ffffe9207fff69881ffdd85a07fb4b3381f9fcf1607bf193581ee955fe0⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, 0x1fffffdc07fffdf3c1fff34e707fd513481facebce07a9ddc7c1db6ce2f0⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, 0x800000182000016508000909020020fc708048c318206013230845c4a402155ff310⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, 0x800000482000049e080020f8820084c7e08144901821de202a09853581828586cba0⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, 0x2000001b080001878200096ed0801fb690203ced75083e84ef821a1ff030⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x80000144200010b7880056bf8200dbf990810e7ac4207f57cf8⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, 0x200000090800004fe20000c9a87fff96641ffb5fa807f96581e1fd104148⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, 0x800000182000011708000456020003b2507feaa6781fbc571107b41e6101e1aa5330⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x7ffffe1a1fffe96087ff968ec1ff109e707ef88b7a1f9035d88⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, 0x7fffffd01ffffcee07ffea2201ffa82da07f29f9501ec5c3420701288c01a8eadf60⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, 0x2000000408000050020002ba00800d9680202a4a680853ddc00266c3a400c67de880348fa7b40⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, 0x800000482000045c08001d5f82006f600080ff1338215d626c090617288252552380⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, 0x1ffffffb87ffffba41fffe37d07ff9acfc1ff32d2087f2132801f9d336f0⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, 0x2000000908000073e20002791880074ebc200c1b18080a658462038ffdd8⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, 0x2000002d0800025202000d09508027cd202044bb87083e6d0c0216f54770⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x800000a22000076f8800242642005ade308073adba2038ffdd8⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x7ffffebc1ffff14987ffb95cc1ff5139a07f26a8981f9966a48⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, 0x2000000908000073e20002791880074ebc200c1b18080a658462038ffdd8⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, 0x2000002d0800025202000d09508027cd202044bb87083e6d0c0216f54770⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x800000a22000076f8800242642005ade308073adba2038ffdd8⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, 0x800000092000008288000335d2000b50088017cb6b201d553788132f72f205062458⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, 0x1ffffffca7ffffcf11fffecb9c7ffbcf111ff78f1067f6c39d61fbcea7f4⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, 0x1ffffff947ffffb4e9fffe9f1a7ffc984d1ffb9a1187fd7df149ffa84efa⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, 0x20000006c80000798200034f8c800c145820189824481a3565020b3096c4⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x80000079a0000593a8001b1cb2004426a48056c24ba02abfe62⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x7fffffca1ffffe0c87fff86ec1fff144707ff29aca1ffb9d8c8⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x7fffffca1ffffe0c87fff86ec1fff144707ff29aca1ffb9d8c8⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, 0x1fffffee07ffff1f01fffb5d207ff2e4201feb931207f006df01fb4002e0⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, 0x800000182000014a080007a582001934a0803115082037570e0820f4888207eaa5e0⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, 0x2000000408000042020001dd808007b4a02013bba0081fb826021edb5280906c84e023a0e15c0⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, 0x800000182000017a08000a15820026aba080596508207b451e085cb018821d070ae0⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, 0x2000000908000063020001cdd080047dc020060e13080419f10201145c70⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, 0x2000000908000063020001cdd080047dc020060e13080419f10201145c70⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, 0x800000182000013e08000727820016fb60802bb4c82030455a081c428a8206b2db20⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, 0x800000182000016e080009678200227a60804b4cc8206030ea0840e6ca82116aa020⟩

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
  ⟨38, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨39, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

/-- The equation of index 5. -/
def eqn5 : Row :=
  ⟨39, nil, [co5_0, nil, nil, nil, co5_4, co5_5, co5_6]⟩

/-- The equation of index 6. -/
def eqn6 : Row :=
  ⟨39, nil, [co6_0, nil, nil, nil, co6_4, co6_5, co6_6]⟩

/-- The equation of index 7. -/
def eqn7 : Row :=
  ⟨39, nil, [co7_0, nil, nil, nil, co7_4, co7_5, co7_6, co7_7]⟩

/-- The equation of index 8. -/
def eqn8 : Row :=
  ⟨39, nil, [co8_0, nil, nil, nil, co8_4, co8_5, co8_6, nil, co8_8]⟩

/-- The equation of index 9. -/
def eqn9 : Row :=
  ⟨39, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

/-- The equation of index 10. -/
def eqn10 : Row :=
  ⟨39, nil, [nil, nil, nil, co10_3, co10_4, nil, nil, nil, nil, nil, co10_10, co10_11, co10_12]⟩

/-- The equation of index 11. -/
def eqn11 : Row :=
  ⟨39, nil, [nil, nil, nil, co11_3, nil, co11_5, nil, nil, nil, nil, co11_10, co11_11, co11_12]⟩

/-- The equation of index 12. -/
def eqn12 : Row :=
  ⟨39, nil, [nil, nil, nil, co12_3, nil, nil, co12_6, nil, nil, nil, co12_10, co12_11, co12_12]⟩

/-- The equation of index 13. -/
def eqn13 : Row :=
  ⟨39, nil, [nil, nil, nil, co13_3, nil, nil, nil, co13_7, nil, nil, co13_10, co13_11, co13_12,
    co13_13]⟩

/-- The equation of index 14. -/
def eqn14 : Row :=
  ⟨39, nil, [nil, nil, nil, co14_3, nil, nil, nil, nil, co14_8, nil, co14_10, co14_11, co14_12,
    nil, co14_14]⟩

/-- The equation of index 15. -/
def eqn15 : Row :=
  ⟨39, nil, [nil, nil, co15_2, co15_3, nil, nil, nil, nil, nil, co15_9, co15_10, co15_11, co15_12,
    co15_13, co15_14, co15_15]⟩

/-- The equation of index 16. -/
def eqn16 : Row :=
  ⟨38, nil, [co16_0]⟩

/-- The equation of index 17. -/
def eqn17 : Row :=
  ⟨37, nil, [co17_0]⟩

/-- The equation of index 18. -/
def eqn18 : Row :=
  ⟨38, nil, [co18_0]⟩

/-- The equation of index 19. -/
def eqn19 : Row :=
  ⟨39, nil, [co19_0]⟩

/-- The equation of index 20. -/
def eqn20 : Row :=
  ⟨39, nil, [nil, co20_1]⟩

/-- The equation of index 21. -/
def eqn21 : Row :=
  ⟨38, nil, [nil, nil, co21_2]⟩

/-- The equation of index 22. -/
def eqn22 : Row :=
  ⟨38, nil, [nil, nil, co22_2]⟩

/-- The equation of index 23. -/
def eqn23 : Row :=
  ⟨39, nil, [nil, nil, co23_2]⟩

/-- The equation of index 24. -/
def eqn24 : Row :=
  ⟨38, nil, [nil, nil, nil, co24_3]⟩

/-- The equation of index 25. -/
def eqn25 : Row :=
  ⟨37, nil, [nil, nil, nil, co25_3]⟩

/-- The equation of index 26. -/
def eqn26 : Row :=
  ⟨39, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, co33_5]⟩

/-- The equation of index 34. -/
def eqn34 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, co34_6]⟩

/-- The equation of index 35. -/
def eqn35 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, co35_6]⟩

/-- The equation of index 36. -/
def eqn36 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, co36_6]⟩

/-- The equation of index 37. -/
def eqn37 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

/-- The equation of index 41. -/
def eqn41 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co41_10]⟩

/-- The equation of index 42. -/
def eqn42 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co42_10]⟩

/-- The equation of index 43. -/
def eqn43 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co43_10]⟩

/-- The equation of index 44. -/
def eqn44 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co44_10]⟩

/-- The equation of index 45. -/
def eqn45 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co45_11]⟩

/-- The equation of index 46. -/
def eqn46 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨38, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

/-- The equation of index 54. -/
def eqn54 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co54_14]⟩

/-- The equation of index 55. -/
def eqn55 : Row :=
  ⟨39, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co55_15]⟩

/-- The equations. -/
def eqs : List Row :=
  [eqn0, eqn1, eqn2, eqn3, eqn4, eqn5, eqn6, eqn7, eqn8, eqn9, eqn10, eqn11, eqn12, eqn13, eqn14,
    eqn15, eqn16, eqn17, eqn18, eqn19, eqn20, eqn21, eqn22, eqn23, eqn24, eqn25, eqn26, eqn27,
    eqn28, eqn29, eqn30, eqn31, eqn32, eqn33, eqn34, eqn35, eqn36, eqn37, eqn38, eqn39, eqn40,
    eqn41, eqn42, eqn43, eqn44, eqn45, eqn46, eqn47, eqn48, eqn49, eqn50, eqn51, eqn52, eqn53,
    eqn54, eqn55]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [8, 24, 25, 28, 86, 23, 185, 56, 30, 30, 5873, 1436, 13754, 1187, 1296, 715, 3, 2, 2, 3, 4, 5,
    4, 4, 8, 7, 9, 11, 5, 5, 20, 2, 2, 6, 18, 17, 42, 10, 7, 55, 733, 399, 4509, 357, 1327, 70,
    325, 1831, 3864, 188, 13, 85, 171, 11, 83, 111]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel4

end
