/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol7
public import QED.FourLoop.SetTwoB.TwinStartPanel6Sol8
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[5/3, 2]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel6

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, (join 352 [
    0x18800000024010000017b98200008e73404002080ab508046fd6ee010561b5c87823283960a4049ff335c058,
    0x400000000])⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003f6200000247bc40000bbb5b88002305ec910038e99422202a793fc144098e326be8])⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, 0x10000000024200000029104000013fbf080005353f81000b4b5adc200a3689e104027e236a10⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003f6200000247bc40000bbb5b88002305ec910038e99422202a793fc144098e326be8])⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, 0xffffffff701ffffff36a03ffff8660807ffd7505d00ff82c4abb01f3527a202038118f51700⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, 0x1000000002420000003210400001e09f080009f7e781001e5759dc20303f75b1041d14f28010⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, (join 352 [
    0x800000000910000000e0a2000009a0d440003c36588800e55b08b10209b0243e227f0344fdc53b0d986b58])⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, 0x1000000006c20000009630400005a1dd08001de7b681005b060d942090be611304573ed78030⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x20000000a20400000d284080006a479010019c487a0202f0aaa3a041ef672a140⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, 0x10000000024200000018c040000013b907fffd5ab700fff4403c2c1fee58381803f7331ec330⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, 0xfffffffeec1fffffe5c303ffff05bbd07ffb5fac680ff4bdd33141f2ed2327303a4d4901230⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x1fffffff0d03ffffeeb7607fff86e7c80ffe6beee301fd875417103e9454dc1e0⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, (join 352 [
    0x7ffffffffa0fffffff6ac1fffff99fe83fffd8469307ff694fbbe0feaaf351241e60b696d383346d5e7f90])⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, (join 352 [
    0x4800000007c1000000689c200003273904000f2d9718802e174c6410545355b9c252a2fa97f060c47dada04,
    0x400000000])⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, (join 352 [
    0x80000000061000000090c2000005fbf8400023f82f080082c0752101185dfb24213eca7dca849168bc8050])⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, 0xffffffffee1ffffffe4b83ffffee6a087fff9c57640ffebb238121fdd17afc383e8ffb938f8⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, 0x1000000002420000002ac04000015de908000619bf01000edd9aac201158361804077a6a3e30⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, 0x100000000b42000000dd1040000758430800225ee3810059cdc48c2075a04e11043afe9b78d0⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x200000005104000005a7e080002ad7e81000ab6bf7020156504a5040ef4d47c60⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, 0xffffffffb81ffffffade03ffffd808207fff5958100ffe9694a481feb92ec3e03fb03b92be0⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x1fffffff5e03fffff4d8c07fffacec700ffebafd2e01fd909060603e786a44bc0⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, 0x1000000002420000002ac04000015de908000619bf01000edd9aac201158361804077a6a3e30⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, 0x100000000b42000000dd1040000758430800225ee3810059cdc48c2075a04e11043afe9b78d0⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x200000005104000005a7e080002ad7e81000ab6bf7020156504a5040ef4d47c60⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, 0xffffffffb81ffffffade03ffffd808207fff5958100ffe9694a481feb92ec3e03fb03b92be0⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, 0xfffffffff29ffffffed3a3fffff453a67fffbec3c30fff2a8d61d9fe8634919a3ef79f8f85a⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x200000000a240000009bac800004054510000d951b6200143e316a4005e1a0f3c⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, 0xffffffffe51ffffffe5d83fffff524447fffdb97f00fffcda7a57200068db6e840290b059cc⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, 0x1000000001b2000000315c40000219dd48000c138a210026c2e015203f05a045c42628b5f0ec⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x200000003cc40000043de880002021ee10008090f9420100bc37bc40b379f5d48⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x1fffffffe503fffffea4607ffff84f880fffead58b01ffea3bf2903ffa6f51ae0⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x1fffffffe503fffffea4607ffff84f880fffead58b01ffea3bf2903ffa6f51ae0⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, (join 352 [
    0x7ffffffffd0fffffffbc21fffffd66243ffff1c52687ffd28f9470ffb07fb6261fc119ac7cc3f17586bff8])⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, 0xffffffff701ffffff36a03ffff8660807ffd7505d00ff82c4abb01f3527a202038118f51700⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000041a200000279cc40000d9bfa88002cfdd411005740edfe205ab8b5724426a324ebf8])⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, (join 352 [
    0x800000000910000000e0a2000009a0d440003c36588800e55b08b10209b0243e227f0344fdc53b0d986b58])⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, 0x1000000006c20000009630400005a1dd08001de7b681005b060d942090be611304573ed78030⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x20000000a20400000d284080006a479010019c487a0202f0aaa3a041ef672a140⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, 0x10000000024200000018c040000013b907fffd5ab700fff4403c2c1fee58381803f7331ec330⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000002e22000000a3ec3ffffc171887ffd900b310ff84c6c7361f594b723443ae62c27e18])⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x1fffffff0d03ffffeeb7607fff86e7c80ffe6beee301fd875417103e9454dc1e0⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, (join 352 [
    0x7ffffffffa0fffffff6ac1fffff99fe83fffd8469307ff694fbbe0feaaf351241e60b696d383346d5e7f90])⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, (join 352 [
    0x4800000007c1000000689c200003273904000f2d9718802e174c6410545355b9c252a2fa97f060c47dada04,
    0x400000000])⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, (join 352 [
    0x800000000910000000d02200000843b440002fb38a8800a5c661b10151478f46216943bd8bc49af6eeec38])⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, 0xffffffffee1ffffffe4b83ffffee6a087fff9c57640ffebb238121fdd17afc383e8ffb938f8⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, 0x1000000002420000002ac04000015de908000619bf01000edd9aac201158361804077a6a3e30⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, 0x100000000b42000000dd1040000758430800225ee3810059cdc48c2075a04e11043afe9b78d0⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x200000005104000005a7e080002ad7e81000ab6bf7020156504a5040ef4d47c60⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x1fffffff5e03fffff4d8c07fffacec700ffebafd2e01fd909060603e786a44bc0⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, 0x1000000002420000002ac04000015de908000619bf01000edd9aac201158361804077a6a3e30⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, 0x100000000b42000000dd1040000758430800225ee3810059cdc48c2075a04e11043afe9b78d0⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x200000005104000005a7e080002ad7e81000ab6bf7020156504a5040ef4d47c60⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, (join 352 [
    0x80000000013000000017c6000000dc96c000047bfc58000d9d40370016aa3edce01149b8bf7c03ee5dcd97])⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, 0xfffffffff29ffffffed3a3fffff453a67fffbec3c30fff2a8d61d9fe8634919a3ef79f8f85a⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, 0xffffffffe51ffffffe5d83fffff524447fffdb97f00fffcda7a57200068db6e840290b059cc⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, 0x1000000001b2000000315c40000219dd48000c138a210026c2e015203f05a045c42628b5f0ec⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x200000003cc40000043de880002021ee10008090f9420100bc37bc40b379f5d48⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x1fffffffe503fffffea4607ffff84f880fffead58b01ffea3bf2903ffa6f51ae0⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x1fffffffe503fffffea4607ffff84f880fffead58b01ffea3bf2903ffa6f51ae0⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, 0xffffffffb81ffffffade03ffffd808207fff5958100ffe9694a481feb92ec3e03fb03b92be0⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, (join 352 [
    0x8000000003100000003ae2000001f59c4000093bdd8800189b6d91002252de6a20160c2bff440491eb97c8])⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, (join 352 [
    0x4800000006010000003f442000017bde0400056ac738800bd4e7d0100e59e4c142086b43ac6041aa888f564,
    0x400000000])⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000046e2000002dc9c400010bbad88003abaf5910077f4c1aa207f3af06f44355111eac8])⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, 0x1000000002420000002250400000e2170800030fc18100050fa39c200399bb050400c88ec990⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, 0x1000000002420000002250400000e2170800030fc18100050fa39c200399bb050400c88ec990⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000037e2000001cadc4000082c0988001514a391001cabee9a20121a96934403b842bd08])⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, (join 352 [
    0x80000000031000000043e200000299dc40000e3ad988002d706b91004f8049da203ee65383440e8a794008])⟩

/-- The equation of index 0. -/
def eqn0 : Row :=
  ⟨1, nil, []⟩

/-- The equation of index 1. -/
def eqn1 : Row :=
  ⟨46, nil, [nil, co1_1]⟩

/-- The equation of index 2. -/
def eqn2 : Row :=
  ⟨46, nil, [nil, co2_1]⟩

/-- The equation of index 3. -/
def eqn3 : Row :=
  ⟨46, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨47, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

/-- The equation of index 5. -/
def eqn5 : Row :=
  ⟨47, nil, [co5_0, nil, nil, nil, co5_4, co5_5, co5_6]⟩

/-- The equation of index 6. -/
def eqn6 : Row :=
  ⟨47, nil, [co6_0, nil, nil, nil, co6_4, co6_5, co6_6]⟩

/-- The equation of index 7. -/
def eqn7 : Row :=
  ⟨47, nil, [co7_0, nil, nil, nil, co7_4, co7_5, co7_6, co7_7]⟩

/-- The equation of index 8. -/
def eqn8 : Row :=
  ⟨47, nil, [co8_0, nil, nil, nil, co8_4, co8_5, co8_6, nil, co8_8]⟩

/-- The equation of index 9. -/
def eqn9 : Row :=
  ⟨47, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

/-- The equation of index 10. -/
def eqn10 : Row :=
  ⟨47, nil, [nil, nil, nil, co10_3, co10_4, nil, nil, nil, nil, nil, co10_10, co10_11, co10_12]⟩

/-- The equation of index 11. -/
def eqn11 : Row :=
  ⟨47, nil, [nil, nil, nil, co11_3, nil, co11_5, nil, nil, nil, nil, co11_10, co11_11, co11_12]⟩

/-- The equation of index 12. -/
def eqn12 : Row :=
  ⟨47, nil, [nil, nil, nil, co12_3, nil, nil, co12_6, nil, nil, nil, co12_10, co12_11, co12_12]⟩

/-- The equation of index 13. -/
def eqn13 : Row :=
  ⟨47, nil, [nil, nil, nil, co13_3, nil, nil, nil, co13_7, nil, nil, co13_10, co13_11, co13_12,
    co13_13]⟩

/-- The equation of index 14. -/
def eqn14 : Row :=
  ⟨47, nil, [nil, nil, nil, co14_3, nil, nil, nil, nil, co14_8, nil, co14_10, co14_11, co14_12,
    nil, co14_14]⟩

/-- The equation of index 15. -/
def eqn15 : Row :=
  ⟨47, nil, [nil, nil, co15_2, co15_3, nil, nil, nil, nil, nil, co15_9, co15_10, co15_11, co15_12,
    co15_13, co15_14, co15_15]⟩

/-- The equation of index 16. -/
def eqn16 : Row :=
  ⟨46, nil, [co16_0]⟩

/-- The equation of index 17. -/
def eqn17 : Row :=
  ⟨46, nil, [co17_0]⟩

/-- The equation of index 18. -/
def eqn18 : Row :=
  ⟨46, nil, [co18_0]⟩

/-- The equation of index 19. -/
def eqn19 : Row :=
  ⟨47, nil, [co19_0]⟩

/-- The equation of index 20. -/
def eqn20 : Row :=
  ⟨46, nil, [nil, co20_1]⟩

/-- The equation of index 21. -/
def eqn21 : Row :=
  ⟨46, nil, [nil, nil, co21_2]⟩

/-- The equation of index 22. -/
def eqn22 : Row :=
  ⟨46, nil, [nil, nil, co22_2]⟩

/-- The equation of index 23. -/
def eqn23 : Row :=
  ⟨46, nil, [nil, nil, co23_2]⟩

/-- The equation of index 24. -/
def eqn24 : Row :=
  ⟨46, nil, [nil, nil, nil, co24_3]⟩

/-- The equation of index 25. -/
def eqn25 : Row :=
  ⟨46, nil, [nil, nil, nil, co25_3]⟩

/-- The equation of index 26. -/
def eqn26 : Row :=
  ⟨47, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, co33_5]⟩

/-- The equation of index 34. -/
def eqn34 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, co34_6]⟩

/-- The equation of index 35. -/
def eqn35 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, co35_6]⟩

/-- The equation of index 36. -/
def eqn36 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, co36_6]⟩

/-- The equation of index 37. -/
def eqn37 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

/-- The equation of index 41. -/
def eqn41 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co41_10]⟩

/-- The equation of index 42. -/
def eqn42 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co42_10]⟩

/-- The equation of index 43. -/
def eqn43 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co43_10]⟩

/-- The equation of index 44. -/
def eqn44 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co44_10]⟩

/-- The equation of index 45. -/
def eqn45 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co45_11]⟩

/-- The equation of index 46. -/
def eqn46 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

/-- The equation of index 54. -/
def eqn54 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co54_14]⟩

/-- The equation of index 55. -/
def eqn55 : Row :=
  ⟨47, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co55_15]⟩

/-- The equations. -/
def eqs : List Row :=
  [eqn0, eqn1, eqn2, eqn3, eqn4, eqn5, eqn6, eqn7, eqn8, eqn9, eqn10, eqn11, eqn12, eqn13, eqn14,
    eqn15, eqn16, eqn17, eqn18, eqn19, eqn20, eqn21, eqn22, eqn23, eqn24, eqn25, eqn26, eqn27,
    eqn28, eqn29, eqn30, eqn31, eqn32, eqn33, eqn34, eqn35, eqn36, eqn37, eqn38, eqn39, eqn40,
    eqn41, eqn42, eqn43, eqn44, eqn45, eqn46, eqn47, eqn48, eqn49, eqn50, eqn51, eqn52, eqn53,
    eqn54, eqn55]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [8, 17, 18, 17, 263, 71, 419, 114, 78, 40, 5201, 1326, 8315, 1076, 1688, 957, 3, 2, 2, 3, 3, 4,
    3, 3, 6, 5, 6, 12, 5, 4, 52, 2, 2, 14, 11, 11, 82, 7, 5, 34, 442, 241, 2717, 216, 1015, 43,
    259, 1104, 2328, 114, 9, 52, 104, 7, 51, 68]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel6

end
