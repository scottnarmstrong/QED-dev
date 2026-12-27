/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol7
public import QED.FourLoop.SetTwoB.TwinStartPanel2Sol8
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[20/3, 12]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel2

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, (join 352 [
    0x8000060008000cf000800c3600080696480082385060087a713b009074213009427475008ac18ef00])⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, 0x8000060008000b5800800936000804296c0081210920082f04d980843d81a00829cb8a80⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, 0x80000240080003a80080027ba00800e6b200802f1c2408051e5800803b013c0⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, 0x8000060008000b5800800936000804296c0081210920082f04d980843d81a00829cb8a80⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, 0x7ffff70007fff037007ff465b807fb6c7f407efa926207e0baa8807e6f9c320⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, 0x80000240080003f0008002e320080122be008040b0240807b61c80806257640⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, 0x800012000800243000801f4d00080f19c800846337a008c4752f009323768008cce0bb00⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, 0x800006c008000bd0008008a9600803683a0080c2106c08172255808127062c0⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x80000510080007bd208004b51608016c5d688036b6c7080342c4c8⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, 0x8000024008000325808001bdec080079ed20801064910800d965c07fff34f90⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, 0x7fffeec007ffe0b0007fe8906007f6bea2007df76c2c07c3ae95807d1ef7ec0⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x7ffff86807fff501407ff9ab5e07fe305db07fbe1f8c07fc484f30⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, 0x7ffff40007ffe7e8007feb300007f5f914007d173a00077ded368073591c100778c7d680⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, (join 352 [
    0x80001000080026000080277400081765800088ab47000a0e126000cde23bc00e9499f800be2572c00])⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, 0x80000c00080017d000801452000809aa880082c46e400879fcc5008bb02060087aed3d00⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, 0x7ffffee007fffdf6007ffe745a07ff5f5c307fdb244a87fb7885647fc477e5c⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, 0x80000240080003b58080028f080800f1f440803267e408059accd8804261638⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, 0x80000b40080012c600800d1f400804ea8f00810a4fb4081e214fe0816bdcf20⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x80000288080003a38080021c6c08009e3400801755e88801620768⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, 0x7ffffb8007fff8b0007ffb08c007fe329c007fa1c7b807f5c350007f89fd880⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x7ffffaf007fff8c3207ffbd37f07fec956a87fd28b4a47fd553adc⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, 0x80000240080003b58080028f080800f1f440803267e408059accd8804261638⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, 0x80000b40080012c600800d1f400804ea8f00810a4fb4081e214fe0816bdcf20⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x80000288080003a38080021c6c08009e3400801755e88801620768⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, 0x7ffffb8007fff8b0007ffb08c007fe329c007fa1c7b807f5c350007f89fd880⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, 0x7fffff2807fffe86007ffee93187ff9124e47fe6f56967fcf4b98b7fd83c84d⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x800000510800006e1c80003c6f080010b43b800250c9880020c259⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, 0x7ffffe5007fffd67207ffe546e07ff6d53707fe3cc8f07fd21dc627fe152fea⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, 0x800001b008000352808002a9c008011fa3c08043b90f0808748168806ff99d8⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x800001e6080002baa080019551080076a7008011806e680109858e⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x7fffff2807fffeeb407fff70c607ffdab9307ffb25ca07ffbfa190⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x7fffff2807fffeeb407fff70c607ffdab9307ffb25ca07ffbfa190⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, 0x7ffffa0007fff460007ff6550007fb8720007ec220a007cb17a2007b1eb36007ced44e00⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, 0x7ffff70007fff037007ff465b807fb6c7f407efa926207e0baa8807e6f9c320⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, 0x8000060008000b7c00800975000804579e008133350008330fdbc084b8e368082ff100c0⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, 0x800012000800243000801f4d00080f19c800846337a008c4752f009323768008cce0bb00⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, 0x800006c008000bd0008008a9600803683a0080c2106c08172255808127062c0⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x80000510080007bd208004b51608016c5d688036b6c7080342c4c8⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, 0x8000024008000325808001bdec080079ed20801064910800d965c07fff34f90⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, 0x8000060008000a4400800741000802b27200808cf340080e7b9c4080786af807fbbb0940⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x7ffff86807fff501407ff9ab5e07fe305db07fbe1f8c07fc484f30⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, 0x7ffff40007ffe7e8007feb300007f5f914007d173a00077ded368073591c100778c7d680⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, (join 352 [
    0x80001000080026000080277400081765800088ab47000a0e126000cde23bc00e9499f800be2572c00])⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, 0x800012000800232800801d8800080dd3f40083e5776008a9019e808feda20008a4b8c780⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, 0x7ffffee007fffdf6007ffe745a07ff5f5c307fdb244a87fb7885647fc477e5c⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, 0x80000240080003b58080028f080800f1f440803267e408059accd8804261638⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, 0x80000b40080012c600800d1f400804ea8f00810a4fb4081e214fe0816bdcf20⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x80000288080003a38080021c6c08009e3400801755e88801620768⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x7ffffaf007fff8c3207ffbd37f07fec956a87fd28b4a47fd553adc⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, 0x80000240080003b58080028f080800f1f440803267e408059accd8804261638⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, 0x80000b40080012c600800d1f400804ea8f00810a4fb4081e214fe0816bdcf20⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x80000288080003a38080021c6c08009e3400801755e88801620768⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, 0x800002400800044100800375180801909d40806cf2a60811c71860819bead2080fecb260⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, 0x7fffff2807fffe86007ffee93187ff9124e47fe6f56967fcf4b98b7fd83c84d⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, 0x7ffffe5007fffd67207ffe546e07ff6d53707fe3cc8f07fd21dc627fe152fea⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, 0x800001b008000352808002a9c008011fa3c08043b90f0808748168806ff99d8⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x800001e6080002baa080019551080076a7008011806e680109858e⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x7fffff2807fffeeb407fff70c607ffdab9307ffb25ca07ffbfa190⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x7fffff2807fffeeb407fff70c607ffdab9307ffb25ca07ffbfa190⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, 0x7ffffb8007fff8b0007ffb08c007fe329c007fa1c7b807f5c350007f89fd880⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, 0x8000060008000b10008008c1000803d9f800810432e008292155008399b6a008226b6300⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, (join 352 [
    0x80001000080022800080209000081190c00085eb81000946834800abe058800b5be138009caed2800])⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, 0x8000060008000bd0008009ff000804b67800815619e0083a4c61008585cf0008395da500⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, 0x800002400800037200800234c00800c1410080252ec40803cde2a080294daa0⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, 0x800002400800037200800234c00800c1410080252ec40803cde2a080294daa0⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, 0x8000060008000ae000800879000803acb00080f4f3e008263d6600834f0620081f4a5a00⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, 0x8000060008000ba0008009ab00080478e000813ddf600834e85e0084e14ca008312bb200⟩

/-- The equation of index 0. -/
def eqn0 : Row :=
  ⟨1, nil, []⟩

/-- The equation of index 1. -/
def eqn1 : Row :=
  ⟨40, nil, [nil, co1_1]⟩

/-- The equation of index 2. -/
def eqn2 : Row :=
  ⟨40, nil, [nil, co2_1]⟩

/-- The equation of index 3. -/
def eqn3 : Row :=
  ⟨40, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨41, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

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
  ⟨40, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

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
  ⟨41, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, co33_5]⟩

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
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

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
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨41, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨40, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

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
  [10, 39, 38, 54, 48, 8, 152, 76, 48, 48, 5242, 808, 26953, 900, 1204, 582, 3, 2, 2, 3, 6, 9, 6,
    6, 14, 11, 16, 12, 8, 7, 14, 2, 2, 3, 33, 31, 44, 18, 11, 108, 1210, 783, 8868, 701, 1478,
    108, 228, 3600, 7599, 208, 12, 121, 278, 16, 161, 135]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel2

end
