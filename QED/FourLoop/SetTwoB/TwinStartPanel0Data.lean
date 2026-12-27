/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol1
public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol2
public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol3
public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol4
public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol5
public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol6
public import QED.FourLoop.SetTwoB.TwinStartPanel0Sol7
public import QED.Quadrature.ResidualCheck

/-!
# The system in `t`: the equations on `[20, 32]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel0

/-- The denominator of the system on the panel. -/
def den : Code :=
  ⟨9, (join 352 [
    0x32c1db02000d0829ac0801e97dfc70202ce38fe58082a27429210218bd42d9740884bc45f3d02137889ee920,
    0x200000567f608000])⟩

/-- The coefficient of the function 1 in the equation 1. -/
def co1_1 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b1ccf00800272c1c482004cbcfc9c0805a38f57e8203fa8d6e780818f52ad7f82043197ccfc0,
    0x8000])⟩

/-- The coefficient of the function 1 in the equation 2. -/
def co2_1 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a908000065b6f8200012b2bb708001d58231020019e9d0170800c351c7f82002657b5090])⟩

/-- The coefficient of the function 0 in the equation 3. -/
def co3_0 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 3 in the equation 3. -/
def co3_3 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b1ccf00800272c1c482004cbcfc9c0805a38f57e8203fa8d6e780818f52ad7f82043197ccfc0,
    0x8000])⟩

/-- The coefficient of the function 0 in the equation 4. -/
def co4_0 : Code :=
  ⟨7, (join 352 [
    0x1fffffc655c07fffe5bed1c1fffb0397fd07ff7e943dc81ff89c43a1207fc65481c1c1ff4445ced50])⟩

/-- The coefficient of the function 4 in the equation 4. -/
def co4_4 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a908000068eb18200013e7b3f080020424d502001d7048e70800e57c05982002ea205b10])⟩

/-- The coefficient of the function 5 in the equation 4. -/
def co4_5 : Code :=
  ⟨8, (join 352 [
    0x40df882000223379a08007bb9db88200f8d67a6a0812c7d4565820d9de5d45e0857d146169820f2e132f9e0,
    0x8000])⟩

/-- The coefficient of the function 6 in the equation 4. -/
def co4_6 : Code :=
  ⟨7, (join 352 [
    0x2000002b3fb0800013ac14820003bb71bd080060c6e7f02005850dab50802b07410c82008be611130])⟩

/-- The coefficient of the function 0 in the equation 5. -/
def co5_0 : Code :=
  ⟨6, 0x80000039aa420000164ef988000372dcc82000442b4d108002a0fdb542000a5e7b058⟩

/-- The coefficient of the function 4 in the equation 5. -/
def co5_4 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a90800005fe87e200010800d988001808720420013833d62080085c600fe20017963c3b8])⟩

/-- The coefficient of the function 5 in the equation 5. -/
def co5_5 : Code :=
  ⟨7, (join 352 [
    0x1fffff9179b07fffccecfc81fff62f793d07feff031af01ff13e748d507f8c8caef481fe88636fd30])⟩

/-- The coefficient of the function 6 in the equation 5. -/
def co5_6 : Code :=
  ⟨6, 0x7fffffa980a1ffffdf502987fffb107c6c1fffa0b5f7d07ffc692ca0a1fff22c20b98⟩

/-- The coefficient of the function 0 in the equation 6. -/
def co6_0 : Code :=
  ⟨8, (join 352 [
    0xfd4c0501fffe93638607ffad9b69001ff5a62747207f381f2f4101f6f29c2d4a07c5a77b0ea01f5eba56fbe0,
    0x7fff])⟩

/-- The coefficient of the function 4 in the equation 6. -/
def co6_4 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 5 in the equation 6. -/
def co6_5 : Code :=
  ⟨9, (join 352 [
    0x3d2860020054c87ae0080cf313f080213c6db0428093541fdd5002bce41e82000c1ebfa354802a1077ba7340,
    0x20000206fc408001])⟩

/-- The coefficient of the function 6 in the equation 6. -/
def co6_6 : Code :=
  ⟨8, (join 352 [
    0x2b3fb0200016acf2808005192c0d0200a3209510080c3d887150208d28340e808388d8ce630209b71684e00,
    0x8000])⟩

/-- The coefficient of the function 0 in the equation 7. -/
def co7_0 : Code :=
  ⟨7, (join 352 [
    0x1ffffff8cab87ffffcabd6c1ffff5bea3907ffef22fcdc1fff063c88a87ff8496cc581ffe69234e90])⟩

/-- The coefficient of the function 4 in the equation 7. -/
def co7_4 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a90800006650be200012ecaa088001de40afc2001a9306be0800c9b9b38620027e5a4288])⟩

/-- The coefficient of the function 5 in the equation 7. -/
def co7_5 : Code :=
  ⟨7, (join 352 [
    0x2000004814d080002022e1020005f9a5c1080097d2794020087bc63df08040c62d3b0200ce3896530])⟩

/-- The coefficient of the function 6 in the equation 7. -/
def co7_6 : Code :=
  ⟨6, 0x8000001cd52200000adcbc880001a3b7c420001fba3f508001337c2aa20004a9cd5e8⟩

/-- The coefficient of the function 7 in the equation 7. -/
def co7_7 : Code :=
  ⟨7, (join 352 [
    0x1fffffe32ae07ffff3492101fffda9a89207ffc54fb9e01ffcc2c5fd207fe795c70101ffb35095ee0])⟩

/-- The coefficient of the function 0 in the equation 8. -/
def co8_0 : Code :=
  ⟨6, 0x7fffffc655c1ffffea535787fffcbc863c1fffc10168007ffd9f25f081fff6cb01808⟩

/-- The coefficient of the function 4 in the equation 8. -/
def co8_4 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a90800006650be200012ecaa088001de40afc2001a9306be0800c9b9b38620027e5a4288])⟩

/-- The coefficient of the function 5 in the equation 8. -/
def co8_5 : Code :=
  ⟨7, (join 352 [
    0x2000004814d080002022e1020005f9a5c1080097d2794020087bc63df08040c62d3b0200ce3896530])⟩

/-- The coefficient of the function 6 in the equation 8. -/
def co8_6 : Code :=
  ⟨6, 0x8000001cd52200000adcbc880001a3b7c420001fba3f508001337c2aa20004a9cd5e8⟩

/-- The coefficient of the function 8 in the equation 8. -/
def co8_8 : Code :=
  ⟨7, (join 352 [
    0x1fffffe32ae07ffff3492101fffda9a89207ffc54fb9e01ffcc2c5fd207fe795c70101ffb35095ee0])⟩

/-- The coefficient of the function 0 in the equation 9. -/
def co9_0 : Code :=
  ⟨7, (join 352 [
    0x1ffffffa980a7ffffd8a7d71ffff8870adc7fff3dd47091fff4e434d5e7ffa90f00d81ffee3f050dc])⟩

/-- The coefficient of the function 1 in the equation 9. -/
def co9_1 : Code :=
  ⟨6, 0x800000039aa600000153954800003212b9a00003b27340800022fba3460000848940c⟩

/-- The coefficient of the function 4 in the equation 9. -/
def co9_4 : Code :=
  ⟨7, (join 352 [
    0x1ffffff530147ffffb55da69ffff293ecae7ffeb656ccd1ffee352b7207ff7ce84efc9ffe6db3465e])⟩

/-- The coefficient of the function 5 in the equation 9. -/
def co9_5 : Code :=
  ⟨7, (join 352 [
    0x2000000acfec8000052e4bc200010789f5c8001bd2a4102001a5b17ae4800d4842f742002c88634d4])⟩

/-- The coefficient of the function 6 in the equation 9. -/
def co9_6 : Code :=
  ⟨6, 0x800000159fda000008258d6800013ac9d3200017cbaf7c8000e69d1ffa00037f5a06e⟩

/-- The coefficient of the function 7 in the equation 9. -/
def co9_7 : Code :=
  ⟨6, 0x7ffffff663a1fffffc8bcd87ffff80b36c1ffff6d30bd07fffab425da1fffec6bb958⟩

/-- The coefficient of the function 8 in the equation 9. -/
def co9_8 : Code :=
  ⟨6, 0x7ffffff663a1fffffc8bcd87ffff80b36c1ffff6d30bd07fffab425da1fffec6bb958⟩

/-- The coefficient of the function 9 in the equation 9. -/
def co9_9 : Code :=
  ⟨8, (join 352 [
    0xfea60281ffff4c65be07ffd80875c81ffb0ecabf607fa21c061f81fbd19ef15a07e5843198181fb81b8c8f20,
    0x7fff])⟩

/-- The coefficient of the function 3 in the equation 10. -/
def co10_3 : Code :=
  ⟨7, (join 352 [
    0x1fffffc655c07fffe5bed1c1fffb0397fd07ff7e943dc81ff89c43a1207fc65481c1c1ff4445ced50])⟩

/-- The coefficient of the function 4 in the equation 10. -/
def co10_4 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 10. -/
def co10_10 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b2b3990800279507602004dfb77db0805c3d1a53820417fdb75f0819daa6dd902046039d2ad0,
    0x8000])⟩

/-- The coefficient of the function 11 in the equation 10. -/
def co10_11 : Code :=
  ⟨8, (join 352 [
    0x40df882000223379a08007bb9db88200f8d67a6a0812c7d4565820d9de5d45e0857d146169820f2e132f9e0,
    0x8000])⟩

/-- The coefficient of the function 12 in the equation 10. -/
def co10_12 : Code :=
  ⟨7, (join 352 [
    0x2000002b3fb0800013ac14820003bb71bd080060c6e7f02005850dab50802b07410c82008be611130])⟩

/-- The coefficient of the function 3 in the equation 11. -/
def co11_3 : Code :=
  ⟨6, 0x80000039aa420000164ef988000372dcc82000442b4d108002a0fdb542000a5e7b058⟩

/-- The coefficient of the function 5 in the equation 11. -/
def co11_5 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 11. -/
def co11_10 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a90800005fe87e200010800d988001808720420013833d62080085c600fe20017963c3b8])⟩

/-- The coefficient of the function 11 in the equation 11. -/
def co11_11 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aae48b080023faec1020042ec75d90804a29272d82030e74b74d0811bdf5c740202b9fb3ccf0,
    0x8000])⟩

/-- The coefficient of the function 12 in the equation 11. -/
def co11_12 : Code :=
  ⟨6, 0x7fffffa980a1ffffdf502987fffb107c6c1fffa0b5f7d07ffc692ca0a1fff22c20b98⟩

/-- The coefficient of the function 3 in the equation 12. -/
def co12_3 : Code :=
  ⟨8, (join 352 [
    0xfd4c0501fffe93638607ffad9b69001ff5a62747207f381f2f4101f6f29c2d4a07c5a77b0ea01f5eba56fbe0,
    0x7fff])⟩

/-- The coefficient of the function 6 in the equation 12. -/
def co12_6 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 12. -/
def co12_10 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 11 in the equation 12. -/
def co12_11 : Code :=
  ⟨9, (join 352 [
    0x3d2860020054c87ae0080cf313f080213c6db0428093541fdd5002bce41e82000c1ebfa354802a1077ba7340,
    0x20000206fc408001])⟩

/-- The coefficient of the function 12 in the equation 12. -/
def co12_12 : Code :=
  ⟨8, (join 352 [
    0x40df88200021c9c18080078bedd18200efdd91ac0811e117c93820ccd10af60085182b7be2820de8ae51dc0,
    0x8000])⟩

/-- The coefficient of the function 3 in the equation 13. -/
def co13_3 : Code :=
  ⟨7, (join 352 [
    0x1ffffff8cab87ffffcabd6c1ffff5bea3907ffef22fcdc1fff063c88a87ff8496cc581ffe69234e90])⟩

/-- The coefficient of the function 7 in the equation 13. -/
def co13_7 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 13. -/
def co13_10 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a90800006650be200012ecaa088001de40afc2001a9306be0800c9b9b38620027e5a4288])⟩

/-- The coefficient of the function 11 in the equation 13. -/
def co13_11 : Code :=
  ⟨7, (join 352 [
    0x2000004814d080002022e1020005f9a5c1080097d2794020087bc63df08040c62d3b0200ce3896530])⟩

/-- The coefficient of the function 12 in the equation 13. -/
def co13_12 : Code :=
  ⟨6, 0x8000001cd52200000adcbc880001a3b7c420001fba3f508001337c2aa20004a9cd5e8⟩

/-- The coefficient of the function 13 in the equation 13. -/
def co13_13 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 3 in the equation 14. -/
def co14_3 : Code :=
  ⟨6, 0x7fffffc655c1ffffea535787fffcbc863c1fffc10168007ffd9f25f081fff6cb01808⟩

/-- The coefficient of the function 8 in the equation 14. -/
def co14_8 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 14. -/
def co14_10 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a90800006650be200012ecaa088001de40afc2001a9306be0800c9b9b38620027e5a4288])⟩

/-- The coefficient of the function 11 in the equation 14. -/
def co14_11 : Code :=
  ⟨7, (join 352 [
    0x2000004814d080002022e1020005f9a5c1080097d2794020087bc63df08040c62d3b0200ce3896530])⟩

/-- The coefficient of the function 12 in the equation 14. -/
def co14_12 : Code :=
  ⟨6, 0x8000001cd52200000adcbc880001a3b7c420001fba3f508001337c2aa20004a9cd5e8⟩

/-- The coefficient of the function 14 in the equation 14. -/
def co14_14 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 2 in the equation 15. -/
def co15_2 : Code :=
  ⟨8, (join 352 [
    0x81bf12000042acda08000eb124612001cca52ed08021dd50d8b2017e87d8b00809613beb2320193d231490,
    0x8000])⟩

/-- The coefficient of the function 3 in the equation 15. -/
def co15_3 : Code :=
  ⟨7, (join 352 [
    0x1ffffffa980a7ffffd8a7d71ffff8870adc7fff3dd47091fff4e434d5e7ffa90f00d81ffee3f050dc])⟩

/-- The coefficient of the function 9 in the equation 15. -/
def co15_9 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 15. -/
def co15_10 : Code :=
  ⟨7, (join 352 [
    0x1ffffff530147ffffb55da69ffff293ecae7ffeb656ccd1ffee352b7207ff7ce84efc9ffe6db3465e])⟩

/-- The coefficient of the function 11 in the equation 15. -/
def co15_11 : Code :=
  ⟨7, (join 352 [
    0x2000000acfec8000052e4bc200010789f5c8001bd2a4102001a5b17ae4800d4842f742002c88634d4])⟩

/-- The coefficient of the function 12 in the equation 15. -/
def co15_12 : Code :=
  ⟨6, 0x800000159fda000008258d6800013ac9d3200017cbaf7c8000e69d1ffa00037f5a06e⟩

/-- The coefficient of the function 13 in the equation 15. -/
def co15_13 : Code :=
  ⟨6, 0x7ffffff663a1fffffc8bcd87ffff80b36c1ffff6d30bd07fffab425da1fffec6bb958⟩

/-- The coefficient of the function 14 in the equation 15. -/
def co15_14 : Code :=
  ⟨6, 0x7ffffff663a1fffffc8bcd87ffff80b36c1ffff6d30bd07fffab425da1fffec6bb958⟩

/-- The coefficient of the function 15 in the equation 15. -/
def co15_15 : Code :=
  ⟨7, (join 352 [
    0x1fffffe32ae07ffff3492101fffda9a89207ffc54fb9e01ffcc2c5fd207fe795c70101ffb35095ee0])⟩

/-- The coefficient of the function 0 in the equation 16. -/
def co16_0 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 0 in the equation 17. -/
def co17_0 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 0 in the equation 18. -/
def co18_0 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 0 in the equation 19. -/
def co19_0 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 1 in the equation 20. -/
def co20_1 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 2 in the equation 21. -/
def co21_2 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 2 in the equation 22. -/
def co22_2 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 2 in the equation 23. -/
def co23_2 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 3 in the equation 24. -/
def co24_3 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 3 in the equation 25. -/
def co25_3 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 3 in the equation 26. -/
def co26_3 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 4 in the equation 27. -/
def co27_4 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 4 in the equation 28. -/
def co28_4 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 4 in the equation 29. -/
def co29_4 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 4 in the equation 30. -/
def co30_4 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 5 in the equation 31. -/
def co31_5 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 5 in the equation 32. -/
def co32_5 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 5 in the equation 33. -/
def co33_5 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 6 in the equation 34. -/
def co34_6 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 6 in the equation 35. -/
def co35_6 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 6 in the equation 36. -/
def co36_6 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 7 in the equation 37. -/
def co37_7 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 7 in the equation 38. -/
def co38_7 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 9 in the equation 39. -/
def co39_9 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 40. -/
def co40_10 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 10 in the equation 41. -/
def co41_10 : Code :=
  ⟨8, (join 352 [
    0x159fd820000afff9e08002660ae582004a66a52e080568df11c8203c6b9ce4a08176e874808203e4e862ea0,
    0x8000])⟩

/-- The coefficient of the function 10 in the equation 42. -/
def co42_10 : Code :=
  ⟨9, (join 352 [
    0x308b2202004e30fa08080b78f3eaa0210d555f61008fceb8f6c602946f9118b80b1c69a3b6e0274d33b976c0,
    0x20000206fc408001])⟩

/-- The coefficient of the function 10 in the equation 43. -/
def co43_10 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 10 in the equation 44. -/
def co44_10 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 11 in the equation 45. -/
def co45_11 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 11 in the equation 46. -/
def co46_11 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 12 in the equation 47. -/
def co47_12 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 12 in the equation 48. -/
def co48_12 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b4cdce080028836e5820050bbf85e08060942afc820455a16fda081badc91a08204bc7493fa0,
    0x8000])⟩

/-- The coefficient of the function 13 in the equation 49. -/
def co49_13 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 13 in the equation 50. -/
def co50_13 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a9080000634fe0200011d38c108001b515460200178e4c9b0800ad5de2c0200213af23b0])⟩

/-- The coefficient of the function 13 in the equation 51. -/
def co51_13 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 14 in the equation 52. -/
def co52_14 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The coefficient of the function 14 in the equation 53. -/
def co53_14 : Code :=
  ⟨7, (join 352 [
    0x2000000e6a9080000634fe0200011d38c108001b515460200178e4c9b0800ad5de2c0200213af23b0])⟩

/-- The coefficient of the function 14 in the equation 54. -/
def co54_14 : Code :=
  ⟨8, (join 352 [
    0x159fd820000aecc12080025dd553820048f04fda080545482008203a840b39608168fc3dae8203ba7c747e0,
    0x8000])⟩

/-- The coefficient of the function 15 in the equation 55. -/
def co55_15 : Code :=
  ⟨8, (join 352 [
    0x159fd820000b39a42080027f78a382004f13540a0805de3f9e082042e610ea6081a7bce67e82047e47370e0,
    0x8000])⟩

/-- The equation of index 0. -/
def eqn0 : Row :=
  ⟨1, nil, []⟩

/-- The equation of index 1. -/
def eqn1 : Row :=
  ⟨49, nil, [nil, co1_1]⟩

/-- The equation of index 2. -/
def eqn2 : Row :=
  ⟨49, nil, [nil, co2_1]⟩

/-- The equation of index 3. -/
def eqn3 : Row :=
  ⟨49, nil, [co3_0, nil, nil, co3_3]⟩

/-- The equation of index 4. -/
def eqn4 : Row :=
  ⟨49, nil, [co4_0, nil, nil, nil, co4_4, co4_5, co4_6]⟩

/-- The equation of index 5. -/
def eqn5 : Row :=
  ⟨48, nil, [co5_0, nil, nil, nil, co5_4, co5_5, co5_6]⟩

/-- The equation of index 6. -/
def eqn6 : Row :=
  ⟨49, nil, [co6_0, nil, nil, nil, co6_4, co6_5, co6_6]⟩

/-- The equation of index 7. -/
def eqn7 : Row :=
  ⟨49, nil, [co7_0, nil, nil, nil, co7_4, co7_5, co7_6, co7_7]⟩

/-- The equation of index 8. -/
def eqn8 : Row :=
  ⟨49, nil, [co8_0, nil, nil, nil, co8_4, co8_5, co8_6, nil, co8_8]⟩

/-- The equation of index 9. -/
def eqn9 : Row :=
  ⟨49, nil, [co9_0, co9_1, nil, nil, co9_4, co9_5, co9_6, co9_7, co9_8, co9_9]⟩

/-- The equation of index 10. -/
def eqn10 : Row :=
  ⟨49, nil, [nil, nil, nil, co10_3, co10_4, nil, nil, nil, nil, nil, co10_10, co10_11, co10_12]⟩

/-- The equation of index 11. -/
def eqn11 : Row :=
  ⟨49, nil, [nil, nil, nil, co11_3, nil, co11_5, nil, nil, nil, nil, co11_10, co11_11, co11_12]⟩

/-- The equation of index 12. -/
def eqn12 : Row :=
  ⟨49, nil, [nil, nil, nil, co12_3, nil, nil, co12_6, nil, nil, nil, co12_10, co12_11, co12_12]⟩

/-- The equation of index 13. -/
def eqn13 : Row :=
  ⟨49, nil, [nil, nil, nil, co13_3, nil, nil, nil, co13_7, nil, nil, co13_10, co13_11, co13_12,
    co13_13]⟩

/-- The equation of index 14. -/
def eqn14 : Row :=
  ⟨49, nil, [nil, nil, nil, co14_3, nil, nil, nil, nil, co14_8, nil, co14_10, co14_11, co14_12,
    nil, co14_14]⟩

/-- The equation of index 15. -/
def eqn15 : Row :=
  ⟨49, nil, [nil, nil, co15_2, co15_3, nil, nil, nil, nil, nil, co15_9, co15_10, co15_11, co15_12,
    co15_13, co15_14, co15_15]⟩

/-- The equation of index 16. -/
def eqn16 : Row :=
  ⟨49, nil, [co16_0]⟩

/-- The equation of index 17. -/
def eqn17 : Row :=
  ⟨49, nil, [co17_0]⟩

/-- The equation of index 18. -/
def eqn18 : Row :=
  ⟨49, nil, [co18_0]⟩

/-- The equation of index 19. -/
def eqn19 : Row :=
  ⟨48, nil, [co19_0]⟩

/-- The equation of index 20. -/
def eqn20 : Row :=
  ⟨49, nil, [nil, co20_1]⟩

/-- The equation of index 21. -/
def eqn21 : Row :=
  ⟨49, nil, [nil, nil, co21_2]⟩

/-- The equation of index 22. -/
def eqn22 : Row :=
  ⟨49, nil, [nil, nil, co22_2]⟩

/-- The equation of index 23. -/
def eqn23 : Row :=
  ⟨49, nil, [nil, nil, co23_2]⟩

/-- The equation of index 24. -/
def eqn24 : Row :=
  ⟨49, nil, [nil, nil, nil, co24_3]⟩

/-- The equation of index 25. -/
def eqn25 : Row :=
  ⟨49, nil, [nil, nil, nil, co25_3]⟩

/-- The equation of index 26. -/
def eqn26 : Row :=
  ⟨49, nil, [nil, nil, nil, co26_3]⟩

/-- The equation of index 27. -/
def eqn27 : Row :=
  ⟨48, nil, [nil, nil, nil, nil, co27_4]⟩

/-- The equation of index 28. -/
def eqn28 : Row :=
  ⟨48, nil, [nil, nil, nil, nil, co28_4]⟩

/-- The equation of index 29. -/
def eqn29 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, co29_4]⟩

/-- The equation of index 30. -/
def eqn30 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, co30_4]⟩

/-- The equation of index 31. -/
def eqn31 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, co31_5]⟩

/-- The equation of index 32. -/
def eqn32 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, co32_5]⟩

/-- The equation of index 33. -/
def eqn33 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, co33_5]⟩

/-- The equation of index 34. -/
def eqn34 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, co34_6]⟩

/-- The equation of index 35. -/
def eqn35 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, co35_6]⟩

/-- The equation of index 36. -/
def eqn36 : Row :=
  ⟨48, nil, [nil, nil, nil, nil, nil, nil, co36_6]⟩

/-- The equation of index 37. -/
def eqn37 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, co37_7]⟩

/-- The equation of index 38. -/
def eqn38 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, co38_7]⟩

/-- The equation of index 39. -/
def eqn39 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, co39_9]⟩

/-- The equation of index 40. -/
def eqn40 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co40_10]⟩

/-- The equation of index 41. -/
def eqn41 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co41_10]⟩

/-- The equation of index 42. -/
def eqn42 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co42_10]⟩

/-- The equation of index 43. -/
def eqn43 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co43_10]⟩

/-- The equation of index 44. -/
def eqn44 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co44_10]⟩

/-- The equation of index 45. -/
def eqn45 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co45_11]⟩

/-- The equation of index 46. -/
def eqn46 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co46_11]⟩

/-- The equation of index 47. -/
def eqn47 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co47_12]⟩

/-- The equation of index 48. -/
def eqn48 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co48_12]⟩

/-- The equation of index 49. -/
def eqn49 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co49_13]⟩

/-- The equation of index 50. -/
def eqn50 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co50_13]⟩

/-- The equation of index 51. -/
def eqn51 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co51_13]⟩

/-- The equation of index 52. -/
def eqn52 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co52_14]⟩

/-- The equation of index 53. -/
def eqn53 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co53_14]⟩

/-- The equation of index 54. -/
def eqn54 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co54_14]⟩

/-- The equation of index 55. -/
def eqn55 : Row :=
  ⟨49, nil, [nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, co55_15]⟩

/-- The equations. -/
def eqs : List Row :=
  [eqn0, eqn1, eqn2, eqn3, eqn4, eqn5, eqn6, eqn7, eqn8, eqn9, eqn10, eqn11, eqn12, eqn13, eqn14,
    eqn15, eqn16, eqn17, eqn18, eqn19, eqn20, eqn21, eqn22, eqn23, eqn24, eqn25, eqn26, eqn27,
    eqn28, eqn29, eqn30, eqn31, eqn32, eqn33, eqn34, eqn35, eqn36, eqn37, eqn38, eqn39, eqn40,
    eqn41, eqn42, eqn43, eqn44, eqn45, eqn46, eqn47, eqn48, eqn49, eqn50, eqn51, eqn52, eqn53,
    eqn54, eqn55]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [8, 11, 10, 55, 15, 8, 154, 32, 10, 10, 559, 88, 7292, 251, 107, 76, 2, 2, 2, 3, 3, 3, 3, 2, 14,
    11, 15, 4, 4, 3, 4, 2, 2, 3, 33, 31, 41, 8, 7, 54, 138, 117, 2966, 111, 148, 18, 24, 1442,
    1918, 62, 3, 50, 27, 1, 22, 19]

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53,
    sol54, sol55]

end QED.ChainPilot.Twin.Space.Start.Panel0

end
