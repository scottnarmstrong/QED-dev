/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeCheck

/-!
# Group IV(a), the sum over the grid: Gauss rules, part 1

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

/-- The rule with 3 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule3 : Rule :=
  ⟨152, [⟨0xc64bf7a1fb923e09790030698d903990781f0d, 0x8e38e38e38e38e38e38e38e38e38e38e38e38e⟩, ⟨0x0,
      0x71c71c71c71c71c71c71c71c71c71c71c71c72⟩]⟩

theorem gaussRule3_fits :
    IsRule 3 gaussRule3.node gaussRule3.weight (1 / 10 ^ 43) :=
  rule_fits (n := 2) (E := 1) (by decide +kernel) (by decide +kernel)

/-- The rule with 6 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule6 : Rule :=
  ⟨152, [⟨0xeeb652740500ee65a359a0316e3994655a14bb, 0x2bdbec03c5b7ef29751c9c4249c3a044fb82af⟩,
      ⟨0xa94504b2ae4af25083e154a81bac11ba36f72b, 0x5c5aded5e530701804afd6f1c9fed78158585f⟩,
      ⟨0x3d1625a06ceb8a4843fc3741b1d600b2acb73c, 0x77c935265517a0be86338ccbec3d8839ac24f1⟩]⟩

theorem gaussRule6_fits :
    IsRule 6 gaussRule6.node gaussRule6.weight (1 / 10 ^ 43) :=
  rule_fits (n := 5) (E := 3) (by decide +kernel) (by decide +kernel)

/-- The rule with 8 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule8 : Rule :=
  ⟨152, [⟨0xf5d58e58566334006aef72dd3ef697f33de5d7, 0x19ea1d04ca037408f8d65c4f7ca2f3a1df3db2⟩,
      ⟨0xcbf255924fa0f0d674e8dfb0b777f4ac2da8c8, 0x38edf6a63a572b2bba4e30288df8b25b8c8a57⟩,
      ⟨0x86894ac194259fa3c49aa22fab659642068b6f, 0x504f142895585550ff06c1e97983e1c5a60721⟩,
      ⟨0x2ef5929e78e689ca90661f02c4418c05d0440f, 0x5cd8d82c664d0b7a4dd4b19e7be0783cee30d6⟩]⟩

theorem gaussRule8_fits :
    IsRule 8 gaussRule8.node gaussRule8.weight (1 / 10 ^ 43) :=
  rule_fits (n := 7) (E := 3) (by decide +kernel) (by decide +kernel)

/-- The rule with 11 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule11 : Rule :=
  ⟨152, [⟨0xfa6d317ebf4da96d8802d60f5813870c83e511, 0xe404b932ddc92be6319145f9daa4e3bd5262f⟩,
      ⟨0xe31688d7823a96b9df585f5b59ad5ac17c4feb, 0x202608fbdf119ae81500603c3d57461e1bd9d7⟩,
      ⟨0xbaeb3de90ca24dab4f82d45fbaef85d3205ae1, 0x2fb0b71b7fe3313a05afc303f8fd5ca994951f⟩,
      ⟨0x84e37be26c6708a1fe0665d9c5b3c43c7e2859, 0x3bb296288dc0b7d53781b7ff6b8179062253d2⟩,
      ⟨0x4500c7bfad0b04eeb21d86c0ddf8ec750e5fab, 0x4347289be9643cc4995b0542f64a05631c0b35⟩, ⟨0x0,
      0x22ef3590fc09ac85b15a0b1dca3590933c0bd3⟩]⟩

theorem gaussRule11_fits :
    IsRule 11 gaussRule11.node gaussRule11.weight (1 / 10 ^ 43) :=
  rule_fits (n := 10) (E := 6) (by decide +kernel) (by decide +kernel)

/-- The rule with 14 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule14 : Rule :=
  ⟨152, [⟨0xfc7d187eed5859c7d0a139df522b73eb35fdc0, 0x8fd96c593faa9b2ebad510128cd8f673c64e9⟩,
      ⟨0xedade895ccf4f7f2faa612ed2c8c32085f9af0, 0x14853d8adc703d229cec2e7295446391fb67ab⟩,
      ⟨0xd3c377236ece1e177de7285fa7d4d54667acb0, 0x1f1bd74ef611c0f72c431a622a8d5054fd2f9d⟩,
      ⟨0xaff26d84f064475ede1f8312dc5dcb0ab6d099, 0x283e777dc5a5e32681925c0254db80009f70a7⟩,
      ⟨0x83e755aa7784af73c04b3d8017da55eee6bee5, 0x2f7f71c551eafb67a9c18c59b3fbec24435420⟩,
      ⟨0x51b159244b5c0923c5c2008a2240c6e81fefc1, 0x3487e2f2df5611fbdf9f834478e91f40c9a23b⟩,
      ⟨0x1ba97d36de76af994446dc3802a7be980fbd43, 0x371b882aa29c67a9402ffa8995a0314c1e9ccd⟩]⟩

theorem gaussRule14_fits :
    IsRule 14 gaussRule14.node gaussRule14.weight (1 / 10 ^ 43) :=
  rule_fits (n := 13) (E := 5) (by decide +kernel) (by decide +kernel)

/-- The rule with 15 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule15 : Rule :=
  ⟨152, [⟨0xfced13e1973683ae5481d90276edd46fe5fcc6, 0x7df71c89e8a46b196dac84ccb00c0f808fa0c⟩,
      ⟨0xeff12627c5a23c9b8458d60749b5bc62977025, 0x12038260b5d026062ba8bbd96c03884a43d084⟩,
      ⟨0xd924110fffeb18b8ced2f463efc1034eb8e947, 0x1b6ec9635f1145ad4dce377697a587ec16c3b2⟩,
      ⟨0xb97370c0d59e1e66646f3043cbc4e0f7c48211, 0x23bae7692c62c14fcac9aa927312b7dfe80413⟩,
      ⟨0x922b3b78479d213ac35477ef5c614ad26d62d2, 0x2a909e6150dda2f620c13ac459fcd21eec5e73⟩,
      ⟨0x64e71a495f5ad6e2335fad2a06b82a75fa29de, 0x2fa83f4edb84cdfa6b2b1e94eebf060a5b0dac⟩,
      ⟨0x338174c5de096a91faf0d0a27c80ba2bc40c54, 0x32cc67e3fa059bd847dd39d9fc57ae9837b630⟩, ⟨0x0,
      0x19ee1575f9c97f82511b069d792ff030354b5e⟩]⟩

theorem gaussRule15_fits :
    IsRule 15 gaussRule15.node gaussRule15.weight (1 / 10 ^ 43) :=
  rule_fits (n := 14) (E := 4) (by decide +kernel) (by decide +kernel)

/-- The rule with 18 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule18 : Rule :=
  ⟨152, [⟨0xfdd73702387b3b825b492ab67c76cb9015c952, 0x588a0872a881d6662a0f4ed642ddb4a77c0e1⟩,
      ⟨0xf4b0e0dc24886b0abe7e8728afa251adfda2e8, 0xcba17b9a3a86476bf285d7a65520ca664e6b2⟩,
      ⟨0xe4819861ef999aabbc47019b9a6d5deedc08a8, 0x1390a2fc0485c65b3526adfc8706f9a21b36fd⟩,
      ⟨0xcdbf9bb26b85ae127f0d30aa4cf470ab49086d, 0x19d7567a3a5730cfe65730bd18b78d61e3c84f⟩,
      ⟨0xb11266ed02db6ed9d28a104894c0daba57d4c9, 0x1f5fc72cc7c3080f72817c0492d254facd16ce⟩,
      ⟨0x8f4d2424b7a3efae84d6969227607a1c6549b4, 0x24012c8eecb02bce8c484550efd458ca6030f5⟩,
      ⟨0x6968862c92ab312c803457bbd76fdf82566f4e, 0x27996a34dc14e636a8fde99c430bd36a3674be⟩,
      ⟨0x407b9d9da86b8de7f1dcfabca6be5ef71f9e24, 0x2a0e060d30b2b981b480e3d3b0ef6a68b01bfd⟩,
      ⟨0x15b3d0b4884000a95364340c3db3105fac6455, 0x2b4cea4b31b7b36166704019201fa5731080a3⟩]⟩

theorem gaussRule18_fits :
    IsRule 18 gaussRule18.node gaussRule18.weight (1 / 10 ^ 43) :=
  rule_fits (n := 17) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 19 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule19 : Rule :=
  ⟨152, [⟨0xfe0e5ffaa2808bb061848fa4a1b908bddb9ea0, 0x4fb729ff7e5faabf82b61ce98316a07decc4d⟩,
      ⟨0xf5d03392c58d50f68a1fcc874e20ec68d56374, 0xb78f1f65aad5a0d28de690a867c71ed7d1b68⟩,
      ⟨0xe73539ad3708580d02c97909a4320efbc1ee89, 0x11ace735068375054db90675134455cc68d362⟩,
      ⟨0xd29d6d7fc453a0711654aa453109baf16f0741, 0x176be3dac75c87080ccd0a0075b55c293c19ef⟩,
      ⟨0xb8913d492d4c5f7e4f58442a8415e805a2bb4d, 0x1c8fa1b5f341d95d9e7939f069da5a98c30b7d⟩,
      ⟨0x99bd564b49cc7a6d4f1c94027814d9d1220498, 0x20f6050a563c56f969e78348d6c6b6e8d67ab7⟩,
      ⟨0x76ee1bace362cc88610cefd543e7fb6855062d, 0x2481df7206ab609ec99e2d35ea49e3df6f0921⟩,
      ⟨0x510a58486e747c1f86c631f9ea44a49679cc7a, 0x271bace29cbaf1cbd2032688ee0cece1b3403e⟩,
      ⟨0x290d43a2a7d6c6a6d524c898b0d71301332b39, 0x28b22e9f75c1388e44abd029beb273a28110ee⟩, ⟨0x0,
      0x149d6ea57ce6f3e99bc2438f80ae1c2fc24a7a⟩]⟩

theorem gaussRule19_fits :
    IsRule 19 gaussRule19.node gaussRule19.weight (1 / 10 ^ 43) :=
  rule_fits (n := 18) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 22 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule22 : Rule :=
  ⟨152, [⟨0xfe8a17073c9db3bcc6d42906fbbfc8d4116b78, 0x3bea9096980c0ced44a16fa4566e9a8e68aaf⟩,
      ⟨0xf855e281583aaa835835bff2cc5c199fdb17af, 0x8a578d1bb7e433cbd565595827c7ceaebea43⟩,
      ⟨0xed4d09fd5981a9446470b163f79451034b7ccb, 0xd63189447900e7f6de21f32ab9b3d7f9b51fc⟩,
      ⟨0xdda5e4a1c62e84d51be5201a57459d917c5a94, 0x11de2e6d4275f0f69831aed80443c63493e0d9⟩,
      ⟨0xc9ae5cb8eb7d03937aeab40c3ac1ec98c3c5ab, 0x160044e4116981e9b1e694e6db991dce4ff428⟩,
      ⟨0xb1c9ead2e016c2715116c0f178a7f54fbabd90, 0x19b4bdca70205e015d325d6b5cccd5b9d40e86⟩,
      ⟨0x966f99faded46f5fe2663f92293c4421ecef14, 0x1ce9218653feaf32b99d0725732db57da0c68e⟩,
      ⟨0x7827b44656fcdd5eacb41a96e35dba75559192, 0x1f8d77bf8e2ffb75ec9d2e6dd7c5c938b1d8fc⟩,
      ⟨0x57891b200ffa72d755ca50c2495d04c2739bbf, 0x219496392981810eb29c1b09e33c632ee215ac⟩,
      ⟨0x35365746c22e1aee7a7a66efa2ea582c4f7ec0, 0x22f46235f166b1f21e5fa8226f318540dcc952⟩,
      ⟨0x11da6eda27aee2b443f82ce1b6151700cf5559, 0x23a602bfd25a3ee9e1fcda53b2763b09c8d704⟩]⟩

theorem gaussRule22_fits :
    IsRule 22 gaussRule22.node gaussRule22.weight (1 / 10 ^ 43) :=
  rule_fits (n := 21) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 24 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule24 : Rule :=
  ⟨152, [⟨0xfec496f348cc1391b9e8351016c015cbc1dede, 0x328cb7a62244034438fde2c0e745055cac128⟩,
      ⟨0xf987cf865fc3b1c1fd96b3b2de6706679bda4d, 0x74dd545121bc73c82235e626836febdf2b404⟩,
      ⟨0xf032c2d385526529b96a405c4e12cb3c6d74dd, 0xb55c427abe4bc62dbd54431599ac6f543bb23⟩,
      ⟨0xe2ec20c32687a5506b87b4e8aba58389eec754, 0xf2e312ae92f6cd0314914620301e72cf061ff⟩,
      ⟨0xd1eba67069b7fe30809d30e7159665efb5f32b, 0x12c6d5c2eff0646cbd4d26f0c4ade0db44cca8⟩,
      ⟨0xbd78c76dceeeb074b2c8c577a3e2d0efedef91, 0x16108ef504463a1d095c89ac4d394d2353006e⟩,
      ⟨0xa5e9772fd08431b5b49ba9f6df22951b632709, 0x18fd8936444b1647b62cce44cb72123ea8a36a⟩,
      ⟨0x8ba0bdd626b9560d2de413acc666feeb152682, 0x1b8177ba4a68dc0796819b9cbbe3e30454683c⟩,
      ⟨0x6f0d17607892d4cf29d81d48485679a82e5109, 0x1d91c78acb1b2d27c2025f8b7beb01380279c2⟩,
      ⟨0x50a6a31623a43e61cbf0bf6534c322d39f38d6, 0x1f25cbce1d1ff5fc4baef12f94b106e4b32f28⟩,
      ⟨0x30ed2a85729f19e41cbda9987acd4bddc49d02, 0x2036e22f9f17af8a5473c84e6fee7ed514406e⟩,
      ⟨0x10660853eda2e7b82ad5b4423029d3b5953548, 0x20c08ebcec6e6bd4b7b1375612f05896afab9e⟩]⟩

theorem gaussRule24_fits :
    IsRule 24 gaussRule24.node gaussRule24.weight (1 / 10 ^ 43) :=
  rule_fits (n := 23) (E := 6) (by decide +kernel) (by decide +kernel)

/-- The rule with 25 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule25 : Rule :=
  ⟨152, [⟨0xfedcd2528e17b6080d3344527bdeafdf5d8867, 0x2eab437f06a4819c24aac3bc6457aa1ce2e1c⟩,
      ⟨0xfa06a591da0ba6fc6e8796f36658e33c0e6b64, 0x6bf334d991bd24a1536964b8896c4695f4b71⟩,
      ⟨0xf166c8106358612c51221b75e954d10328c9aa, 0xa7afd13286e174321f86747199fadd2c29b26⟩,
      ⟨0xe51e321111a30b2a37690f0395d1c3bc7f7023, 0xe0e3bf19cefdbdda3e687cf4c8df23cd73d15⟩,
      ⟨0xd55c7f019ebbaa4254a455d5f53cc1388ba548, 0x116af5d29931007e5bd633d9b7aea4b20dd0a9⟩,
      ⟨0xc25ed0a7ee3613b67be3a6cd588f07dcff2703, 0x148419d7047212b2ea2876f328c4d18727a7ab⟩,
      ⟨0xac6ed874476ea54b8d70e1661dc508b941d00f, 0x174da0d03a822fb086bfff4b659605ac0ca773⟩,
      ⟨0x93e1b7c17f618951c8ce7f90aea0223b704bc3, 0x19bcb95550b7c723a78e0c8ba7a82bca8ed02f⟩,
      ⟨0x7916b4fe7a5f4afdbace784f613d7013855e53, 0x1bc7f12e17567f23127298c8c476f81278253c⟩,
      ⟨0x5c75c9c9ac175e4cc0c80d98d099345621109e, 0x1d6759d2b4d1ad7fc21ff7af5a8bac3dfa019b⟩,
      ⟨0x3e6e0f6228b97945f6dbb616d480a981b49cdc, 0x1e94a725b474a6248fa6342846010128975f7e⟩,
      ⟨0x1f740f7c98999dfe11bc8ab6f22b8ce3099019, 0x1f4b47ded3973678ecfe8f5f4a7fe95f245f27⟩, ⟨0x0,
      0xfc43ba1340adf359d1bc3beadc0ea5d39d8c5⟩]⟩

theorem gaussRule25_fits :
    IsRule 25 gaussRule25.node gaussRule25.weight (1 / 10 ^ 43) :=
  rule_fits (n := 24) (E := 5) (by decide +kernel) (by decide +kernel)

/-- The rule with 26 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule26 : Rule :=
  ⟨152, [⟨0xfef25d84f975d8af9e22e2454dfd080249a78f, 0x2b37ea851c4138dbf875966abeffdc2cb875a⟩,
      ⟨0xfa7777f543f274ed54928ac7c4b4af8a7981c3, 0x6403f8fe1a6d52b233642cf799df722a690e8⟩,
      ⟨0xf279043f6c04b13e12bd9d0d64eb4ac07878a1, 0x9b7e71aba3dc160a0399bd91182e665f425cf⟩,
      ⟨0xe71346615a9d2895f86f0589ae88cb0623c7fb, 0xd0cc06e89b1263c005f14cd36df54637f4ede⟩,
      ⟨0xd86f2532cfff15b7c5790c2b0f708f9dc4b186, 0x1032ba57abce0babebdf48e63bb66b3a373dba⟩,
      ⟨0xc6c13ac3423d2466f07f650b96f0ecb6724cc0, 0x131e801cc5e838c3886ce2b9841df72d31f902⟩,
      ⟨0xb2490e938bed6ea698e79a5dabd370e6acc157, 0x15c59156bc492b541f6393acd3779bcfaa6a52⟩,
      ⟨0x9b502fa53ef487b56d79c9b896bc4f02e1debf, 0x181e65475c4b5432f6039ab15ebcf6b8fdab78⟩,
      ⟨0x82292bb220490925e6d8c1380f7fe33428fe21, 0x1a208c9728627c242558b9e6baa42a377976a3⟩,
      ⟨0x672e665ad9cc554f5b219be03f660a91c382d7, 0x1bc4cf7f9b6f16648eeffeb5f275ec774a0dcf⟩,
      ⟨0x4ac0d443ddac8f83f258778387069b8e49ff44, 0x1d0547aeae7cfc7301e2e8787179d9dcf8b42f⟩,
      ⟨0x2d469ea17125c1ffa1950ffe17cb53c5256058, 0x1ddd75758196a7e9ad84a42682d89176541d13⟩,
      ⟨0xf29b41237c9e9f7ecded0066d96c29720c58f, 0x1e4a4ff10a7634ce8f4613e9fe9a595ef8d0d7⟩]⟩

theorem gaussRule26_fits :
    IsRule 26 gaussRule26.node gaussRule26.weight (1 / 10 ^ 43) :=
  rule_fits (n := 25) (E := 6) (by decide +kernel) (by decide +kernel)

/-- The rule with 27 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule27 : Rule :=
  ⟨152, [⟨0xff059aab0fc4848df4085338b29d7398f83a0e, 0x2822fdf92ede3e19bec03ac3b15bc8a755d72⟩,
      ⟨0xfadc43d1d658a1a0d2db0227a2c352d1f4f440, 0x5cec3cec66b7d3cab3db889e52e8e5ed55238⟩,
      ⟨0xf36e380d8ff3e41cd772103a470542721bebd3, 0x9093a4b88847c6b9cdc3104e01bd036a59cbe⟩,
      ⟨0xe8d3d557999a2e2f20d7c41773381f4837480e, 0xc25a50afd8e6f199565000ef00dcbe7ebfe73⟩,
      ⟨0xdb30710383e0efb153b1f334705ee46fa87bed, 0xf198b89d0bdc8340cecf19406019c1b0bf96c⟩,
      ⟨0xcab18bcfb5493b422dd951a2adb53e6e2920d0, 0x11db0f1502afa0c4769f3ec7ca9fcfa37783d0⟩,
      ⟨0xb78e31ec808ed7dc6351cc2798d076b375619d, 0x1460fc0fb00c4959b41c52e3dfaab5c90c760c⟩,
      ⟨0xa20641c0e34c3da44e4fead2b564fa77d70549, 0x16a2e66e278aa1732fac97d8dd4060c63d6ec6⟩,
      ⟨0x8a61965bab9f4ad1bd63078b71ef37b3212a47, 0x18994555918b59119001b0698cc25190466a71⟩,
      ⟨0x70ef1781f4356d1bf6fd63d704dac4dd0944aa, 0x1a3d8c1e36b218509d9fb5f5e60b8b6bb60f21⟩,
      ⟨0x5603b24bc863b055f36bf7d4af260b5ab14937, 0x1b8a402338b3ac9918f7c1fe050c833fe840be⟩,
      ⟨0x39f93db06f8b92d7b21e0c1b84d65997a06dcc, 0x1c7b0b07175d8745cd27c8dcec5f38ef4cf4c6⟩,
      ⟨0x1d2d4eafd55fb1d2225b61921a79c42abee3e5, 0x1d0cc92b68574e083c5b1855f19d23780ef4a1⟩, ⟨0x0,
      0xe9eca14f4e96c4dcf23ee0d2c2eda0715af60⟩]⟩

theorem gaussRule27_fits :
    IsRule 27 gaussRule27.node gaussRule27.weight (1 / 10 ^ 43) :=
  rule_fits (n := 26) (E := 6) (by decide +kernel) (by decide +kernel)

/-- The rule with 29 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule29 : Rule :=
  ⟨152, [⟨0xff2662491ad3091a23ceaa5b8faf5e143a2f64, 0x22e29ef9f550a99decc1f53da17d6f8db8b31⟩,
      ⟨0xfb881a2bedf8017634c58a988a2a3ee8341628, 0x50d2973ff78d26bce9eadc5aa6e6ed7de9e64⟩,
      ⟨0xf510ab36cc7bb240999a2390f30c2ccb800776, 0x7de9be0abc267a1a01ef6e89ead92f5357746⟩,
      ⟨0xebd277be414ae3ea116056aab575d3a4bf086b, 0xa99535881335fff0ca9ec81e826fb5225b1dd⟩,
      ⟨0xdfe8435ffa2137ff960067916479bc82bc1438, 0xd35518e3062ee47a2a72715c7b41a133002bb⟩,
      ⟨0xd1749aa75e8be7b2ef6fd4b8480a277c0dae03, 0xfab0178c94984b246066f994c3f485d909034⟩,
      ⟨0xc0a167cba78bc0002f442abcff7398f446785e, 0x11f33fb6318ce3f71dbf59105fba3cc3e9f284⟩,
      ⟨0xad9f77caace083cb7c2cda54ce24060c4f1813, 0x14076d505783cbe11cb952f108ed3897a7cfca⟩,
      ⟨0x98a5ec81e8a6c8000fc8931e623408f234c449, 0x15e182861a5e9ba187a49314f58843126b2eae⟩,
      ⟨0x81f19ca5f045081d3cef67d01c86870d304330, 0x177c202ab8b4ad363a91b1cf5ba67b5526d4d1⟩,
      ⟨0x69c4633ef48f59f4bc4827401e62fb878fd5fb, 0x18d29f30548b931dea3e0a9fada2c9f59a5168⟩,
      ⟨0x5064609e8d031c08a0babd4d9ec46896e96fe5, 0x19e11e22b5b69d76f397ccba4a0c859ccf9512⟩,
      ⟨0x361b2ef5048f0e0374dd1400364136737f1397, 0x1aa48c672b99c182e1be9ca33b52f4e4782cf3⟩,
      ⟨0x1b350cd2b255a002b3fa1473d750db65f8cf2c, 0x1b1ab31f91b836eb0417e47e654b9fdcbd3e0f⟩, ⟨0x0,
      0xda11dcb16d7c6acfcc36f6b8e8db160670312⟩]⟩

theorem gaussRule29_fits :
    IsRule 29 gaussRule29.node gaussRule29.weight (1 / 10 ^ 43) :=
  rule_fits (n := 28) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 30 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule30 : Rule :=
  ⟨152, [⟨0xff34694fb234b28729b4189748f9b867198c3a, 0x20a34162de484eb3849eae2feb891b38a7102⟩,
      ⟨0xfbd1ac939aad8a80ef0e9f96a180cadc44d188, 0x4ba37ed7800650f2772baf833dfe935017fc9⟩,
      ⟨0xf5c3fe317bdae56f82f417d873dd96a0685439, 0x75e6f42fbd97b4716ca284a53575b8de81ea4⟩,
      ⟨0xed1b7241432b7935ff8af1a1145171cfa39857, 0x9eebe6f32a007f6c1ef45387959844b3b8585⟩,
      ⟨0xe1ef7cbdf7941c1225f818fdb9ea846cbd9eea, 0xc641e18d8acf6852e96e3b45c729ad4049f5f⟩,
      ⟨0xd45e6bfb50b752ec2371c24759b50073b97efc, 0xeb7df19b2d06f16b2574cd054e9e8094b5ba1⟩,
      ⟨0xc48d0fd17f4138b37a05cbd71cb486a308ebfe, 0x10e3afe7b90638523f8e686a786eec49ab1f5a⟩,
      ⟨0xb2a6547ca27c5483629185d282a5688a63d9f5, 0x12e1abeb620f4e226a2df266bf8e839adaefa6⟩,
      ⟨0x9edacdce402165cf6936fe0d0a3bcaf94ebb15, 0x14ac6b18f8353b28c83beaa019baa347157b64⟩,
      ⟨0x8960333e838aaa967f886271c1b21e0e703656, 0x163f10800ed9cb494a19c06b069682f36c03ca⟩,
      ⟨0x7270ce1c5faa69a31b013d12c500f5614dcca5, 0x179557743c7fbd7316615fd25689a4a594211d⟩,
      ⟨0x5a4adb5d4cbe3bd220e886e911f9366f8ffb42, 0x18ab9f1e859c527394fd3cfc655c7dafb7a1a7⟩,
      ⟨0x412fe2b63ebbd36e2fa1422523d6f772aa00d3, 0x197ef454512ac3ff466e6e3e3f42c1ea5acc86⟩,
      ⟨0x276404c6c986b460bc04be3461b1bae3f9f73b, 0x1a0d1997eea523673570d5ff3bd47ead75c095⟩,
      ⟨0xd2d423870a099d14db209a426e2f8ee344288, 0x1a548d2c7c13a8f8034bd534c00e2954dc9201⟩]⟩

theorem gaussRule30_fits :
    IsRule 30 gaussRule30.node gaussRule30.weight (1 / 10 ^ 43) :=
  rule_fits (n := 29) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 32 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule32 : Rule :=
  ⟨152, [⟨0xff4caf38204daf8b33299ffc79dd2323b48403, 0x1cbf8bc743cc5c46899563c44e6fecb723081⟩,
      ⟨0xfc510938a5e6dcaa00be3e7340ed48a465d848, 0x42a8f0921a5b2443d1f239d5613cfcc4db3ed⟩,
      ⟨0xf6faa8c029dd52f23bef4d4418992e310fdd68, 0x680182a14c7fe8c3e317483db4266feda8a22⟩,
      ⟨0xef56012cfbfa119d38694cbaec416182d589a6, 0x8c62c0051aaec9e6ceb745a5101e2f3a9a90d⟩,
      ⟨0xe5754da2ba65ca5ce51707a6bb45dbe7054198, 0xaf74b1d19aa4a54558f93cbac7b7538f6ac7f⟩,
      ⟨0xd97027eb435097fa8603eacb0e4e9ecbeca2b2, 0xd0e3574b0fdfd1b8165e112e1e0367b6e4b6b⟩,
      ⟨0xcb634a40e25e298af77c10ec67f9ca121f2b67, 0xf05ebb64924c0b6621d858cb4af331609a4fa⟩,
      ⟨0xbb70498eb49dcdc58c5da003d8a65934060c15, 0x10d9b9a62cac0fcf32080185524510446c667d⟩,
      ⟨0xa9bd44e243fc4dce48365635b1e56e281306e9, 0x12854103b35e0c1e306400aac794a7ad330ae6⟩,
      ⟨0x96748a34b16521c8886bbdcf3dd9a213bf3812, 0x140483e126fd13ab0f162542a75f8a846c6d4f⟩,
      ⟨0x81c431433594ea34a14d44582af90c1b66daeb, 0x1553ee25ebebc67a3fbd4c1f67864548cf22b9⟩,
      ⟨0x6bddad5f1be3c4e9b3b86b768dfb731e46de8c, 0x16705e18e13ed102556603868a2628f29361c5⟩,
      ⟨0x54f557395ef7d6c074bf5e595f33d919af8c05, 0x17572bdb3f6e508f800895490e99da19d6a7cc⟩,
      ⟨0x3d41efc3381296b6037b44d3e629be65fcebf4, 0x18062fc0f6fef8f24bd528bb80c023c5b704cb⟩,
      ⟨0x24fc1d4e2fe46e6cc553aca6683aa74c616d08, 0x187bc776f8c6d6e382e3438ec473acd050bc0b⟩,
      ⟨0xc5de42446624c6c08903d8a4cbe8505273aa3, 0x18b6d9eaec77ad2c20b12a30ef02ad4a007fab⟩]⟩

theorem gaussRule32_fits :
    IsRule 32 gaussRule32.node gaussRule32.weight (1 / 10 ^ 43) :=
  rule_fits (n := 31) (E := 7) (by decide +kernel) (by decide +kernel)

/-- The rule with 33 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule33 : Rule :=
  ⟨152, [⟨0xff57398a02e629f40167d0ad5fbbac46d95f29, 0x1b0f21c8e28f1c132aabe8ca63d11547016be⟩,
      ⟨0xfc885ccb1ccf586b3102fd0196c37808739ba4, 0x3ec1f7eeac8e927c489fec5b41b1327230885⟩,
      ⟨0xf781b4ca245f623f9948c2126912074ec02671, 0x61f5450f682821f63e0f66d3c0f9ce7f26744⟩,
      ⟨0xf04e463f4de074f18c4cfb974c8d47346b1dcc, 0x844d617f994a0eccc424334c7d64b61df53cf⟩,
      ⟨0xe6fe3b5017295de9517db9165db41a793514a4, 0xa57c162ba3e4dd84eb4361e5ef15a1157adf6⟩,
      ⟨0xdba68545e5dd066c6a3e73127922e066103876, 0xc536914c857877a52a50d77b6179515cbc913⟩,
      ⟨0xce60a7fb76be9b11fd8a6ae328e9a5fe29d799, 0xe3356602a17df2a21aa743b2bb459f3d29b1a⟩,
      ⟨0xbf4a7f70d3206de5363e11783989145c8c7edd, 0xff35150cbe801f2f2c97fe5a12f94411975c9⟩,
      ⟨0xae85fc58b541381fcd97bd55027922ee22e5ce, 0x118f69f6f070cb9ac468b165b36688c3e41073⟩,
      ⟨0x9c38d7a60066df0466ec66c817b2f8ec624f37, 0x1304012b4e70e7074eca9342a1c1119cc55294⟩,
      ⟨0x888c3da512ec3969da31b6c15993b526ff51a8, 0x144dd0acf663cc2a3acf1178ff6ae5eb21356f⟩,
      ⟨0x73ac7156e1d892278373f6d223a87942f00c0f, 0x1569f27c16798f43fa25f3e900dfb871a61daf⟩,
      ⟨0x5dc868db44d5f303e552367eb3394def164835, 0x1655e75df476d37f5704dcfc73253fb623ac2b⟩,
      ⟨0x471163c957915719cb9aa24fbb8ece2902dd7d, 0x170f9c7a683585246eb812201c9c8a6ce3b2aa⟩,
      ⟨0x2fba7c6327c7f6593fa7d82fe29a12659f7fff, 0x17957005cf6864c98a500307635d6d42abb4ed⟩,
      ⟨0x17f8349dbc56fa5b33b826780d7ac6a4d7e03c, 0x17e634ecd2bbbedbfbca7b99da4366861694db⟩, ⟨0x0,
      0xc009abcd3d1c1418edb198c9d003f35513efd⟩]⟩

theorem gaussRule33_fits :
    IsRule 33 gaussRule33.node gaussRule33.weight (1 / 10 ^ 43) :=
  rule_fits (n := 32) (E := 10) (by decide +kernel) (by decide +kernel)

/-- The rule with 35 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule35 : Rule :=
  ⟨152, [⟨0xff69b29d49827eae8d27de2ae6ebb11a453d07, 0x18193a22105e99a805d8aaaa4679350f5026f⟩,
      ⟨0xfce95bb6d5c93b7cd6385c1ca979a68d637d61, 0x37e9ee551cc36b80a81b894cb0ca384d8b067⟩,
      ⟨0xf86e997fb25abf30085f39673021dfb066def3, 0x5756c3d5f82a06d270a8809a1d42ccd018e7b⟩,
      ⟨0xf20223befc21d79cf6ebc065231bfabd3ad068, 0x7615ab955e874478e257612446f30cc169843⟩,
      ⟨0xe9b0d11e8d7102c8468b8f4eb191d10964d1d1, 0x93e8336b03771df28c8690d8324fc6b173021⟩,
      ⟨0xdf8b49e0399ddd9cd16f26b0585cf58b1c851e, 0xb09275012b3e2aed61c500075057427099a85⟩,
      ⟨0xd3a5e1a29289582ed3239f5a32fae5a9cb7472, 0xcbdaf7a3760ff324ea9d510d860a71f735f8c⟩,
      ⟨0xc6186dbee1bd8e25560f076ca80e1729b632b6, 0xe58b0e0df8f08fe5707b7b02c8e954e3226a2⟩,
      ⟨0xb6fe154ae46b438a438001bcd1197842f9857f, 0xfd6f3f593e730b1535cca7798cba5ba8d0fe9⟩,
      ⟨0xa6751a9d4d68975d48bafbcc337581da002853, 0x11357acccb094f68f828666467815254c5d851⟩,
      ⟨0x949e9ea58b97b9554ef9a9d5b9935f3d426c68, 0x12718715652a55d87598ea6b9c2707af93cf93⟩,
      ⟨0x819e5e884acec450de17117b6f317a848cadee, 0x13889f950dea970623e607bb7c746d9c31cff7⟩,
      ⟨0x6d9a6c0302444891cdfcc45ffe50ee08d01e80, 0x1478951bc1df2c90fd12a40684c89fb8b90b73⟩,
      ⟨0x58bae12505ea85f9b9f66f68d41a393f655811, 0x153f86e39d3087562c764b1ef3df9ba90fb333⟩,
      ⟨0x43298ff680dab5ef463781977796744753505b, 0x15dbe653d57df519307a1574dde731df1cc0d3⟩,
      ⟨0x2d11aeae224f306c0d59898b140107650df3d2, 0x164c7a1f3066ce251fb365f5b677e066999087⟩,
      ⟨0x169f811d45c593f36d65223daf8caf0d6815f7, 0x169060b7a66ea7041d5d62b7fbdd9afa9e6218⟩, ⟨0x0,
      0xb538909207ee3179f42888a8b6168941ddbba⟩]⟩

theorem gaussRule35_fits :
    IsRule 35 gaussRule35.node gaussRule35.weight (1 / 10 ^ 43) :=
  rule_fits (n := 34) (E := 11) (by decide +kernel) (by decide +kernel)

/-- The rule with 36 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule36 : Rule :=
  ⟨152, [⟨0xff71d133525b2a90dfa3feae2599cce4c237e4, 0x16cc147efc76a0deb5968b4fbd99fc590bbe9⟩,
      ⟨0xfd1400e4271d9bdaede557c75f14b668cf2878, 0x34e75a32e926b0d41d76c62abefc82921dfbc⟩,
      ⟨0xf8d6ce87dd6674b653f082641225bf91008fdc, 0x52a9da42fffd6f2997519e5f332a64ff9d4f5⟩,
      ⟨0xf2c204afad1ba58e12845f2d2077830d53a712, 0x6fd0ade8feea908bdddf88e45025d65f7cdc9⟩,
      ⟨0xeae12257b291d87f685f96c876e0f09cbd2e38, 0x8c23c7e547b04daa90db3359a587154eb5c7d⟩,
      ⟨0xe1431455999cb435338d9f9678fdfff5503d1b, 0xa76d54d6a9f85be445464abc465d002ebd043⟩,
      ⟨0xd5fa1476afdac88a594959e183eaa98d1977a5, 0xc179932d084820c5f68525623274fbc7498bb⟩,
      ⟨0xc91b8618eecbc4347fc7ae85240f2cf7197ba4, 0xda17211382783622c95caa7eaa9c3fba4b83e⟩,
      ⟨0xbabfcd66c7cc13d238ec929080d270218a98b1, 0xf11755a924ea7de22632d2864317afc9da54b⟩,
      ⟨0xab022108d286f31ec46cbc4db0e81be6c356b9, 0x1064e98348421d587fbe5cc61fcb2cba04d03d⟩,
      ⟨0x9a00568a067cfdd37e3972ae6a8766ce973879, 0x11994b25a09e6b83fe88bf4147b8af18242a05⟩,
      ⟨0x87daa9c8af661fb919572dbb761a476f801f09, 0x12ac51c29b9d8b256759f4c02b7fa6beb7ae82⟩,
      ⟨0x74b37fdcc460c027abf3a3232ec02bc54bbb36, 0x139bf414a64bb675583d240686090db46f3141⟩,
      ⟨0x60af25e679e0a726ee5a3581341fdbfa7fcabb, 0x14666beb110c1810710472f610e5772b62e81a⟩,
      ⟨0x4bf38c40376d70f4bd4792acff4e80b50049f4, 0x150a3986a48c7e37d1f02cece190edebce5f4a⟩,
      ⟨0x36a7fe962af2036b78342a9d86aae00934ba8f, 0x15862670d2d5c745ecc5ba289aeeffc5a0860c⟩,
      ⟨0x20f4d96bacff2d325687c917b0f1f853915e35, 0x15d947c8128c0448696e650a0d01c38a2b952b⟩,
      ⟨0xb033d9b93d181f8f006cacd3eb54be9b2946a, 0x1602fffd01de46b608b1c2889bcd0ba28061f8⟩]⟩

theorem gaussRule36_fits :
    IsRule 36 gaussRule36.node gaussRule36.weight (1 / 10 ^ 43) :=
  rule_fits (n := 35) (E := 10) (by decide +kernel) (by decide +kernel)

/-- The rule with 37 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule37 : Rule :=
  ⟨152, [⟨0xff794bd0f68811f02e224aba420ad186802192, 0x159933890bca337774d2025633fc3bc0a458b⟩,
      ⟨0xfd3b4a91aaf250d86b171fe1a4e7e1e8fb3976, 0x32214a84614e8da06da4acb5554a1d4a1d3ef⟩,
      ⟨0xf936d6d6f9ff442c0c9cf1abd754ebd339a875, 0x4e5a41c7bfe03083df82f299c3e80a30e2b52⟩,
      ⟨0xf372ec69b6101a65d6ff2d4da1ad8254ac15d7, 0x6a077a24c28c16b4bf157a1da2ea10f9c8b58⟩,
      ⟨0xebf9de47bf143e45e7e2114529b865158b7837, 0x84f67f18506cfc9a10668a824f2671f2cbeef⟩,
      ⟨0xe2d915e4a0865f9a1bf84d37aff1dd851cd6d8, 0x9ef6d15843dd7bdc1dd8ad74516033bc9155f⟩,
      ⟨0xd820f6ba2d90bef27a4aede63e5b5537491bce, 0xb7d9b754b50cda4cdb0c193c224d1962d657f⟩,
      ⟨0xcbe4c00ac9d0720541d4d3ed2e2380ea33bb75, 0xcf727e01748b4d1d61685f3916a2fa06c5094⟩,
      ⟨0xbe3a6a1a4d6716ab3fba343ecf3d389a078152, 0xe596c4f541066f0f9322e2ab241d0a925c6ca⟩,
      ⟨0xaf3a7ea846f7ab22892ce8b46c05139b0e7ea6, 0xfa1ec9569ce80c0e17578a0d0c8a195b163eb⟩,
      ⟨0x9effecd8e7569b15cccb79286386ab98545735, 0x10ce5acdc33bf7c2068451b655c0cbcf596b81⟩,
      ⟨0x8da7d8d489316b03c001904fc363fe2168f9cc, 0x11dc9b7d97ee20ea206630592c2306ad55c62e⟩,
      ⟨0x7b5167724acef11027cbcf8a7064d62f605cca, 0x12cac95b96468569d733183ba38459c31a932d⟩,
      ⟨0x681d864ac9ebc67d667d1db49dc180d29bb46d, 0x139738b6cd658b4ab156df2751a7ce753d3d91⟩,
      ⟨0x542eb0970d1c672e0ad57633d8af4a21191ff2, 0x14407a766a7d15ee633e6d5756b642d2aa70f8⟩,
      ⟨0x3fa8b1459b7fe8af0b44f940367ea5300587e2, 0x14c55eacc58d6f6eec3085a2186ff547df340d⟩,
      ⟨0x2ab062b4dc10b0c5386013306fe5d745bca649, 0x1524f6b90f4977a1674e6e5104f707396abb8c⟩,
      ⟨0x156b6c861a8aebdfa1c7dbd42e41f25448d3af, 0x155e96f3c547aae8de2eb3162fd29a67241846⟩, ⟨0x0,
      0xab8ebf173d8cc82d23b9e9e755cc67c22ff82⟩]⟩

theorem gaussRule37_fits :
    IsRule 37 gaussRule37.node gaussRule37.weight (1 / 10 ^ 43) :=
  rule_fits (n := 36) (E := 17) (by decide +kernel) (by decide +kernel)

/-- The rule with 38 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule38 : Rule :=
  ⟨152, [⟨0xff8033436d0482e8d288beeb23ac609cdfd06a, 0x147de69349aec8edae53568e9facff791e434⟩,
      ⟨0xfd5f909ba2904211979c14f08c644c1366391d, 0x2f91945404a82d357ccbe6f0acf387a62eed5⟩,
      ⟨0xf98f876beb9df703099806beab26be7366e701, 0x4a5e8d378569a09f10af9bfcd99bde6930c74⟩,
      ⟨0xf4165e953255de91d23602b910dec94e07fe92, 0x64adb9a51e4f19d97f856d3de59fa92f83dbb⟩,
      ⟨0xecfd6249b442f4bc53b20b3a0083e37ef3e8e5, 0x7e518f644396959b8cbda49d9af85752c97e0⟩,
      ⟨0xe450a85fc659bfc98e749b3a8f2cc118c619f9, 0x971e3f9dcbf27c62ce4960141530e506db56f⟩,
      ⟨0xda1ef79a3f02ebd8efcf0afa15687fe880ff08, 0xaee981d36a6b025a91e0b3389f713b775d413⟩,
      ⟨0xce79adb6a4f5fae81013ace33547f264ebc138, 0xc58ac9c710120950c88e7b37685f479c417f8⟩,
      ⟨0xc174a1a2abe7edcb4fcb4ce39a432714fec777, 0xdadb88a12f818f3027fbf1359fc348242be07⟩,
      ⟨0xb326019e0336b7ee8c0597a57a392356782ae9, 0xeeb76d8558cc63d55dd4540b00bbd61075aa1⟩,
      ⟨0xa3a62d69cfe3aa2d315085520b82d419b20e0d, 0x100fca310a2b78825b53872c59b7ef1ab11ce4⟩,
      ⟨0x930f8cbf63ff9c71977729af3ec5bd93d47c22, 0x1118c08d84bc71329d108eefa26ec46e0ae52a⟩,
      ⟨0x817e6252ae8da78163ab6684792c3fa9fa4da5, 0x120496861014f6f174474c3461520c967982e9⟩,
      ⟨0x6f109bac2c9a32d795af79610ccddec1d09991, 0x12d1ba527e0c4754238dcc6c5715f94599370d⟩,
      ⟨0x5be59e2c064451486c763c6ffbcae6735e1a6b, 0x137ece7669421504061106d1999375190f024c⟩,
      ⟨0x481e118d0b39634de9c95899f04ac98ede48b3, 0x140aac147b39619fe22f300226285107f232f5⟩,
      ⟨0x33dba8429a3e90692a4fee4a8af4c3090b753d, 0x147464e4b293582bb5eea276cb358db70a7ccf⟩,
      ⟨0x1f40e61030af5e7767e55a6a46eb266dfa0cd7, 0x14bb44ca4b11a9daea7996e19637987aa7e379⟩,
      ⟨0xa70e53c69a5d2084a4ccdd1db33437b838d4a, 0x14ded3069090234637b4b52564030b82df3f38⟩]⟩

theorem gaussRule38_fits :
    IsRule 38 gaussRule38.node gaussRule38.weight (1 / 10 ^ 43) :=
  rule_fits (n := 37) (E := 13) (by decide +kernel) (by decide +kernel)

/-- The rule with 40 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule40 : Rule :=
  ⟨152, [⟨0xff8c81acd73e3c56a46d0151457d2792ae4038, 0x1284e71463c0d665008f83d8d868413164545⟩,
      ⟨0xfda03c1a80d57a5dc9fc344b6322458ba65ef1, 0x2b003fcb9b4140f28c998e9311dfdb376ab7b⟩,
      ⟨0xfa2db544def3b53eb7f20d6cc3d92a09f8e2ae, 0x4342ba4b74bd8710ea952e4d4a87e86c59f2a⟩,
      ⟨0xf53a0962cfc3ae25a2d0cb52307fa64cee65b7, 0x5b1e76ac2bce8eb47f6ffe8d8bcb906c0c24c⟩,
      ⟨0xeeccd1f8d8ca18fd991e5d94e22bec8db9f572, 0x726e13353cb855c1050f73c26ff6ccdebb580⟩,
      ⟨0xe6eff289b1227486ee2ddbb8155ad02b78a04a, 0x890d8ec74d12837dd3c5aa0a0470e8bab312e⟩,
      ⟨0xddaf85a1f501fbc3f0518022ebb2a7db56458d, 0x9eda0cf1e4b4298a9aba91d622c43a7fb3fa9⟩,
      ⟨0xd319c9834f887d6afd58a37b4c9d0f5a0cbb9a, 0xb3b1fb3e73db63f6cebdd81c8ad910685bd6b⟩,
      ⟨0xc73f0a072b3b7dceb1844d6fe8db58a4572b72, 0xc7754153eb48a88b4be803506aa7cfcf8b6e0⟩,
      ⟨0xba318777d313b055112d07011cfe30148e3f18, 0xda057160851fa95b87af9ca5c2f9d348c163c⟩,
      ⟨0xac055a70bf19ceab4650a5dda69149ae0117a2, 0xeb45f69c58cb1f110c93fc53d43c2ed3296a7⟩,
      ⟨0x9cd054eb295c7b82a26d92b51cb8e2d886cf59, 0xfb1c4128c3b009c6989bc8cb3eaff51be6c5d⟩,
      ⟨0x8ca9e0a482be51515e94918aac2600a26ad25c, 0x1096feee7215d0b24c81a339ede68b144b1343⟩,
      ⟨0x7baadb11bb2aa1321a0f15b2092cb85fdfdf48, 0x1162af0fc7e7f7625bf8e00835c561b4881849⟩,
      ⟨0x69ed6f168a7b4982815b35cbbdc1694357ecc4, 0x12139adc43237ff3b4b137cb12252639457380⟩,
      ⟨0x578cecbb859a56c77d052b104462f607ab72eb, 0x12a8b1efb50a41d2de12fe5edf6ef18fc99251⟩,
      ⟨0x44a59f20f5043fb8cded4a45acd6ab9cc0c210, 0x13210ebf5b8207386a275fd03a26f869e459e4⟩,
      ⟨0x3154a0ef21762f746fc85804fda88b16a1ee02, 0x137bf7fb3ffa5f0dbc9aa3399b4c1790aca8d2⟩,
      ⟨0x1db7af8723039adccb419b906676cd6e163c53, 0x13b8e1ab8156de83317618c54d8c98ee4cfbcf⟩,
      ⟨0x9ecfd392ce37c70a16c5ae0eaeb9501a7e7c3, 0x13d76e07d0147071b164f803158d6cb89eca06⟩]⟩

theorem gaussRule40_fits :
    IsRule 40 gaussRule40.node gaussRule40.weight (1 / 10 ^ 43) :=
  rule_fits (n := 39) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 42 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule42 : Rule :=
  ⟨152, [⟨0xff971e0fe6b3a4634a95613225cf48655b2c45, 0x10d1739b971964dbb11703a6e815a8847814f⟩,
      ⟨0xfdd80258e15f41b33a6ce618fb67aba9f28268, 0x270f73a52ce583aed710d7f93ee74dcd3166d⟩,
      ⟨0xfab630cbb766f56dae0476aa0dbffaadd6a59c, 0x3d1f50fa813c6acea646175d875c69af3ac2b⟩,
      ⟨0xf635dc9cbfd26765221b6f67f27bd726da1413, 0x52da756444f47c8702aa3e739e972963d6ebf⟩,
      ⟨0xf05d4b54489d94a2c37a33f19821e671da372d, 0x6821e7bbb709ec8d915b477fd892c1f372296⟩,
      ⟨0xe934a8126fb6df0c1ab4f190693df6081a4d99, 0x7cd7cce02ff5d5ff76d5d46cad263995b53e1⟩,
      ⟨0xe0c5f4c08efe3bbb10e0fe86d30dcd0e55de05, 0x90df28ba7704690a0b0003a555f0945755cf5⟩,
      ⟨0xd71cfb71658e96f1aee38bcaf7307f1f385797, 0xa41bf7e4a90aa46d01c236a36c4fe42f4e3d1⟩,
      ⟨0xcc473dba2e6b8ffb2bae5f3828a7656e108a76, 0xb673539c70563c6d3a9a5300f25e3ee2b02f5⟩,
      ⟨0xc053e1c1ed63a881d54c8e3588fd52a9497a4f, 0xc7cb96776fb648de3e936fc6e03324fb3104a⟩,
      ⟨0xb3539d0d76b2cd83638fa99a899467fdbb45c4, 0xd80c7ff035a656c76b9a009f97f2ac7b26cd2⟩,
      ⟨0xa5589d20391b1b5757e02b1a19002e51636c59, 0xe71f563065318ea3969d9ab3f5a5859c7edba⟩,
      ⟨0x96766e109967081bcf4cb8199a65bb13333ad8, 0xf4ef05ca007a76622fed775b2a15bc23dc5ec⟩,
      ⟨0x86c1df32b536a61bff0a450d35b087c731a102, 0x101683f2914bdbd3d078bf3d114cfef460e3f4⟩,
      ⟨0x7650e5ff78e55d8678c906a3ee65b49dfec682, 0x10c799190b0e294be5646b19bd86f3c42a1243⟩,
      ⟨0x653a7f60953a49cfb6bbda5a562046cabf307f, 0x11613837bcbfdbc25b0dcf89b293e6d83061cc⟩,
      ⟨0x53968f8c32135c75e4b2f0763f15b0be575e6b, 0x11e28a83f4d5ad14484e711511dd2a4cf5999c⟩,
      ⟨0x417dc09d46369d0f5fcb88fd60061d7762025e, 0x124adb2ce9f794db85ac5ddad547c16affa99b⟩,
      ⟨0x2f096017447cbdbc11219ce59f1b7d572cc2f3, 0x12999858864b19f85ee3fd1cd5509591770bc0⟩,
      ⟨0x1c533b85535c07866e1a1b1796e369da8c1f93, 0x12ce53ef51f89e1333751b4c45baa259143b91⟩,
      ⟨0x9757c668456be47c5d1034b5cb97fba59f790, 0x12e8c4365f0b4d12bfab38f4aa756dd3e57fda⟩]⟩

theorem gaussRule42_fits :
    IsRule 42 gaussRule42.node gaussRule42.weight (1 / 10 ^ 43) :=
  rule_fits (n := 41) (E := 14) (by decide +kernel) (by decide +kernel)

/-- The rule with 43 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule43 : Rule :=
  ⟨152, [⟨0xff9be1fcf1423d13dcb8fae3dfc7b5ef6cefbb, 0x100de22750e6b3d110270efa5a34194dae25e⟩,
      ⟨0xfdf10fc2d14f0675ecddf318dc671335e453c1, 0x254a3b7d20e73565202605b7034a91b1371d1⟩,
      ⟨0xfaf38374175caa524d6b5e7b94932a049fb829, 0x3a5ce76e1ddcd235227f3a624869438f7e96c⟩,
      ⟨0xf6a70f05077eff0b3ef34ef5eeba12cf9ed956, 0x4f22628c6d39876bbdee14dd8b4a9602a4be4⟩,
      ⟨0xf11169d2388eba9e46050c13f0b6d09eb9779a, 0x637e63cc2e77b0fc2f9a6fbbe6a339229e669⟩,
      ⟨0xea3a06aafe77588aec8e8934e74d8076cf8b16, 0x7755a582572ea8a33301a84d7559a6574ed8e⟩,
      ⟨0xe22a06a5245b890bcde7b8d6aa409102101b15, 0x8a8da5d406030b51e1061339239d61cf4082b⟩,
      ⟨0xd8ec2c534358c4562c6bdaa7d6d136f51e62be, 0x9d0cbbe6138499229cc7cc8234785d05f4b5a⟩,
      ⟨0xce8ccd3f346c7b64e6362280d2d2011ee38cbd, 0xaeba3709383d6aca683ce9cf2fb3a60564201⟩,
      ⟨0xc319c1661989589018152bf030f289bcdc6770, 0xbf7e7ed02500f4c73dc535e21eb9789d597a9⟩,
      ⟨0xb6a250b8fb2425b7fe631fe703bb1fba1304d0, 0xcf4332425c5a23ce337ddd309e5f9965a9ff5⟩,
      ⟨0xa9371eb54e791d2efa822f33fc4303e42edb9d, 0xddf3459d5d7b27237567213330a56ff9f132d⟩,
      ⟨0x9aea142ed75cbc04ff05298fd85aa73d19ebf8, 0xeb7b1e5efd63e43d4263ddab47fbb5cec3ce1⟩,
      ⟨0x8bce4767ddf695677dc3b181831241532fc0f1, 0xf7c8ad699630a22b77347abf17cb01447ed49⟩,
      ⟨0x7bf7e29758207161385347d4ae6cb43e385192, 0x102cb871b6ad93e39f65fbf1aa8ea47ed1c37a⟩,
      ⟨0x6b7c08fee6368b4fb2cb377a48be22bb043a5c, 0x10c74f9378c62ce42bec5c5334df36e02ca812⟩,
      ⟨0x5a70bab47f639d1f5f10ae6d24f849836c2eee, 0x114b81e82527b0fed433e3bb57a041ef7f38d8⟩,
      ⟨0x48ecb7456cb14c68c650af1a3647a0ff7ceae1, 0x11b89eff6e773d4cb80817dcaba04e01f12a06⟩,
      ⟨0x37075f59bf346e6ec38c06110ffc87b2463062, 0x120e1537ec60b694e3fd6ee52781be29aed3d8⟩,
      ⟨0x24d89580c49d2f006215376a12f11d8ea5e313, 0x124b728176eeed6974403939080e67cfc7f5aa⟩,
      ⟨0x12789e501d6c55e3e0e4f7fcc52950754b6dc6, 0x127064f5613cbab70e78794079762eddf3196f⟩, ⟨0x0,
      0x93e5da1e3f54b19d2214da11e235fb8cae6b3⟩]⟩

theorem gaussRule43_fits :
    IsRule 43 gaussRule43.node gaussRule43.weight (1 / 10 ^ 43) :=
  rule_fits (n := 42) (E := 9) (by decide +kernel) (by decide +kernel)

/-- The rule with 44 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule44 : Rule :=
  ⟨152, [⟨0xffa054a179e9cb64ae6088c21873058726ab21, 0xf5757723c025ee9bf5ffe2f3891e2b019c7e⟩,
      ⟨0xfe0872738506ec80c830a11dd092dd18475d30, 0x23a31daeed78d4d9ccc3d3ab7ad9a66f1943f⟩,
      ⟨0xfb2cc43b7ae746e871188dce9429fe2f71c86b, 0x37c92bfb343a2a55d2b57b60a8c8a7402d166⟩,
      ⟨0xf710c54bf21580e190a9bf513914e256f91d24, 0x4ba8c09f7e13d39e7955e76fe029546daca1e⟩,
      ⟨0xf1b9ae3340f4f01586ee441ab0413071dba529, 0x5f27f9701bce237ed72678aff2b68155276de⟩,
      ⟨0xeb2e4d4546bdb8d61580e38f6d7318029597b3, 0x722de07915b607dbab6e5b41e5f509286c189⟩,
      ⟨0xe376fad6d0987aaa01219ab9250e2775548369, 0x84a22c4fb79ea662b987620abfabed2345e00⟩,
      ⟨0xda9d8e056bf50eeb622d588de86f311a1ffcec, 0x966d517cb66980d510c3e29114993741cdb9f⟩,
      ⟨0xd0ad500349f0c8975f6a3a61db01eb6c3ad009, 0xa7789d9386ea6dd1c19c833f44719ec8ba549⟩,
      ⟨0xc5b2eda55580518967b68d0045df5b37bd60a2, 0xb7ae5350ded8b011e2b6ec0202fc1b1852ad9⟩,
      ⟨0xb9bc6733b48806e45a7f019249e7b2ab6d59e0, 0xc6f9c60cc9b0e203d71235e13e1a8d8fb8223⟩,
      ⟨0xacd8fe8c39ca2108276befb2cda8579ee70126, 0xd54773fd03e2227809e0831093b60ad2a56e5⟩,
      ⟨0x9f1923abdc5950970c711f6e16ab821c3569c4, 0xe2851f0a023ebc086a09f472bc06ac45933d3⟩,
      ⟨0x908e5fb762395ffed2031baf918b37b4557712, 0xeea1e40d8044622c59d4fe91e5361864875c6⟩,
      ⟨0x814b3e9db6a8c9a6f391b84b0b1575abaedf4d, 0xf98e50595d06cd43ddedf66f16ccec72c5df5⟩,
      ⟨0x716337705343e36ae8e4199539609f55c29484, 0x1033c7569d871dcaf424fff959c3c24833f5ee⟩,
      ⟨0x60ea938fd812ee047f9cf7a50f128d5e663de8, 0x10b9ffaa969fc2bbe2d74799a140f3c77bfd0d⟩,
      ⟨0x4ff654cc745398493b4b4fbbf76832d4c16162, 0x112ae2d2f38eb7ab6f1706c3ad9e4c1e13e96a⟩,
      ⟨0x3e9c1a9b1b6b3ba42e6092e048be0114053ffa, 0x1185e0d63fa009736baed664af2c54399b9c07⟩,
      ⟨0x2cf20681af3ab21d955200cf050c608e4df6b3, 0x11ca85a7bb706f8678bc20ab10135f0c1fefd6⟩,
      ⟨0x1b0e9fdd4a6c1da6ba962e47c063a600456e4f, 0x11f879bb5d23c0bd6df79b0fa2138f9e50923f⟩,
      ⟨0x908b726a968d22f644eb722c2b4c8649d9871, 0x120f82757732d4f442c7f99bfa60577d301680⟩]⟩

theorem gaussRule44_fits :
    IsRule 44 gaussRule44.node gaussRule44.weight (1 / 10 ^ 43) :=
  rule_fits (n := 43) (E := 11) (by decide +kernel) (by decide +kernel)

/-- The rule with 45 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule45 : Rule :=
  ⟨152, [⟨0xffa47d0db909cd8cc217c61d0612fcdbdc7e65, 0xeacb1d15a390a9c76102426dbda4e41b88de⟩,
      ⟨0xfe1e4f6fb48763450b9b2b18571d5c21baa57f, 0x22177f1d35f692ecef10511e5fbd2a8b05fd2⟩,
      ⟨0xfb624d3cc4bc1ad20f974393db98378fcc36e9, 0x35601a9c503e09b291558e55ab15b4b7dd5b9⟩,
      ⟨0xf773a469324c746c355e999c4ca213b59f5751, 0x48683d3ce85c89ba100d4efce78dbcfd3b58d⟩,
      ⟨0xf2571c1fdb3ab42e00b551eb24b5d1a5e6e8b1, 0x5b182b9e5d3b04746ee20a582b3b327861542⟩,
      ⟨0xec12ef8dc23b7cd3233619992c285e18ceb692, 0x6d59025eaf29cd42edb9b362a0993dc605039⟩,
      ⟨0xe4aec353f826aebacf92e5f3c1c8246dd0b644, 0x7f1476ab09c1c8dedb96fdcd2618e998a89a0⟩,
      ⟨0xdc339ba77f582a0ec1da7b742d5f0c4d5483f3, 0x9034e479b3321cee05419017cd450168d42ba⟩,
      ⟨0xd2abd12bd0d299dfde3039a8eb2596e056f518, 0xa0a566217fed24c6157901d4006b1d64c9422⟩,
      ⟨0xc82304471dddfbc98c56fdf31865f87dbc19e0, 0xb051ed0d73698e82482d39bdd2893be946c0f⟩,
      ⟨0xbca60eee5a98379ef46122dac61e37be219b05, 0xbf2759f01e901eae03ed2009db34a2becbbc3⟩,
      ⟨0xb042f4f57fcf64952915e19b7bfa7c1869917c, 0xcd1393fd1cb55a9594cbbfddfa29628da8b83⟩,
      ⟨0xa308d2f585ef4399922af7faae99cd5580da4e, 0xda059ef177c560e5d7c0dd063ecfa2c3c7714⟩,
      ⟨0x9507cbdc584620c5ef22cd46bb7b80a65200f3, 0xe5edafc702e658cb6feee8344a4b7689cbcc8⟩,
      ⟨0x8650f53cfd017f2c8a63fe5fbde126bd3fc47c, 0xf0bd3ff5ffaa77c46c4508f47d8f91a1876c5⟩,
      ⟨0x76f64277d872b17b2ba7fd5e8bb96cd2035937, 0xfa671f2c2695192896ca6a0e99e0a52ace0a4⟩,
      ⟨0x670a6ed46a8990923314def8d3d739fd782ed2, 0x102df8362d5a634718a5b5164c772fc0b60dd8⟩,
      ⟨0x56a0e6a736854fc0a47aa779b027c8514dbe1d, 0x10a1c174078c37c1d93c96b2cf022971ac152e⟩,
      ⟨0x45cdaf9fb1be685f9480b10b18775005bceae0, 0x1101406b37aca29e08650d872aedb7fd0cb5a4⟩,
      ⟨0x34a5505b1fa507d0a781ac408db4afd9d35a58, 0x114c009b74aaae9bf787c3af91cc50d1d99182⟩,
      ⟨0x233cb75a2635981bd0a3934a50c3b0160f4459, 0x1181a6d36465198aae4bafee9e8222cb249467⟩,
      ⟨0x11a92177a6877e503094650a5d66fe632dfee6, 0x11a1f19fdaf3b124d79865b35783c191bcadbc⟩, ⟨0x0,
      0x8d65ccdd94ea3133ffb6e3f44620a5a73db2b⟩]⟩

theorem gaussRule45_fits :
    IsRule 45 gaussRule45.node gaussRule45.weight (1 / 10 ^ 43) :=
  rule_fits (n := 44) (E := 12) (by decide +kernel) (by decide +kernel)

/-- The rule with 46 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule46 : Rule :=
  ⟨152, [⟨0xffa86191b04949b39fce0e62cf596901ea8377, 0xe0cee60b40f9773956515e3ad14e8f781a76⟩,
      ⟨0xfe32c7ceb61bb4d6dd0b04d69b44a8b4bbceaa, 0x20a50b43fc6095dccb9f0521163362291989a⟩,
      ⟨0xfb946f0c7ca95f17129467a58fee5f15032164, 0x331e1b4a77ebbd17016bb64eeda656a1bb154⟩,
      ⟨0xf7d03ffbd75f3015fff80ddbd5959d6c5d10b8, 0x455c138deb945b1f6764878dcaa75458b5670⟩,
      ⟨0xf2ea9c246cd3743650261894ae117786089b59, 0x5749273ba10ae151cd561b10c0e5e9321cd7b⟩,
      ⟨0xece93abc7cf0fa8d01fa18512b04cfcf4fb6e7, 0x68d04fc342279e366c4cfda37e548db563904⟩,
      ⟨0xe5d31f27ef0096c55d3492dd92bb99dc447888, 0x79dd0deec41ad785e3ecf10fa5e90285322b1⟩,
      ⟨0xddb09040180601b511e83821341a3d77d91cdd, 0x8a5b7568f5686c0c49550510ff1b6dae59ba7⟩,
      ⟨0xd48b0e84ce62bfba1eeafd79743af913a8a310, 0x9a3841529640aba98dd2c4fce52faa8e20b4c⟩,
      ⟨0xca6d48f71a3e82b793ce59310cf7a987038f26, 0xa960ea0239870986c46bc309a27aa1dc8c3dd⟩,
      ⟨0xbf631099dd1534ca9fa1c8566cbc452e27ccd5, 0xb7c3ba6788cc8e6723d60daf9d94549319cd0⟩,
      ⟨0xb3794aa259aea90cd1cff2b7adc04250671068, 0xc54fe4a0c569b014d6b282bdc06abe373e0e7⟩,
      ⟨0xa6bde1672eca03b494667f375457d5d0077635, 0xd1f59590bfa2baf153ba09cc878ef8b7af305⟩,
      ⟨0x993fb41ec6ca549af50f801381478c4f5ec70b, 0xdda60755b6c158347aa970d591908671c37c4⟩,
      ⟨0x8b0e857ffa5670151cfdca512c4e05ae4b0a2a, 0xe85392884b640b2d4debdc94c3e29113d1f3a⟩,
      ⟨0x7c3ae95914356dcb569bda7594e2fb44ef0b88, 0xf1f1be2d0544e5e1854737f98b7cb28550b0e⟩,
      ⟨0x6cd63132a9af4033f327dab5fb80d2b1d37f3d, 0xfa754e45331d4b5009386dde421d0dadf182c⟩,
      ⟨0x5cf25814deaba332e6209387ccdad5899f8a72, 0x101d450edd82eebdc824e0bccddd42385e4e0d⟩,
      ⟨0x4ca1ed86b2e105d2606322c121d537e53d43a5, 0x1080629fd2f91060452aeffc28b43c9662e544⟩,
      ⟨0x3bf7ffdfde4ce515589108077450dca0d977a5, 0x10d039d1120f14fa2a82ddcec1c43bc65d069b⟩,
      ⟨0x2b0806068ea9a9ead4bf3bc4ded6cbf3ad1f80, 0x110c6d602dd49a5ba0ab12ba08fa255edf9426⟩,
      ⟨0x19e5c8b30517a2f3ec4bf341a9ba0c5b3437a0, 0x1134b6fb5be7c9f8dcc738c48a66d6442fb804⟩,
      ⟨0x8a54b53a21c18f3c31fadf4a424b25654f144, 0x1148e793972ba2d628360e262547a8fa184022⟩]⟩

theorem gaussRule46_fits :
    IsRule 46 gaussRule46.node gaussRule46.weight (1 / 10 ^ 43) :=
  rule_fits (n := 45) (E := 9) (by decide +kernel) (by decide +kernel)

/-- The rule with 47 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule47 : Rule :=
  ⟨152, [⟨0xffac07d52c0112fe429d1675f53d387420ca9b, 0xd77252bda2edf8120ecb10e4ef4a6ee6b733⟩,
      ⟨0xfe45f937c627e3518f6c2de7a94538558e6855, 0x1f49ab72d67b01682fc8e2149eca22e5a22d5⟩,
      ⟨0xfbc371e7693890d4a1aa7fe114d05801376de9, 0x30fff4aebd56add38e98993ec8305fd57bad5⟩,
      ⟨0xf8271c6e0cddf4dc96638150d50cbb1a510b5d, 0x427ffb0e751fca3714be5a8b766f1b73b545e⟩,
      ⟨0xf374ff0253fae6021d5ee49928d393f995201f, 0x53b5aecf980167cdd1bb90b628d1999444e27⟩,
      ⟨0xedb25a3cbc6b97492839c5f13ffab250da3b25, 0x648db6d38876e40de9edfafaeea60402d546f⟩,
      ⟨0xe6e5a080d96709247d7062740ca202498bac0c, 0x74f53276ca028af10ec7b8bc405b7dc48200d⟩,
      ⟨0xdf166e44677a3eb39370f65c0262d8e82d1f58, 0x84d9c2ccef88fa5a0637c0bcee5ccac2daa5f⟩,
      ⟨0xd64d8167b16a0ac902821215c688db7c76af52, 0x94299c9d7fced9fad3cd6839fa764174477b5⟩,
      ⟨0xcc94af60f3ff5dfb75098cc78b2deb4cd3679f, 0xa2d39b953e3c2dd7a3db6a47aceb9614129f1⟩,
      ⟨0xc1f6da35c9bc9a2b72e062faa4fbebd1664140, 0xb0c75537a6d8155d0d8535074de6a2e8fed10⟩,
      ⟨0xb67fe44a788fd6ba44a4c455cca7bcb9fc05c9, 0xbdf52b26ee0928b9c1e6a9e8325560793b5f1⟩,
      ⟨0xaa3ca313483d800b7b3ca928e1b55f20239c4c, 0xca4e5c9564f49a465eeeee6b0deefc35ef7bb⟩,
      ⟨0x9d3ad0b636613d9fffb0ffab5c1021636a2af3, 0xd5c516c46c6c6ad03e520b38d60af1d21ab50⟩,
      ⟨0x8f88fcace130ea254d4de5fe01425baec74fb8, 0xe04c847b5cdbb6d80008cdb1e65c5e07cc2c2⟩,
      ⟨0x81367b77c1915fe874d4d9415ae4bd120769a0, 0xe9d8dc63c83e513aa092649ff136e6b88bb72⟩,
      ⟨0x72535574e65b27cc8475623bff76eff324dff3, 0xf25f6e3a6f78771feb093efe1327fb22e5209⟩,
      ⟨0x62f034ed5ff61645572a4f2b917976fe099657, 0xf9d6aec5e0fead4d226361d9be45e3828e32a⟩,
      ⟨0x531e536d6fef6327a971b0ac241a9e56e97723, 0x100364285398ca1986dd3e101d7273b6b38708⟩,
      ⟨0x42ef667c5ca7f182c52d9ac3658718fc9317bc, 0x10577070aff52bf442fc0dc5fb1be0f1974949⟩,
      ⟨0x32758bc97d94fd464a3baa57317f4f627c3d57, 0x109931af994d18d8a0741f0b9a7192d14b3cb0⟩,
      ⟨0x21c334e4b0600e18ceb9f191ef15548acbfd82, 0x10c85e4984d343fdf8f1cc5a75db5c1f24a566⟩,
      ⟨0x10eb1298e9fb1bd2300d404bedf0cc28aa3434, 0x10e4c16f9c0a30d9f89a50eeb74e782cfb685d⟩, ⟨0x0,
      0x8771dad6cd75227feb5472fbd63d2c107f3e6⟩]⟩

theorem gaussRule47_fits :
    IsRule 47 gaussRule47.node gaussRule47.weight (1 / 10 ^ 43) :=
  rule_fits (n := 46) (E := 12) (by decide +kernel) (by decide +kernel)

/-- The rule with 48 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule48 : Rule :=
  ⟨152, [⟨0xffaf74ec5797139c5ff58bce8ba8aef6bf1618, 0xcea85e2ae96cca915ef9870c7965e9ee0a9b⟩,
      ⟨0xfe57fe4d79251f8969a43be189aee9362592d1, 0x1e037f45d9bcff8c8e3a9e476bc199616b1a1⟩,
      ⟨0xfbef96b64776b879a1874ccee161964991a9d5, 0x2f02c0b2a94c7188ca7c4908d81e2d794388e⟩,
      ⟨0xf878b0cbc2397666cf0d9a6cb8503f370a2f41, 0x3fd018b862b93a049235d39abe9647014c994⟩,
      ⟨0xf3f7008a906fd470f922024b050b2b8319206f, 0x505908fa32ea36a51428ebc507e768d8dff87⟩,
      ⟨0xee6f5bb083aa58122359fa10b841b1f053645a, 0x608bbbef25d45a7adbd68715f3ffeec0a82b7⟩,
      ⟨0xe7e7b1f2527422e24e6ea0d0f1326232a94619, 0x7056c7a3da65a49101931790c667b11313fa8⟩,
      ⟨0xe067061faaa29a4d63bd7df8fb8b7802aff2a1, 0x7fa93503fb48d3255bcb4231088c9be3a8b32⟩,
      ⟨0xd7f5667af75cf32123789ef601eab5708e0286, 0x8e728f98fb80f42b7b19bcab1d7e0221fd529⟩,
      ⟨0xce9be4080368e833eaad986ccdd48f1673da4f, 0x9ca2f682ebeb7d3067b04415226b8af824b00⟩,
      ⟨0xc46488cb7c7166a996aef51686aed523871a19, 0xaa2b2d48d420319636509404aaf4e425c7c9a⟩,
      ⟨0xb95a4d01816cc97f4d9e3275072eefd71d9efd, 0xb6fcac1d7b8ce868ce863297c74e473190a23⟩,
      ⟨0xad890b55624d090d13ef85e5bce98cca9808af, 0xc309af6f85504427c514b5c746ad882dbd58c⟩,
      ⟨0xa0fd7426ad0009d4ab46b67d93fd947573e95d, 0xce4546ac30c492b4a371dfa55672a07e6de06⟩,
      ⟨0x93c4ffe8f9250177a20c1b32a434d0d3f6fe0f, 0xd8a36221e3f11ff2bc0a71416b691aab965f1⟩,
      ⟨0x85ede0acf9b8a2ae5ef47c16ea4e679fa7f3ad, 0xe218dff2598cfdba2b812f499de749bf984b1⟩,
      ⟨0x7786f2e25011a750b0994fda752a11dcafe9af, 0xea9b9805fea6f9f6399d003096e60d9cab7cd⟩,
      ⟨0x689fad6277a8eca0568364b5cce62e7c83241e, 0xf22266f368013075a598b77767d7bd26e152e⟩,
      ⟨0x594810d5e98e22c9b8962aa8897919a9b4cba6, 0xf8a537cf08569f085ca36f75e9a9d3f62cbc4⟩,
      ⟨0x4990968549f509a9a5fa7bfd2ee6c05e0541ef, 0xfe1d0cd88d151ee265617e670b19d0f60311d⟩,
      ⟨0x398a1ea911f7dec9854342f5ad14dc4c1433f9, 0x1028406fc86d37684acf4d2adcf9e3374b68db⟩,
      ⟨0x2945de4ab33062a70537d2ba8b4cbdebcc8679, 0x105d56c2248c44182f1da83b2f60178a426313⟩,
      ⟨0x18d54ccaa9b7b4241612cdec8bebb58a76f188, 0x1080dac3f3725e9638340ae223adcdb180166a⟩,
      ⟨0x84a111f530cb69dcb66e0dc3258027989c0b2, 0x1092a652a0fbb75c0b6c838ab1e7cb28b7033d⟩]⟩

theorem gaussRule48_fits :
    IsRule 48 gaussRule48.node gaussRule48.weight (1 / 10 ^ 43) :=
  rule_fits (n := 47) (E := 20) (by decide +kernel) (by decide +kernel)

/-- The rule with 49 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule49 : Rule :=
  ⟨152, [⟨0xffb2ad6970f89c9eabd84a1cfbe2cda27a4a9d, 0xc6655040d7bba29733a4c096287a7baa2fe3⟩,
      ⟨0xfe68ef0a2f909e1a2aa610b93542b96a02d86a, 0x1cd0d62a9dcbac08eefb5f5a5307ecc13c9fa⟩,
      ⟨0xfc1917ed6de7b5f30a0336c099e7eefc4cecda, 0x2d23e2a43bc662694b84b2d673fd909a1fefc⟩,
      ⟨0xf8c568585c751e1d1880ad494b12b76a27457f, 0x3d48f232d3068840cf29619174bdc226e15f5⟩,
      ⟨0xf4714a1478ab73880790e331c231b4cf070423, 0x4d2ef13ed955e8a30111105adc2d41b994671⟩,
      ⟨0xef2132692900910f1df9c8ad8b8dc5c31b07ed, 0x5cc568c193d81947ea6e70c77e15eab93b536⟩,
      ⟨0xe8da9b04b139b120ff02e337eeb3fa352ffc5b, 0x6bfc42118908450113deeebd71970ba9d3214⟩,
      ⟨0xe1a3fbe0277e3082ea07955305a81c6c247994, 0x7ac3cc83eb14d0d412eb5f094ed2884aa8be1⟩,
      ⟨0xd984c474ba055c6a6ab568bff24d9d42aad274, 0x890ccb39c92d1c157138144236ddeaec26fc8⟩,
      ⟨0xd0855406fa06d4371be50774818086077367a0, 0x96c8842a03dd0150cd85e0cd6aa19267672fc⟩,
      ⟨0xc6aef10169f025fe215993cb3e51c08ebb2c00, 0xa3e8cf15a356e2f2ca0ffac772ed2dbbe3274⟩,
      ⟨0xbc0bbf63165a35d76d79b36e1905320c708b79, 0xb0602409602b737e95e343bd1215369d63eb8⟩,
      ⟨0xb0a6b64ab6740f3dc475670bc184b228a0d735, 0xbc21a946b8036332459d218419dc6cf072f68⟩,
      ⟨0xa48b94a8962a8588a771272086f548d212259b, 0xc721407e916c9e1c3929114134d8b09fd84a9⟩,
      ⟨0x97c6d522b9c2428ffc6b9aaade01add429704d, 0xd153934ce95539f87242eb6ffcc0a6d6d0f43⟩,
      ⟨0x8a65a1379d2436e55b45e95dcdcbb644287b87, 0xdaae1ee77b324cdcd16a063c833853e6a9bff⟩,
      ⟨0x7c75c3acc5729c24d1bbdef4cf44042edbe109, 0xe3273ef2d160bd531f77c1be175e4a605f316⟩,
      ⟨0x6e059a571b292b1ea90c94e1bf463a6b4ca615, 0xeab6377252fa84a4402fd5dca22e9b810ad44⟩,
      ⟨0x5f24074bb1444af6fb2a195baff47feb979915, 0xf1533dc8f08f8d4150ab60c2c8afa950dec7b⟩,
      ⟨0x4fe061883ba2a4ada49128ff8581e04d0e454a, 0xf6f780c11740ffcaed9031195fa1a275f460d⟩,
      ⟨0x404a652304219f732441f8d8d7a1a0075517c0, 0xfb9d2f9399c89dac805274143f7608f94c608⟩,
      ⟨0x30722312aa9c6eed130fea57f2967d286621b3, 0xff3f7fe64bea3b8106d40aba28c74d7c788ba⟩,
      ⟨0x2067f09e67a01ac59e26b88b733f69c09edce3, 0x101dab2bc1f6b31a60c2e900fcb3843ebf8f1d⟩,
      ⟨0x103c5687e3fb9d234f640aed385b0019152257, 0x1036c1851a9b8d2ffba1b0830e63e91a3a306f⟩, ⟨0x0,
      0x81f909710b19ee91245ad8bf564600b39a324⟩]⟩

theorem gaussRule49_fits :
    IsRule 49 gaussRule49.node gaussRule49.weight (1 / 10 ^ 43) :=
  rule_fits (n := 48) (E := 8) (by decide +kernel) (by decide +kernel)

/-- The rule with 50 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule50 : Rule :=
  ⟨152, [⟨0xffb5b56c0eac323eac005cacc5a470e07b225a, 0xbe9e96be016e9dc1bc8e3080af51d4902e42⟩,
      ⟨0xfe78e10fe3a9400ea4d638e2e5057af5899ace, 0x1bb029c792725e66e7b412535bb336e2e4387⟩,
      ⟨0xfc402a4df75a3b039f0ee9027a3ad95f71b36c, 0x2b60feaf4593b6c155a0687b43c6decd80dc5⟩,
      ⟨0xf90da3ed79f4d244024e6c8e4448d2aecab2c4, 0x3ae762b733d3948a020c436a8492c49df9e4d⟩,
      ⟨0xf4e4749fc35fc1438bfcae6f9d89a21db3e11d, 0x4a338acd029e6a3fd4f3bcf89c601ba18405d⟩,
      ⟨0xefc8ba69f33f4ed44a4f833ee7162b5f1c4e62, 0x59363d81d574cee577e45a2077e446d345fcf⟩,
      ⟨0xe9bf842b83f86b0a6274d6bd06d380e8a2e20a, 0x67e097f9675c968cdbdcf41bb26595b44bb46⟩,
      ⟨0xe2cecc295b6bef4c186297844c6c8f29dcce85, 0x762412225aabed121a3a1332afa4089fe2066⟩,
      ⟨0xdafd7203b9f7e7f449a91115488fd5039cb0b0, 0x83f28ad33d7062c604650263a4cf5dc6aeb7a⟩,
      ⟨0xd25333dd52201d141c86de8e43704df5a70ebb, 0x913e55249e0f433f5044b743dc5f2d0e5f483⟩,
      ⟨0xc8d8a6ac31793403daff25898ca2efafadf4e6, 0x9dfa45c4c671353188be91332e273a22ba64b⟩,
      ⟨0xbe972db81e8abb317f227ffd656f32073d11f9, 0xaa19bfed348a9123792f61d072d2eb092f2eb⟩,
      ⟨0xb398f14d861c03eed48fe06bbbbf47f8931db5, 0xb590c1d72ce279e6eaac39ebb4a66360c9511⟩,
      ⟨0xa7e8d4adae52a0580e1d997cef18ea3dd38f94, 0xc053f09bb828af5d6a877ed419e238bda5197⟩,
      ⟨0x9b926b45f15d58f96ec248f4945d51ec869f1f, 0xca58a37083c14de7ece6535a498eda60827e4⟩,
      ⟨0x8ea1ed3895d1b52e733facb043a038556750e5, 0xd394ee355f2e9a09eb11ed5fef6c80b70892f⟩,
      ⟨0x81242b429411373f327aa5ab9778236669781b, 0xdbffab4760811a1089790622b8bd79d2de9d9⟩,
      ⟨0x7326820a3f43197e70976e981fd5ecf1084d25, 0xe390848fb713cdca8d5eb6327c2ff0357b70d⟩,
      ⟨0x64b6cce360dde661a7ca822f34d497519249fe, 0xea3ffbc51527ebc84d8592893e011b2d8a400⟩,
      ⟨0x55e35815e05f809a888390e082e00688fe276d, 0xf00771d7731701d6c6e02b353f443c10b6ae1⟩,
      ⟨0x46bad2b48dd2fa99ab1a6c6c7220e6481b38d5, 0xf4e12d7ec9c5249265151740be91cab7d9dd7⟩,
      ⟨0x374c401214f901e5d0f552cc3c63a031701ea1, 0xf8c860e640bc656c66353c5245e94f7295cb3⟩,
      ⟨0x27a6e8e2800be28c7726859743dc9ace536d91, 0xfbb92e6e2fccbea356ba422c90e5453f92327⟩,
      ⟨0x17da4c1803df91dc3d11c6d9586994c843d87f, 0xfdb0ac803c26f8e3b9cf0ea2b3682397a1ba8⟩,
      ⟨0x7f60f8a134196fb64406691d65790c5abf69b, 0xfeace871c5341b1cd7127bbc36081c2076c40⟩]⟩

theorem gaussRule50_fits :
    IsRule 50 gaussRule50.node gaussRule50.weight (1 / 10 ^ 43) :=
  rule_fits (n := 49) (E := 12) (by decide +kernel) (by decide +kernel)

/-- The rule with 51 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule51 : Rule :=
  ⟨152, [⟨0xffb890ae57fcb59a4d94429491f05da8279106, 0xb74aa35542b95b34cc90e97d03513fa787b3⟩,
      ⟨0xfe87e7ed416e692753fd3a9cb6ac85d53a3c98, 0x1aa019231286c444769e28b1614b3aef826a9⟩,
      ⟨0xfc64fd8d1bee9bfcb69353d8cd78b25bbacb3d, 0x29b7f278713f295830a5247ca8aa413130d8d⟩,
      ⟨0xf951bb2b1b749ffdee477e5a5deb4bed8f7211, 0x38a8916ace45f8bdec69907e98aa0373c8c95⟩,
      ⟨0xf5510aae9ae23d11de4c84d3a19738ac4adb6e, 0x476354fbf91fa7fdde39d12c0121830822a40⟩,
      ⟨0xf066bb063a4ec3ee757271b37f0bdfee196cb6, 0x55da240b5b907f482771f0fa6c5595e5f741f⟩,
      ⟨0xea977a39879b474dbd4627c7b37ee30e3ea901, 0x63ff3378d435fbcbfe16ec078e226b79b740a⟩,
      ⟨0xe3e8d08601c48c3629989842d220198df4e295, 0x71c5092950bc1436474ee36cc934a47b62f43⟩,
      ⟨0xdc611afd11efa9f0987d59f1d205226af3275f, 0x7f1e86ab939aa7d35b23003073bf2657235d0⟩,
      ⟨0xd407856adde8665103f5ef6790c2ab1de6afd4, 0x8bfef51883191853ca09d8b7b859e3888782b⟩,
      ⟨0xcae4037e2ec4c1df3167ab982f58b955fa40e9, 0x985a10f9761471e021a799ef82d3b0c0df30f⟩,
      ⟨0xc0ff49341efad35422b555b44f97185b7b3912, 0xa42415e154f23c18b1c922373e05c7b3df951⟩,
      ⟨0xb662c28d8284560c80ee2c7bd73611879641c7, 0xaf51c9988cea2b8b752db7374216e7e4a5d13⟩,
      ⟨0xab188a9573961b70137bec36d3d3900b425492, 0xb9d886ca21c46db545e63a3452f70e38950e7⟩,
      ⟨0x9f2b61c15c8e18569c53c224806990db173440, 0xc3ae4725096f8d458b469646b65d1f6bd2c08⟩,
      ⟨0x92a6a3b392650d34b00fe75f3d6f7071098bf6, 0xccc9ace71239bb0e73d8c04a56fd6e1de9e34⟩,
      ⟨0x85963c6a34dc3780e10bda9034ed1402f6b001, 0xd5220bc7c0042a9649570e1e920880cd74862⟩,
      ⟨0x78069ce49bcb69eb970cdf9827057d3cf38f5a, 0xdcaf713a67158dff59b9fd7b81e1fcbf7e5c9⟩,
      ⟨0x6a04af4a1e83162b1151452bf0bebced995b6f, 0xe36aabff8993189ee47bad8db9b5487e1f661⟩,
      ⟨0x5b9dca9d7c2e284e6a0528abf0b506a23dfa7b, 0xe94d52fe33186e251c2a9553973b652583b37⟩,
      ⟨0x4cdfa6089ab831de5b6ed5c07bdc1124a68566, 0xee51cb5ec432e9cbfdc88347d4aaed1b9777c⟩,
      ⟨0x3dd84bccb4db9b2de7e37cdb01a5f3b0728d73, 0xf2734de158ae45b569617aae812c506e5fe06⟩,
      ⟨0x2e960be36769d23828bcdd42298decf2a499c5, 0xf5adeb6ab0a854037feb833c6542f984da942⟩,
      ⟨0x1f276e5d595d313dae0cf8ffbaca0c507c478e, 0xf7fe90c34562ea68f753c0e44898e1375791c⟩,
      ⟨0xf9b258b79941d5122a8a2e741517645e26340, 0xf9630984f77676dff9f9ec62df8f471718486⟩, ⟨0x0,
      0x7ced011a45ebd8cda58d281ff0e4b3049e71d⟩]⟩

theorem gaussRule51_fits :
    IsRule 51 gaussRule51.node gaussRule51.weight (1 / 10 ^ 43) :=
  rule_fits (n := 50) (E := 11) (by decide +kernel) (by decide +kernel)

/-- The rule with 52 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule52 : Rule :=
  ⟨152, [⟨0xffbb42907e8c56be732fcdb96fc400eec36300, 0xb060ce489b811c653778156479509401bbab⟩,
      ⟨0xfe961559a5565dcbbb72096d6076a4e50e2766, 0x199f646d71eda883e7c0ad6ac5714ac9751be⟩,
      ⟨0xfc87bce59647341068e9866765d7222e326f7b, 0x2826ceaeef5596c5479ab28f7b51a1db1c636⟩,
      ⟨0xf991fd80213d64f27e38b35a32f4bb99f1f734, 0x3689e8f644220f1029d69bf5968700522fd4a⟩,
      ⟨0xf5b789e25668f012679d2c7137b488cf42d438, 0x44bb213b696032ab5a875b5db1f9b3f294889⟩,
      ⟨0xf0fbe929ae24b5f60e9b5dc35ad04e8db23577, 0x52ad648e66c02f52817446053d7954297943b⟩,
      ⟨0xeb637164d259d67a4bd2bd2a650f5df7b8c34c, 0x6053e6798fc502a1f3578f8a4c0e730a7ad66⟩,
      ⟨0xe4f3433073b5934aaf4d1c4e86fb6a24df9ff6, 0x6da222ffccbb6804e04e0e86ed6b4f537c727⟩,
      ⟨0xddb144e8365f3a50beaf16f342d686e20a0158, 0x7a8be7f91d836cc2f2d1083644fbfaa0cabcf⟩,
      ⟨0xd5a41d353250d6eeddc7d91840f7241e217df0, 0x87055fa7b6c1f558ccd3ae9f8cd29ac313670⟩,
      ⟨0xccd32cf1f3ca344df3a5fd2ca8972d43176266, 0x93031b5d1145cfda60abca35659327f08609b⟩,
      ⟨0xc3468865e8dc51723878c7065547738c9b91ee, 0x9e7a1de00da129dc7a04ca53e5c80c5a9d82d⟩,
      ⟨0xb906efdd36e75923ab283f303a084028a83bb8, 0xa95fe5767956d3c651193127568d15746e657⟩,
      ⟨0xae1dc7a34b7b40a96696dcdffa646fe95c2b4f, 0xb3aa7581f728b269db2b7dc66925326bbd7fe⟩,
      ⟨0xa2950f67510a40c9a5e6dd6b63e8b833b24672, 0xbd505fa4eb6173c52e97567a9f7dd6f2b26a5⟩,
      ⟨0x967759125472ada9bb30c24b304b9d525809e9, 0xc648cc65fc15881fc33d3d5b8403e76cc9df0⟩,
      ⟨0x89cfbf17765801857f0b17da2c05e510be5309, 0xce8b8349c2453e333724e3f6919628ae16e88⟩,
      ⟨0x7ca9da47034b894f91031b86a4ba62c92e5ed0, 0xd610f25b06793b71a9a650afeb58aa4b5bf0e⟩,
      ⟨0x6f11b72dc2f8eb370c43677b4d99bec7212da5, 0xdcd2351a8548cad000aa70050865901ac75da⟩,
      ⟨0x6113cb0a39f4a3723dae0241cf6a0b4afe1baf, 0xe2c91acfd1896707c2c22081b19679169e53a⟩,
      ⟨0x52bce861fbaceb29ed3ced06091b855dde10de, 0xe7f02c35824bb86d978d3ed2be2d5e1919643⟩,
      ⟨0x441a3341824b310531b66202ac7d5771a53863, 0xec42b07b75449a2d90681411618bee71c64c0⟩,
      ⟨0x3539153150e1c9d03dec9d53855e1c49ac781a, 0xefbcb19a8be35db473a82e94c6b921d41fea0⟩,
      ⟨0x262730eb68d9cadbc3ad1780da95f13a482dca, 0xf25afff5ea58c310df56fd46ff636e34c3b10⟩,
      ⟨0x16f255dc56033d5116ccb9d6ffa4367cf16bdf, 0xf41b354664045671362e5345157e9a8bfe4a4⟩,
      ⟨0x7a8737b44bdef86a3266e7a926be799aefa87, 0xf4fbb6cd67bd800595ec1df085971c15d9dd6⟩]⟩

theorem gaussRule52_fits :
    IsRule 52 gaussRule52.node gaussRule52.weight (1 / 10 ^ 43) :=
  rule_fits (n := 51) (E := 10) (by decide +kernel) (by decide +kernel)

/-- The rule with 53 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule53 : Rule :=
  ⟨152, [⟨0xffbdce22bb697101290d05b32102d14d7059b4, 0xa9d93cd247fdd7a45435ed7cec72585fcf52⟩,
      ⟨0xfea3796959b3e73285b6a306b38e42ee5243ee, 0x18ace956076efb8a8740bf076cc94e9eeb3e2⟩,
      ⟨0xfca88f964f3e7d9a612888e8e59b615ba5e922, 0x26abd170c7a2cf74fbe92fd886f45801156d6⟩,
      ⟨0xf9ceb310e87112cac4350f7da1ce22265adb5b, 0x3489102d3c0536149aafbce92bfa11bfbd627⟩,
      ⟨0xf6186463bbef216b1c67634bd28df72c0e314f, 0x42380a442c9ad94dc13338cad1862553c1a5e⟩,
      ⟨0xf188e9570ec7edbcd2f8801a6ec56fe7c39756, 0x4fac9ba021a45572e7584585ff26ecb48a7d6⟩,
      ⟨0xec2447eaf6be7dfa4f80b400308493fa240947, 0x5cdae00642105d0ad54e6365680bc310b6079⟩,
      ⟨0xe5ef42646dcec9fec40435cafc3624251a4767, 0x69b73434f758e3ea762c27dfdaac68e042b93⟩,
      ⟨0xdeef52ff159203cfd228266366d74b2a0ed145, 0x76363e2172cee7553691c8a36ebe8fa3a082e⟩,
      ⟨0xd72aa70ebac61e6c473c25d1b4681169b15d98, 0x824cf669cc35752f7ad4959e59ad77aa471c5⟩,
      ⟨0xcea81988509a8634b22c60d68401bbc433d3ea, 0x8df0b1df13ffc19f7cc09a3c83cf8a30b9ec0⟩,
      ⟨0xc56f2cf3ad0a0c695aa6fa4196a46b982ce1ec, 0x99172adc625eb75cde90e04ae93aa6d9dcaf3⟩,
      ⟨0xbb8804ca31155cb89a70a5921052cd72454f31, 0xa3b68a4f39e9a46067b13f1878136e3aa7ff9⟩,
      ⟨0xb0fb5e47c4eaa8ad0a7d865ec1353a59f1892f, 0xadc57062ba3efd2100dd9fd15578529fa294e⟩,
      ⟨0xa5d288b44f5ccbb1d4428d6d689b0e4cff3b15, 0xb73afcc384b0b24950cc30ebf3428f8f34a2c⟩,
      ⟨0x9a175d2c61a86fef18b35846bb0ee7d03820a6, 0xc00ed6740312479f3f8bdcafabb7241427405⟩,
      ⟨0x8dd435f04d48f68199f94721129e94c0b3173a, 0xc8393329b3f8e5ace94a9bf5d801557f94ec6⟩,
      ⟨0x8113e54149ff6aa2ba13477864ddcc7cdae5a6, 0xcfb2de2cc5c4e6856e0a719610f8cd78ee4cc⟩,
      ⟨0x73e1abd4b930e63728879f178db49e71ee9dc0, 0xd6753eb3d431c5aae198fac7e473be9e917c5⟩,
      ⟨0x66492ee5f27501f8ab7225630633d7e76470a9, 0xdc7a5db61d9c2e051dca081f7a8ac03ae5da4⟩,
      ⟨0x58566def5bdb43ffe758f4bae24cb87df85e78, 0xe1bceb2f0515dab21a620f4b8edf69e573e5f⟩,
      ⟨0x4a15b813df153f6297fbb88548add3d27a4bf5, 0xe63842ce37b5a88527bfef0e5e7a47f873604⟩,
      ⟨0x3b93a1421330cd011e0e0b04a4c7d54d77af5c, 0xe9e870104f762d0023edc7807f596ba283a49⟩,
      ⟨0x2cdcf71ab0b68411fd6e5b2ead9d4fc6b7ee7b, 0xecca31bc54b2569e264fe105951c96f11ff00⟩,
      ⟨0x1dfeb5a41ba72a28a44c85ccf7e84d5094e32b, 0xeedafcc308cf3c9290f3fc91152a2fcdbe02a⟩,
      ⟨0xf05fbd4fbcd1d9be2377e1abfb1f5073b40b3, 0xf018fe7d709ce4f112cbbd9b6c3bab4ff0f6b⟩, ⟨0x0,
      0x78418f24518658951c66b4fa90f205e9a7034⟩]⟩

theorem gaussRule53_fits :
    IsRule 53 gaussRule53.node gaussRule53.weight (1 / 10 ^ 43) :=
  rule_fits (n := 52) (E := 14) (by decide +kernel) (by decide +kernel)

/-- The rule with 54 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule54 : Rule :=
  ⟨152, [⟨0xffc0362e06f117f5070d8626311c4d1de273b2, 0xa3accace94475c20421fcfbeabc766c46887⟩,
      ⟨0xfeb022bb32ac19b0ae77bd3f63fab1e0056e42, 0x17c79fd7199cd7c69f03d13d2bbc4b309e96e⟩,
      ⟨0xfcc79951045e618f9a82c1a7e39d29199a53b4, 0x254561639c3297da60fda031a94c2b52e125b⟩,
      ⟨0xfa081d80e51e6bbafe37516f6c7370fcafb97d, 0x32a3e39fbad96bfccfef72a735c15ab48fbd5⟩,
      ⟨0xf674021e427b4e74146fe5d8a5795383add4c3, 0x3fd76c5ce09f8cd1375f7eabde631af6dcc69⟩,
      ⟨0xf20e5167b04b108de4de1a4c7fc677a1575745, 0x4cd4b17b022946c95d6c95cdb4cf6bb547c10⟩,
      ⟨0xecdac8627315840917c000c8f567d19261cd18, 0x5990a2dbda0435bdbbe764008a965321901c9⟩,
      ⟨0xe6ddd34a6590ecdffd5aa11bb088dade1f3ab5, 0x66006ac2eb213aa90caa0f6c440bb6acd17a6⟩,
      ⟨0xe01c89b4f87493e3b7548363c15fc5f3e73026, 0x721975179eccd6f9a2734caae4714ce7ef241⟩,
      ⟨0xd89caa33ea3fc4648556bffbe1fd654210006c, 0x7dd177d72c96470a0d86965d933524fd3803e⟩,
      ⟨0xd064956f4e1d59710ee499770d877205079131, 0x891e7ba4deb5feaa968a947ec910dc470a8ab⟩,
      ⟨0xc77b48b7a3f9be6c6e9c48c1e16600d11c04d5, 0x93f6e4314bec45e858d4f9f7dafecefccdb9f⟩,
      ⟨0xbde858137d85b46bd01105b553c223ae34145b, 0x9e51785eaba90f988a7ebb297a30289251bff⟩,
      ⟨0xb3b3e7cd5119b1b97636c3eb2b28afac53845a, 0xa8256a150a22762f0194125125da9cd1c955a⟩,
      ⟨0xa8e6a586c8043885d5ca82111fa56818c8957d, 0xb16a5dbd5388126fabae3f699e2603cf58b39⟩,
      ⟨0x9d89c0d7570f143441728c008b618e97b3886d, 0xba18715bdea0d64c1ce2416d02fc3305b7993⟩,
      ⟨0x91a6e37c5df9d602ff0355dfae0fce30388ccd, 0xc2284343fca1996cefdaea70a66e26e79cec0⟩,
      ⟨0x854829216d7efa912cdb26969d17fc7a3a1831, 0xc992f85ea669e81f13141e6481adc04c60359⟩,
      ⟨0x787816c7ae2964c79e2adb8a13ff698131dc4b, 0xd05241fed66534a12625324127765a5a702fa⟩,
      ⟨0x6b4191d3b5d765abbff2dd22f049a0c9c32cc4, 0xd660633e8c2135cd0a585c1b40d580c98f726⟩,
      ⟨0x5dafd6c96699192966dcb11a931247d5ea2727, 0xdbb835dfe2721858bd58dcd15760dda6c80d1⟩,
      ⟨0x4fce6fbdb7a730bc24566ad284a5ac8ef523f2, 0xe0552eae0da8eff62c91194913f6c8393a371⟩,
      ⟨0x41a92a8688646746adb14f3da14085e6b79af4, 0xe433615a861633440e6bef766dd1b416f10ef⟩,
      ⟨0x334c0eb0d592aa4fe07834edcdd48bab80b631, 0xe74f83d3142c187e6f9c9186e210197d7f4f8⟩,
      ⟨0x24c35345d9f700ff6451d6523ca5fb3dd7870a, 0xe9a6f10de70fc7dc6f71109ea3c27e3670b7b⟩,
      ⟨0x161b5467cd6fb5a906f45da996f005e89e535a, 0xeb37ab4954125a767ce13148b3e191dbff966⟩,
      ⟨0x76088cf17de90a9bbf1f148d0e2b938f7c3f5, 0xec005dbd5519372652e18706a87cc8a0195c0⟩]⟩

theorem gaussRule54_fits :
    IsRule 54 gaussRule54.node gaussRule54.weight (1 / 10 ^ 43) :=
  rule_fits (n := 53) (E := 14) (by decide +kernel) (by decide +kernel)

/-- The rule with 55 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule55 : Rule :=
  ⟨152, [⟨0xffc27d3bb9ea38ba1778aa356bce8c47b2446c, 0x9dd4f72f9d88a7b23befd8e89c49e92f0cf8⟩,
      ⟨0xfebc1ea07a80b62489c02f351b8b58c9dfaa75, 0x16ee9767cb9b81ddafb5ea6f822118635f966⟩,
      ⟨0xfce4fa9b2ef1bd18a681e0eff3a2381fea64a5, 0x23f2096871eede4f3c59eccec70677f1e25ab⟩,
      ⟨0xfa3e78a350a5220c2c080134080c4d42c7db6f, 0x30d86ff4a9237c513f37557e55ed7579fcebc⟩,
      ⟨0xf6cac1d4a07f7ddfa22f40e5bd6211569e5220, 0x3d96de8ca43fadbce5826621aa16094c1474f⟩,
      ⟨0xf28caa148acc4a370fcaca5beeae7603b702a9, 0x4a22d246fce1062585eb1c3f057bc368529ce⟩,
      ⟨0xed87abc4b909d4e6ee8439c2b1b4132f7ec46c, 0x5671fd0f3e3f200d65c70682cadd9ada2e5cb⟩,
      ⟨0xe7bfe48a2fbf06b70a9cecc44d6343428aaac8, 0x627a4563832131364ad2c0ec6720d74e87c7d⟩,
      ⟨0xe13a11d410ba0acbf2f815e51a7188f182d401, 0x6e31ccb9eead0f9a502a8da1784e865c276dc⟩,
      ⟨0xd9fb8cf0241cbf48acdad7cabfaaed0d03a846, 0x798ef710876829433497e5793a4182b6e6870⟩,
      ⟨0xd20a46a4af311e45643179afa413a094f09fe1, 0x848872a0886974427bfabf4ac5be4eb5d0e5f⟩,
      ⟨0xc96cc24feb7a1d37b2a751b84e3eddef67d085, 0x8f153f71051aa3b62cc7d69fb4fb601ec12d2⟩,
      ⟨0xc02a109006030daf555d50a01c13efdf9d126f, 0x992cb6b09f99df34363dc2cebc2dc29cded00⟩,
      ⟨0xb649c9779f0569e240e92843b064a4ad92984e, 0xa2c691ca36afd71bf371dfbf0dba05d2ff54d⟩,
      ⟨0xabd406535e4c82910abb7d486776c15ec1d2dd, 0xabdaf12c724762b33a1bfd9295cb6be81b8e6⟩,
      ⟨0xa0d15b05a3de6db438dd390145cce304cdd301, 0xb46262bdad1062e8a32a7fde173a01490d127⟩,
      ⟨0x954acefdbd96e0fdec28e0e7ca4fe11f1fc449, 0xbc55e7f684fbaea7614a2e4a4fb845a0ba623⟩,
      ⟨0x8949d5d0617e51765c023c766cdbd180f47fac, 0xc3aefb9dde324786950bbed0fa0c17ccfc37c⟩,
      ⟨0x7cd847777ca0c09217b0cf22b3139e11ebf9a6, 0xca6797218b37ccf4a6c36cda9faab7a3ce3ea⟩,
      ⟨0x7000583fb0093725608e2817d7e038afa3c17b, 0xd07a37872a8734e4407f1906f838325b73124⟩,
      ⟨0x62cc906a19a7cf3300e99aa8fba386f72a6504, 0xd5e1e1f1252765957205a4d3359fc0da73c78⟩,
      ⟨0x5547c3894554f7f4773e978ecd931570dc0758, 0xda9a27b41554bee0afc606de168410eb1dc01⟩,
      ⟨0x477d07a05acb8910a8910f5457eec8f11dbb19, 0xde9f29f93995fda3bdfb1ded3f52f9ff647ad⟩,
      ⟨0x3977ac0bd036c92652016a1cf73975164886a6, 0xe1ed9ceaf7cc46aa42ec44429b5292175e834⟩,
      ⟨0x2b43303b15b1153fdfb82252f8b40f709ca039, 0xe482ca68d512b4764ac690ebb040f359ec0b5⟩,
      ⟨0x1ceb3a42d4ab8a7df040eea939d905146b0da9, 0xe65c9440aa6ffb3660b57138093dc955b447f⟩,
      ⟨0xe7b8d4f7e9204f853de6ee7f309da23085f33, 0xe77975eb433c10f2d4e32afbe6db20a90a308⟩, ⟨0x0,
      0x73ec42e57c33a5b3dfccb4e3a894ac96155bb⟩]⟩

theorem gaussRule55_fits :
    IsRule 55 gaussRule55.node gaussRule55.weight (1 / 10 ^ 43) :=
  rule_fits (n := 54) (E := 14) (by decide +kernel) (by decide +kernel)

/-- The rule with 57 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule57 : Rule :=
  ⟨152, [⟨0xffc6b16cf53fdd23885a387d2224ebfd9271fa, 0x930bf18068331662ed43076bfaf911639b20⟩,
      ⟨0xfed23db4c89d67a242b756219993914d9d438e, 0x155dee8ac22d36ad20e17a3e12f76eab6c1d0⟩,
      ⟨0xfd1b380aacc18aed2898d01cb73fb054583a19, 0x217f6c20861ff93a9c39ece3b370443fc5b47⟩,
      ⟨0xfaa2d6cbf4e80d17196f46a1280258771b2dca, 0x2d87b91b3506d6cc89f222ca02233a8d9dd1f⟩,
      ⟨0xf76afa0a2deac9a43fad2ea400959061c6d2d4, 0x396d51c870072a3489481327758967acdc594⟩,
      ⟨0xf37616786a4195e2a4b547d56df8d6ec58ea43, 0x452710cdd8a2b6994cf18221a27466f60f7fe⟩,
      ⟨0xeec731b1e173654258c5974c55741bcb561142, 0x50abfcf8a4898c6a5fb9d84a6ed94e3a623e4⟩,
      ⟨0xe961df92a8859efbbbb27cb14c2a1b145f1d41, 0x5bf347fb99e49de6e448398f9520624baf4d8⟩,
      ⟨0xe34a3f647f721408c98d0f94dbb8cdca593310, 0x66f45367abed7c0afabfb35e6d420f45cbef3⟩,
      ⟨0xdc84f8b0c12ef97fc1548d8dd42899e5048942, 0x71a6b6c303800f4849e6ef9019145964d7dba⟩,
      ⟨0xd51737af014b1bdd2acc8f837d45afca9cd63e, 0x7c0245caa7e514834809f3e5f45f2b411510b⟩,
      ⟨0xcd06a95001910515b4b13b4fb5730c9d0ee286, 0x85ff16a06976f43e78272502396a89001a9fe⟩,
      ⟨0xc45976e701048268df7f582aa3d2945db9bf94, 0x8f9587cf8802de04f7892751e36f99dc89034⟩,
      ⟨0xbb1641745255c3729349f9ebfd3da8cfffb36c, 0x98be461dd2a4bb7d951993bf49ab49fc18ad3⟩,
      ⟨0xb1441c94a9a19cc8f2f3be7157f96fa6756f13, 0xa1725222ad1c5da8d5296e48f38001d6cfa0f⟩,
      ⟨0xa6ea8918ed95bc87bd372cdaecc8e04a6bc6d4, 0xa9ab059ed3d64a2100324725bf1f20eca0753⟩,
      ⟨0x9c116f4aa480ecf141b739722ea077196b1484, 0xb16218906568ad25d90beafa51e6c513e0023⟩,
      ⟨0x90c118e159f2030d510ddb3e16c35e3cafc274, 0xb891a5ff20cd82ea2160850c5f74a8abcf48e⟩,
      ⟨0x85022aad980a8da9fd192e2388c46aab150e77, 0xbf34307d163f791aa6333c60339747ba19d56⟩,
      ⟨0x78dd9dfe499cbeda4cb7a5b7880cad00567841, 0xc544a6584da7135c932d5d030391ce5bc9031⟩,
      ⟨0x6c5cb9c58feb4d605f691af45cefd9b772f003, 0xcabe657a278f31e1c6ccfbbd1ea6fcff55e3b⟩,
      ⟨0x5f890b824884e4f6e1032eba6e183ac9b96eac, 0xcf9d3ef17f650ddef706c6b460c230d5d2b67⟩,
      ⟨0x526c5ff3ad3459c9fb01021a22c1b344f9d2cd, 0xd3dd7a24d8805f5c6e933d001189bfba562e8⟩,
      ⟨0x4510bb9ca14841f516b61561786038c0cd971c, 0xd77bd7aa2387f1f808a58f6d7096e5531e355⟩,
      ⟨0x3780531c6470a47a0f497a521ab3633f4fcee6, 0xda7593c1ef5c7da7e19c042cc867840e402f9⟩,
      ⟨0x29c583628408630a1a972a06a4bf8e1c27d1cf, 0xdcc868741fbd0691ce071ef77f2e3777b83af⟩,
      ⟨0x1beac9c3ffbb8af76fcff4cc5dc8ed5e6d02da, 0xde728f4c8c361be0ab55562699ee948daa0f9⟩,
      ⟨0xdfabbf7ae07d0b827a16a4719429e801c5199, 0xdf72c2b633757b9f579f6ae48bb232a920caa⟩, ⟨0x0,
      0x6fe41f79fcce7e0eed9af5ab70af054b219dd⟩]⟩

theorem gaussRule57_fits :
    IsRule 57 gaussRule57.node gaussRule57.weight (1 / 10 ^ 43) :=
  rule_fits (n := 56) (E := 14) (by decide +kernel) (by decide +kernel)

/-- The rule with 59 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule59 : Rule :=
  ⟨152, [⟨0xffca7af3bf7ddf72a40fabbaed1a884d61aa64, 0x895486d4c499a643c6ae1ab9761e33b221e6⟩,
      ⟨0xfee62bf015c2b65c7ab73e40ad21fa8464dd57, 0x13f4e9be2d0378cac0037f296a66de844aece⟩,
      ⟨0xfd4c184786b94de35969bcae672cdb5efced61, 0x1f4aa0928d8c92869760e9f43ad843e1e3ae5⟩,
      ⟨0xfafd4d2e3d9f82eded05aabdc1d2668f8592fa, 0x2a8a63e911859a25c9e2877eca02842a78825⟩,
      ⟨0xf7fb6d5067c08c3c42925c89f4e0050ad5ee81, 0x35abe01c0d5b509726b0f6cf5d5dd0f03ea83⟩,
      ⟨0xf4489d5009a47ca6666ff94f91ba1e9a0afd27, 0x40a71677f9682e429a91837c0a9f932eb1f5d⟩,
      ⟨0xefe78083cb0c34ded26a04650a45f635fff620, 0x4b742d8acd76509fb235f069c4705876ba689⟩,
      ⟨0xeadb36c2b3c693e59dbf33261f010c4795d6db, 0x560b6f2a2cea5d3c5d546daad8740ed68e4dd⟩,
      ⟨0xe5275a138cfb71f3bc375659dc968d56cddded, 0x60654c501b197bcbd43dea7d819193c3827c9⟩,
      ⟨0xdecffc13b2de1aee79143dfe3416d91c43aef6, 0x6a7a62095ce509ee6b1b2dc98eeedb5c56afb⟩,
      ⟨0xd7d9a30d070d1568ac8ee3f7f80f5221c70dc5, 0x74437e92b30f362649fda9fd74493c0954c52⟩,
      ⟨0xd04946ba3c7d5de6f93559496379d4c5b89a8e, 0x7db9a66b80fca16f3da4794c5342796165dfc⟩,
      ⟨0xc8244cbad82c4deb36a4f29ec69277ab81497d, 0x86d6194a90dfd39db4eecbb05a22ad3cd78bc⟩,
      ⟨0xbf7084b91289e4feec063639d6d8f8078cd78e, 0x8f9256ec22f542498bbf02263fe8ea981bfd9⟩,
      ⟨0xb634244432dacb60158973d3f6f1539be8b9a6, 0x97e823b3dc1a56dbdfe2f23363aa3032e5286⟩,
      ⟨0xac75c26248b7690ff4ab6b9330c649296d3776, 0x9fd18d1e731494f85efb81a18588bc58716bf⟩,
      ⟨0xa23c52dc649746bceed418dd445a569ed22c5b, 0xa748edff932ea41801405c37c57fb780dd990⟩,
      ⟨0x978f2148a6092c92bdc27cf2945ac4cf9e84b5, 0xae48f288c10d1afc4b78be11d0aea9d5c874d⟩,
      ⟨0x8c75cbd5a76b752edc115964d139352d03a88c, 0xb4cc9c164c07b4639291af2de34519934d526⟩,
      ⟨0x80f83ddafcacbda4153dda06600931dd89020c, 0xbacf44bf8a3b5bcb6dbb15db49d3a2e41d206⟩,
      ⟨0x751eaa32a532f721e04217db05619c0cb8ed25, 0xc04ca2a7ce2073e23da10e9142fc7d7b8ee32⟩,
      ⟨0x68f1855f789b0b5f3fb7293bb4f4cfea990984, 0xc540cb0db456320f476ac33c90d9d2ab2d511⟩,
      ⟨0x5c797f84ba968c9ea59ec8deccfd9b3c9d5ead, 0xc9a8351698a941cbd376ab4f945f37b35daf1⟩,
      ⟨0x4fbf7e3323b3f6c1ccb6767e240fd20f6238d0, 0xcd7fbc543299ca12b6136361f7c0da3427f2c⟩,
      ⟨0x42cc960fcb48b630159de4b02a9a48c1437a97, 0xd0c4a3028bf5cadbc3c90394afa40592ba8b8⟩,
      ⟨0x35aa045979f106dd26b19bded6f8ed6ddbc541, 0xd37493fcb784db3c8370beb98958af2d833d8⟩,
      ⟨0x286128510417bd2c54b0120bed6f899716a11f, 0xd58da466e2326c991fd5fd966216723757e54⟩,
      ⟨0x1afb7c8960a76d8bef21ed602624155331337a, 0xd70e550c8e824eb6088e83c450492b440da6c⟩,
      ⟨0xd82902441593bbce629ddca3f11a2fda71e3e, 0xd7f593720048eab1a762da90be031c760318b⟩, ⟨0x0,
      0x6c215d4c0abd6737185cfa0fcc93134f26bcd⟩]⟩

theorem gaussRule59_fits :
    IsRule 59 gaussRule59.node gaussRule59.weight (1 / 10 ^ 43) :=
  rule_fits (n := 58) (E := 12) (by decide +kernel) (by decide +kernel)

/-- The rule with 61 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule61 : Rule :=
  ⟨152, [⟨0xffcde774d3627682247a6a4181bebb7f0fc1c9, 0x808bba0a7f2e44a882d20de9dea07d337720⟩,
      ⟨0xfef830fdda45e5c80f42741b7ce53a812e2a63, 0x12ae79b72036ac00fed66ba9ec31ca88bf7cc⟩,
      ⟨0xfd784a7ffee141cd60d535a5e1a9af8496a8a4, 0x1d4bc9ac768eb4f43631273ff0e6486c25dc6⟩,
      ⟨0xfb4f1e7bbb90037f63c3e793ec73d27d9eff1c, 0x27d5e2c7ff7dddaa264c31b5202e88bc446f3⟩,
      ⟨0xf87e1bb4c1ef6ee567086640c3d5705feb661e, 0x324573161992804392d563394708c4d2fe590⟩,
      ⟨0xf5072312279cf168ca2054c174e4febf33b79e, 0x3c9375a506f41b4b9b98742a245fad8cf5f86⟩,
      ⟨0xf0ec84bfc4a5325922c0144c5131f2687ffdeb, 0x46b9053b477f10527d83ea8ebdad26401eba4⟩,
      ⟨0xec30fe559744a6f467bfe963e5212ccdf258cf, 0x50af59db353349c48d5ebacdc7cb594fdb622⟩,
      ⟨0xe6d7b8eeace0d1df9059a4b9a8ff951be5aa1a, 0x5a6fcbc176b50b6cee59e89abe6af70d68d80⟩,
      ⟨0xe0e44705ec105431e039643a6109e48708010c, 0x63f3d7683208d3e94d53a595c8ea87b1f852d⟩,
      ⟨0xda5aa210a9a60ce161830d4a820cab11a7b952, 0x6d3521bb50cea93623c362187bef9ac28efc9⟩,
      ⟨0xd33f27d5f5e7a0ee3f84a7ab0c5e4fb87f0167, 0x762d7c48b39eb7e750800a5887e35c12e1179⟩,
      ⟨0xcb96978384d4c7a41f1d24f371bb0558c6b754, 0x7ed6e95ad9b1ff354d54faeb825e6f814d690⟩,
      ⟨0xc3660e81ce70fc0b969e922bd2a589d148428a, 0x872b9ff64cefc6086ae110804dc760c33e218⟩,
      ⟨0xbab305096164793b02079474e42aa7444411b1, 0x8f260fb54aebd76c5a0b61d8f479a1154c3cf⟩,
      ⟨0xb1834a7b9fe4671ad3180ad73effad69f2c8c5, 0x96c0e47e52405a08ce297fb05ae8ebba014e2⟩,
      ⟨0xa7dd01814fabd5f93df7e98142afe6263e0ce1, 0x9df70a12c1d654069eedc3fc5282d4c34571e⟩,
      ⟨0x9dc69bf1907fd73a5a22bf0982de5ef82c04e5, 0xa4c3af7300778e0de9a9b0f85a3d55524f445⟩,
      ⟨0x9346d683f3b790a297f0ba60fcf0a6f74e85dc, 0xab224a15d4221638c2d72e91179f1b6fbc48d⟩,
      ⟨0x8864b4509383ddace59ea905b4264843e52fa3, 0xb10e98f0b863fb377c106ee18e51ff854d7be⟩,
      ⟨0x7d277a212a988f70b3142c90afa9372667f5bc, 0xb684a74f2759473bdc876a0fa49fbab490577⟩,
      ⟨0x7196a9964c84b112469ba27754e94b893164f7, 0xbb80cf76ec3b266bcdbde57a100a309596951⟩,
      ⟨0x65b9fc23fc7d66f4af37ee16a49c7c8d0225c2, 0xbfffbd17b9dc964e6737b74457a0d327df931⟩,
      ⟨0x59995de8fb9a2bc595ed2eff6eff2820977174, 0xc3fe6f84637082075d352b617f5e3d538ecea⟩,
      ⟨0x4d3ce8644076718632e9582afb94be962dad9e, 0xc77a3bb43ab74610b5e149f2c09c648d0c33c⟩,
      ⟨0x40acdd0c20cf54327bbe3c10b1a9a12f2f20c9, 0xca70ce0b3c4341e4b93254a49d52b5dbde9b2⟩,
      ⟨0x33f19fcac9f7353aa04caf65b45151264b0baf, 0xcce02be7d8e06265451e94b7c0fc015c7c18c⟩,
      ⟨0x2713b163b6d08430544a5f44c8528fa6704b22, 0xcec6b4f55242e40166ab67620f9b738a1c69e⟩,
      ⟨0x1a1ba9c5e161823554d43801704e43e81f3a90, 0xd0232441c8e21bd287fa4cf54acd5a295494c⟩,
      ⟨0xd12324e7af2a32cc91682e0443b2434a7d6d6, 0xd0f491174135fe7a26a2fa6226a675685e960⟩, ⟨0x0,
      0x689d37cb87ac4e1e53268f8c4ae8f8319bbe3⟩]⟩

theorem gaussRule61_fits :
    IsRule 61 gaussRule61.node gaussRule61.weight (1 / 10 ^ 43) :=
  rule_fits (n := 60) (E := 9) (by decide +kernel) (by decide +kernel)

/-- The rule with 62 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule62 : Rule :=
  ⟨152, [⟨0xffcf7e7fefcf67d571b2f197093ad3ee84c87d, 0x7c77624829dc93d9c3a4e6a0b42e175d6740⟩,
      ⟨0xff008f62261c40cd1619f1f2339d7c0b90cb35, 0x1216dc7c4081e09ad0b2d938ef8915dc8578c⟩,
      ⟨0xfd8cd18f3c7931ec521fa63b63f101229d0f28, 0x1c5e7b37586e5b5882b0c34f542ae432b8752⟩,
      ⟨0xfb752039ac8ffdc8af99f7878558d92df14e6f, 0x269418a9eae17a1aa95bbe9dd9e3ca54a66a1⟩,
      ⟨0xf8bad333a6b437082ca3e4b684172cca810c7d, 0x30b0d4fc990036a18cdd8ab0dfce93219785d⟩,
      ⟨0xf55fad716d7d7ad922c42a114c21e68b432827, 0x3aae19d5c06547a7bfc25bb2ecd70b719f50e⟩,
      ⟨0xf165da5567307fcc4288094daf4883b47f176a, 0x44856e38a2d1b8c4de98ccfa063114347da85⟩,
      ⟨0xeccfebfe4cb3d96ab3c2a8d19b8931a6ba88cf, 0x4e3073d74c57d3e806d0e5ce11e2c131635b3⟩,
      ⟨0xe7a0d989b5d60eacf2aedb44f2dcc1a6d5ad2b, 0x57a8e9b461465dcc71c1aa0c616e847a2e45b⟩,
      ⟨0xe1dbfd22955b818618e979f1e7dce67bfab372, 0x60e8afc343bea6cadf8e5d18de58263a53309⟩,
      ⟨0xdb8511d3b08194a0e4e8527b650619afc49f7c, 0x69e9cab9dce9a91c5f408c7ea0ffa184248f3⟩,
      ⟨0xd4a0311ce3c456e17cd117ebf5791f628d0758, 0x72a667e0d7b4a647fd0a47f4bb509923d4ec4⟩,
      ⟨0xcd31d04be88c9c0ad4307235702b9028248a68, 0x7b18e0d19ea9e2289c5bc956d9523ee1d386b⟩,
      ⟨0xc53ebd99ffbd30f2910ca8758cd4a0618c8f3a, 0x833bbf1ae782f4006ea152ed718dad2a332ae⟩,
      ⟨0xbccc1d103bd54ba2ac0eeb73ed15c346dc4fe9, 0x8b09bfc7a356ce713da4e6184a674c220a001⟩,
      ⟨0xb3df65345d81b1808ceeadece63e8055d0e82f, 0x927dd6c54ccf916b51fec3c24939f584049b3⟩,
      ⟨0xaa7e5b80616ccb2c8d380cdf9b70d9b8e97e55, 0x999332270cd1bf4090d44e2541fdb6674ff41⟩,
      ⟨0xa0af10a7044da1e0fc7c6c52bb067c2ab5ab69, 0xa0453d43715f9111a50e1a3357fd2f3d7de42⟩,
      ⟨0x9677dca7a50442ab517516cf18c1ed4c2ca8db, 0xa68fa3aa9ece7c35d98dda568398134e09559⟩,
      ⟨0x8bdf5ab40cf0626095f4a0b0bf2332d3b78e94, 0xac6e53f3068365679db67ce70a26fa6e53a19⟩,
      ⟨0x80ec64eac4fc7027847311751705b756a35a5e, 0xb1dd825ace034212a7e662a8f20427e5d3a22⟩,
      ⟨0x75a60fe8ba35e16adcc01bcc69b72414e3c43e, 0xb6d9ab3c2fa521ca364636e11598fb5a1630c⟩,
      ⟨0x6a13a6350f435b5154d704fabd431a2b99c81c, 0xbb5f95533ca918e09d7a9abf2397b1200b2d2⟩,
      ⟨0x5e3ca38a1096b3befa58a2ed65dd127f51c84f, 0xbf6c53d3875e23357b2e564a42e47d88fc6e0⟩,
      ⟨0x5228affe57d2c38b05c3578fa7b9670d19f2a0, 0xc2fd484c5b8a0cd6748e63b3156d6455c710a⟩,
      ⟨0x45df9b113f78e84a44bbd9b42b05c2077eed27, 0xc610245a4b81b591281854743795958ced139⟩,
      ⟨0x3969569dda84b3830051f87a8d74af4209bfd5, 0xc8a2eb24f94c3af815ab5054f886be120c03a⟩,
      ⟨0x2ccdf1b7b41adc0e2eae78b0b4fcbddcaab5dd, 0xcab3f2a824be29977dffb16319facd1fe3c9d⟩,
      ⟨0x20159374a9d126f421ffdd6239a6df64a9137b, 0xcc41e4c729a3281c08f2d2ae55b4da4c96167⟩,
      ⟨0x134875a73f4eccee47601fd353e98a544f9fd9, 0xcd4bc02a3bba0f07b91637645db69b250dc18⟩,
      ⟨0x66edf8cd4103ec0ec653f805f1ff4cc15f6a3, 0xcdd0d8e4d164bbbf566a0d70cf10934e39148⟩]⟩

theorem gaussRule62_fits :
    IsRule 62 gaussRule62.node gaussRule62.weight (1 / 10 ^ 43) :=
  rule_fits (n := 61) (E := 11) (by decide +kernel) (by decide +kernel)

/-- The rule with 64 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule64 : Rule :=
  ⟨152, [⟨0xffd27488fba995c4d8843d97c69fb8ed1aa4e1, 0x74de7c611810b6b19235757b896d6dc0d726⟩,
      ⟨0xff1025593a766449dae8629769a324659643cc, 0x10fc7ac3ac322eaa62d8c8e7a01e435950c82⟩,
      ⟨0xfdb30d64642d4a6f2500ea050cf550802f66e9, 0x1aa46b24145a0218b5f0a3c07d65496a5a1f8⟩,
      ⟨0xfbbbecbb67d6ce8cdc102427517a3b787be56d, 0x243c800213a8f2e882828e52b9c18272e75ef⟩,
      ⟨0xf92bf26dad55df272840d2b4f0d3147b185570, 0x2dbea49bd09c48bbd20e34c9bfc32954ea894⟩,
      ⟨0xf604ac35ac7d4c6485dbfc865bd4a5cb127612, 0x37250766bbf537fe2c2cc50407ef14e7dec96⟩,
      ⟨0xf248040f9448dba9e0ef47ec262567ea5922f3, 0x4069f0297261fd6176c1c637d9df6bc0fb358⟩,
      ⟨0xedf83ec9ad2d78748c98dcf47ad4bb5b726cd9, 0x4987bd029e8b9bdef3d139364781f1b0d8e2d⟩,
      ⟨0xe917fa9109444ea591763f33874ce093dd9ec9, 0x5278e46f48517c7127711eb19eb0798ebeba6⟩,
      ⟨0xe3aa2d54606d658af316fc788bc8c7e59ef86b, 0x5b37f842ee8f00d30989629095974452d14ed⟩,
      ⟨0xddb222f56d71639807839f96f720d5d92a2ee5, 0x63bfa8d1a116cf576994ba6831561a3826d5a⟩,
      ⟨0xd7337b4776de336128aecabcd75abe47e7aad5, 0x6c0ac81c7030b43fc41a61748499a759713fb⟩,
      ⟨0xd03227db6c6dc186ee2951ec9e1e73c73d99f9, 0x74144cf0ebe4dbe02f16433e41f0e8672faf7⟩,
      ⟨0xc8b2699aa12f119bd63e9682244859060487c3, 0x7bd755f54ed2890b696b7532f232bbc00b54b⟩,
      ⟨0xc0b8ce3176346ce467f169940675cc39f46f29, 0x834f2c9dc91b83bc471d16d96a7e86efe81f4⟩,
      ⟨0xb84a2d4b78961c07281a72c43e435762d3040d, 0x8a7748086c96439842774bdb537410eaf8112⟩,
      ⟨0xaf6ba5a2997c160016a1b26ab95d3d4ac3a6fd, 0x914b4fbdae4645a41eda5fd482bb42a135afb⟩,
      ⟨0xa62299e345a092108627f749fb43021d92f663, 0x97c71e53aba6e71a14d8ab138d80854e76d31⟩,
      ⟨0x9c74ad673d9e1608249277869053af57853c94, 0x9de6c3f286f0e3a76fc6f4f9041a47fb783a6⟩,
      ⟨0x9267c0c92a43fa70dc539a88a23ff337a7b44a, 0xa3a688b849409696d43ebc5f5178eb9ee6ae4⟩,
      ⟨0x8801ee5300799e9a71e6a9c7c4a971ab0c1838, 0xa902eefad1b6d93c9f239fae1440bb7bfe81a⟩,
      ⟨0x7d4986495f0e84229377f3a168423d18be8066, 0xadf8b5666fa16e06b651dc099f8811b074608⟩,
      ⟨0x72450b16263f14149fd6534bb4c52fc0f41082, 0xb284d8f7dc6f736733154a437595379015f8e⟩,
      ⟨0x66fb2d549cb272678c6f7ba405782de6d9a1f3, 0xb6a496d061287c5a5d7ef87e0784d4e4a0adb⟩,
      ⟨0x5b72c7c1883ffb4f2a8a458344c38669c6c226, 0xba556de30a7d9acfc38ec62db2acbe4e56d06⟩,
      ⟨0x4fb2db11b1db2b046fc9f7f8144af9f851c274, 0xbd952079e66ed12039a9059375ba902b74e5a⟩,
      ⟨0x43c289b15b926f7a4fc71a07326648795a8420, 0xc061b5925ee8c476fe03acc06c27151a5be59⟩,
      ⟨0x37a9136f3d90761249b2376365a30e007cfec7, 0xc2b97a0fdda9685ecb14ec337808a84834597⟩,
      ⟨0x2b6dd115ab801d0fc8179b2e247fc766f771fe, 0xc49b01c3ff1d4509efd2d347d52e7ae50b413⟩,
      ⟨0x1f182ff48e8a26b9c90df16b4c6e6788e1ca26, 0xc605284bb3b5d34a9c4cb49ca1444159e4098⟩,
      ⟨0x12afad5ee95acfca33ce53f30c77118978692e, 0xc6f711c0c9667e8709498671c2379ee9cda90⟩,
      ⟨0x63bd21ea32f0cbfc7021411911a387deb3bba, 0xc7702b3f71727c30a8870e67cecf869931ac3⟩]⟩

theorem gaussRule64_fits :
    IsRule 64 gaussRule64.node gaussRule64.weight (1 / 10 ^ 43) :=
  rule_fits (n := 63) (E := 13) (by decide +kernel) (by decide +kernel)

/-- The rule with 66 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule66 : Rule :=
  ⟨152, [⟨0xffd52738c8559ccfe2ff564296bfcacbffd00a, 0x6df25bf6eafb79d3933ae0925b2e63b9c3eb⟩,
      ⟨0xff1e590b2f7338ca04db64c90b368c89351f94, 0xffb26a8853a919bca4cffa7ccb7b4d1e2187⟩,
      ⟨0xfdd5e5260207624643ea3d19aec9c787023585, 0x19117c890816028f29211e2d76c5029a2bc73⟩,
      ⟨0xfbfc746f772e685095224342a36d80e8399959, 0x2219cd879f67231bbd03f538a0ac237fbdcd7⟩,
      ⟨0xf993130e06d669281b7ff41428fa8e65907437, 0x2b0eb33a16e5b3a00c6eaef4538d96102bc80⟩,
      ⟨0xf69b2120a5b5917f5574cb8f5f87910b3ff9f8, 0x33eb05010fe1dffa3b7bb408ab3002c92d56d⟩,
      ⟨0xf316509411f828a6ae34205b1ecba016cfcd1a, 0x3ca9b03d4f32f601854533350eb69594ba6a3⟩,
      ⟨0xef06a3e90427bb54289b8dfeb3d3bdda4d83b3, 0x4545b5253ca9c43b7cb02779314663e7b1659⟩,
      ⟨0xea6e6cfcbea076916c19cc7d4dde179554b0c9, 0x4dba284ff120afdf315e21fd38769da964016⟩,
      ⟨0xe5504baffa8424d3e891da1bf1c5f7e4636737, 0x56023525fdc50422cd12c80091ea3a4a085c7⟩,
      ⟨0xdfaf2c64d4d5e27acd0a9ebbd2b308c4cb4499, 0x5e192083d00bcff00456babf528f25a3f056e⟩,
      ⟨0xd98e46524f0c68600ce39045ff8ba6e547e8a7, 0x65fa4b61294cde4269e7fb6314dd8a1f117b2⟩,
      ⟨0xd2f119ad953562b9623164adcb278674321dba, 0x6da1356f985a03a0ee5d6e0cc3af274bd73e9⟩,
      ⟨0xcbdb6da9cd08d3d72c2ead145ca7ce5e711416, 0x75097faa3ba673ac3d08e5f997793103f319c⟩,
      ⟨0xc4514e4f73d3a48a4f419655539def6133c6b6, 0x7c2eeed3bd71d8052a86ff6d0efcbc8411fc1⟩,
      ⟨0xbc570a2c79088c199ce3e584732c164cfd728f, 0x830d6de07533432480634ddbf0d03499f631b⟩,
      ⟨0xb3f12fde60df2b948a46cb8d7d289910bf31a6, 0x89a1104b025451121d48c46241bdfbfff7049⟩,
      ⟨0xab248b77d360c8067ecd596791333daa195bd8, 0x8fe61451e8018adce4757fe0cc57c7b9c1209⟩,
      ⟨0xa1f623c312bde308586a699ce6fe93f2b16668, 0x95d8e51cd0b3deab06ef4f48399650b8faacc⟩,
      ⟨0x986b3762e8a3f2e106d67b62c7b97fd3057832, 0x9b761cc8366f66ec9a15cb55c131df19e793b⟩,
      ⟨0x8e8939d3ade12c19bf1b003d87f26c2556555e, 0xa0ba86563f8b4a6fc56532b35abf2146e5be7⟩,
      ⟨0x8455d04e221a1846cc02c8afd09d8daf5f6d59, 0xa5a31f83b1570bab55a8fa7a147534e1d57d7⟩,
      ⟨0x79d6ce8ddab6422de3039690aedd25730ed4af, 0xaa2d1a7feb13d3e0fb624092e11dfe81d6716⟩,
      ⟨0x6f12337d20786cd9b95adff624215760d4da58, 0xae55df86ecee6c5e11f628fb0eabf31ce18f7⟩,
      ⟨0x640e25c82270821df20f18ec42a89e9b50ca95, 0xb21b0e5c8024ce9ad1d4f0617c579bae2f146⟩,
      ⟨0x58d0f05973145844da8dba55766e3da6322e8f, 0xb57a7fa7a75e941b2ebb696277bece704c5a7⟩,
      ⟨0x4d60fec1d14a759b423d89a3af48928dc406a2, 0xb872462d9081102e5096062ca9e8fdb7ee689⟩,
      ⟨0x41c4d98d4b08c1615a5611eaf5eff5c937dcff, 0xbb00afeb53ed885ed17f63faf0ef8350a2b19⟩,
      ⟨0x36032287d1d27fdb7e418c7ddb0b1ae7cc7cf0, 0xbd24470de01c88c65a2fa766071eeae1f709f⟩,
      ⟨0x2a2290f362d7588d2dc18b0e60458b8015c65c, 0xbedbd2c783e4f60512ee307fb0522245ac416⟩,
      ⟨0x1e29edb1ecb3508508675b36e5d1720068c03c, 0xc02658029d6708f9e978eed17ec4752752875⟩,
      ⟨0x12200f6523d1089f7d424f01dda8044d8744f7, 0xc10319f10780b418f935a45627428c6cfbae2⟩,
      ⟨0x60bd6867c304911e0023fcc52bc047b75d120, 0xc1719a77f3d75f974bde1b38d663a62786c3f⟩]⟩

theorem gaussRule66_fits :
    IsRule 66 gaussRule66.node gaussRule66.weight (1 / 10 ^ 43) :=
  rule_fits (n := 65) (E := 15) (by decide +kernel) (by decide +kernel)

/-- The rule with 67 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule67 : Rule :=
  ⟨152, [⟨0xffd669c673ecbbe13d0b552f3b39689fda2632, 0x6ab6c2c60b8f8c23123a9cc1a16122b9507f⟩,
      ⟨0xff24fb00256937bb00045b48118bd8aa75f5b7, 0xf82f74ce57655addbccb77a06eec7b9b017b⟩,
      ⟨0xfde62b361be0a903a6190e18981221db89d38c, 0x185544ae9cd1cd6650609e0261d8386cc766d⟩,
      ⟨0xfc1a98fed6c669624e54ff156168013f9866df, 0x211a5f10705f15f098309830770bc24b97921⟩,
      ⟨0xf9c340edc343cfb9a09604038d99ba21faded7, 0x29cd2df3010fb1f9d1d1eb9923a01cc946fe6⟩,
      ⟨0xf6e16ec730d90363fb9767864cce410e55fab6, 0x3268d430b6055fe611e670a5fece7a58a365e⟩,
      ⟨0xf376bb71398ae4684b917dbf8eb564725c6856, 0x3ae88934fbfcbfd85ddb5fda0e971b6a50a6d⟩,
      ⟨0xef850bd10e025d2558cfee4c2be11cb8616f4a, 0x434795c09b951e38ded8e6daa0958f2f84355⟩,
      ⟨0xeb0e8fad182501cd887a94892ed7d2597535b3, 0x4b815540f61e5dcf079c7fdb96bc3a8e125a0⟩,
      ⟨0xe615c070f449cdd095e3d885c3712ab135ad4a, 0x53913807293ec04d1b771265a3c73ef4f3fef⟩,
      ⟨0xe09d5fcc0b268248dc6ff4249fd52c9ffd8d62, 0x5b72c5b06a894a9edeb0744eb6919e2d5829e⟩,
      ⟨0xdaa8762958699e40aa9a01efe84e77fdc10889, 0x63219f9482056d0328ac8696e4a3e822f0b28⟩,
      ⟨0xd43a51007a8a36f9d76d75f4de4bf90b2b754c, 0x6a99832cdbb8abd9dc5bc4921259d761edf88⟩,
      ⟨0xcd568100b360c989a071a10d37e5d029cc37cc, 0x71d64c6ec0ad8f1ac6bc815cb0982a602ce56⟩,
      ⟨0xc600d816bfcaff8ed8f67aa4f6149901cc0a9e, 0x78d3f815dda80f9a6924315eda8639367de2c⟩,
      ⟨0xbe3d674e9185ac7d827f434627c648e022adac, 0x7f8ea5dd2efb6cb53ad31fcd3ea10ef513208⟩,
      ⟨0xb6107c9211634da1eeab997559a69873f96741, 0x86029aa4cd72887e323d637c4b8e7bb810ba3⟩,
      ⟨0xad7ea0462696d88499c15dd1f13b1c94162d71, 0x8c2c42834914c18a0a6c4e91695c2ec6a3a2e⟩,
      ⟨0xa48c92c75409263eb2a4f86966c40710b8a6ab, 0x920832c15b1d04b47beb90a05855cd38713fe⟩,
      ⟨0x9b3f49c74f71776f16924ece4c93c6303f79b6, 0x97932bbeccab7d9b352d9274ef245b3386fe0⟩,
      ⟨0x919bed8d07886277ae3991c3beed43236d237f, 0x9cca1abf80749b55b46363a0a2668ca5582b7⟩,
      ⟨0x87a7d6189f4c6a004c71a380f623f8c376669b, 0xa1aa1b9f9d0cb7638bae06be70698c0412de8⟩,
      ⟨0x7d68882cf3fdc9fc3ae8b4b1dc8492fc487777, 0xa6307a6de4611178e8da1574c6d7d5f9b30cb⟩,
      ⟨0x72e3b24052367eb7317a87a67281c524189dce, 0xaa5ab4eb53e51ee846833eb52df5a4e95940d⟩,
      ⟨0x681f29560c5200d98f5a017aaa549f0e93a47d, 0xae267bef382a3551a78e93d4e2757f525700e⟩,
      ⟨0x5d20e5c2b1314eb615078982db67d044e11fac, 0xb191b4aeee16168caee9bd98efb40d120d071⟩,
      ⟨0x51eeffdcae4658f53f2674db2f6664b7cd6b8f, 0xb49a79e89bc2e94da3dadc0b005d4cc2acd16⟩,
      ⟨0x468fac9b32b043d747bcceb1df57f7fd772f3e, 0xb73f1cf03b411d3f6dcaa4963c16493a13e50⟩,
      ⟨0x3b093a25330ac20fd2aa119f625b2c3ce8ebf8, 0xb97e269e61f5d3fe832809165329578b7a4a4⟩,
      ⟨0x2f620c52766106f3a811027a4b83bd7f5d15e8, 0xbb5658204020872cfd8c48cd33cbd099ab397⟩,
      ⟨0x23a099209c73c5e4c02e3457aea45f5be14af0, 0xbcc6aba865293e8020728b073dde7484cf7ba⟩,
      ⟨0x17cb651e142d4714149dc6b52b3fdfdacdfd84, 0xbdce54ffe6ad5bae02165cb8258958c450282⟩,
      ⟨0xbe8ffccfeb32b340f4016403ddf095b59d350, 0xbe6cc1f799cade009d7425493388271944b03⟩, ⟨0x0,
      0x5f50cd5c8fefdc0d7290dcaa5224fa85cf081⟩]⟩

theorem gaussRule67_fits :
    IsRule 67 gaussRule67.node gaussRule67.weight (1 / 10 ^ 43) :=
  rule_fits (n := 66) (E := 13) (by decide +kernel) (by decide +kernel)

/-- The rule with 68 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule68 : Rule :=
  ⟨152, [⟨0xffd79e4ecd2bd48fe5c2778a37c26a3773c3ae, 0x679f21b106d8a8dc6c62d67c75134480af70⟩,
      ⟨0xff2b5331a7f5ce84df44865064dd2a931549fa, 0xf0fff942cf78a2d721cd9167b8d8b4274c91⟩,
      ⟨0xfdf5bc7b79c51bfa697950cc0779fc553347ab, 0x17a134121eefd00116e3922bda8f3e87de875⟩,
      ⟨0xfc376f3339094d3a8c846391ce5ffdbcd5a4f6, 0x2025f86bfdb341f814b6f3fb02ddc2353eed7⟩,
      ⟨0xf9f15975c7cecc4895f3ea81698aedf33f24a0, 0x28997c936a62511918b5d7ad34b7461a34bdc⟩,
      ⟨0xf724b41f864b6eafc91b8e94251cea7dd0e03b, 0x30f7298b46584b6e6cbfccff15dc062561f9c⟩,
      ⟨0xf3d300d6b1be5899cb14d00effa9a5fe790e7b, 0x393a7b99226aa0efff139a10fca0753e1447c⟩,
      ⟨0xeffe08fda24de22340cf5e43eb23fcbcbc39a3, 0x415efefc8dac3be9af096016567d1e52b21f6⟩,
      ⟨0xeba7dcac06551e7e5e99ff6dbfe14aa7866451, 0x496051180ddce38318cb89f8df26ed57daaca⟩,
      ⟨0xe6d2d18d12ce5a69ad9450b158df1a594fc14b, 0x513a227452e341dbe0fc6e1ab2d7badc83ace⟩,
      ⟨0xe181819b9a721f2aaae1ff0401eee94cd61a90, 0x58e838f4240678e70618f41399ab1f9389508⟩,
      ⟨0xdbb6c9ba927052499ac680aa2d96e875b47dc7, 0x6066720f4a6ade936a15d5d7419407234a586⟩,
      ⟨0xd575c82a0edc82866a1065c388af8fed4719e6, 0x67b0c507713c4bc55383ed7bb5a9729a87efb⟩,
      ⟨0xcec1dad94630157591b2a3f2a2dd4459a61f86, 0x6ec34511cf7099bf13250de0af367677756d6⟩,
      ⟨0xc79e9d9666787281fb1a5ab2343f7c3a303a11, 0x759a2372f0a7a60f719e8f74d02e0cb2847db⟩,
      ⟨0xc00fe81d2903b5bf9b68054dbf1319d50000af, 0x7c31b18adbf441f3a7834e535334e4c1dc8a8⟩,
      ⟨0xb819cc052a06d83d0355fb1fcfd00b13fc82f6, 0x828662d037dafa149ad397babf4ab8ec80688⟩,
      ⟨0xafc092911e298950a1c137f5b2185bfcc0f6a0, 0x8894ceb9391e1e4ec75ae25cf8d7ee6d4a737⟩,
      ⟨0xa708ba6012264b2857f220f7e12c306071a411, 0x8e59b29144715b266515a1dbaa65040549eae⟩,
      ⟨0x9df6f501f192400fcfc973d0cc3b95eed61548, 0x93d1f33a3d86afc26a8ead3c7087537b73e95⟩,
      ⟨0x94902470a1bedd86bad4f244f5017cc02c4cf1, 0x98fa9ed88ccffa38be02db9db8a2ff4caf10f⟩,
      ⟨0x8ad9586f0ca4bd1b8cb39fe7d870d5ecd00254, 0x9dd0ee68f2d7acc4da2264d94331f55e04006⟩,
      ⟨0x80d7cbcf85efcc81605315dec252da8d6c103c, 0xa252473f4d24f05db71c8e22ade8a3e84491c⟩,
      ⟨0x7690e1a3019dac36d5783f9a9ca8ef0680c171, 0xa67c3c6d7da95cf83378b33ac104eff817057⟩,
      ⟨0x6c0a2252a025cc2dee22fd3eacf298fc896377, 0xaa4c9011b2ebe0dfcfca901f0705faf6d8ded⟩,
      ⟨0x614938a51fd43ca63f931278a9e7e2881b7296, 0xadc1348b5c9c8d928c354d11a8a6ca346ee1e⟩,
      ⟨0x5653eeb1cdd7b7703c0e8d26fbc5cec529c7df, 0xb0d84d962600b591e04c3f1e8bfab7e075582⟩,
      ⟨0x4b302ac29b7c4e80d07a84daca4660de79a7b5, 0xb390314a5db793fd74545ecfbe25919b85c09⟩,
      ⟨0x3fe3ec270521aedddfc0da24f8d632e0fb8a2d, 0xb5e7690240b31539c04df91ff5489d8f51171⟩,
      ⟨0x347547f980a97d9604980f5838c465750587cd, 0xb7dcb223ace179abbcfd35459e66be8e01ddc⟩,
      ⟨0x28ea65d9305bd333d27bc23b4ce4478313707d, 0xb96efecdcee54ceeaeccf82d6fccb72f41a9b⟩,
      ⟨0x1d497c999d917dc2e77370624e280f4d4bf710, 0xba9d766a6d5297d850f05a90c9ab9e8da47d5⟩,
      ⟨0x1198ceea43d22aa5a0d412accf64117aae1d3b, 0xbb6776228332cffbfdf0943d7261baf5558c9⟩,
      ⟨0x5dea7f7b97d134e8be5936b1a1f1c9818a15a, 0xbbcc9135eb05023f9e075ddfd55ab39a0c6aa⟩]⟩

theorem gaussRule68_fits :
    IsRule 68 gaussRule68.node gaussRule68.weight (1 / 10 ^ 43) :=
  rule_fits (n := 67) (E := 12) (by decide +kernel) (by decide +kernel)

/-- The rule with 69 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule69 : Rule :=
  ⟨152, [⟨0xffd8c59edfbb2fc602de57fa85d29ed6ee670e, 0x64a96ac7974198a4a8f9afb193058e3e05e2⟩,
      ⟨0xff3165d5aee9efc286528ca9440d66e1f9002e, 0xea1f35103aa212d9ac9a5763db0bef1165e0⟩,
      ⟨0xfe04a344bc0a1f053cb261d6614f1b1a38992d, 0x16f4d3f7f7e62c168baf1156870ddb20841ea⟩,
      ⟨0xfc530a134236743b8d45fad5715619b60e5cb8, 0x1f3bf99569cbffb2ca88c9c568a2307017c71⟩,
      ⟨0xfa1d7aec1b08b30bc8048c3069592e9d305bba, 0x2772d78719068a974699648dc6596ab0e219c⟩,
      ⟨0xf7651d173f7db5a97ae8fe8dee2a40d9d7a55a, 0x2f9518186f151add760f2b38a0fe99d538191⟩,
      ⟨0xf42b5c9baf4a3b344a5d66a1cd94933c904c3c, 0x379e77a679bd1557615a8f2474423310b0f29⟩,
      ⟨0xf071e944b30870c82139206b6b14e137acf29f, 0x3f8ac14dc554ff139e6fa536ff25b572ed1f7⟩,
      ⟨0xec3ab5affb843fad88929a804b51ad8d3a50cd, 0x4755cfe9fd1a7ebc18a46a3d04926d12e600a⟩,
      ⟨0xe787f643841345ad70c33fa5b90e8cb23a1091, 0x4efb8fea42553aed70972fcd23ad144c9a077⟩,
      ⟨0xe25c200450dda77060502a1db0ecfbfc4e53c2, 0x56780155aaa526438f04ef16f8628a1d756f2⟩,
      ⟨0xdcb9e74c8cdba20361330b1fe1df8df45655b3, 0x5dc739d77387d6c62f5e7d9b04232111c49c6⟩,
      ⟨0xd6a43e6101e01cf88b6ab820740bbf5e119988, 0x64e566c65b67a61a7f3fb5a0f0342612798ac⟩,
      ⟨0xd01e53e664ff39ecf434f07ed3d28b9748b41f, 0x6bcecf2231d63bc4e4b4f7ce5773554d66b43⟩,
      ⟨0xc92b913729aa554a30b8055a985c8a97e82ab7, 0x727fd5851f10857cd16da30c719411cbd6122⟩,
      ⟨0xc1cf989aadb21d0b8e243d90d532e516146200, 0x78f4fa0704abff41b3186ba6538d267bf7ecc⟩,
      ⟨0xba0e435ea6f6b774b6ca952bb645f618f3b913, 0x7f2adc11b622eb84d98aec8dfddd7e4273fbd⟩,
      ⟨0xb1eb9fd3ce1c22772e8ef4f5ef0136775306c0, 0x851e3c24f3f3b8aeb6850d6a30fca01e0796f⟩,
      ⟨0xa96bef2ed2182fecacfa6ae951428089419344, 0x8acbfd892cc0d038ad6cfc0aff73bc637520a⟩,
      ⟨0xa093a34eafac302c372333c5042b849ba86808, 0x903127f0189950eebf79e34d5a319c5404528⟩,
      ⟨0x97675c69962c3f8141e7e5d15351bcca60f80c, 0x954ae9024fec3605cb724b2cfb3fbd8d95981⟩,
      ⟨0x8debe6a1907d57ebe8161cc4fe9f1956b802b7, 0x9a1695d90b9be58dc16144dc662337f9445a6⟩,
      ⟨0x8426378235ffe87e767b641fd6ef385cbd50ba, 0x9e91ac63471e8afb789d6ec2be48d94751344⟩,
      ⟨0x7a1b6b68b332e08c7f3fe0374d20687c28b34e, 0xa2b9d4b588fb865b2baf505fda5a27e4026a8⟩,
      ⟨0x6fd0c2d7853a368814a37cf7548e42b68886b3, 0xa68ce243a17a541fc169cd4dbd44063e70d86⟩,
      ⟨0x654b9fb74e1921a6b3f2027f019a278d65a7f5, 0xaa08d503bb12fb32e3da924add86218399da5⟩,
      ⟨0x5a9182863157afe60a837b5f1fae34c43911b2, 0xad2bda7a242cd953f50df20736f85b166347b⟩,
      ⟨0x4fa8077731f0ebcc985a3b9b2ba64acd7b63d2, 0xaff44ead45f8f3b3d84a65d22a4f977ec9d09⟩,
      ⟨0x4494e38312c6365a9c0198503d22646e3f301a, 0xb260bd0148b740c63a3456c9ce37a32b025d8⟩,
      ⟨0x395de16c4269cd66ce5e4b5ca800c1cc25c305, 0xb46fe0faf276fd001729c20babc104030ccae⟩,
      ⟨0x2e08deb761d9eecd4b72d4677ba4618bcf877c, 0xb620a6e95a5c0ad8b867b315849e280fb5ec2⟩,
      ⟨0x229bc899fbbc3d95f79fc3719e707c4c66082a, 0xb7722c7617a0db0e1d3ceaf845e21cfb9c5e8⟩,
      ⟨0x171c98e106caf8375d571eca06fc8d15cf30b2, 0xb863c11ba0e7225eedc1c79250678b8ae4301⟩,
      ⟨0xb9152d0d2708df79cb1b28e620ad777a920b7, 0xb8f4e6819deb1fca4e6ee99d7fb4241997a82⟩, ⟨0x0,
      0x5c92a85f7da74dd7d3fb157119f4eb5b151af⟩]⟩

theorem gaussRule69_fits :
    IsRule 69 gaussRule69.node gaussRule69.weight (1 / 10 ^ 43) :=
  rule_fits (n := 68) (E := 14) (by decide +kernel) (by decide +kernel)

/-- The rule with 70 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule70 : Rule :=
  ⟨152, [⟨0xffd9e07547e7ff8af2de155b37a8d2bc629c84, 0x61d3b51e1d02ae6201fb371c6d57ec20bc5c⟩,
      ⟨0xff3736d65f4a9aa4b132da553cf8e1475a7b80, 0xe388bb055b0410726c6e53f83d74c41dedda⟩,
      ⟨0xfe12e92732822d03f7974292ca123a8e795b63, 0x164fb5f5b7fa118759f397ad19585f56d595c⟩,
      ⟨0xfc6d7b50474742dfef95564f51f38c83aee400, 0x1e5bcdb0538b7d64c475ba7807099c59d3247⟩,
      ⟨0xfa47c17947b1aded9b94982723f59094130b75, 0x2658850edc3b850bb122049fda781bf950967⟩,
      ⟨0xf7a2d28d238e4bc046472f15a36170b17e8259, 0x2e41c32bd389e0d69895d3a7fbeea94267edd⟩,
      ⟨0xf4800671c221a1d21c56ac1e871f11c0aabc92, 0x3613801c8dac62b7db4806dd149fe550ba888⟩,
      ⟨0xf0e0f51e8ff469f9db289452a0e13e51401a32, 0x3dc9c198aea21fa9bf645259c334b7462631f⟩,
      ⟨0xecc775bd8a9c95a65e4575fb5a18c3a2a0bcd6, 0x45609bd4d1cc51b81abee3eb2eec4c231055e⟩,
      ⟨0xe8359db695c1de3610b91e7c617b1f1d39e5d6, 0x4cd4332c8c22cdf8f1b41713f6e212acc0df9⟩,
      ⟨0xe32dbf9e5937683b184ac9a0dda22b63ef0096, 0x5420bdfbf2d9236aab5b71e1571992e0142a9⟩,
      ⟨0xddb26a072a6950b41828bea8b9d197663056af, 0x5b4286816e6bdb34ab01a4902c067f18819a3⟩,
      ⟨0xd7c66633ee04632b58bef7805bbcfc6c8bd4a5, 0x6235ecbbbab0fe47fd2d01f5ea6224a906e4e⟩,
      ⟨0xd16cb6ad59c3d18e9db0b6cad26da7e8429574, 0x68f7683f5e32409614f6eeb8d64502e757b08⟩,
      ⟨0xcaa895ba337b15052271c54b0aa38f3515bf50, 0x6f838a013f5e654a5e572bb1f086a196a0b12⟩,
      ⟨0xc37d73bb4822e12ce922159c488afcae064965, 0x75d6fe14d8cae4076fbe1c32a5d18b709682c⟩,
      ⟨0xbbeef56bea6fc1b4abe250b85cb5bd139d58f7, 0x7bee8d5ce72f005f8472588d46ded85dbd7f6⟩,
      ⟨0xb400f207d9598947dc2cd701426df2899f4504, 0x81c71f2d95ad87319a5ed8c9c035304ba340b⟩,
      ⟨0xabb771577de8e81ef004f0761f89ac7a7caa62, 0x875dbadf442713c7d48078dcfae97dbd0a897⟩,
      ⟨0xa316a9a37d63ba2598d2c03aa0e2dc413c0865, 0x8caf895112a3354c3f30b827a76bd438c124b⟩,
      ⟨0x9a22fd90a9dcf6d9cb5809213efc6cf310479e, 0x91b9d65a68dde159e26777dca2eebad525d5c⟩,
      ⟨0x90e0f9e567666b1945da578b5f6884680663c5, 0x967a122abba055de265451e5d65a5bbe6ecde⟩,
      ⟨0x87555339a7b6f30367a633aab0f910a45057d2, 0x9aedd296dba186a2e506578e6f6ac80c9fc57⟩,
      ⟨0x7d84e392a90c625b3ca4c62f0e5a6f67b28872, 0x9f12d45323a3a22de0c0223a3659795acf26a⟩,
      ⟨0x7374a7ebaf64a3c32c465c6c068117415cbb84, 0xa2e6fc19e59424239ca90365b337c4c49a21e⟩,
      ⟨0x6929bdacf8db97724d019d764871f7080a2b3a, 0xa66857bd80b1bb57cbfecf46666bcdd927d24⟩,
      ⟨0x5ea960123707a55ed80c9e8fefb7c94a37a88a, 0xa9951f2595310ddcaf93b2558687b22b76654⟩,
      ⟨0x53f8e581df922ea586592e751b3c98e35645aa, 0xac6bb536d48a357897d92f78a6f1aab37b620⟩,
      ⟨0x491dbcd6adff5f2ee17a4534e759ad74369b89, 0xaeeaa8a4f883fe36c9feb8053444a432530d4⟩,
      ⟨0x3e1d6a9cb79ec17cf9ac241d3c54187801fdd9, 0xb110b4ae7634b532a01e8c654a854a9ad5e1a⟩,
      ⟨0x32fd864378f008c154652f0a2a0586226962ed, 0xb2dcc1c18d86a97859cde01418fc3798dce84⟩,
      ⟨0x27c3b7464962b549dd615ef0362aa40da05ee5, 0xb44de60a61539eb39fd87de670892f59c36f4⟩,
      ⟨0x1c75b24ca738c1c9b85c66c246fbaef0a0b2e7, 0xb56365e9cfd91b6a7bc39ea8a0b5a0424fbe0⟩,
      ⟨0x11193643d17a005073e2f9b8596753116826d3, 0xb61cb454cf1a259f5a82da02a2599d922aa84⟩,
      ⟨0x5b40973294d21d04311c803a2b6edcabd2589, 0xb679731c1cb3e644881f24358bd5dc6daf3a6⟩]⟩

theorem gaussRule70_fits :
    IsRule 70 gaussRule70.node gaussRule70.weight (1 / 10 ^ 43) :=
  rule_fits (n := 69) (E := 20) (by decide +kernel) (by decide +kernel)

/-- The rule with 71 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule71 : Rule :=
  ⟨152, [⟨0xffdaef8366786c784f34c2137b4c8edbe12905, 0x5f1c39b860f5e40ec55c7402ff5ce79723fd⟩,
      ⟨0xff3cc9d85ab1d085ce4f9d1fe23a03612115da, 0xdd386c76dbcb38bffa4a0d7d48da28c0fdc5⟩,
      ⟨0xfe20970e419665c150a374752538a70c691ada, 0x15b17341bd5906179dceb60611f6ac7e3872d⟩,
      ⟨0xfc86d36296033b0747624f7405fc9f4c3bb453, 0x1d84ea1d7d70db6d92429564f1f405b10a542⟩,
      ⟨0xfa7047551407eb60d94cf106d32d7b803ec856, 0x2549d81ede3b626942757bcd910bb665d5f23⟩,
      ⟨0xf7ddfa918600f36c5637575fba7372f52e78c9, 0x2cfc5d12de3939c54bbaa67680c578d873397⟩,
      ⟨0xf4d1323bad70e26fb85953a1e2d0dfebab37f0, 0x3498a8c202ae2b4fbc2d0061c269078bc8973⟩,
      ⟨0xf14b701592272534fdc57b4b37d0903f732211, 0x3c1af7942325424aa8bb88d97edd78d7ef64e⟩,
      ⟨0xed4e71b1b8d790922beb22e86b3322d9a83235, 0x437f9349fbd58e7e5f574defc66155625a34e⟩,
      ⟨0xe8dc2f91e922fe41350a9e0659c56b6df8f3fe, 0x4ac2d480e696a380f3791e1b382346fd6020e⟩,
      ⟨0xe3f6dc2be962caff8c32b99177fcc926a4fa6e, 0x51e1246568edd213165fac30f36cf487dce88⟩,
      ⟨0xdea0e2d2b24a0372391554506bdf23f6787f8b, 0x58d6fe6e89b5ef4c465c95d6ad4a8b7b87cf1⟩,
      ⟨0xd8dce683fbccf409adc7c83b1ea19ba9bbae4d, 0x5fa0f216385d097a1bf69c7ff1087ac10add2⟩,
      ⟨0xd2adc09a7b2c064460c3944970902da5d961b3, 0x663ba48a4420e34593c4e99400f1271295003⟩,
      ⟨0xcc167f655c89598ae2fef926024dca0c7edad7, 0x6ca3d253ac9d897dc4363dabe841dce724700⟩,
      ⟨0xc51a64a59e3207b3c64a8fdb4b068503a00ea9, 0x72d650f2e8fa07940c46fd57ab97cbd6d734d⟩,
      ⟨0xbdbce3f206de64d761e941f23a6d8b522c7bcc, 0x78d010701947d084151aa374d68f193f51cf6⟩,
      ⟨0xb601a1027f8e6747e0ea25cbec13f56999c190, 0x7e8e1cde3db45c3857a41e530ddab20102e43⟩,
      ⟨0xadec6de3a73081fab48b1ea395b477327b4f67, 0x840d9fd0a4eaa5941f0a12c54afe8415c1c49⟩,
      ⟨0xa581491382b424c2f7c6a9a1a13ad99cab768b, 0x894be1c1d11d3fb0ffef7f39bcebe6978b0ca⟩,
      ⟨0x9cc45b8837d82e6945e2eee6224d9fbffc906d, 0x8e464b6b1e051badd32c4a2791d4eecfe9aa7⟩,
      ⟨0x93b9f6a1cc14455e61a442ed4d7f719783fc8a, 0x92fa670c7b8f971aaf4ff7d7e48e877c81fd5⟩,
      ⟨0x8a669207eb78dcb365c7760ccb5dc3f0f2d92a, 0x9765e1a399daf89e4c3aa6d85b5fcd81286ff⟩,
      ⟨0x80cec974c551a7b52bbad864481a135203e0cf, 0x9b868c11ebe1f411938506a73cc7fbf7e620c⟩,
      ⟨0x76f75a6e15b9df067a650565bb5055144396cc, 0x9f5a5c30ef066355bf7a1f4d218b1165eb26f⟩,
      ⟨0x6ce521ed7c2749b9d3b1c95351522e0ee19fac, 0xa2df6dd42ea07678acb1c76343cef6141e0ff⟩,
      ⟨0x629d19f94735c4447f87dd65e4539f8abe612a, 0xa61403b883dc9d322fdd82432c1806e088a77⟩,
      ⟨0x5824572ee5addbe1ca5d0d9427c1e9b64ab782, 0xa8f688601b8afd1d062aae829d1f54677f77f⟩,
      ⟨0x4d80064033daca6686eaa97b353f94b5c4cbb2, 0xab858edad50f6d27d202cb2629012751473aa⟩,
      ⟨0x42b56964e2c3819efc7cce217176afbb399aa3, 0xadbfd37a975e9e8cb3b1227042befb60ebc07⟩,
      ⟨0x37c9d5c13cbc86044baa596df2f289341b4a16, 0xafa43c7342e11d3dbbf2cc5aedd384df8a822⟩,
      ⟨0x2cc2b0c3900a508a59ba657a575c7b0ac062bc, 0xb131da65f12b34b711a66e70ae570ebf28a82⟩,
      ⟨0x21a56d798ceb4b09966e8f849351062e009000, 0xb267e8d73db526e493e7ffeed7190a04c843b⟩,
      ⟨0x167789dee85affa27e7c3b6125c718e3efc689, 0xb345ce905d1cd262a592e37de8693d36d0036⟩,
      ⟨0xb3e8c269833d3535488902ea5d07279343557, 0xb3cb1dead2f4022edf15b364f4135df2f946e⟩, ⟨0x0,
      0x59fbca83505812fdc51017e39a79923fda9f2⟩]⟩

theorem gaussRule71_fits :
    IsRule 71 gaussRule71.node gaussRule71.weight (1 / 10 ^ 43) :=
  rule_fits (n := 70) (E := 12) (by decide +kernel) (by decide +kernel)

/-- The rule with 72 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule72 : Rule :=
  ⟨152, [⟨0xffdbf36e76fe53510f8bb3728ef7e834ee7480, 0x5c8150bff861aacd06da6e1246be421ca69f⟩,
      ⟨0xff422240740562e3a110929ad01915b74a9df5, 0xd72a72cf35a9c0260fc8b9ceb16a713bfcae⟩,
      ⟨0xfe2db5494ec723f5849636fedab93ccad7cdda, 0x1519ac13a67996f73fa636538a6f3f002a3bf⟩,
      ⟨0xfc9f21a30b3ccded0a422479a41835f32132c3, 0x1cb6cda5bc36ca122e4a8ef8ab29f30ca3c2a⟩,
      ⟨0xfa9724eefa91a946d57f497b598fe304691263, 0x24462f5829419ba678f7c54a10244a9b2ee8c⟩,
      ⟨0xf816b8a090fc59f73bc8078b0ac7e41b16d6b9, 0x2bc425e1fd943f8a465e77b165343a8fd6fc9⟩,
      ⟨0xf51f105c183783f300412ffa9a5f32981d94e4, 0x332d150ba690b7b8469d45207e73e7c990d48⟩,
      ⟨0xf1b1992b5ead02489d96c4ac9cfe0004e11488, 0x3a7d6c515703013818213e9c6dba7b1a43ca7⟩,
      ⟨0xedcff8bf869b16b57f64ee2241b6da4abb3e79, 0x41b1a77efaddb905bfad5302589bd2480116d⟩,
      ⟨0xe97c0ca171bebccba2ab7d2c039764cbb72751, 0x48c65011456a36e9bdcc2ed99f8006441d9f0⟩,
      ⟨0xe4b7e94a55b5f2c27a882e71c7cc0597c22da1, 0x4fb7fec4db9041c72ab19aa6234303fb56c7a⟩,
      ⟨0xdf85d922fc208999e71cc985a2559b721d77ae, 0x56835d2ea8fb3956704b33e158f65f745a0e7⟩,
      ⟨0xd9e85b698630d000a41449a3776d4d162f7024, 0x5d2527520d31dadd376688d2d507a6c7422ca⟩,
      ⟨0xd3e222fdfd7f363d3e3a67309304a900e2af0b, 0x639a2d308f26df13245183b8b5270279609e3⟩,
      ⟨0xcd7615162c17d311357bc7e5fc81fc68d3e5dc, 0x69df5451001ff0ca6bfa12b79e934535fcbc0⟩,
      ⟨0xc6a747d94fbb88bce9a111bbf3733cc933b323, 0x6ff1993cc471381d65aa4f35e2769343143fc⟩,
      ⟨0xbf7900e44defd45a3cb6e3c3551f7ff42193ea, 0x75ce10f24be3afb47e97664790413f9ffbf36⟩,
      ⟨0xb7eeb3b71c84b909e557f8d343ba1a6de4d01e, 0x7b71ea4be9f146e2a4fcbbed212239096bcde⟩,
      ⟨0xb00c000c1e82f44305da8162797f2b46e960d2, 0x80da6f5a5280c387fcbd39788f78293d83b90⟩,
      ⟨0xa7d4b01a40bb8427d31551cf5172dfa3880042, 0x860506b20cd3a33fa2037a15a0b4f22f8f2dc⟩,
      ⟨0x9f4cb6c2abc5340f224136bcc4035f1b5ebe10, 0x8aef34ab38273a3366c9cb08d432c87c734aa⟩,
      ⟨0x96782daaeb384db86268b45580e677106fd99c, 0x8f969c9305f5f95b8181f95c343668715f333⟩,
      ⟨0x8d5b5344737a6877079e250a2d5ad49c6e075b, 0x93f901ce55a3874d7ceb32266e8aad6048de2⟩,
      ⟨0x83fa88c27871f3a0ebd5e78ef20159c52ed550, 0x981448ece512aec455d0c6712275af52650fd⟩,
      ⟨0x7a5a4fff10036bd05ac2cfddbf3c7db620480c, 0x9be678ac915f7532c286e856e999f8a578c9e⟩,
      ⟨0x707f4950a347eab4b5043d1a8da00a1eaf4358, 0x9f6dbaec2ad13286cb48f3544568bcc600cc9⟩,
      ⟨0x666e3150b8fbaac6a71acfeca56c48fea364f9, 0xa2a85d8d671ae942fec404469031fc76a147e⟩,
      ⟨0x5c2bde952ab07644e0a2c45e4cd005292330c4, 0xa594d345852f7c890f252692416f1522a18f2⟩,
      ⟨0x51bd3f5cdcd8f3eaa6dbe77b9e1866cf3cde3f, 0xa831b45c3e4c49062b65a4f4c2a1884bdf24a⟩,
      ⟨0x4727573117c38ca18d028be400c9841e5284f4, 0xaa7dbf58a865aca9f2bb5cee2960385a03bb8⟩,
      ⟨0x3c6f3c7ca5138d5188ab8d2cbeab7f31998dae, 0xac77d99bb6d3a18c24f629ab525fa9e6a14c5⟩,
      ⟨0x319a1619da32af0aafd807df36419010fb5b9a, 0xae1f0fe80ef57c1581a93223611ec65a0a83c⟩,
      ⟨0x26ad18d8bc920dce20b76db5bed0df90be012e, 0xaf7296d6ef7f6ef40cdcb04a0ea568a6ebab9⟩,
      ⟨0x1bad84fe705dc01e97100f04173b4424774ca8, 0xb071cb39f23ebc9848a53db6686e6625d24e5⟩,
      ⟨0x10a0a3bf257fecfdb293e0d8fb1da335817972, 0xb11c3269795651bbe1265755eac1ad9753cd7⟩,
      ⟨0x58bc4b3b975e42ffb7eb78965b0376f1a6daf, 0xb1717a7fa240a121e83f4c555cdc06f2f1fd5⟩]⟩

theorem gaussRule72_fits :
    IsRule 72 gaussRule72.node gaussRule72.weight (1 / 10 ^ 43) :=
  rule_fits (n := 71) (E := 16) (by decide +kernel) (by decide +kernel)

/-- The rule with 76 nodes: half of the nodes and weights, in units of `2 ^ (-152)`. -/
def gaussRule76 : Rule :=
  ⟨152, [⟨0xffdf9f305f772d1befaed4b4bdea227e44c755, 0x5316039b462420bf58972032214f48672539⟩,
      ⟨0xff5576197fc18530b305ebbc4ea45b5b46a75b, 0xc145bcbd09d7aa6579d13dc633b49c0d48e3⟩,
      ⟨0xfe5d24ffddc23fa57b676ac7f2f3fdf7885348, 0x12f4bde73d241f430946143449883f5ce5c1b⟩,
      ⟨0xfcf708eee78025a2975e8d44210a27dfdb3870, 0x19cd2b63a45be26d32aa8a4c57b193d85c5c7⟩,
      ⟨0xfb23bac0d211a646be38e432a6a86a44cedc1c, 0x209a814988c6d9fa9ad9b06080da9b52d085a⟩,
      ⟨0xf8e403c4b5d823aaa04d4eb1d60a6ad1b016e6, 0x2759c7b90bf5eff48840348e2dd00a910ec6b⟩,
      ⟨0xf638dc5c8dd5b752905224050928021031a3fe, 0x2e0812e7941a375d66b9387b2b7b05639c174⟩,
      ⟨0xf3236b603173a789b95c6f554fcba793622516, 0x34a27fcde8f3cadbd7fdf94a8c83347bcce98⟩,
      ⟨0xefa50590cf6f8e93f9378f0f0faa0587c42d25, 0x3b2634696d3025a3188b1ee0e9b75bc511c4c⟩,
      ⟨0xebbf2d016d4158dfcb393ef46e64105954c3e9, 0x419060afc59992b2bef4145b9c9ac803f38e3⟩,
      ⟨0xe773906e876ab3ff968470cb68e218af4e9622, 0x47de3fad83456fb722e22cc7e0eef5e5a43d8⟩,
      ⟨0xe2c40a83616270999b2ecafdd92b115aa1384e, 0x4e0d18aed47578bb3a9e75fd5a4b3d9045f41⟩,
      ⟨0xddb2a10cc2b3b31b325b2052cd517428f356f2, 0x541a406841259c1c340d4627381dea13afe4c⟩,
      ⟨0xd8418419426a0f5ba415df94af37c4b33643fb, 0x5a031a1bc1d2acfa9118e6638b13694478152⟩,
      ⟨0xd2730d076a33d10aafeff20a9c5f5abb2f49b7, 0x5fc518b87df3ed95428088e4806c5d4a6b0e8⟩,
      ⟨0xcc49bd820f29f26952a1de09512d4a6f70afc3, 0x655dbff436e1498bf31feb0a6f6fc15f6ee04⟩,
      ⟨0xc5c83e6b4b4451597be1c7403218c7b0be24ac, 0x6acaa55dad2ff347734e4725006ce5a09db3b⟩,
      ⟨0xbef15eb68c79c7f26fb0d7b3a58ec24aad9bbf, 0x700971676f56b3230cbf062eb548264d1977a⟩,
      ⟨0xb7c81232370c2f72ef21a6b64535eeab79bd8b, 0x7517e06a91143defc3f736099cedc047756d7⟩,
      ⟨0xb04f704160340d349d6903cd7c8247283fe0d4, 0x79f3c3a0d4ee27683edbf11a719d27f513670⟩,
      ⟨0xa88ab2862d90b4c6bf555ba680bc4c3de76b6c, 0x7e9b0215d7fe571632a1f1c1c32f9fa5eb956⟩,
      ⟨0xa07d337d6c90dafa56ccedaba789b250539cae, 0x830b998ed5ce845e690a411aea7a79d9b6f26⟩,
      ⟨0x982a6d0bfb837db8d80e3c8ffd7162d1a26080, 0x87439f689ef5ffe535e6084d32e02d81987e1⟩,
      ⟨0x8f95f6fea42fbdf519ecbc4ee71380dc18e4c5, 0x8b41416b61e96ff72dee50814da89b694b1f6⟩,
      ⟨0x86c3857d0db5dab14e90605d548f69a5caf2c8, 0x8f02c693ea1ad873acbc11c3d95a6d00e550c⟩,
      ⟨0x7db6e7707113eabae41ef1b985e56021aaffe7, 0x92868fd1fe407c83fc002e3c5123210387a91⟩,
      ⟨0x747404dec0f544642f30bb1b61e8d33c65df28, 0x95cb18bb8b65ca9d479c3f6c5d8d5180371cd⟩,
      ⟨0x6afedd3afa724258a9fc4b9bdf933c57694ad1, 0x98cef8344f4fa1bc882529c0eac1b3795efbb⟩,
      ⟨0x615b85ab5915987e1016da29c95f38ad86d1e5, 0x9b90e109b9bec56ea0bf87b5c20ed53c3325d⟩,
      ⟨0x578e27462cdafa0059c9296e71b6d82cd799d4, 0x9e0fa282c13872fd3546f00abeaaf3f7112b8⟩,
      ⟨0x4d9afd4614e6b65424d9a4e36c987aa2a7520f, 0xa04a28e36d34eb2b33efaae12c6db5e0d31e3⟩,
      ⟨0x43865336656d8c970bc9809b8bbbe88975d531, 0xa23f7de3dce4ffb084de2454520339f8dbc0f⟩,
      ⟨0x3954831882a5bb6a5423a46e45ca4d53dcd496, 0xa3eec91a972883346d5e5bf013c9eecfe18aa⟩,
      ⟨0x2f09f382fda4ddc947564247451e47095b910d, 0xa5575059f5cddb78c5b7f1117beeaec11144f⟩,
      ⟨0x24ab15bb42c02b7eec730a99e1914fde14bfc9, 0xa678780083c4bded061702c3d59293f4c796b⟩,
      ⟨0x1a3c63caab5d114e607afadf67c7798182a929, 0xa751c33c2b910a1e56c335987e28df64ffd15⟩,
      ⟨0xfc25e8fc71dca1c7afba437e4c5341e836a1c, 0xa7e2d44018fc6b75d5e2baf464ae9b7979e7e⟩,
      ⟨0x5418bccb1f7d5e3e50624842fa4cff667f0dc, 0xa82b6c6d36c38699f5cb1dd751a6767b4cbee⟩]⟩

theorem gaussRule76_fits :
    IsRule 76 gaussRule76.node gaussRule76.weight (1 / 10 ^ 43) :=
  rule_fits (n := 75) (E := 13) (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
