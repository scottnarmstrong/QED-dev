/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDigits
public import QED.FourLoop.SetTwoB.TwinStartFarEndEnd
public import QED.FourLoop.SetTwoB.TwinStartNearEndEnd

/-!
# The start values at `s = 4 / 3`

The fifty-four functions at `s = 4 / 3`, that is `u = 1 / 3`, as rational numbers with error bounds.

* `startNumbers`, `startErrors`: the values and the errors, multiplied by `2 ^ 400`, in the order of
  the data of the panels in `u`.
* `start_number`: the statement about the functions, from the two end points and the seven panels
  of the integration in `t`.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start
open Value (listValue listError)
open QED.Quadrature.RegularEnd.Check (nth)

/-- The values of the functions at `s = 4 / 3`, multiplied by `2 ^ 400`. -/
def startNumbers : List ℤ := [

    0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1193ea7aad030a976a4198d55053b7cb5be1442d9b7e08df03d97eeea5149358caa9782d20cc698505071f733039a8ed5625c,
    -0x49a58844d36e49e0efadd9db02aa70a8c3d243732d50de6ad6823fccc60cbecb24d9696ecf10c0e05ab8aec39259a74c7801,
    -0x1ac89b834770d3d388375410b0a905e0745b8c9c012824ac5ea9c6e83dd62b322f44a55afaae81a1105e354ba284ddd6e525f,
    -0x1e5a9a7c3ac418090cf257ef10a03a29d0d1eb43424300c775b8da27942227a6995dcfead27c555bb36e68ac8f8dbc1dc3c5b,
    0x0,
    0x4901403cb74c7d5848f9e65fb6f15b39babe3c15c51f1a8ab5db10f7820408671ee6cdfcb822cf0706e0c13abb88b39b9f384,
    0x10514e1badeb6f2c21c5296ca7be9b20be43b2206eaba064fd9f5659aa42713b6b1ec38ef5f833fb43076680b55867add8bd8,
    -0x1da885689f4587b762f1d5d6ba0422c00530d8e857273aa55ccaac3f532c6a1596aa7296222ebc52711a74ed144e891d89ff8,
    -0x2694ee51cd1bd0c6da5fe4745dc978ae5aced437e130e8549b4f20535638c87bcaee125f98a61ee0b856fe9d3fc58968d4b3a,
    -0xcda1afdcccc467c2e65a05d3e2f34f1f2e4e94c1c6ca26bcb5543b57a69fda600380f7aefd2abbe8b7cdd4f88e070d40766c,
    0x60ac5a16786698a10739ac600a38e37e65e629d7f857662ea39a7fef1b942a55acc331d34e5530d9160795ae15114f5a816df,
    0x50086db122d2839d43fc55e99104f24941238b03b4edc80834a1f2c2cf58d62b2aba6df694df109f0298b0e9a0df040c2c947,
    0x8d200345d7bcf57cdc93d93c54ba378e7f74b464220b2e9d6e4865d01016f73935f0dbcad0c2c705652fea2c5b1ad53e3637,
    0x45d301b332249dd40d410c25a37b5f0ebc614f44c477b1358b3313bf57ffd1e623d2f1985d936f46717f4c52756ae0589c91,
    0x3d6d21164b93b7ca3b7ed0000d89563d01417369ea225675d814ec89b997b0134da7e45c9d82775e1d66c418338dd4fb945a,
    0x64e280b1421d97ab37e7f7bd63b54f3853b173d5d9893f7740da4be379f04652402d374ba5f645218c96af8c0a5be68f218c,
    0xe327c8cf578776ee4a576253a6a1a8a6221d1cb7b81b99d76f8c64c3ab6c535e418418b38294ef919c69ce7e93f1b31523f,
    0xbf155be35f02c2e7c4938ff56a4929587cdb06ceb7907ae6ab23ff809c9111b3b3bd5081da8009806bf1bbb0f2d704ace3f,
    -0x132e803c854e58df74a5537d4d83782ce59e55ea045fd95bc23dd25c5e794233380983bfd3542264d01737969ff6cfcb07a2,
    -0x1c07e7cf5f829eda0df76a3e607d04ff61dfb0d0187241c895202e57c5591e7dea6b0a958dc9c595069c06bc87da9c449dcbb,
    -0x1f66e250e867d938ad79676e95b9eaff4df83f437e0b737f574199d851531c97f56728980973fa4006e36f0db71420d1b955a,
    0x2295c5f8fa2f62e7860660dbab057d1b8e876d239394014ce9e0820cfef4b3969fda5f15bf94690493600aac6ca15b3b7add,
    0x428edb19cae6823a0e71d52c4c18a7f85710d93b3e00b8df9799da4929dd90d8c1b8025000f415bd409a2c5168328d872840,
    0x1d91f5cade60634f02e545891e5f33593214fdab36ba57ddc65115739de37f1ebdc868a23cacac8f14c05fae834be7834125,
    0x3243c32a650e03232ba13fefdc62ead5a20ab90dc3d80929d2803a918087369bd7d48aa6b95b36853e07458c0e2591da1aa5,
    0x1b368e3bfed26f93063d151a1122926a02c0b6251054ee58789f52bcb10d3cc308fbd6424462ccbbecfe17b58c46cae01ba06,
    -0x167e310e42dc7140a5239faac418aa461ce16cb6dbc9ed5c95559491b6eafc305b289e09b66e3dc74056f1e1ba3eb96b6cbb4,
    -0x2c365ed03154fce273b24efecde298feda20460d4294683fb77bbd180f9f9778d2b9067d071440712c45cee7a348871977bd7,
    -0x1ffc0516b4af6e6bce42a05bc0b8a3dc7d0b180bf8c199adf710c7e0b3c71a123bd126318582fc686a3d9a882970c5fc982fb,
    0x347594631e6f3848fbc2ed1615f5f5dff644a1c23402c72bb07cf1ad04cf37122f5a943dfb94af3b41f24b806590fd86408cd,
    0x9d66b255a7654ca95d6affcffa7351a62ad36ccc24495f6b7f672813ef370f20d72f94fe22f63ac7666f670384e383320b64,
    0x111a6cb4b337614ce04b2008f55bb82d45c63d350bb16d7e69f602462064221ebaab895c864de149b8fb980082c40bde03f5f,
    0x5341a49714dc77173f674f74bd011c4ef3ba08065569b39c2eb6327eacfb219002df131dd775fce1f4f9e49a6c01616629202,
    0x39dc91ea8edb26b481d95ad268db352b36ae9841eab03d172d6d44d618ab523c811f350771f82cf2170bf18a161a97a4e24fa,
    0xc38fb5f623f10489671308caa319cf0aba9e8f9d88ee8f258aa50e7c8a2a7d99878b455e51d48ff2096febad56c9bcab6335,
    0x3d04758a24cc6afc1f9e1407e8bcca15d5399718df101438fc003624799e9928cefc04acf2535e248795c0cb7e3aedef68b3,
    -0x107b8297578fda4fa026554180fdab7939ccf0ce04f76f4cee7a4fd1c3c3504debdb5f4383617cc0e71e052c12e0cadd37107,
    0x11066b0773fcc9b999841dc864ca9b03e32afc9af00abbc23a4e7e3665366c20a5c0012da921ce2a6fdac1c32718a3670be20,
    0xd2257ca9080e1a51f436adda91c0a73b98be4bacba98f9503482ab71dc2bd77e941f56055d5f5f202adaa1d99c0af2b756f,
    0x8d966e6992f58075a7b2743f4214d5e8cddf13754ef899205bd3873fb46cfd5550183ed850fd7714f59a589a81979867304e,
    0x88f999fcdca6ad28184d94d53e871aa5e30f9d829158d95ecca573e54adea473e66988002c9ab47fbcd70168724e96bda88e,
    0x39430c935c6b81809e028ac85c495f1de0343e97237828d133e8be014ea3bcfce4ae3c4f7c12a1057b4b4a3876fd9e829448,
    0xab5796ab194cf2b8dfe5de5321d58fb98b9135de4f5fdf9ed61f7bba81b8156a0dff24d514e2627ca5aa7f6b54d66abc406a,
    0x2ba029f91444207c6bc308f2883e52e612cac2163a0897cd6558720b480611730a5e3e460cea6ba50d9e65404aa1989693bd,
    0x2ba029f91444207c6bc308f2883e52e612cac2163a0897cd6558720b480611730a5e3e460cea6ba50d9e65404aa1989693bd,
    0x147b35067e76dcde7aa17fa6b6dfcb5c5c502a1ccf4e3439a3196a6e34de2aac718cc6f2f99b6d48e9a458394c57ea0f4b71,
    0x96258e5da3afc18f6cbb93c376bae645fc63658dafbca5c845c668ccc3c5b07bef174cc6a981c507e3e5d7770ee45474e1,
    0x3ee89c8bbe6e3b06ef1861f80e8be52626095171fe304ab8cc5398de082df087c86778636fce159979c14aa9cea32c527fd0,
    0xbc3d13d0c300fe733548346961b8b5df7e4abdb871def07295e3988b0c335ce5fb8c00b14638e5fcf0b1ad4c1d80f523aa49,
    0x2fed7b6f28c978cb8984cef30ade5baa214118b8ccf498ac654b9fc52781ce51073f5fb01f7a2d4c6d7dd2b3174b3a84f02e,
    0x2fed7b6f28c978cb8984cef30ade5baa214118b8ccf498ac654b9fc52781ce51073f5fb01f7a2d4c6d7dd2b3174b3a84f02e,
    0x1680407502738bc74365c37fa2c2323fb5e623ccf1347e6752e040d0e97c53f3ab754d45a68f0ac63b06034749abb092e29f,
    0xa4f3f8b3f2443e18d0294e00a69b48632fd80a5a0c059e82e12c36825306d8bb501c0ef59a25482fb3c68b53b0f6d64367]

/-- The bounds of the errors, multiplied by `2 ^ 400`. -/
def startErrors : List ℕ := [
    0, 2 ^ 20, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64,
    2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64,
    2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64,
    2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64,
    2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- The bound of the errors at `t = 32`, relative to the weights of the first panel, multiplied by
`2 ^ 432`. -/
def enterBound : ℚ := 6

/-! ### The inequalities between rational numbers -/

theorem number_enter : ∀ i : Fin 16, |startQ FarData.startData i - endQ 440 432 Panel0.sol 1 i| +
    FarData.data.vn i * startErr FarData.data FarData.startData FarData.size FarData.coordError ≤
      Panel0.wt.getD i 0 * (enterBound / 2 ^ 432) := by decide +kernel

theorem number_enter' : ∀ k : Fin 40, |endQ 440 432 Panel0.sol 1 (16 + k)| ≤
    Panel0.wt.getD (16 + k) 0 * (enterBound / 2 ^ 432) := by decide +kernel

theorem number_leave : ∀ i : Fin 16,
    |endQ 440 432 Panel6.sol (-1) i - startQ NearData.startData i| +
      Panel6.wt.getD i 0 * passErr enterBound ≤
        (nth 0 NearData.startData.del i : ℕ) / 2 ^ NearData.startData.P := by decide +kernel

/-- The approximate values of the functions at equal squares. -/
def edges : Fin 7 → ℚ := edgeQ Log.sharp NearData.data NearData.leadData NearData.startData
/-- Their errors. -/
def edgeErrors : Fin 7 → ℚ := edgeE Log.sharp NearData.data NearData.leadData NearData.startData

theorem number_forty : ∀ k : Fin 40, NearData.error k + 2 * residueE Log.sharp edges edgeErrors k +
    Log.sharp.errThree * |residueQ Log.sharp edges k| +
      Panel6.wt.getD (16 + k) 0 * passErr enterBound + FarData.error k + tailErr Log.sharp k +
        |resultQ NearData.startData (NearData.result k) -
          residueQ Log.sharp edges k * Log.sharp.three +
            -endQ 440 432 Panel6.sol (-1) (16 + k) +
              resultQ FarData.startData (FarData.result k) - tailQ Log.sharp k -
                listValue 400 startNumbers (Fin.castAdd 14 k)| ≤
                  listError 400 startErrors (Fin.castAdd 14 k) := by decide +kernel

theorem number_edges : ∀ j : Fin 14, rimE Log.sharp edges edgeErrors j +
    |rimQ Log.sharp edges j - listValue 400 startNumbers (Fin.natAdd 40 j)| ≤
      listError 400 startErrors (Fin.natAdd 40 j) := by decide +kernel

/-- **The start values.** The fifty-four functions at `s = 4 / 3` have the values `startNumbers` up
to the errors `startErrors`, both divided by `2 ^ 400`. -/
theorem start_number : Sys.StartStatement (fun k => (listValue 400 startNumbers k : ℝ))
    fun k => (listError 400 startErrors k : ℝ) :=
  start_values Log.sharp_near FarData.far NearData.near (by decide +kernel) number_enter
    number_enter' number_leave number_forty number_edges

end QED.ChainPilot.Twin.Space.Start
end
