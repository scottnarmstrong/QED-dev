/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hSharpDefs
public import QED.ThreeLoopE.SetEThmRDec
public import QED.ThreeLoopE.SetEThmREx

/-!
# Source of the certificate of f3h for Theorem R

The numerators are expressions in the tables of `SetEF3hSharpDefs`. The packed numbers are made by
`plans/m3/lean/f3h/enc.py`; `SetEThmRDec` rebuilds the certificate from them.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3h.R

open QED.Algebra.IBPCert ThmR ThmR.Ex

/-! ### Numerators

The variables are `w₁ / 2, x₁, w₂ / 2, x₂, r / 2, y, δ₁, δ₂`, and `9` is `d`. -/

/-- `(a + s) (a + s + 2) ⋯` with `m` factors. -/
def xRis (a : Ex) (s : ℤ) : ℕ → Ex
  | 0 => c 1
  | m + 1 => xRis a s m * (a + c (s + 2 * m))

/-- `fhGauss`. -/
def xGauss (m l : ℕ) : Ex :=
  if l % 2 = 0 then c ((-1) ^ (l / 2)) * pw (v 4) (m + l / 2) * xRis (c 1) 0 (l / 2) *
    xRis (v 9) (2 * (l / 2 : ℕ)) m else c 0

/-- `fhMomA`. -/
def xMomA : ℕ → ℕ → ℕ → ℕ → Ex
  | 0, 0, m, l => xGauss m l
  | 0, j + 1, m, l => xMomA 0 j (m + 1) l + (c 2 - c 2 * v 5) * xMomA 0 j m (l + 1) +
      (c 2 * v 5 - v 5 * v 5) * xMomA 0 j m l
  | i + 1, j, m, l => xMomA i j (m + 1) l - c 2 * v 5 * xMomA i j m (l + 1) -
      v 5 * v 5 * xMomA i j m l

/-- `fhMom`. -/
def xMom (i j : ℕ) : Ex := xMomA i j 0 0

/-- Twice `fhMomC`. -/
def xMomC (δ : Ex) (i j : ℕ) : Ex :=
  (if 2 * i + j ≤ 2 then c 2 * xMom i j else c 0) -
    (if 2 * i + j ≤ 1 then c 2 * δ * xMom i (j + 1) else c 0) +
    if 2 * i + j = 0 then δ * δ * xMom i (j + 2) else c 0

/-- The variables of the blocks, exchanged for `s`. -/
def bv (s : Bool) (i : ℕ) : Ex := v (if s then (i + 2) % 4 else i)

/-- A polynomial in `d`. -/
def xPoly : QED.Algebra.IBPCert.Poly → Ex
  | [] => c 0
  | a :: p => c a + v 9 * xPoly p

/-- `fhEv`. -/
def xEv (s : Bool) (M : ℕ → ℕ → Ex) : LinComb → Ex
  | [] => c 0
  | t :: T => (match t.1 with
    | [a, k, b, l, i, j] => c (2 ^ (a.toNat + b.toNat)) * pw (bv s 0) a.toNat *
        pw (bv s 1) k.toNat * pw (bv s 2) b.toNat * pw (bv s 3) l.toNat * xPoly t.2 *
        M i.toNat j.toNat
    | _ => c 0) + xEv s M T

/-- `w * fhF`. -/
def xF (s : Bool) : Ex := bv s 0 * (c 4 + (v 9 * v 9 - c 4) * bv s 1)

/-- `fhH`. -/
def xH (s : Bool) : Ex := xF s + bv s 1 * (c 2 - bv s 1) * (c 2 + (v 9 - c 2) * bv s 1)

/-- `fhNumUv`. -/
def xUv (S : FHUv) (p q : Bool) (M : ℕ → ℕ → Ex) : Ex :=
  let N := xEv false M
  let N' := xEv true M
  match S, p, q with
  | .one, true, true => N fhTabN
  | .a, true, true => xH false * N fhTabA
  | .a, false, true => N (fhTop₁ fhTabN) - xF false * N fhTabA
  | .b, true, true => xH true * N' fhTabA
  | .b, true, false => N (fhTop₂ fhTabN) - xF true * N' fhTabA
  | .ab, true, true => xH false * xH true * N fhTabAB
  | .ab, true, false => xH false * (N (fhTop₂ fhTabA) - xF true * N fhTabAB)
  | .ab, false, true => xH true * (N' (fhTop₂ fhTabA) - xF false * N fhTabAB)
  | .ab, false, false => N (fhTop₁ (fhTop₂ fhTabN)) - xF false * N (fhTop₂ fhTabA) -
      xF true * N' (fhTop₂ fhTabA) + xF false * xF true * N fhTabAB
  | _, _, _ => c 0

/-- `fhNumD` if `p` holds, with the blocks exchanged for `s`. -/
def xD (s p q : Bool) (M : ℕ → ℕ → Ex) : Ex :=
  let w := bv s 2
  let x := bv s 3
  let u := bv s 1
  let d := v 9
  if p then (if q then c 64 * (d - c 1) * (c 2 * (d * d - c 4) * w * x - c 8 * (d - c 2) * w -
      c 2 * (d - c 2) * pw x 3 + c 8 * x)
    else c (-128) * (d - c 1) * (d - c 2) * w * ((d + c 2) * x - c 4)) *
    ((c 1 - u) * (c 1 - u) * M 0 2 + (d * bv s 0 + c 2 * u - u * u) * M 0 1) else c 0

/-- Twice the numerator of the terms with the blocks `s`, `t` in the outer loop, and the blocks on
shell for `p`, `q`; without the factor `d - 2`. -/
def xNum (s t p q : Bool) : Ex :=
  match s, t with
  | true, true => c 2 * xUv .one p q xMom
  | false, true => c (-2) * (xUv .a p q xMom + xD true q p xMom)
  | true, false => c (-2) * (xUv .b p q xMom + xD false p q xMom)
  | false, false => c 2 * xUv .ab p q xMom - xUv .one p q (xMomC (v 6 + v 7)) +
      xUv .a p q (xMomC (v 7)) + xUv .b p q (xMomC (v 6)) - xUv .ab p q (xMomC (c 0)) +
      xD false p q (xMomC (v 6)) + xD true q p (xMomC (v 7))

/-! ### Polynomials and atoms -/

/-- The variable `αᵢ`. -/
def al (i : ℕ) : ThmR.Poly := [((List.range 6).map fun j => if j = i then 1 else 0, 1)]

/-- `α₁ + α₄` or `α₂ + α₅`, or `1`. -/
def pB (s : Bool) (i : ℕ) : ThmR.Poly :=
  if s then al i ++ al (i + 3) else [(List.replicate 6 0, 1)]

/-- The numerator of `b` over `pB s 1 * pB t 2`. -/
def pb (s t : Bool) : ThmR.Poly := pmul (pmul (pB s 1) (pB t 2)) (al 3) ++
  (if s then pmul (pmul (al 1) (al 4)) (pB t 2) else []) ++
  if t then pmul (pmul (al 2) (al 5)) (pB s 1) else []

/-- The pairs `(s, t)`. -/
def bts : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

/-- For each pair: `U`, the numerator of `α₀ + b`, and the exponent; then the exponents of the
blocks. -/
def polys : List ThmR.Poly := (bts.flatMap fun b =>
    let P := pmul (pB b.1 1) (pB b.2 2)
    let V := pmul P (al 0) ++ pb b.1 b.2
    [pmul (pmul (pB (!b.1) 1) (pB (!b.2) 2)) V, V, pmul (pb b.1 b.2) (pb b.1 b.2), pmul P V]) ++
  [pB true 1, pB true 2, pmul (al 4) (al 4), pmul (al 5) (al 5), al 1, al 2, pB false 0]

/-- `w₁, x₁, w₂, x₂, δ₁, δ₂`, then `r` and `y` for each pair, and `α₃² / (α₀ + α₃)`. -/
def atoms : List (ThmR.Poly × ℕ) :=
  [(pB false 0, 16), (al 4, 16), (pB false 0, 17), (al 5, 17), (pmul (al 1) (al 4), 16),
    (pmul (al 2) (al 5), 17)] ++ (bts.zipIdx.flatMap fun b =>
    [(pmul (pB b.1.1 1) (pB b.1.2 2), 4 * b.2 + 1), (pb b.1.1 b.1.2, 4 * b.2 + 1)]) ++
  [(pmul (al 3) (al 3), 13)]

/-- The nine terms: the pair, and which blocks are on shell. -/
def kinds : List (ℕ × Bool × Bool) := [(0, true, true), (1, true, true), (1, true, false),
  (2, true, true), (2, false, true), (3, true, true), (3, true, false), (3, false, true),
  (3, false, false)]

/-- The certificate data, as computed. -/
def dataD : Data := ⟨polys.map col, atoms.map fun a => (col a.1, a.2), [1, 1, 1, 4, 2, 2],
  kinds.map fun k => ⟨4 * k.1, [(4 * k.1 + 2, 4 * k.1 + 3), if k.2.1 then (18, 16) else (20, 22),
    if k.2.2 then (19, 17) else (21, 22)], (xNum (bts.getD k.1 default).1
      (bts.getD k.1 default).2 k.2.1 k.2.2).toNum [(0, 2), (1, 1), (2, 2), (3, 1),
        (6 + 2 * k.1, 2), (7 + 2 * k.1, 1), (4, 1), (5, 1)] 1⟩⟩

/-! ### Packed certificate -/

/-- The rays, 148 digits per number. -/
def rays : List ℕ := [
  0x36e45562eb4595ee461943f0b46cb9787d647a97ca109d1c953ee9b5172e2e1522bd31afa8cbdfb2a5cb68c321fe61ea,
  0x3c48e1c373ff99865464a1c6c83cb05dd3e92c5f8cdc70d9e24a6a5f8ad14f5f1d3369b68df71b81959596d6896adede,
  0x4cc276b13c22243d54bc6441a11609aeb79cb3442ea607d573dc8c632151567c7f6546ed9790697805f4047ae8190a4c,
  0x618347b6cca5d486561d23f14921606327d47117d69]

/-- The forms of the tree, 121 digits per number. -/
def forms : List ℕ := [
  0x7110516e615303f13c9b4e5beac63830b4bd02a572eae8aafbf0b8155190b28e2022d6990d8854607744d94f2c6eac08,
  0x60b5b500539959c2e45aa417800b6d140429b7c1eac93e85be799856c576802bb989079a77660157d0df6403b3c85e32,
  0x5eb1f6471aae6de7048a0cfc428f49aa9bac6c64cb2aac05e9964587206924b9dcd205ac3194f6d3de7fd643410d8754,
  0x88675d9feaf23aaf6f0ca447123e7d918f100bcb7603379e023f569c76335af80da5905873d6b71064758ae31756de03,
  0x5df4dbb1740aaebb21611abe6c21b68ca153862d8841daee73af77980343979e0e80f4d781895b0265e4f1ef175ef751,
  0x731b72dc6fab836eb35204c958ac1ba314e48ad21b89db9888cdffbbb2e0aa7ceddb874ac985634766e054ef82b66561,
  0x7110e0036c5fbe3f0b184aa86befd44f01fcae7b89b0f56e13d0ff3c0506c9adbdfb2bfa137d85765f30f9a0f5039f71,
  0x6346fbb978cb086971b2b9ee11c953b09ee75e4d667e3771af7d3c20c3b68c315d49d2d661751add4e1649f1057e2c58,
  0x36abe3a47a1a1640305fcae77b54076a9341bdf26461c5df746283680c43edae25f69233357187c3fe74c4cf8cd479a1,
  0x73641daed56fa2822b1bf6bcc9b6e2602a4f2444c944ec452aefdd3aa16d065d2088dd049196e5d17b565751f09e16f2,
  0x5ebace2ba092a22910d991b1d5ca12e51029cd50c6355a07cd5b4814e677d294280951ec5ebdf9ed0dc0d8c2098e8770,
  0x70cec05ee34cfed1a2757447f2551d4efdeee030ccde692d421b890266af990caeaabfb6944c41c90d8442d9e33a7e21,
  0x1b3d1b1146fc7b706ebdd6f8bc8e6f1a958eb17d7587a2a37974f9ede43259102d328b62]

/-- The shape of the tree, 384 digits per number. -/
def shape : List ℕ := [
  0x9729ca393964cbe4b2964f265c99529b9658cf294e4e52c9c9f89ca3c9c65ca4e52f1931e32718f94b4b138cb9394bff,
  0xf2594792ca7949e5319725f18e39651d1e52d2729a64f932997265ca94d964f932729a64f264d38cb4bf18e8e39394b2,
  0x25c98e4bf264cb92c9ca792c9c964f8c9c98cf1938c9f1938c9e31c638ff931c98cf198ce33c664f199478cc6653e4c9,
  0x67c6632ca59794ca597ca6329e4c8f9329a72964e5f926cb2972594bc94b6594b2794b263f18c78c718f8cc9c993e4c7,
  0xca94dcb2c67fc638c9e4cb297932c65e319c98cf2658ca5f25964ca7c6651e331994f9327e4c71cb1964e3c966394cb2,
  0x632ca597c8e394b949e32c9ca4f196594c9fca3939327278cb27264f263393263f932997265ca94d964f2594b27932e4,
  0x3319e327264f949c993c6594b8cb197e4b4ac9ca4f264c9e4c9c997ca64e52cb94b2ca59327ca59327fe3319726393c6,
  0x678c9c993f1964e4ca5e327264f94b272964ca7f19651e51ca392f94a5c63c99393297ca59652cb94b264f2964c9ff26,
  0x97265496e59633e51c9c6633ca59652f28e4c9791ca653f264e52e51c63e47198cf2994c9fe4b19719719632f26338cc,
  0x94b27e32ca72964e4cbca594b2e3327264bff2632e4c67931c9e25c9695c9e4ca71992f264e52794b264c7f8cca593c9,
  0xe53f931c72ca3938f2598e529c93f2994b2e3319652cbf298ca79323e4ca69ca39397c9964c9e527272965e32c997293,
  0xa4b64f299394c7e32ca5c99632cb92cbc9964c9ca593ca5f8cb1972725c964e31d1f24d9296e4727293e52d2729652e4,
  0x5b9658cf192e4e32c9c9f93463c9c63ca5932f2638e4c718f8c747268c7938cbfc63964b631d18f93274a5b8cb2994f2,
  0x264e52794b264c7fc632e4e4c71cb8c9ca4f918f1c9c8c7478e53f18e8e3938cb19725ca3938e4cbe332964f265c9952,
  0x26c638f18e5949f18e8e393c993a32c9e4c731ca7c98c79329e4cb279497263c9e4ca7258cf]

/-- The numbers of the forms, 47 digits per number. -/
def idx : List ℕ := [
  0x17f6220ae4a9d529e16a41f40fe7a81214309d0cecbad66f017223cfe2e8741ff9474d4e5bfe5e0b72befaa5fa6f2a,
  0x17f2912a7e596fe199c3906bada0f20550f5f80b89ce657a331b8e4f64b7bcd8a56f00d750edbebf31e6a029464c8c,
  0x327367e06af745edbe69fcf1b08c3c4f4c52d9685dd0af8e0f9ae3a135d91a91e9268fe75df183a461534fccabb994,
  0x10e5299ce6a578e17e3208b1042f1430f333cdced6fc94408ac8a7846757ef6959f88a98cade8b79935b311640c4b8,
  0x1599dc10dbbb86cd5ecdc0a287648b7450e2fe629d4f410a0ac3b31ff1ef9db31f6283d9c31bf8c79ed416f295a2b3,
  0x39a5e3cf519bb2ca15eed5085dbb238c61b691530524793854a43432349edd64100d67bcf92e8e6ea8d232bd80d03b,
  0x8758604b2933c72d2cefff028210fda51cef72f3d440fde0e0925b3bf19c56530af233d237839e553cd1751acd037,
  0x52a20213892d3519cdadbcb6fc6e5447e06a550b8b434acf640f773e9eba0bb4ac0785a78f0c987413eae9f0dcd99a,
  0x5b031cfd922c54d219e1ea8e0cd0e97666c6390e33126e0c9beb1d52e67b8111d5d69e40b3fc3889e19b543738f580,
  0x8c422988b680708464c2a6c363fa757d6e6fe320accffe844d41d9952bd1316301c85225bdfcd6329918d58450623,
  0x1ab6c31136e744d73ae56ab5d19984927d8511b0b2d40138ea6bcbba1e0c8d5549f65498feea38a4738b5e7f0504a4,
  0x17f73c9de75cd181513a05a5fca9ef595f64921f776429ca3fe651374a0b1b0143b9f05825245d2ed69e23149ce15a,
  0x16be2e89c1c96fa3b003d87222fe14810f2b42fce3e3a3fdfcc6acd9036a81179965adfbab7509e6d0ed08fed0bc5c,
  0x14bafc6659118bdc41ad931416b07763729c19c4839b62bdaaa6b80da81aaf27ab5cb8f0800efb60f600309989b38c,
  0x1257f81d8d35db5f9a90d5fec9b117162db951d9dc5d901fbae8a360085833a7c2f918c30ef8aa1dfc41e748658279,
  0x2c55624ee432ad1a4f2ba60bb290f04b4ef8de682fd1036910c921ca4b16f5c1f5a73c44d38c81e6739d232beeaa62,
  0x21e6ddb62300a62a06ae6b99966dfacd1d4130c25ad549bfdf3a51dfc8653d8125c32e738c549ea8790476cd3c40af,
  0x4097debd61dd88a80aa387141949e274041b423a490ba620478781753846afd0e155496f1c8946b86fd03d0b6bde4,
  0x1a668f7383894b2041714cd4da80e1625a5901001a41c3466226b5cec52fcddb9c39f1fcda1f2096ae6de23b1325b8,
  0x7314e75aab61aba7fb45dd6904b6f36451e72eea366ef9afd0572d42287b833c4ab7258a61421d0a49b82725b2cf1,
  0x192c7c23c4a3455851ee321d44d23361f672c805c5671aa6dd0932e846d40372edd0ce12c12819731a479c298f3e1d,
  0x8dc9129e6dad2b79fe38d7946bc010ee4f820e3b2511cf83c769f6ea1eebf20a6f95373d353359e7e8c2ea47ef5b5d,
  0x16d2a5db39bafa887b93a4a193db2a156be5b316de03c7ed6b42eac53f726ae2932e8351206c22d1f0874c55bb234d,
  0x6511b23a17b5a3bb43384cf8f49e539b27fad454cb6767d46725fd767d1db9c9acf2e853720259717893ab451acc96,
  0x5b9b00f958e8bdd6a932f218e253b49c24321f3fe876663abf12ef1286be681c5d25d66be43b2272dc4cfe0a9f1a56,
  0x2b1f63c9b38da35249f4d394b25ef1f6efc2d9a6c5122f21bac1d61e3f4b36999ba19fa6cbb7c7c7d56803d13ff0c7,
  0xb7928a50f2ab832cfce9a115cb786d362869fb93c23cbd9130c002234bcba79aa1f11eceac049244c9fd8ff71fa45f,
  0x1c3b75f8760a2e77593500a984b682e383191545d46b3ac422586517b283e67947a7858ce0e79e17fd8f9233a99cdb,
  0x1144564ad5bf8025d394fda828e362eebda07fa1333b98781861a6c44f71eb7507adff6123730d8e615e1eb17a14e6,
  0x8e011517cd8b2f5a684733f0dcdd087212d4b5289c67e943e2053993f727ac55e0d1dd6e0aa2a90ce3afb3d9fb2c27,
  0x2c60ca407e633ddab32598a2462c2813ad4325b6f43f8374dde28b0bba41f5580e698ab356ff1981dc5c746b815ac7,
  0x90233df9e0c93e0f991d89c343a99ca3e01681b37c532e076c601cbf16c3dfc6c6704e391b297c9f7f337d29a4323a,
  0x1c36ef83497b24bf35a2fa3b1eb35e078102693f55b48b6e081f33f118c4d4187b606aa293d1ff84671f5df26b1f1e,
  0x1a0ee2ae52f64b27a7e0d4bbaad5099b1ec18cd09e6ec98043a3023a5474a68041cc68833ef3d3ba69500297db14d1,
  0xbb5da6b7d7cf8b6ed1567aefdd12504960564156f9adf2afe2e7e62efad89842aa1b5e99389c68f35a4f01d1f35d97,
  0xb11ed3e1ee560ee0377705a2325ba27366d3f7c186fe4b647d9a87a33753cc119665ddf00eef6e3840de657f682463,
  0xf29fe28dafdaba946363539610f0705d1948dec724d83607a59a3e399673ab070e969d2c608bc58881c2399590c49d,
  0x902279431db35aad9c381a20b81d1920931f097a1a22622602aeccb8975c8d07d8103f2b81dfea2c63dbf89e4ae23a,
  0xce5ba42aa3aa01be020f9033ea5f385c7f1ba23327c16b7fe3762194a94d461f53b08c1036a9f9587e8f86b1306db3,
  0x15919179769a3aba341aad6da96c6a6073652e12a80a47f30f1a1123e2a06df81766c0c281a922a507a96d38cf0acf,
  0x146b6900fe4cce7afe5e042634463c0bcfa4e2ccba8cb9a21b05dc70e97ef9122be6e76c62a0760a22fa78523a088a,
  0x1b882425fc2a455e899ae8b91b8ea54d067ad8f1a69301cbd44f41c63926df874f76b4583f8a68449658630a7d8632,
  0x8742e6cb1cef7051ff4b801c191013c068e749dfb51672593f9da9cfd9f74b7348d0ed83126c5073ccd5d626c6fb33,
  0x2eb9ccd9f47a4911d7a227846a2ae6a56e7f055fb76b38de83895c0952acd4fbe31018791f68307f8f7b79f728565a,
  0xb14ddf8f05aafe1b64b58e3faca3df0ccec52efeb58e949f6c534375c271788547566c3edc2ed2f406da21cda1e8b,
  0x1096fe3b3e9f8efff07d20faba0ac6c54cc76b14a2dfea1df0a9df539dba95471c500bf4976dd8cced4d42539837d48,
  0x92ff21f531673b84e9783aec13ee42ae7392fd301ffa052235d01243b6416ea921137ecda93944edc85930485a2a27,
  0xd655273012512fd5ad9dfaa30cab5751592ed6d13dd59f762c50683446b9a63da039549e44203e8da408d387a82a8f,
  0x111ca67d6de737cd8712ad632f2bfd031363917c9cf4b725c4f24567b8d0623218f5f5b79a76a084f45d0419d477c30,
  0x4baa18edfb0cfb5487ffb7a5a15557e940fb08b9a12947b83dd4136c5b31dcba84f8c9fb53c78a470e4b1b32b75f07,
  0x1332eceb5638eb1bee3b6239003ee606ccb8a1aec270b22108676ded837602a1d1689b57676501be064f5ab18500a4,
  0xf9e74807da7a8840d69c25aca853537cc5f424248bd60d95a0bdb1db671d1975d34b1d6900b028d9946d14d56f524,
  0x13520373a6898248af03ec5a416ec46b0197b4cf898251f7b683170330b41e664c19ced4f2d61bc42a0573071026ba,
  0xd317a7f0dcab4daa286215423ae1d431e9768de6413c15d2f2bc7e291d0c64902218820fe2e3ee6f42d4df4cf5e0a,
  0x99aa5c0dff275a9a41fceced6bf00836b47f827019ecb3e020264dff3786214f7d702da307a150f5e5203f4ca500e,
  0x878e02e0f381eaf3fac7795252a44c939daa119c8cfb3aec7a8c0f4077b8077a5a74aad6ddac79380f585103319af,
  0x128efbb01b3bb0dd627e1a0c09c443316c4027be8ab67268086d7127a0969e076d020407a357c4b408610cfa7e9e8e6,
  0x111db3143ac150ab670e16866f9471671565abe804132b76923c0dc484a2b34df6fa855132fe753f26a1449771b0a49,
  0x15676d2f4119465d1081bd88df07df4bc1f802370e777442974b8fee092e32a9bc086ebc750f2774d71f5effcd6869,
  0x11e071c2e3d8bdc24da7689745bb1041baeb314de427a9224811607f64d6a06ca2a1f2ea2b8e88ca05c8223c17747e,
  0x103ed92c4dc86dbfb835b872296c3d20abff1]

/-- The exceptional simplices, 59 digits per number. -/
def exc : List ℕ := [
  0x4648922b96854482fb8e8cadbdc5dee867f7c87f7fadc6e0f2f3c95671da4ee0976999269aab9e956906f965fdfb8ef,
  0x33b2d5f2711146c3e8571fc622b7e27e403c2dc7af88fa2da0999feaeb4d12b2bcbe882df38cec3d7d96c685e145b55,
  0x23564b847cc5310021f9a4bd944391275f8fd3d4407a945ed176fb73e1b03a68b8cc9ed54c2f7d9a47bd623b9c9281c,
  0x2859da183cbdac5bec3bd66bf1f3016850c1c84c00af2b9ecd0abdba5e0d774a589c6509942bc5f2bc2cd2e24af811a,
  0xc7988310e30f52eed69fee2d9cbece209e3e655261b0b32ccfed3fe6e03dcfb9e2436f746fbe91265e56fd55cc4613,
  0x42f389953b9c75b2a6e773fe4f4e96cb257c4ce4b3d9dea4b04b4d3bf945dce193425444eb7795de3c163cf2bed5325,
  0x3717ad5904945eb059543f16a57813f98ee2de77072ac54c57f5bfac8660cd0b516a6e2277f0885fd0f75e09bddf2c8,
  0x2ce89e918cefd6ccafd56b20e2056e98b7d701bde1ca287643471e62fef0360f717572bed90115b4b56cffaf33c5528,
  0x2b39223f35b1a777c9b9e59b1c018fda81b5821970a425372092a534ac2f46baa97b3a85adbcea2ed08045b5dfc6525,
  0x127fbebf07d166c11d378840257722121549647c94cd6514a20c79e2ee071d4b5e4be4de707c5da43bcc0f73ee16839,
  0x5cb11093318aba4f87369fe16551cc804136454f695bb2b38232c2a27c89131d4ae62bc67e8cd88659e957d92d2fe6,
  0x41e070c91c6430df1597dd0ede0c4a26a264b640a2c6eb32140a8a838c394f1cd4a9e0e355b1705f4f3544c12549118,
  0x304870d1e09621064f6b221e8883fe08cf6adbfaf8c0b6027d8fc45d5ffa2dce73f3490a7bc756cec616378ec1e513a,
  0x303e0a23664628bd41c81a5139794788bd4e73db9c2f7983bcea82c3d9bd584bf60401508d8fa2d9b0c37f2a6c2e3cc,
  0x362a1f207db9ba09c4b9e766db326c18b714c0b463940646b225c72d89d1d84fb1491eaf75ab9d050fa8cd5cce536e6,
  0x1e4bfd0dc1c953357150ed638c447a59d371a12c31d29f435e1b86a3e2616d1cd9b58137887caa1122441a9bd0684fe,
  0x1ab5607e934a9d62d1456ca59b11faa2c26b40f20d8d936f32b4549d3005ddde38b197a11440778cabb271026593fca,
  0x43ac07434652129be9388f2e91849dc8e22ef523a53d1b1afb5f8d0a4ce8f31da841f8deb19f662e0704793e64b4f01,
  0x28a95bec6f3490b00ebda764be2cd45ffd104beef07e3c2d5ac00ae18f68172a39ef0d4278b30719df3f6caa156a44c,
  0x2f557cf42dd681ae821afe53bdb73611611472ebae0453097eb83140facb0d565a1f49fb0650fbbf3b1088573d463e7,
  0x67f26b44d9a034b2e6f6e111e492ad5a5e00be05e524695c422c56ff60f8feae3d55657050a4c07ad7e290f598]


/-- The classes of the terms on the rays. -/
def classes : List ℕ := [
  0x304d6c69767fdbd75e2a4c4071212947fa081b7b7bbdb3654c517a6b78df69acac8858dbcba186a0,
  0x22fed88b03aeb303d5bf947ac619a2e013f7a7b1764cc3cb7c2cf1fc71bc9229304e236687885ff9f8dbe6956db000,
  0x13f33f828767d70d73582ff5c2855016f50b1032187602526b009d27,
  0x14cab7520a78789a4ec9f128b7439acd2175d10fd4de3e74340b98bef83322c4a0f71ba9286e595cd441db00132b3aa,
  0xb9b223868c17cd9273891c13a8faef09f171a38f0ceb7be19c982b1042e99f55cf1b611c2460fbcaa7ce1f7803d01e,
  0x66abb3e630d88d9203a72491fd2471ce960a36a1e0d0ec25dd14aef59d1c69d7aa615bc3ec8aebf46502bb29a1b9e08,
  0xefe334134a6cd88bc1cefdee43f4e1dda32b6cdb8b65484ccdc9af9ef6d20f77c35]

end QED.ThreeLoopE.SetEF3h.R
