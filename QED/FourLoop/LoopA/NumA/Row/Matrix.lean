/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck

/-!
# The system of the row, as stored numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The number of functions. -/
def N : ℕ := 58

/-- A stored column of the system. -/
def c0 : ℕ :=
  0x10187e83e81b81000e00400034e1c803290083

/-- A stored column of the system. -/
def c1 : ℕ :=
  0x2181a01a0380200030a1c803c042

/-- A stored column of the system. -/
def c2 : ℕ :=
  0x3f421e10c04a040038010000d3872e600c200a501040000709860800e4

/-- A stored column of the system. -/
def c3 : ℕ :=
  0x1ff440788780bc819407c0080001e70e5f53c207020012505a5010400007c042

/-- A stored column of the system. -/
def c4 : ℕ :=
  0xfb91e0e20881c010001860e480a101302080201cc4400c3

/-- A stored column of the system. -/
def c5 : ℕ :=
  0xfb841814203a0040040001c60e64805100ae600c20080392200a3

/-- A stored column of the system. -/
def c6 : ℕ :=
  0x8391e8053c2600f802000800038e1c9920190267d9e20e0808008302d60840800e401b480630094031000034639c2040800e6

/-- A stored column of the system. -/
def c7 : ℕ :=
  0xfa218520680402004000b387200e041

/-- A stored column of the system. -/
def c8 : ℕ :=
  0x3e8861481a01008010002ce1c803c042

/-- A stored column of the system. -/
def c9 : ℕ :=
  0x20247a623f08480e00c80200080003901cbfa890b23202808010002ce04805019d65b0081c0200400800168

/-- A stored column of the system. -/
def c10 : ℕ :=
  0x1c042

/-- A stored column of the system. -/
def c11 : ℕ :=
  0x1fd082423606800e0080020000e3872d1c1010010402c028331380408040200127

/-- A stored column of the system. -/
def c12 : ℕ :=
  0xff481e3ee2241000200400034e1cbecf1070400414168c738400720230662700810009281cd710400c402d020802036041

/-- A stored column of the system. -/
def c13 : ℕ :=
  0x3e8861481a01008010002ce1c803c042

/-- A stored column of the system. -/
def c14 : ℕ :=
  0xffa40011383400b807001000071c397d2782038080028a072041037018401012033acb6010380400800167

/-- A stored column of the system. -/
def c15 : ℕ :=
  0x1ff7203f207e1b38200032002000040e1cbecf1070400414167590840072022fa9e103810009281d2471010010402f02080328082000078c73840800e5

/-- A stored column of the system. -/
def c16 : ℕ :=
  0x20063fb88510d3c1d607c0080001e70e5f67883820020a0b3ac84200390119238808008201728082000058c73840800e5

/-- A stored column of the system. -/
def c17 : ℕ :=
  0x7f8903c22582d406201f002000079c3974c8208008202281040a940410000241989c02040200126

/-- A stored column of the system. -/
def c18 : ℕ :=
  0x100c7884b42780400800069839c082091014202007c042

/-- A stored column of the system. -/
def c19 : ℕ :=
  0xfdc82a4901760940e00400034e1cbea7840e040024a076041004038c73840800e5

/-- A stored column of the system. -/
def c20 : ℕ :=
  0x20187e21ee09982300380200080003901cbfa890b23202808010002ce0a005019d65b0081c0200400800168

/-- A stored column of the system. -/
def c21 : ℕ :=
  0x6041

/-- A stored column of the system. -/
def c22 : ℕ :=
  0xff1207844b05a80c403e0040000f3872fa9e103810009282c8104089404100002406eb5b01070100400147

/-- A stored column of the system. -/
def c23 : ℕ :=
  0x8247b8650920c808008000c387200c67710400c5

/-- A stored column of the system. -/
def c24 : ℕ :=
  0x7ff87f007c60a2008f00080080001038739110030c26b101440c418c4700404001450594e20801880368062015100510058050800044c4400c3

/-- A stored column of the system. -/
def c25 : ℕ :=
  0x20e43d0053c13003e0040000f3072510083099f53c207020012505ac2208018803640208024040800036041

/-- A stored column of the system. -/
def c26 : ℕ :=
  0x3fb8ebc4f914f8064106040001c70e7880184134c471003101f4401440e4c40104004101b5070200123059e960205820100093028d41c400c404dae0880188084c471003100f68380202000a201d06311d804100400146025470800e301b9005100922401460101f2910084

/-- A stored column of the system. -/
def c27 : ℕ :=
  0x4030ef84cc14200a0100040001c70e631ce102003941b7590840800e505a30e382020020a0a3a6410404004140e8c38e080800828120341989c02040200126

/-- A stored column of the system. -/
def c28 : ℕ :=
  0x40367f88e5f26fc565017c1060200007a039759084007204ceb210800e407dd88401480e3d261302040024a0dbe4020c1a7f5151406a05010002cc0b40cdc6402858100400147052195b51420020a09c639c20039010759084007201f031c45e0081c020005980e746408100800494098650f8208008280cd710030c0492200a30081084c3040800e5

/-- A stored column of the system. -/
def c29 : ℕ :=
  0x10061fdc43606440c403e0040000f387251008309ac48028c1d7a58021c080049416538820062023311c41003140b8c38e080800828139008200901020001318e70800e4

/-- A stored column of the system. -/
def c30 : ℕ :=
  0x8113e41a113a0ec040020001a70e5be4800e3099d6b8801880ff402081e75ae01860eb780a206230e382020020a0b5821020039011b1210052020a511008502dded8e202020020c04d84410031006602100aec401460101d324200a4

/-- A stored column of the system. -/
def c31 : ℕ :=
  0x41989c02004901f0060cc4e010200125

/-- A stored column of the system. -/
def c32 : ℕ :=
  0x3d9049c049c019004000081439c08210005c042

/-- A stored column of the system. -/
def c33 : ℕ :=
  0x2520106108032910084

/-- A stored column of the system. -/
def c34 : ℕ :=
  0x7f6e880f608e700604404fd00f080014307380c217c67700c3091010211461c70040c1f83188e00800a2036eb21007182efa13c0401c00184059fdc87e15e0da00e000e2828e9904010304e0f1823500e0030808ba6410040c1074c82008181f0183ac16c00401c0007140e7d2603e38020028a05c031fd0dc0d40100034a04821290083

/-- A stored column of the system. -/
def c35 : ℕ :=
  0x20c01ff414301e503f802000040c1cd9020823b08801860fba64104004101bb1200a305e0cf45070200125059f4862c0202000a28296110030c135388018608584400c303e301c0e010002c807704004080b830c43801008001650240d99200a3

/-- A stored column of the system. -/
def c36 : ℕ :=
  0x3fe584054042fc0358c03630065800400000a1c3973080186124428604004101f821b0c010080028a0dbcb08200390177e0940400c008000c282d008808350360040080006981478b04080082027021b86802010002ca08bc58204004101078b0408008201efc04a00800600100007140e841b0a010080028a05c021fe0e80b8020020001a60240e84c3040800e5

/-- A stored column of the system. -/
def c37 : ℕ :=
  0x10048fe08fa312a010f00700100002070e60d8b80820020a0b4639c200390118331380408004940e6b88200620168104017c04100003e041

/-- A stored column of the system. -/
def c38 : ℕ :=
  0x100d8fd00ec2148014200100100002070e5dc8880188133fb15251f010100051816408201bb00a20000586a3840800e5

/-- A stored column of the system. -/
def c39 : ℕ :=
  0x6041

/-- A stored column of the system. -/
def c40 : ℕ :=
  0x100e08182357c260819aa007603fa0044e1ccb00a20ab020850d1c0a010309b010210a030840d381007183f30803881e71828038c1c7e87a0bc02c00c2036fd12108e1900d0018505a061be2fc0682f0200030c0a460f9c068049013406104a610e00e3041a70200e303e0c1943680202c0030a073a320408004900b830b83e00408001650263070f828024803346404080498601c40102dc042

/-- A stored column of the system. -/
def c41 : ℕ :=
  0x3fe53f61490233741d907c204060081c39404085580c214c639601c613203084381042053806103ed700c207a4c4028c1c86094350058c1b2040831033719c041600514167f5151347004410002cc0a3d58164c041013c0820958403081053806101efd2481f0e00a002ca07461c704004100b7d278143e080028a04bab0438039006602100b18e0388047340610040c68062

/-- A stored column of the system. -/
def c42 : ℕ :=
  0x14900830aa30e382002080f805244200a4

/-- A stored column of the system. -/
def c43 : ℕ :=
  0x40501f8d0e640a540552001f00fa001138732100c20ad018428746408012309a2530061842e8c81002460fc42860040c1c8181b20cb00b000e2036fdc4660a006100d0007141680c3d02181540380400034c0a430ac6a0a00510138c1c380123041d19020048c0f7e84781700d00e0006940e8302f83c8010080006940986140f80800a200cd1c010201242007100409488400c3

/-- A stored column of the system. -/
def c44 : ℕ :=
  0x104c7a43182801c0080006983991300a30b2488028c1f6b806103b08606020012406e420800e305df140404002480b42181808040024a0a4a31001c609c910802901176200a3041d88028c0f7ea404830080028a073f4c204004100b80a006830080028a04cc21001c6030211298400c4

/-- A stored column of the system. -/
def c45 : ℕ :=
  0x3f72240e505c064020010000d387200e041

/-- A stored column of the system. -/
def c46 : ℕ :=
  0x6041

/-- A stored column of the system. -/
def c47 : ℕ :=
  0x7f100fe5025c4040c002f001000004cc1cd40620be648028c246021044fa13c0401c01000185052303838080028808c1831070010040006140e7d2485038080028a05811290083

/-- A stored column of the system. -/
def c48 : ℕ :=
  0x217c0d08068406f80200010000113072a01882f98208008184cd38400718499008208a688028c2174320202000a203f60100142076300e038020003080df0070830e83201008010002ca0b460381c02004000b2828a0e040200124045d06402010020005940e9810381008004940b8c0380e008008000c2812a1c1010010401b1005100a096041

/-- A stored column of the system. -/
def c49 : ℕ :=
  0x10004e8010e3db8e240921242403e600400002000002a80e5bc05106aff5048ca1c001840c6066238080028812406c6d71af8050040000f2836fee46308b0640100040001c605a02439d0ba80700200040000f3028fee231822c0c801000200007980e8090e742ea01c00800100003cc0481300cee16c0401000185

/-- A stored column of the system. -/
def c50 : ℕ :=
  0xfff7400c504443eca1180842f805500400002480e5808419518400c30c6488028c2c84c304007204d8900830916031047326200a407df201060f3f0600c307605402c5820012506df01040c3e0480290178130784984040024c0b3fe83cefa42190f010002ce0a3e9a62c40072826ff82223c100092822de2200a4041fa8f1001c807bfdbf73a267810040006180e8d63040072017101de230e010002ca04bea46204007280d244014602031290083

/-- A stored column of the system. -/
def c51 : ℕ :=
  0x100214011af1c2370a13cb8658e0ff40091c39c0821bf030864fcc60071862f7601461620410adf01041520410a5bf6200e309938063091f010410a0410818f6200e307e6201840f42b600c3071f4decafc0b003080dd89005182effb1e07a9ae0d0018505a04b70a89540204000b3029128fcca010404d020824fa5507040014404678ae00e30424c6200e303e0f4900b1a838005940e774f08100092016fe8d91c0028100018502612b8ce2802480337e00e20125201840103dc042

/-- A stored column of the system. -/
def c52 : ℕ :=
  0x3ffca800a906f61fc1c464507f1001f0004ce1ce0410d0818432b1c01c418f402082c98880186137080a209081842393308038c1f300c40f3480a207601cf62f13002c80d9030830d71c030c1780cd7aa2580200165059ff50487ee3fa14019000d3028ea4cce00e404dfebf46219002c808b769c01c6083769c01c607bfc5ef9078bc0100034a073f66130e004900b7fd8fc638440e000c2812d7d0400c401ba010402033c042

/-- A stored column of the system. -/
def c53 : ℕ :=
  0x1fffea7ff922023b07e3881af7208930032c0008000005901cca020835500c41a74020832804fa1d02000b2062fd242100104092085c3008002880fbfd50aa2761a0040001c506df948404002480bc018f7e533044060010000718167fe105e16a87800200100003cc0a3f148201000510138043c42f804008000694117e290402000a2020fc5208040014403e0061f6e262c0dc030002000040c074023e43e020040006140b7fe105618086b00400100003cc04825290083

/-- A stored column of the system. -/
def c54 : ℕ :=
  0x200b4fb68833a4df61c3a06ca08000089c3988c801861378204238cee2006203fa01881e6601440ee402081c812b3410009203780c20c2dcd001c60bc17685881004000b282d029c65c024170200059814a84c200620270a620800e4046842006181f0898a6304810002ca0741b46a084004140b7d13a068780800165026490880188031a00a201340310040ae041

/-- A stored column of the system. -/
def c55 : ℕ :=
  0x1feb9119c6aa81f8c36701ed808300089c392028437c0408670646040050c3176014415c60e1c009184d30840071848f588030c218c1c38012307de2c1002060e40f0fe82801a8007101b7a029c03e026000e202cfe88a82f81e819008000698147a2a82c2c00a2026e8c810024608460e1c009181efa08c040026004000d281d0308601903e010000d2812f45801070014401a60802040238c00e20081592200a3

/-- A stored column of the system. -/
def c56 : ℕ :=
  0x8740c6018c07a00800100003cc1ce200a20dda1c080048c31c20061056026041

/-- A stored column of the system. -/
def c57 : ℕ :=
  0x86c4a0d108008000c287200c6c2f1d8200400800166

/-- The stored columns. -/
def cs : List ℕ :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
   c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39,
   c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57]

/-- The singular points. -/
def badList : List (ℕ × ℕ) :=
  [(2, 1), (4, 1), (16, 1)]

/-- The factors of a leading coefficient. -/
def f0 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f1 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f2 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f3 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f4 : ℤ × List (List ℤ) :=
  (6,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f5 : ℤ × List (List ℤ) :=
  (2,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f6 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [0, 1], [-4, 1], [-2, 1]])

/-- The factors of a leading coefficient. -/
def f7 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f8 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f9 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f10 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f11 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f12 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f13 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f14 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f15 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [-4, 1], [-2, 1]])

/-- The factors of a leading coefficient. -/
def f16 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [-4, 1], [-2, 1]])

/-- The factors of a leading coefficient. -/
def f17 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f18 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f19 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [-4, 1], [-2, 1]])

/-- The factors of a leading coefficient. -/
def f20 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f21 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f22 : ℤ × List (List ℤ) :=
  (3,
    [[0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f23 : ℤ × List (List ℤ) :=
  (3,
    [[0, 1], [0, 1], [-4, 1], [-2, 1]])

/-- The factors of a leading coefficient. -/
def f24 : ℤ × List (List ℤ) :=
  (6,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f25 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f26 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f27 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [0, 1], [-2, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f28 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1], [0, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f29 : ℤ × List (List ℤ) :=
  (6,
    [[-2, 1], [-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f30 : ℤ × List (List ℤ) :=
  (3,
    [[-4, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f31 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [-2, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f32 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f33 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f34 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f35 : ℤ × List (List ℤ) :=
  (3,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f36 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1], [0, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f37 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f38 : ℤ × List (List ℤ) :=
  (3,
    [[0, 1], [0, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f39 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f40 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f41 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f42 : ℤ × List (List ℤ) :=
  (2,
    [[-4, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f43 : ℤ × List (List ℤ) :=
  (4,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f44 : ℤ × List (List ℤ) :=
  (2,
    [[-2, 1], [-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f45 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f46 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f47 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f48 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f49 : ℤ × List (List ℤ) :=
  (6,
    [[0, 1], [-16, 1], [-4, 1], [-4, 1]])

/-- The factors of a leading coefficient. -/
def f50 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f51 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f52 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f53 : ℤ × List (List ℤ) :=
  (1,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f54 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f55 : ℤ × List (List ℤ) :=
  (2,
    [[-4, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f56 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f57 : ℤ × List (List ℤ) :=
  (108,
    [[0, 1], [0, 1], [0, 1], [-4, 1], [-2, 1]])

/-- The factors of the leading coefficients. -/
def factors : List (ℤ × List (List ℤ)) :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
   f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39,
   f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57]

end

end QED.FourLoop.LoopA.NumA.Row
