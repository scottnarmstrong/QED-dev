/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.FacMV0pData1

/-!
# The two-loop factor V0p with each photon massive in turn

`valMV0p` is the reduction to the masters.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num.CtRed

/-- The coefficient of an equality of two labels. -/
def yMV0p_100330 : PolyXY := [(0, 3, -347892350976000), (0, 4, -32614907904000000), (0, 5,
  84032914194432000), (0, 6, -90206191484928000), (0, 7, 53316616716288000), (0, 8,
  -19072926351360000), (0, 9, 4240089022464000), (0, 10, -572535078912000), (0, 11,
  42882564096000), (0, 12, -1358954496000), (1, 3, 1852526768947200), (1, 4, 214752257114112000),
  (1, 5, -546759678256742400), (1, 6, 581232473250201600), (1, 7, -340384917592473600), (1, 8,
  120671516491776000), (1, 9, -26585291607244800), (1, 10, 3556444628582400), (1, 11,
  -263676179251200), (1, 12, 8255648563200), (2, 3, -4461574446120960), (2, 4,
  -660138862470758400), (2, 5, 1659493321245982720), (2, 6, -1745077143265607680), (2, 7,
  1011318787124756480), (2, 8, -354834504115814400), (2, 9, 77363668571914240), (2, 10,
  -10237865618309120), (2, 11, 750040760975360), (2, 12, -23147902402560), (3, 3,
  6447777240317952), (3, 4, 1261989237641707520), (3, 5, -3129882356349927424), (3, 6,
  3251859340159614976), (3, 7, -1862336723760971776), (3, 8, 645734106553384960), (3, 9,
  -139111058419744768), (3, 10, 18180477210066944), (3, 11, -1313567103516672), (3, 12,
  39852454182912), (4, 3, -6247587740909568), (4, 4, -1685374134055337984), (4, 5,
  4120314503122386944), (4, 6, -4224028994118352896), (4, 7, 2386905267696041984), (4, 8,
  -816504428391825408), (4, 9, 173498431993937920), (4, 10, -22350709968666624), (4, 11,
  1589093596266496), (4, 12, -47245137805312), (5, 3, 4290656222576640), (5, 4,
  1673679646274617344), (5, 5, -4029642774050504704), (5, 6, 4070311604997062656), (5, 7,
  -2265510239296028672), (5, 8, 763112461691256832), (5, 9, -159617216741965824), (5, 10,
  20225454990786560), (5, 11, -1411482495320064), (5, 12, 40969753001984), (6, 3,
  -2150418251513856), (6, 4, -1283848504246009856), (6, 5, 3041110072181653504), (6, 6,
  -3021851012730191872), (6, 7, 1653497058377596928), (6, 8, -547247976147058688), (6, 9,
  112416074039558144), (6, 10, -13976879046426624), (6, 11, 954682877722624), (6, 12,
  -26932606959616), (7, 3, 796825183322112), (7, 4, 779679430418104320), (7, 5,
  -1815062680804786176), (7, 6, 1771238358127476736), (7, 7, -950766567227850752), (7, 8,
  308423612934946816), (7, 9, -62057851732230144), (7, 10, 7549686972121088), (7, 11,
  -503060846215168), (7, 12, 13718337830912), (8, 3, -218392040570880), (8, 4,
  -380950921349169152), (8, 5, 870591972563746816), (8, 6, -832858605748092928), (8, 7,
  437548259229335552), (8, 8, -138737130974068736), (8, 9, 27260123605114880), (8, 10,
  -3234575545700352), (8, 11, 209464843288576), (8, 12, -5484388261888), (9, 3, 43741322674176),
  (9, 4, 151252383561678848), (9, 5, -338943676059746304), (9, 6, 317294507754651648), (9, 7,
  -162739243206737920), (9, 8, 50281488322461696), (9, 9, -9614161488883712), (9, 10,
  1108540087678976), (9, 11, -69464710797312), (9, 12, 1731579637760), (10, 3, -6224414244864),
  (10, 4, -49045400421662720), (10, 5, 107653889876557824), (10, 6, -98435564905037824), (10, 7,
  49160057883164672), (10, 8, -14749554185248768), (10, 9, 2733356588310528), (10, 10,
  -304945604702208), (10, 11, 18399074716672), (10, 12, -431942555648), (11, 3, 596027375616),
  (11, 4, 12995647577784320), (11, 5, -27912442406764544), (11, 6, 24885011340197888), (11, 7,
  -12067953890852864), (11, 8, 3502521908420608), (11, 9, -626132756643840), (11, 10,
  67249905106944), (11, 11, -3884753804288), (11, 12, 84676664320), (12, 3, -34426847232), (12, 4,
  -2802742760308736), (12, 5, 5885216843366400), (12, 6, -5107215370289152), (12, 7,
  2398125531136000), (12, 8, -670384453738496), (12, 9, 114960049803264), (12, 10,
  -11815554400256), (12, 11, 649284838400), (12, 12, -12889814528), (13, 3, 905969664), (13, 4,
  487577054347264), (13, 5, -1000143804432384), (13, 6, 843453454876672), (13, 7,
  -382324538408960), (13, 8, 102432193961984), (13, 9, -16734508310528), (13, 10, 1633630105600),
  (13, 11, -84785537024), (13, 12, 1492085248), (14, 4, -67381802041344), (14, 5,
  134926978514944), (14, 6, -110402220326912), (14, 7, 48151362469888), (14, 8, -12291245842432),
  (14, 9, 1896115941376), (14, 10, -174079442944), (14, 11, 8465731584), (14, 12, -126872576),
  (15, 4, 7222258040832), (15, 5, -14108151775232), (15, 6, 11181279674368), (15, 7,
  -4674571993088), (15, 8, 1128383356928), (15, 9, -162339184640), (15, 10, 13815824384), (15, 11,
  -624233472), (15, 12, 7469056), (16, 4, -578277081088), (16, 5, 1101133250560), (16, 6,
  -843613077504), (16, 7, 336492396544), (16, 8, -76025323520), (16, 9, 10005958656), (16, 10,
  -770224128), (16, 11, 32048128), (16, 12, -271872), (17, 4, 32510050304), (17, 5, -60283158528),
  (17, 6, 44532629504), (17, 7, -16840163328), (17, 8, 3506741248), (17, 9, -408006656), (17, 10,
  26957824), (17, 11, -1024000), (17, 12, 4608), (18, 4, -1142947840), (18, 5, 2060976128), (18,
  6, -1462894592), (18, 7, 519667712), (18, 8, -97206272), (18, 9, 9285632), (18, 10, -446464),
  (18, 11, 15360), (19, 4, 18874368), (19, 5, -33030144), (19, 6, 22413312), (19, 7, -7372800),
  (19, 8, 1179648), (19, 9, -73728)]

/-- The coefficient of an equality of two labels. -/
def yMV0p_100033 : PolyXY := [(0, 4, -2464237486080000), (0, 5, -15370077339648000), (0, 6,
  25940931379200000), (0, 7, -15400276328448000), (0, 8, 4348994125824000), (0, 9,
  -588785909760000), (0, 10, 29085401088000), (0, 11, 301989888000), (1, 4, 17746133778432000),
  (1, 5, 98596517471846400), (1, 6, -168786668185190400), (1, 7, 100486239328665600), (1, 8,
  -28387858238668800), (1, 9, 3840396754944000), (1, 10, -189292137676800), (1, 11,
  -1989672960000), (2, 4, -62787744379699200), (2, 5, -287257979047116800), (2, 6,
  505784333143900160), (2, 7, -302965911432724480), (2, 8, 85717302918512640), (2, 9,
  -11585400956518400), (2, 10, 567930883932160), (2, 11, 6266161725440), (3, 4,
  143797776705126400), (3, 5, 501170235651391488), (3, 6, -926346188439945216), (3, 7,
  560783085226950656), (3, 8, -159134931700154368), (3, 9, 21484712420966400), (3, 10,
  -1043092853489664), (3, 11, -12594716475392), (4, 4, -235893437382000640), (4, 5,
  -578243090951700480), (4, 6, 1159157718460661760), (4, 7, -713578718995415040), (4, 8,
  203512123958231040), (4, 9, -27441377360609280), (4, 10, 1312317496360960), (4, 11,
  18127108177920), (5, 4, 290892187938324480), (5, 5, 454449283626696704), (5, 6,
  -1047765671712129024), (5, 7, 661825884222652416), (5, 8, -190242489250480128), (5, 9,
  25617096398929920), (5, 10, -1197944928534528), (5, 11, -19796277002240), (6, 4,
  -277047052276334592), (6, 5, -233108969357312000), (6, 6, 703578056402403328), (6, 7,
  -462385093730631680), (6, 8, 134520361649111040), (6, 9, -18089574725681152), (6, 10,
  818870948495360), (6, 11, 16924838739968), (7, 4, 207286775335354368), (7, 5,
  57146499280142336), (7, 6, -353846253732233216), (7, 7, 247654745379962880), (7, 8,
  -73386250794532864), (7, 9, 9858209709572096), (7, 10, -425637403262976), (7, 11,
  -11520517120000), (8, 4, -123213893907513344), (8, 5, 19843794012733440), (8, 6,
  131262576510631936), (8, 7, -102256907559895040), (8, 8, 31185191152926720), (8, 9,
  -4188205481304064), (8, 10, 168512313425920), (8, 11, 6296790736896), (9, 4, 58598225633869824),
  (9, 5, -29059410692145152), (9, 6, -33646222971240448), (9, 7, 32307235205152768), (9, 8,
  -10328615337828352), (9, 9, 1389449061806080), (9, 10, -50032030461952), (9, 11,
  -2772411162624), (10, 4, -22374860325912576), (10, 5, 16830539807850496), (10, 6,
  4454088487206912), (10, 7, -7588880905273344), (10, 8, 2639748912144384), (10, 9,
  -357237672345600), (10, 10, 10598898462720), (10, 11, 982557989888), (11, 4, 6859354074513408),
  (11, 5, -6505984547618816), (11, 6, 599921774297088), (11, 7, 1218912302923776), (11, 8,
  -506650627080192), (11, 9, 69697764335616), (11, 10, -1352656404480), (11, 11, -279054026752),
  (12, 4, -1681920305922048), (12, 5, 1848312026103808), (12, 6, -515290380894208), (12, 7,
  -92379595800576), (12, 8, 68240226820096), (12, 9, -9830726180864), (12, 10, 2732795904), (12,
  11, 62962917376), (13, 4, 327135975702528), (13, 5, -397218174468096), (13, 6, 154876932521984),
  (13, 7, -12485214076928), (13, 8, -5105603534848), (13, 9, 877296381952), (13, 10, 42418233344),
  (13, 11, -11126865920), (14, 4, -49763967827968), (14, 5, 64811482218496), (14, 6,
  -29879797284864), (14, 7, 5388645302272), (14, 8, -143885115392), (14, 9, -21107490816), (14,
  10, -10377271296), (14, 11, 1506070528), (15, 4, 5788858843136), (15, 5, -7926994436096), (15,
  6, 4029948362752), (15, 7, -928667402240), (15, 8, 94315732992), (15, 9, -6410457088), (15, 10,
  1406976000), (15, 11, -150685696), (16, 4, -496813211648), (16, 5, 705295286272), (16, 6,
  -381143482368), (16, 7, 98511486976), (16, 8, -12718923776), (16, 9, 1013710848), (16, 10,
  -118360064), (16, 11, 10498048), (17, 4, 29620174848), (17, 5, -43144708096), (17, 6,
  24240979968), (17, 7, -6652952576), (17, 8, 934248448), (17, 9, -72916992), (17, 10, 5820416),
  (17, 11, -454656), (18, 4, -1094713344), (18, 5, 1623195648), (18, 6, -934281216), (18, 7,
  264241152), (18, 8, -37896192), (18, 9, 2654208), (18, 10, -129024), (18, 11, 9216), (19, 4,
  18874368), (19, 5, -28311552), (19, 6, 16515072), (19, 7, -4718592), (19, 8, 663552), (19, 9,
  -36864)]

/-- The relations used in an elimination, with their factors. -/
def zMV0p_0 : List (List PolyXY × List (List PolyXY × CombL)) := [(fc (8) :: [f3 10, f3 8, fd 3,
  fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110010], eL1_10010), (fc (-8) :: [f3 10,
  f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_120010], eL1_20010),
  (fc (8) :: [fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_111010], eL1_11010),
  (fc (-8) :: [f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_121010],
  eL1_21010), (fc (8) :: [f3 8, fd 2, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4,
  cMV0p_112010], eL1_12010), (fc (-8) :: [f3 10, f3 8, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0,
  ft 4, ft 4, cMV0p_100110], eL1_00110), (fc (8) :: [f3 10, f3 8, fd 2, fd 3, fd 4, fd 5, fm,
  ft 0, ft 0, ft 4, ft 4, cMV0p_110110], eL1_10110), (fc (8) :: [f3 10, f3 8, fd 2, fd 3, fd 3,
  fd 4, fd 5, fm, ft 0, ft 4, ft 4, cMV0p_120110], eL1_20110), (fc (-4) :: [f3 10, f3 8, fd 2,
  fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101110], eL1_01110), (fc (-4) :: [f3 8,
  fd 2, fd 2, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_111110], eL1_11110), (fc (4) ::
  [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 4, ft 4, cMV0p_121110], eL1_21110),
  (fc (-2) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_102110],
  eL1_02110)]

theorem hzMV0p_0 {d t : ℝ} (h : Gen d t) : ∀ z ∈ zMV0p_0, cmbs (probTwo.value d t) (d : ℂ) (t : ℂ)
  z.2 = 0 := List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10010, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_20010, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_11010, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_21010,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_12010, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_00110, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_10110, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_20110,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_01110, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_11110, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_21110, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_02110, List.forall_mem_nil
  _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The relations used in an elimination, with their factors. -/
def zMV0p_1 : List (List PolyXY × List (List PolyXY × CombL)) := [(fc (8) :: [f3 10, f3 8, fd 2,
  fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100210], eL1_00210), (fc (8) ::
  [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110210],
  eL1_10210), (fc (-2) :: [f3 10, f3 8, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4,
  cMV0p_101210], eL1_01210), (fc (2) :: [f3 10, f3 8, fd 2, fd 2, fd 4, fd 5, fm, ft 0, ft 0,
  ft 4, ft 4, cMV0p_111210], eL1_11210), (fc (4) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5,
  fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110020], eL1_10020), (fc (8) :: [f3 8, fd 2, fd 2, fd 3, fd 4,
  fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_111020], eL1_11020), (fc (4) :: [f3 10, f3 8, fd 2,
  fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100120], eL1_00120), (fc (-4) ::
  [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110120],
  eL1_10120), (fc (2) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4,
  cMV0p_101120], eL1_01120), (fc (2) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0,
  ft 0, ft 4, ft 4, cMV0p_111120], eL1_11120), (fc (8) :: [f3 10, f3 8, fd 3, fd 3, fd 4, fd 5,
  fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110001], eL1_10001), (fc (8) :: [f3 10, f3 8, fd 2, fd 3,
  fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_111001], eL1_11001)]

theorem hzMV0p_1 {d t : ℝ} (h : Gen d t) : ∀ z ∈ zMV0p_1, cmbs (probTwo.value d t) (d : ℂ) (t : ℂ)
  z.2 = 0 := List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00210, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_10210, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_01210, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11210,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10020, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_11020, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_00120, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10120,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_01120, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_11120, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_10001, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11001, List.forall_mem_nil
  _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The relations used in an elimination, with their factors. -/
def zMV0p_2 : List (List PolyXY × List (List PolyXY × CombL)) := [(fc (-8) :: [f3 10, f3 8, fd 2,
  fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110101], eL1_10101), (fc (4) :: [f3 10,
  f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 4, cMV0p_120101], eL1_20101), (fc (-8) ::
  [f3 10, f3 8, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101101], eL1_01101),
  (fc (-8) :: [f3 10, f3 8, fd 2, fd 2, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_111101],
  eL1_11101), (fc (-4) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 4,
  cMV0p_121101], eL1_21101), (fc (-4) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 4, fd 5, fm,
  ft 0, ft 4, cMV0p_110201], eL1_10201), (fc (4) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5,
  fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101201], eL1_01201), (fc (-4) :: [f3 10, f3 8, fd 2, fd 2,
  fd 3, fd 4, fd 4, fd 5, fm, ft 0, ft 4, cMV0p_111201], eL1_11201), (fc (8) :: [f3 10, f3 8,
  fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100011], eL1_00011), (fc (-4) ::
  [f3 10, f3 8, fd 2, fd 3, fd 4, fd 5, ft 0, ft 4, ft 4, cMV0p_110011], eL1_10011), (fc (4) ::
  [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, ft 4, ft 4, cMV0p_120011], eL1_20011), (fc (8) ::
  [f3 10, f3 8, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101011], eL1_01011)]

theorem hzMV0p_2 {d t : ℝ} (h : Gen d t) : ∀ z ∈ zMV0p_2, cmbs (probTwo.value d t) (d : ℂ) (t : ℂ)
  z.2 = 0 := List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10101, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_20101, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_01101, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11101,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_21101, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_10201, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_01201, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11201,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00011, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_10011, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_20011, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_01011, List.forall_mem_nil
  _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The relations used in an elimination, with their factors. -/
def zMV0p_3 : List (List PolyXY × List (List PolyXY × CombL)) := [(fc (2) :: [f3 8, fd 2, fd 2,
  fd 4, fd 5, ft 0, ft 4, ft 4, cMV0p_111011], eL1_11011), (fc (-2) :: [f3 10, f3 8, fd 2, fd 2,
  fd 3, fd 4, fd 5, ft 4, cMV0p_121011], eL1_21011), (fc (-8) :: [fd 2, fd 2, fd 3, fd 4, fd 5,
  fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100111], eL1_00111), (fc (-4) :: [f3 8, fd 2, fd 2, fd 4,
  fd 5, fm, ft 0, ft 4, ft 4, cMV0p_110111], eL1_10111), (fc (2) :: [f3 10, f3 8, fd 2, fd 2,
  fd 4, fd 5, ft 4, cMV0p_120111], eL1_20111), (fc (-4) :: [f3 8, fd 2, fd 2, fd 3, fd 4, fd 5,
  fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101111], eL1_01111), (fc (-2) :: [f3 10, f3 8, fd 2, fd 2,
  fd 3, fd 5, ft 0, ft 4, cMV0p_111111], eL1_11111), (fc (-4) :: [f3 8, fd 2, fd 2, fd 3, fd 4,
  fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100211], eL1_00211), (fc (4) :: [f3 10, f3 8, fd 2,
  fd 2, fd 3, fd 4, fd 5, ft 4, cMV0p_110211], eL1_10211), (fc (2) :: [f3 10, f3 8, fd 2, fd 2,
  fd 3, fd 4, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101211], eL1_01211), (fc (-2) :: [f3 10, f3 8,
  fd 2, fd 2, fd 3, fd 4, cMV0p_111211], eL1_11211), (fc (4) :: [f3 10, f3 8, fd 2, fd 3, fd 3,
  fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100021], eL1_00021)]

theorem hzMV0p_3 {d t : ℝ} (h : Gen d t) : ∀ z ∈ zMV0p_3, cmbs (probTwo.value d t) (d : ℂ) (t : ℂ)
  z.2 = 0 := List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11011, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_21011, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_00111, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10111,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_20111, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_01111, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_11111, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00211,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10211, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_01211, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_11211, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00021, List.forall_mem_nil
  _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The relations used in an elimination, with their factors. -/
def zMV0p_4 : List (List PolyXY × List (List PolyXY × CombL)) := [(fc (-4) :: [f3 10, f3 8, fd 2,
  fd 3, fd 3, fd 4, fd 5, ft 0, ft 4, ft 4, cMV0p_110021], eL1_10021), (fc (4) :: [f3 10, f3 8,
  fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101021], eL1_01021), (fc (-2) ::
  [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, ft 0, ft 4, cMV0p_111021], eL1_11021), (fc (-4) ::
  [f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100121], eL1_00121),
  (fc (2) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101121],
  eL1_01121), (fc (-2) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, cMV0p_111121], eL1_11121),
  (fc (-8) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4,
  cMV0p_110002], eL1_10002), (fc (8) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0,
  ft 0, ft 4, ft 4, cMV0p_111002], eL1_11002), (fc (8) :: [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4,
  fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100102], eL1_00102), (fc (8) :: [f3 10, f3 8, fd 2,
  fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_110102], eL1_10102), (fc (8) ::
  [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101102],
  eL1_01102), (fc (-8) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4,
  cMV0p_111102], eL1_11102)]

theorem hzMV0p_4 {d t : ℝ} (h : Gen d t) : ∀ z ∈ zMV0p_4, cmbs (probTwo.value d t) (d : ℂ) (t : ℂ)
  z.2 = 0 := List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_10021, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_01021, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_11021, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00121,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_01121, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_11121, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_10002, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11002,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00102, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_10102, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_01102, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11102, List.forall_mem_nil
  _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The relations used in an elimination, with their factors. -/
def zMV0p_5 : List (List PolyXY × List (List PolyXY × CombL)) := [(fc (-8) :: [f3 10, f3 8, fd 2,
  fd 3, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_100012], eL1_00012), (fc (4) ::
  [f3 10, f3 8, fd 2, fd 3, fd 3, fd 4, fd 5, ft 0, ft 4, ft 4, cMV0p_110012], eL1_10012),
  (fc (-4) :: [f3 10, f3 8, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4, cMV0p_101012],
  eL1_01012), (fc (1) :: [f3 10, f3 8, fd 2, fd 2, fd 4, fd 5, ft 0, ft 4, cMV0p_111012],
  eL1_11012), (fc (4) :: [f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4,
  cMV0p_100112], eL1_00112), (fc (-4) :: [f3 10, f3 8, fd 2, fd 2, fd 3, fd 4, fd 5, fm, ft 0,
  ft 4, ft 4, cMV0p_110112], eL1_10112), ([yMV0p_130030], eqC 68719908457 68720092777),
  ([yMV0p_110230], eqC 68719908967 68720093287), ([yMV0p_100330], eqC 68719909222 68720093542),
  ([yMV0p_100033], eqC 68720105062 68720093542)]

theorem hzMV0p_5 {d t : ℝ} (h : Gen d t) : ∀ z ∈ zMV0p_5, cmbs (probTwo.value d t) (d : ℂ) (t : ℂ)
  z.2 = 0 := List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00012, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_10012, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h)
  chkL1_01012, List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_11012,
  List.forall_mem_cons.2 ⟨checkC_sound (goodTwo h) chkL1_00112, List.forall_mem_cons.2
  ⟨checkC_sound (goodTwo h) chkL1_10112, List.forall_mem_cons.2 ⟨pt1_30030 h,
  List.forall_mem_cons.2 ⟨pt1_10230 h, List.forall_mem_cons.2 ⟨pt1_00330 h, List.forall_mem_cons.2
  ⟨pt1_00033 h, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The relations used in an elimination, with their factors. -/
def zMV0p : List (List PolyXY × List (List PolyXY × CombL)) := zMV0p_0 ++ (zMV0p_1 ++ (zMV0p_2 ++
  (zMV0p_3 ++ (zMV0p_4 ++ zMV0p_5))))

/-- The labels of a check, as a tree. -/
def uMV0p : T := .nd 68719965799 (.nd 68719904377 (.nd 68719900535 (.nd 68719900295 (.nd
  68719900279 (.nd 68719900264 (.nd 68719900263 (.lf 68719900263 0 0) (.lf 68719900264 0 0)) (.lf
  68719900279 0 0)) (.nd 68719900280 (.lf 68719900280 0 0) (.lf 68719900295 0 0))) (.nd
  68719900520 (.nd 68719900519 (.nd 68719900518 (.lf 68719900518 0 0) (.lf 68719900519 0 0)) (.lf
  68719900520 0 0)) (.nd 68719900534 (.lf 68719900534 0 0) (.lf 68719900535 0 0)))) (.nd
  68719900790 (.nd 68719900774 (.nd 68719900550 (.nd 68719900536 (.lf 68719900536 0 0) (.lf
  68719900550 0 0)) (.lf 68719900774 0 0)) (.nd 68719900775 (.lf 68719900775 0 0) (.lf 68719900790
  0 0))) (.nd 68719904375 (.nd 68719904359 (.nd 68719900791 (.lf 68719900791 0 0) (.lf 68719904359
  0 0)) (.lf 68719904375 0 0)) (.nd 68719904376 (.lf 68719904376 0 0) (.lf 68719904377 0 0)))))
  (.nd 68719961719 (.nd 68719908457 (.nd 68719904630 (.nd 68719904615 (.nd 68719904614 (.lf
  68719904614 0 0) (.lf 68719904615 0 0)) (.lf 68719904630 0 0)) (.nd 68719904631 (.lf 68719904631
  0 0) (.lf 68719908457 0 0))) (.nd 68719909222 (.nd 68719908967 (.nd 68719908472 (.lf 68719908472
  0 0) (.lf 68719908967 0 0)) (.lf 68719909222 0 0)) (.nd 68719961703 (.lf 68719961703 0 0) (.lf
  68719961719 0 0)))) (.nd 68719961976 (.nd 68719961974 (.nd 68719961960 (.nd 68719961959 (.lf
  68719961959 0 0) (.lf 68719961960 0 0)) (.lf 68719961974 0 0)) (.nd 68719961975 (.lf 68719961975
  0 0) (.lf 68719961976 0 0))) (.nd 68719962231 (.nd 68719962230 (.nd 68719962215 (.lf 68719962215
  0 0) (.lf 68719962230 0 0)) (.lf 68719962231 0 0)) (.nd 68719965798 (.lf 68719965798 0 0) (.lf
  68719965799 0 0)))))) (.nd 68719970151 (.nd 68719966310 (.nd 68719966054 (.nd 68719965815 (.nd
  68719965814 (.nd 68719965800 (.lf 68719965800 0 0) (.lf 68719965814 0 0)) (.lf 68719965815 0 0))
  (.nd 68719965816 (.lf 68719965816 0 0) (.lf 68719966054 0 0))) (.nd 68719966070 (.nd 68719966056
  (.nd 68719966055 (.lf 68719966055 0 0) (.lf 68719966056 0 0)) (.lf 68719966070 0 0)) (.nd
  68719966071 (.lf 68719966071 0 0) (.lf 68719966310 0 0)))) (.nd 68719969895 (.nd 68719966327
  (.nd 68719966326 (.nd 68719966311 (.lf 68719966311 0 0) (.lf 68719966326 0 0)) (.lf 68719966327
  0 0)) (.nd 68719969894 (.lf 68719969894 0 0) (.lf 68719969895 0 0))) (.nd 68719969911 (.nd
  68719969910 (.nd 68719969896 (.lf 68719969896 0 0) (.lf 68719969910 0 0)) (.lf 68719969911 0 0))
  (.nd 68719970150 (.lf 68719970150 0 0) (.lf 68719970151 0 0))))) (.nd 68720031334 (.nd
  68720027255 (.nd 68719970406 (.nd 68719970167 (.nd 68719970166 (.lf 68719970166 0 0) (.lf
  68719970167 0 0)) (.lf 68719970406 0 0)) (.nd 68720027239 (.lf 68720027239 0 0) (.lf 68720027255
  0 0))) (.nd 68720027510 (.nd 68720027495 (.nd 68720027494 (.lf 68720027494 0 0) (.lf 68720027495
  0 0)) (.lf 68720027510 0 0)) (.nd 68720027511 (.lf 68720027511 0 0) (.lf 68720031334 0 0))))
  (.nd 68720031591 (.nd 68720031351 (.nd 68720031350 (.nd 68720031335 (.lf 68720031335 0 0) (.lf
  68720031350 0 0)) (.lf 68720031351 0 0)) (.nd 68720031590 (.lf 68720031590 0 0) (.lf 68720031591
  0 0))) (.nd 68720093287 (.nd 68720092777 (.lf 68720092777 0 0) (.lf 68720093287 0 0)) (.nd
  68720093542 (.lf 68720093542 0 0) (.lf 68720105062 0 0))))))

theorem redMV0p : checkI 73 24 uMV0p (([fc (8), f3 10, f3 8, fd 2, fd 2, fd 3, fd 3, fd 4, fd 4,
  fd 4, fd 5, fm, ft 0, ft 0, ft 4, ft 4], vMV0p) :: (fc (-1) :: [fc (-8), fd 1, fd 2, fd 2, fd 2,
  fd 3, fd 3, fd 4, fd 5, fd 5, ft 0, ft 0, ft 0, ft 0, ft 2, ft 4, ft 4, ft 4], keys 1 wMV0p) ::
  flatC zMV0p) = true := by decide +kernel

/-- The reduced factor. -/
theorem valMV0p {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dMV0p *
  wM (f2aV0pTarget ++ ctF2aV0pRem) (f2bV0pTarget ++ ctF2bV0pRem) d t = LabList.val probTwo d t 1
  wMV0p := by
  rw [val_keys (P := probTwo) (k := 1) rfl (by decide) (l := wMV0p) (by decide +kernel), wM_eq (A
    := (f2aV0pTarget ++ ctF2aV0pRem)) (B := (f2bV0pTarget ++ ctF2bV0pRem)) (by decide +kernel)]
  have h1 := checkC_sound (goodTwo h) chkMV0p
  simp only [cmbs_cons, cmbs_nil, add_zero] at h1
  refine reduce_sound (Z := zMV0p) h redMV0p (q := qMV0p) (W' := 100) (D' := 21) ?_ ?_
    (by decide +kernel) (by isFacs)
  · simp only [cmbs_cons, cmbs_nil, add_zero]
    rw [add_comm]
    exact h1
  · exact List.forall_mem_append.2 ⟨hzMV0p_0 h, List.forall_mem_append.2 ⟨hzMV0p_1 h,
    List.forall_mem_append.2 ⟨hzMV0p_2 h, List.forall_mem_append.2 ⟨hzMV0p_3 h,
    List.forall_mem_append.2 ⟨hzMV0p_4 h, hzMV0p_5 h⟩⟩⟩⟩⟩

end QED.FourLoop.SetThree.Num.CtRed
