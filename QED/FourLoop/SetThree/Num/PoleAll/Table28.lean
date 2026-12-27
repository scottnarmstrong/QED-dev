/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone28
public import QED.FourLoop.SetThree.Num.PoleAll.Cone29
public import QED.FourLoop.SetThree.Num.PoleAll.Cone30

/-!
# Classes of faces: tables of the pole orders

For the classes 61 to 63 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP61 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 32)
  (nat_lit 9) (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 512) (nat_lit 17)
  (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf))) (nat_lit 4097) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128) (nat_lit 10) (.node .leaf
  (nat_lit 4352) (nat_lit 18) .leaf)) (nat_lit 4608) (nat_lit 18) (.node (.node .leaf (nat_lit
  8208) (nat_lit 26) .leaf) (nat_lit 8448) (nat_lit 26) (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf)))) (nat_lit 131072) (nat_lit 33) (.node (.node (.node (.node .leaf (nat_lit 1048576)
  (nat_lit 41) .leaf) (nat_lit 2097152) (nat_lit 41) (.node .leaf (nat_lit 16777216) (nat_lit 49)
  .leaf)) (nat_lit 16777217) (nat_lit 2) (.node (.node .leaf (nat_lit 16842752) (nat_lit 34)
  .leaf) (nat_lit 16908288) (nat_lit 34) (.node .leaf (nat_lit 17825792) (nat_lit 42) .leaf)))
  (nat_lit 18874368) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 33554433) (nat_lit 50)
  .leaf) (nat_lit 33619968) (nat_lit 50) (.node .leaf (nat_lit 33685504) (nat_lit 34) .leaf))
  (nat_lit 34603008) (nat_lit 50) (.node (.node .leaf (nat_lit 34668544) (nat_lit 50) .leaf)
  (nat_lit 35651584) (nat_lit 42) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf)))))
  (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node (.node (.node .leaf (nat_lit 4294967312)
  (nat_lit 10) .leaf) (nat_lit 4294967328) (nat_lit 10) (.node .leaf (nat_lit 4295032832) (nat_lit
  34) .leaf)) (nat_lit 4295098368) (nat_lit 34) (.node (.node .leaf (nat_lit 4563402752) (nat_lit
  58) .leaf) (nat_lit 8589934608) (nat_lit 66) (.node .leaf (nat_lit 8589934624) (nat_lit 10)
  .leaf))) (nat_lit 8590000128) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 8590000144)
  (nat_lit 66) .leaf) (nat_lit 8590065664) (nat_lit 34) (.node .leaf (nat_lit 8858370048) (nat_lit
  66) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node .leaf (nat_lit 68719476992)
  (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) (.node .leaf (nat_lit 68720525312)
  (nat_lit 42) .leaf)))) (nat_lit 68721573888) (nat_lit 42) (.node (.node (.node (.node .leaf
  (nat_lit 68987912192) (nat_lit 58) .leaf) (nat_lit 137438953728) (nat_lit 74) (.node .leaf
  (nat_lit 137438953984) (nat_lit 18) .leaf)) (nat_lit 137440002048) (nat_lit 74) (.node (.node
  .leaf (nat_lit 137440002304) (nat_lit 74) .leaf) (nat_lit 137441050624) (nat_lit 42) (.node
  .leaf (nat_lit 137707388928) (nat_lit 74) .leaf))) (nat_lit 1099511627776) (nat_lit 81) (.node
  (.node (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186044432)
  (nat_lit 10) (.node .leaf (nat_lit 17592186044448) (nat_lit 10) .leaf)) (nat_lit 17592187092992)
  (nat_lit 42) (.node (.node .leaf (nat_lit 17592188141568) (nat_lit 42) .leaf) (nat_lit
  18691697672192) (nat_lit 82) (.node .leaf (nat_lit 35184372088848) (nat_lit 90) .leaf))))))
  (nat_lit 35184372088864) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  35184373137408) (nat_lit 90) .leaf) (nat_lit 35184373137424) (nat_lit 90) (.node .leaf (nat_lit
  35184374185984) (nat_lit 42) .leaf)) (nat_lit 36283883716608) (nat_lit 90) (.node (.node .leaf
  (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit 281474976710912) (nat_lit 18) (.node
  .leaf (nat_lit 281474976711168) (nat_lit 18) .leaf))) (nat_lit 281474976776192) (nat_lit 34)
  (.node (.node (.node .leaf (nat_lit 281474976841728) (nat_lit 34) .leaf) (nat_lit
  282574488338432) (nat_lit 82) (.node .leaf (nat_lit 562949953421568) (nat_lit 98) .leaf))
  (nat_lit 562949953421824) (nat_lit 18) (.node (.node .leaf (nat_lit 562949953486848) (nat_lit
  98) .leaf) (nat_lit 562949953487104) (nat_lit 98) (.node .leaf (nat_lit 562949953552384)
  (nat_lit 34) .leaf)))) (nat_lit 564049465049088) (nat_lit 98) (.node (.node (.node (.node .leaf
  (nat_lit 4503599627370496) (nat_lit 105) .leaf) (nat_lit 4503599627370512) (nat_lit 10) (.node
  .leaf (nat_lit 4503599627370528) (nat_lit 10) .leaf)) (nat_lit 4503599627370752) (nat_lit 18)
  (.node (.node .leaf (nat_lit 4503599627371008) (nat_lit 18) .leaf) (nat_lit 4503599627374592)
  (nat_lit 26) (.node .leaf (nat_lit 4503599627374608) (nat_lit 11) .leaf))) (nat_lit
  4503599627374624) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4503599627374848) (nat_lit
  19) .leaf) (nat_lit 4503599627375104) (nat_lit 19) (.node .leaf (nat_lit 4503599627378689)
  (nat_lit 26) .leaf)) (nat_lit 4503599627378704) (nat_lit 27) (.node (.node .leaf (nat_lit
  4503599627378720) (nat_lit 11) .leaf) (nat_lit 4503599627378944) (nat_lit 27) (.node .leaf
  (nat_lit 4503599627378960) (nat_lit 27) .leaf))))) (nat_lit 4503599627379200) (nat_lit 19)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4503599627436032) (nat_lit 34) .leaf) (nat_lit
  4503599627501568) (nat_lit 34) (.node .leaf (nat_lit 4503599628419072) (nat_lit 42) .leaf))
  (nat_lit 4503599629467648) (nat_lit 42) (.node (.node .leaf (nat_lit 4503599644147712) (nat_lit
  50) .leaf) (nat_lit 4503599644151809) (nat_lit 3) (.node .leaf (nat_lit 4503599644213248)
  (nat_lit 35) .leaf))) (nat_lit 4503599644278784) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 4503599645196288) (nat_lit 43) .leaf) (nat_lit 4503599646244864) (nat_lit 43) (.node
  .leaf (nat_lit 4503599660924929) (nat_lit 50) .leaf)) (nat_lit 4503599660990464) (nat_lit 51)
  (.node (.node .leaf (nat_lit 4503599661056000) (nat_lit 35) .leaf) (nat_lit 4503599661973504)
  (nat_lit 51) (.node .leaf (nat_lit 4503599662039040) (nat_lit 51) .leaf)))) (nat_lit
  4503599663022080) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4503603922337792)
  (nat_lit 66) .leaf) (nat_lit 4503603922337808) (nat_lit 11) (.node .leaf (nat_lit
  4503603922337824) (nat_lit 11) .leaf)) (nat_lit 4503603922341920) (nat_lit 11) (.node (.node
  .leaf (nat_lit 4503603922403328) (nat_lit 35) .leaf) (nat_lit 4503603922468864) (nat_lit 35)
  (.node .leaf (nat_lit 4503603939246080) (nat_lit 35) .leaf))) (nat_lit 4503608217305104)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 4503608217305120) (nat_lit 11) .leaf) (nat_lit
  4503608217370624) (nat_lit 67) (.node .leaf (nat_lit 4503608217370640) (nat_lit 67) .leaf))
  (nat_lit 4503608217436160) (nat_lit 35) (.node (.node .leaf (nat_lit 4503608485740544) (nat_lit
  66) .leaf) (nat_lit 4503668346847232) (nat_lit 74) (.node .leaf (nat_lit 4503668346847488)
  (nat_lit 19) .leaf))))))) (nat_lit 4503668346847744) (nat_lit 19) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4503668346851840) (nat_lit 19) .leaf) (nat_lit
  4503668347895808) (nat_lit 43) (.node .leaf (nat_lit 4503668348944384) (nat_lit 43) .leaf))
  (nat_lit 4503668365721600) (nat_lit 43) (.node (.node .leaf (nat_lit 4503672910249984) (nat_lit
  59) .leaf) (nat_lit 4503737066324224) (nat_lit 75) (.node .leaf (nat_lit 4503737066324480)
  (nat_lit 19) .leaf))) (nat_lit 4503737067372544) (nat_lit 75) (.node (.node (.node .leaf
  (nat_lit 4503737067372800) (nat_lit 75) .leaf) (nat_lit 4503737068421120) (nat_lit 43) (.node
  .leaf (nat_lit 4503737334759424) (nat_lit 74) .leaf)) (nat_lit 4521191813414912) (nat_lit 90)
  (.node (.node .leaf (nat_lit 4521191813414928) (nat_lit 11) .leaf) (nat_lit 4521191813414944)
  (nat_lit 11) (.node .leaf (nat_lit 4521191813419040) (nat_lit 11) .leaf)))) (nat_lit
  4521191814463488) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4521191815512064)
  (nat_lit 43) .leaf) (nat_lit 4521191832289280) (nat_lit 43) (.node .leaf (nat_lit
  4521196108382240) (nat_lit 11) .leaf)) (nat_lit 4521260534988800) (nat_lit 43) (.node (.node
  .leaf (nat_lit 4538783999459344) (nat_lit 91) .leaf) (nat_lit 4538783999459360) (nat_lit 11)
  (.node .leaf (nat_lit 4538784000507904) (nat_lit 91) .leaf))) (nat_lit 4538784000507920)
  (nat_lit 91) (.node (.node (.node .leaf (nat_lit 4538784001556480) (nat_lit 43) .leaf) (nat_lit
  4539883511087104) (nat_lit 90) (.node .leaf (nat_lit 4785074604081152) (nat_lit 98) .leaf))
  (nat_lit 4785074604081408) (nat_lit 19) (.node (.node .leaf (nat_lit 4785074604081664) (nat_lit
  19) .leaf) (nat_lit 4785074604085760) (nat_lit 19) (.node .leaf (nat_lit 4785074604146688)
  (nat_lit 35) .leaf))))) (nat_lit 4785074604212224) (nat_lit 35) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4785074620989440) (nat_lit 35) .leaf) (nat_lit 4785078899179520) (nat_lit
  35) (.node .leaf (nat_lit 4785143323558400) (nat_lit 19) .leaf)) (nat_lit 4803766301753344)
  (nat_lit 83) (.node (.node .leaf (nat_lit 5066549580792064) (nat_lit 99) .leaf) (nat_lit
  5066549580792320) (nat_lit 19) (.node .leaf (nat_lit 5066549580857344) (nat_lit 99) .leaf)))
  (nat_lit 5066549580857600) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 5066549580922880)
  (nat_lit 35) .leaf) (nat_lit 5067649092419584) (nat_lit 98) (.node .leaf (nat_lit
  9007199254740992) (nat_lit 105) .leaf)) (nat_lit 9007199254741008) (nat_lit 106) (.node (.node
  .leaf (nat_lit 9007199254741248) (nat_lit 106) .leaf) (nat_lit 9007199254745088) (nat_lit 106)
  (.node .leaf (nat_lit 9007199254745104) (nat_lit 107) .leaf)))) (nat_lit 9007199254745344)
  (nat_lit 107) (.node (.node (.node (.node .leaf (nat_lit 9007199254749200) (nat_lit 27) .leaf)
  (nat_lit 9007199254749216) (nat_lit 11) (.node .leaf (nat_lit 9007199254749440) (nat_lit 27)
  .leaf)) (nat_lit 9007199254749456) (nat_lit 27) (.node (.node .leaf (nat_lit 9007199254749696)
  (nat_lit 19) .leaf) (nat_lit 9007199254806528) (nat_lit 106) (.node .leaf (nat_lit
  9007199255789568) (nat_lit 106) .leaf))) (nat_lit 9007199271518208) (nat_lit 106) (.node (.node
  (.node .leaf (nat_lit 9007199271522304) (nat_lit 106) .leaf) (nat_lit 9007199271526401) (nat_lit
  27) (.node .leaf (nat_lit 9007199271583744) (nat_lit 107) .leaf)) (nat_lit 9007199272566784)
  (nat_lit 107) (.node (.node .leaf (nat_lit 9007199288295424) (nat_lit 50) .leaf) (nat_lit
  9007199288299521) (nat_lit 51) (.node .leaf (nat_lit 9007199288360960) (nat_lit 51) .leaf))))))
  (nat_lit 9007199288426496) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  9007199289344000) (nat_lit 51) .leaf) (nat_lit 9007199289409536) (nat_lit 51) (.node .leaf
  (nat_lit 9007199290392576) (nat_lit 43) .leaf)) (nat_lit 9007203549708288) (nat_lit 106) (.node
  (.node .leaf (nat_lit 9007203549708304) (nat_lit 107) .leaf) (nat_lit 9007203549712400) (nat_lit
  107) (.node .leaf (nat_lit 9007203549712416) (nat_lit 11) .leaf))) (nat_lit 9007203549716512)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 9007203549773824) (nat_lit 107) .leaf) (nat_lit
  9007203566551040) (nat_lit 107) (.node .leaf (nat_lit 9007203566616576) (nat_lit 35) .leaf))
  (nat_lit 9007203583393792) (nat_lit 35) (.node (.node .leaf (nat_lit 9007207844675600) (nat_lit
  67) .leaf) (nat_lit 9007207844675616) (nat_lit 11) (.node .leaf (nat_lit 9007207844679712)
  (nat_lit 11) .leaf)))) (nat_lit 9007207844741120) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 9007207844741136) (nat_lit 67) .leaf) (nat_lit 9007207844806656) (nat_lit 35) (.node
  .leaf (nat_lit 9007207861583872) (nat_lit 35) .leaf)) (nat_lit 9007267974217728) (nat_lit 106)
  (.node (.node .leaf (nat_lit 9007267974217984) (nat_lit 107) .leaf) (nat_lit 9007267974222080)
  (nat_lit 107) (.node .leaf (nat_lit 9007267974222336) (nat_lit 19) .leaf))) (nat_lit
  9007267974226432) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 9007267975266304) (nat_lit
  107) .leaf) (nat_lit 9007267992043520) (nat_lit 107) (.node .leaf (nat_lit 9007267993092096)
  (nat_lit 43) .leaf)) (nat_lit 9007268009869312) (nat_lit 43) (.node (.node .leaf (nat_lit
  9007272269185024) (nat_lit 106) .leaf) (nat_lit 9007276832587776) (nat_lit 67) (.node .leaf
  (nat_lit 9007336693694464) (nat_lit 74) .leaf))))) (nat_lit 9007336693694720) (nat_lit 75)
  (.node (.node (.node (.node (.node .leaf (nat_lit 9007336693694976) (nat_lit 19) .leaf) (nat_lit
  9007336693699072) (nat_lit 19) (.node .leaf (nat_lit 9007336694743040) (nat_lit 75) .leaf))
  (nat_lit 9007336694743296) (nat_lit 75) (.node (.node .leaf (nat_lit 9007336695791616) (nat_lit
  43) .leaf) (nat_lit 9007336712568832) (nat_lit 43) (.node .leaf (nat_lit 9007341257097216)
  (nat_lit 75) .leaf))) (nat_lit 9024791440785408) (nat_lit 106) (.node (.node (.node .leaf
  (nat_lit 9024791440785424) (nat_lit 107) .leaf) (nat_lit 9024791440789520) (nat_lit 107) (.node
  .leaf (nat_lit 9024791440789536) (nat_lit 11) .leaf)) (nat_lit 9024791440793632) (nat_lit 11)
  (.node (.node .leaf (nat_lit 9024791441833984) (nat_lit 107) .leaf) (nat_lit 9024791458611200)
  (nat_lit 107) (.node .leaf (nat_lit 9024791459659776) (nat_lit 43) .leaf)))) (nat_lit
  9024791476436992) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 9024795735752720)
  (nat_lit 107) .leaf) (nat_lit 9024795735752736) (nat_lit 11) (.node .leaf (nat_lit
  9024800030720032) (nat_lit 11) .leaf)) (nat_lit 9024860161310720) (nat_lit 107) (.node (.node
  .leaf (nat_lit 9024860162359296) (nat_lit 43) .leaf) (nat_lit 9024928881836032) (nat_lit 43)
  (.node .leaf (nat_lit 9042383626829840) (nat_lit 91) .leaf))) (nat_lit 9042383626829856)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 9042383626833952) (nat_lit 11) .leaf) (nat_lit
  9042383627878400) (nat_lit 91) (.node .leaf (nat_lit 9042383627878416) (nat_lit 91) .leaf))
  (nat_lit 9042383628926976) (nat_lit 43) (.node (.node .leaf (nat_lit 9042383645704192) (nat_lit
  43) .leaf) (nat_lit 9042387921797152) (nat_lit 11) (.node .leaf (nat_lit 9042452348403712)
  (nat_lit 43) .leaf)))))))) (nat_lit 9288674231451648) (nat_lit 106) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 9288674231451904) (nat_lit 107) .leaf) (nat_lit
  9288674231456000) (nat_lit 107) (.node .leaf (nat_lit 9288674231456256) (nat_lit 19) .leaf))
  (nat_lit 9288674231460352) (nat_lit 19) (.node (.node .leaf (nat_lit 9288674231517184) (nat_lit
  107) .leaf) (nat_lit 9288674248294400) (nat_lit 107) (.node .leaf (nat_lit 9288674248359936)
  (nat_lit 35) .leaf))) (nat_lit 9288674265137152) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 9288678526484480) (nat_lit 107) .leaf) (nat_lit 9288678526550016) (nat_lit 35) (.node
  .leaf (nat_lit 9288682821517312) (nat_lit 35) .leaf)) (nat_lit 9288742950928640) (nat_lit 107)
  (.node (.node .leaf (nat_lit 9288742950928896) (nat_lit 19) .leaf) (nat_lit 9288811670405632)
  (nat_lit 19) (.node .leaf (nat_lit 9306266417496064) (nat_lit 106) .leaf)))) (nat_lit
  9324958115168256) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 9570149208162304)
  (nat_lit 98) .leaf) (nat_lit 9570149208162560) (nat_lit 99) (.node .leaf (nat_lit
  9570149208162816) (nat_lit 19) .leaf)) (nat_lit 9570149208166912) (nat_lit 19) (.node (.node
  .leaf (nat_lit 9570149208227840) (nat_lit 99) .leaf) (nat_lit 9570149208228096) (nat_lit 99)
  (.node .leaf (nat_lit 9570149208293376) (nat_lit 35) .leaf))) (nat_lit 9570149225070592)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 9570153503260672) (nat_lit 35) .leaf) (nat_lit
  9570217927639552) (nat_lit 19) (.node .leaf (nat_lit 9588840905834496) (nat_lit 99) .leaf))
  (nat_lit 13510798882115584) (nat_lit 106) (.node (.node .leaf (nat_lit 13510798882115600)
  (nat_lit 107) .leaf) (nat_lit 13510798882115840) (nat_lit 107) (.node .leaf (nat_lit
  13510798882119696) (nat_lit 27) .leaf))))) (nat_lit 13510798882119936) (nat_lit 27) (.node
  (.node (.node (.node (.node .leaf (nat_lit 13510798898888704) (nat_lit 106) .leaf) (nat_lit
  13510798898892800) (nat_lit 106) (.node .leaf (nat_lit 13510798898954240) (nat_lit 107) .leaf))
  (nat_lit 13510798899937280) (nat_lit 107) (.node (.node .leaf (nat_lit 13510798915670016)
  (nat_lit 50) .leaf) (nat_lit 13510798915674113) (nat_lit 27) (.node .leaf (nat_lit
  13510798915731456) (nat_lit 51) .leaf))) (nat_lit 13510798916714496) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 13510803177078784) (nat_lit 106) .leaf) (nat_lit 13510803177078800)
  (nat_lit 107) (.node .leaf (nat_lit 13510803177082880) (nat_lit 106) .leaf)) (nat_lit
  13510803177082896) (nat_lit 107) (.node (.node .leaf (nat_lit 13510803177086992) (nat_lit 27)
  .leaf) (nat_lit 13510803177144320) (nat_lit 107) (.node .leaf (nat_lit 13510803193856000)
  (nat_lit 106) .leaf)))) (nat_lit 13510803193860096) (nat_lit 106) (.node (.node (.node (.node
  .leaf (nat_lit 13510803193860112) (nat_lit 107) .leaf) (nat_lit 13510803193864208) (nat_lit 27)
  (.node .leaf (nat_lit 13510803193921536) (nat_lit 107) .leaf)) (nat_lit 13510803193925632)
  (nat_lit 107) (.node (.node .leaf (nat_lit 13510803210698752) (nat_lit 51) .leaf) (nat_lit
  13510803210702848) (nat_lit 51) (.node .leaf (nat_lit 13510807472046096) (nat_lit 67) .leaf)))
  (nat_lit 13510807472050192) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 13510807472054304)
  (nat_lit 11) .leaf) (nat_lit 13510807472111616) (nat_lit 67) (.node .leaf (nat_lit
  13510807488888832) (nat_lit 67) .leaf)) (nat_lit 13510807488892944) (nat_lit 67) (.node (.node
  .leaf (nat_lit 13510807505731584) (nat_lit 35) .leaf) (nat_lit 13510867601588224) (nat_lit 106)
  (.node .leaf (nat_lit 13510867601588480) (nat_lit 107) .leaf)))))) (nat_lit 13510867601592320)
  (nat_lit 106) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13510867601592576)
  (nat_lit 107) .leaf) (nat_lit 13510867601596672) (nat_lit 27) (.node .leaf (nat_lit
  13510867602636800) (nat_lit 107) .leaf)) (nat_lit 13510867618365440) (nat_lit 106) (.node (.node
  .leaf (nat_lit 13510867618369536) (nat_lit 106) .leaf) (nat_lit 13510867618369792) (nat_lit 107)
  (.node .leaf (nat_lit 13510867618373888) (nat_lit 27) .leaf))) (nat_lit 13510867619414016)
  (nat_lit 107) (.node (.node (.node .leaf (nat_lit 13510867619418112) (nat_lit 107) .leaf)
  (nat_lit 13510867636191232) (nat_lit 51) (.node .leaf (nat_lit 13510867636195328) (nat_lit 51)
  .leaf)) (nat_lit 13510871896555520) (nat_lit 106) (.node (.node .leaf (nat_lit
  13510871896559616) (nat_lit 106) .leaf) (nat_lit 13510871896559632) (nat_lit 107) (.node .leaf
  (nat_lit 13510871896559872) (nat_lit 107) .leaf)))) (nat_lit 13510871896563984) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 13510871913332736) (nat_lit 106) .leaf) (nat_lit
  13510871913336832) (nat_lit 106) (.node .leaf (nat_lit 13510871913398272) (nat_lit 107) .leaf))
  (nat_lit 13510871914381312) (nat_lit 107) (.node (.node .leaf (nat_lit 13510871931224064)
  (nat_lit 51) .leaf) (nat_lit 13510876191526928) (nat_lit 67) (.node .leaf (nat_lit
  13510876208365568) (nat_lit 67) .leaf))) (nat_lit 13510936321065216) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 13510936321069312) (nat_lit 75) .leaf) (nat_lit 13510936321073664)
  (nat_lit 19) (.node .leaf (nat_lit 13510936322113536) (nat_lit 75) .leaf)) (nat_lit
  13510936338890752) (nat_lit 75) (.node (.node .leaf (nat_lit 13510936338895104) (nat_lit 75)
  .leaf) (nat_lit 13510936356716544) (nat_lit 43) (.node .leaf (nat_lit 13510940616032256)
  (nat_lit 74) .leaf))))) (nat_lit 13510940616036608) (nat_lit 75) (.node (.node (.node (.node
  (.node .leaf (nat_lit 13510940633858048) (nat_lit 75) .leaf) (nat_lit 13510945179435008)
  (nat_lit 67) (.node .leaf (nat_lit 13528391068155904) (nat_lit 106) .leaf)) (nat_lit
  13528391068155920) (nat_lit 107) (.node (.node .leaf (nat_lit 13528391068160000) (nat_lit 106)
  .leaf) (nat_lit 13528391068160016) (nat_lit 107) (.node .leaf (nat_lit 13528391068164112)
  (nat_lit 27) .leaf))) (nat_lit 13528391069204480) (nat_lit 107) (.node (.node (.node .leaf
  (nat_lit 13528391084933120) (nat_lit 106) .leaf) (nat_lit 13528391084937216) (nat_lit 106)
  (.node .leaf (nat_lit 13528391084937232) (nat_lit 107) .leaf)) (nat_lit 13528391084941328)
  (nat_lit 27) (.node (.node .leaf (nat_lit 13528391085981696) (nat_lit 107) .leaf) (nat_lit
  13528391085985792) (nat_lit 107) (.node .leaf (nat_lit 13528391102758912) (nat_lit 51) .leaf))))
  (nat_lit 13528391102763008) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  13528395363123200) (nat_lit 106) .leaf) (nat_lit 13528395363123216) (nat_lit 107) (.node .leaf
  (nat_lit 13528395363131424) (nat_lit 11) .leaf)) (nat_lit 13528395379900432) (nat_lit 107)
  (.node (.node .leaf (nat_lit 13528395379904528) (nat_lit 107) .leaf) (nat_lit 13528395379965952)
  (nat_lit 107) (.node .leaf (nat_lit 13528395380948992) (nat_lit 107) .leaf))) (nat_lit
  13528395397791744) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 13528399658090512) (nat_lit
  67) .leaf) (nat_lit 13528399658094624) (nat_lit 11) (.node .leaf (nat_lit 13528399674933264)
  (nat_lit 67) .leaf)) (nat_lit 13528459787632640) (nat_lit 106) (.node (.node .leaf (nat_lit
  13528459787636752) (nat_lit 107) .leaf) (nat_lit 13528459787636992) (nat_lit 107) (.node .leaf
  (nat_lit 13528459787641104) (nat_lit 27) .leaf))))))) (nat_lit 13528459788681216) (nat_lit 107)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13528459788685312) (nat_lit 107)
  .leaf) (nat_lit 13528459805462528) (nat_lit 107) (.node .leaf (nat_lit 13528459823284224)
  (nat_lit 43) .leaf)) (nat_lit 13528464082599936) (nat_lit 106) (.node (.node .leaf (nat_lit
  13528464082599952) (nat_lit 107) .leaf) (nat_lit 13528464082604048) (nat_lit 107) (.node .leaf
  (nat_lit 13528464083648512) (nat_lit 107) .leaf))) (nat_lit 13528464100425728) (nat_lit 107)
  (.node (.node (.node .leaf (nat_lit 13528468377567248) (nat_lit 67) .leaf) (nat_lit
  13528528508157952) (nat_lit 75) (.node .leaf (nat_lit 13528528508162304) (nat_lit 75) .leaf))
  (nat_lit 13528528525983744) (nat_lit 43) (.node (.node .leaf (nat_lit 13528532803125248)
  (nat_lit 75) .leaf) (nat_lit 13545983254200336) (nat_lit 91) (.node .leaf (nat_lit
  13545983254204432) (nat_lit 91) .leaf)))) (nat_lit 13545983254208544) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 13545983255248896) (nat_lit 91) .leaf) (nat_lit 13545983272026112)
  (nat_lit 91) (.node .leaf (nat_lit 13545983272030224) (nat_lit 91) .leaf)) (nat_lit
  13545983289851904) (nat_lit 43) (.node (.node .leaf (nat_lit 13545987549167632) (nat_lit 91)
  .leaf) (nat_lit 13545987549171744) (nat_lit 11) (.node .leaf (nat_lit 13545987566993424)
  (nat_lit 91) .leaf))) (nat_lit 13545991844134944) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 13546051974725632) (nat_lit 91) .leaf) (nat_lit 13546051974729744) (nat_lit 91) (.node
  .leaf (nat_lit 13546051992551424) (nat_lit 43) .leaf)) (nat_lit 13546056269692944) (nat_lit 91)
  (.node (.node .leaf (nat_lit 13546120695250944) (nat_lit 43) .leaf) (nat_lit 13792273858822144)
  (nat_lit 106) (.node .leaf (nat_lit 13792273858822400) (nat_lit 107) .leaf))))) (nat_lit
  13792273858826240) (nat_lit 106) (.node (.node (.node (.node (.node .leaf (nat_lit
  13792273858826496) (nat_lit 107) .leaf) (nat_lit 13792273858830592) (nat_lit 27) (.node .leaf
  (nat_lit 13792273858887680) (nat_lit 107) .leaf)) (nat_lit 13792273875599360) (nat_lit 106)
  (.node (.node .leaf (nat_lit 13792273875603456) (nat_lit 106) .leaf) (nat_lit 13792273875603712)
  (nat_lit 107) (.node .leaf (nat_lit 13792273875607808) (nat_lit 27) .leaf))) (nat_lit
  13792273875664896) (nat_lit 107) (.node (.node (.node .leaf (nat_lit 13792273875668992) (nat_lit
  107) .leaf) (nat_lit 13792273892442112) (nat_lit 51) (.node .leaf (nat_lit 13792273892446208)
  (nat_lit 51) .leaf)) (nat_lit 13792278153789440) (nat_lit 106) (.node (.node .leaf (nat_lit
  13792278153793552) (nat_lit 107) .leaf) (nat_lit 13792278153793792) (nat_lit 107) (.node .leaf
  (nat_lit 13792278153797904) (nat_lit 27) .leaf)))) (nat_lit 13792278153854976) (nat_lit 107)
  (.node (.node (.node (.node .leaf (nat_lit 13792278153859072) (nat_lit 107) .leaf) (nat_lit
  13792278170636288) (nat_lit 107) (.node .leaf (nat_lit 13792278187474944) (nat_lit 35) .leaf))
  (nat_lit 13792282448822272) (nat_lit 67) (.node (.node .leaf (nat_lit 13792282448826384)
  (nat_lit 67) .leaf) (nat_lit 13792282465665024) (nat_lit 35) (.node .leaf (nat_lit
  13792342578298880) (nat_lit 106) .leaf))) (nat_lit 13792342578299136) (nat_lit 107) (.node
  (.node (.node .leaf (nat_lit 13792342578307584) (nat_lit 19) .leaf) (nat_lit 13792342595076352)
  (nat_lit 107) (.node .leaf (nat_lit 13792342595080448) (nat_lit 107) .leaf)) (nat_lit
  13792342595141632) (nat_lit 107) (.node (.node .leaf (nat_lit 13792342596124672) (nat_lit 107)
  .leaf) (nat_lit 13792342612967424) (nat_lit 51) (.node .leaf (nat_lit 13792346873266176)
  (nat_lit 106) .leaf)))))) (nat_lit 13792346873266432) (nat_lit 107) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 13792346873270528) (nat_lit 107) .leaf) (nat_lit 13792346873331712)
  (nat_lit 107) (.node .leaf (nat_lit 13792346890108928) (nat_lit 107) .leaf)) (nat_lit
  13792351168299008) (nat_lit 67) (.node (.node .leaf (nat_lit 13792411297775872) (nat_lit 75)
  .leaf) (nat_lit 13792411297780224) (nat_lit 19) (.node .leaf (nat_lit 13792411315601664)
  (nat_lit 75) .leaf))) (nat_lit 13792415592743168) (nat_lit 75) (.node (.node (.node .leaf
  (nat_lit 13809866044866560) (nat_lit 106) .leaf) (nat_lit 13809866044870656) (nat_lit 106)
  (.node .leaf (nat_lit 13809866044870672) (nat_lit 107) .leaf)) (nat_lit 13809866044870912)
  (nat_lit 107) (.node (.node .leaf (nat_lit 13809866044875024) (nat_lit 27) .leaf) (nat_lit
  13809866061643776) (nat_lit 106) (.node .leaf (nat_lit 13809866061647872) (nat_lit 106)
  .leaf)))) (nat_lit 13809866061709312) (nat_lit 107) (.node (.node (.node (.node .leaf (nat_lit
  13809866062692352) (nat_lit 107) .leaf) (nat_lit 13809866079535104) (nat_lit 51) (.node .leaf
  (nat_lit 13809870339833856) (nat_lit 106) .leaf)) (nat_lit 13809870339833872) (nat_lit 107)
  (.node (.node .leaf (nat_lit 13809870339837968) (nat_lit 107) .leaf) (nat_lit 13809870339899392)
  (nat_lit 107) (.node .leaf (nat_lit 13809870356676608) (nat_lit 107) .leaf))) (nat_lit
  13809874634866704) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 13809934764343296) (nat_lit
  106) .leaf) (nat_lit 13809934764343552) (nat_lit 107) (.node .leaf (nat_lit 13809934764347648)
  (nat_lit 107) .leaf)) (nat_lit 13809934765391872) (nat_lit 107) (.node (.node .leaf (nat_lit
  13809934782169088) (nat_lit 107) .leaf) (nat_lit 13809939059310592) (nat_lit 106) (.node .leaf
  (nat_lit 13809939076096272) (nat_lit 27) .leaf))))) (nat_lit 13809939093983232) (nat_lit 51)
  (.node (.node (.node (.node (.node .leaf (nat_lit 13809943371124752) (nat_lit 67) .leaf)
  (nat_lit 13810003484868864) (nat_lit 75) (.node .leaf (nat_lit 13810007796617472) (nat_lit 75)
  .leaf)) (nat_lit 13827458230915088) (nat_lit 91) (.node (.node .leaf (nat_lit 13827458248736768)
  (nat_lit 91) .leaf) (nat_lit 13827462525878288) (nat_lit 91) (.node .leaf (nat_lit
  13827526951436288) (nat_lit 91) .leaf))) (nat_lit 13827531263184912) (nat_lit 91) (.node (.node
  (.node .leaf (nat_lit 14073748835533056) (nat_lit 99) .leaf) (nat_lit 14073748835537152)
  (nat_lit 99) (.node .leaf (nat_lit 14073748835541504) (nat_lit 19) .leaf)) (nat_lit
  14073748835598336) (nat_lit 99) (.node (.node .leaf (nat_lit 14073748852375552) (nat_lit 99)
  .leaf) (nat_lit 14073748852379904) (nat_lit 99) (.node .leaf (nat_lit 14073748869218304)
  (nat_lit 35) .leaf)))) (nat_lit 14073753130565632) (nat_lit 99) (.node (.node (.node (.node
  .leaf (nat_lit 14073753130569984) (nat_lit 99) .leaf) (nat_lit 14073753147408384) (nat_lit 35)
  (.node .leaf (nat_lit 14073757425598464) (nat_lit 35) .leaf)) (nat_lit 14073817555009792)
  (nat_lit 99) (.node (.node .leaf (nat_lit 14073817555014144) (nat_lit 19) .leaf) (nat_lit
  14073817571852544) (nat_lit 99) (.node .leaf (nat_lit 14073821850042624) (nat_lit 99) .leaf)))
  (nat_lit 14073886274486784) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 14091341021577216)
  (nat_lit 98) .leaf) (nat_lit 14091341021581568) (nat_lit 99) (.node .leaf (nat_lit
  14091341038419968) (nat_lit 99) .leaf)) (nat_lit 14091345316610048) (nat_lit 99) (.node (.node
  .leaf (nat_lit 14091409741054208) (nat_lit 99) .leaf) (nat_lit 14091414052868352) (nat_lit 99)
  (.node .leaf (nat_lit 14110032719249408) (nat_lit 91) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ61 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  324518553658426726783156020576256) (nat_lit 48) .leaf) (nat_lit
  324518553658426726783156020576272) (nat_lit 49) (.node .leaf (nat_lit
  324518553658426726783156020576288) (nat_lit 49) .leaf)) (nat_lit
  324518553658426726783156020576512) (nat_lit 49) (.node (.node .leaf (nat_lit
  324518553658426726783156020576768) (nat_lit 49) .leaf) (nat_lit
  324518553658426726783156020580353) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156020580368) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020580384) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156020580608) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156020580624) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156020641792) (nat_lit 49) .leaf) (nat_lit
  324518553658426726783156020707328) (nat_lit 49) .leaf))) (nat_lit
  324518553658426726783156021624832) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156022673408) (nat_lit 49) .leaf) (nat_lit
  324518553658426726783156037353473) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726783156037419008) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156037484544) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156038402048) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156038467584) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156039450624) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156055244801) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156055310336) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156056293376) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783160315543568) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783160315543584) (nat_lit 50) .leaf)))) (nat_lit
  324518553658426726783160315609088) (nat_lit 50) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783160315609104) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783160315674624) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726783160583979008) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783164610576416) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783164610641936) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783164879011856) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783224740053248) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783224740053504) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783224741101568) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783224741101824) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783224742150144) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783225008488448) (nat_lit 50) .leaf))) (nat_lit
  324518553658426726800748206620688) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800748206620704) (nat_lit 50) .leaf) (nat_lit
  324518553658426726800748207669248) (nat_lit 50) .leaf) (nat_lit
  324518553658426726800748207669264) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726800748208717824) (nat_lit 50) .leaf) (nat_lit
  324518553658426726801847718248448) (nat_lit 50) .leaf)) (nat_lit
  324518553658426727064630997287168) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426727064630997287424) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064630997352448) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064630997352704) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426727064630997417984) (nat_lit 50) .leaf) (nat_lit
  324518553658426727065730508914688) (nat_lit 50) .leaf))))) (nat_lit
  324518553658426731286755647946752) (nat_lit 49) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731286755647946768) (nat_lit 50) .leaf) (nat_lit
  324518553658426731286755647947008) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426731286755647950864) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755647950880) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755647951104) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755647951120) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755647951360) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286755648012288) (nat_lit 50) .leaf) (nat_lit
  324518553658426731286755648995328) (nat_lit 50) .leaf) (nat_lit
  324518553658426731286755664728065) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755664789504) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755664855040) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731286755665772544) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731286755665838080) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755666821120) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755682615297) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755682680832) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755683663872) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286759942914064) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286759942914080) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286759942918176) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286759942979584) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286759942979600) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286759943045120) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286759959822336) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426731286764237946912) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731286764238012432) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286764506382352) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286824367423744) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286824367424000) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286824367428096) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286824368472064) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286824368472320) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286824369520640) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286824386297856) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286828930826240) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286893087949312) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286893088997632) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731286893356384512) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731304347833991184) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347833991200) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347833995296) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731304347835039744) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347835039760) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731304347836088320) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731304347852865536) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304352128958496) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304416555565056) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731321940021084192) (nat_lit 51) .leaf) (nat_lit
  324518553658426731321940022132752) (nat_lit 51) .leaf)))))) (nat_lit
  324518553658426731323039532711952) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 324518553658426731568230624657664) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568230624657920) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731568230624662016) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230624722944) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731568230624723200) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568230624788480) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230641565696) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731568234919755776) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568299344134656) (nat_lit 51) .leaf) (nat_lit
  324518553658426731586922322329600) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731849705601434112) (nat_lit 51) .leaf) (nat_lit
  324518553658426731849705601499392) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731850805113061632) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426735790355292102929) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790355309989889) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426735790359570293024) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735790359587131408) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735790359605018624) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790363865321504) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735790363882160144) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426735790423994802704) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790424012624128) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790424030511104) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735790428289765648) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790428307652608) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426735790432853229584) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426735790492715323904) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790492733145344) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426735790497278722304) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735807947461370144) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735807947479191568) (nat_lit 51) .leaf) (nat_lit
  324518553658426735807947497078784) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735807951756333088) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426735807951774220304) (nat_lit 51) .leaf) (nat_lit
  324518553658426735807956051361824) (nat_lit 51) .leaf) (nat_lit
  324518553658426735808016181891344) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735808016199712768) (nat_lit 51) .leaf) (nat_lit
  324518553658426735808020476854288) (nat_lit 51) .leaf))) (nat_lit
  324518553658426735808084902412544) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426735825539648458784) (nat_lit 51) .leaf) (nat_lit
  324518553658426735825539666280464) (nat_lit 51) .leaf) (nat_lit
  324518553658426735825543943421984) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735825608368979984) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071830252036624) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736071830268875008) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426736071830286761984) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071834547065104) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071834563903488) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736071838842093584) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071898971509248) (nat_lit 51) .leaf))))) (nat_lit
  324518553658426736071898989396224) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426736071903266537728) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071967692030464) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426736089422438076688) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736089422455963648) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736089426733105168) (nat_lit 51) .leaf) (nat_lit
  324518553658426736089491158597888) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736089495470412048) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426736108114136793104) (nat_lit 51) .leaf) (nat_lit
  324518553658426736353305228808704) (nat_lit 51) .leaf) (nat_lit
  324518553658426736353305245647104) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736353309523837184) (nat_lit 51) .leaf) (nat_lit
  324518553658426736353373948281344) (nat_lit 51) .leaf))) (nat_lit
  324518553658426736371996926476544) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426740593095114563857) (nat_lit 51) .leaf) (nat_lit
  324518553658426740593099391705376) (nat_lit 51) .leaf) (nat_lit
  324518553658426740593099409592336) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426740593163817198096) (nat_lit 51) .leaf) (nat_lit
  324518553658426740593163835085056) (nat_lit 51) .leaf)) (nat_lit
  324518553658426740593168380662032) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426740610687283765536) (nat_lit 51) .leaf) (nat_lit
  324518553658426740610687301652496) (nat_lit 51) .leaf) (nat_lit
  324518553658426740610691578794016) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426740610756004286736) (nat_lit 51) .leaf) (nat_lit
  324518553658426740874570073448976) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426740874570091335936) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426740874574368477456) (nat_lit 51) .leaf) (nat_lit
  324518553658426740874638793970176) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426740893261772165392) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458069911686418705) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458069911704305665) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069915963560224) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458069915981447184) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853458069920527024160) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069980406939904) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069984952516880) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458087503855620384) (nat_lit 51) .leaf) (nat_lit
  649037107316853458087503873507344) (nat_lit 51) .leaf))) (nat_lit
  649037107316853458087508150648864) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853458087572576141584) (nat_lit 51) .leaf) (nat_lit
  649037107316853458351386663190784) (nat_lit 51) .leaf) (nat_lit
  649037107316853458351390940332304) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458351455365825024) (nat_lit 51) .leaf) (nat_lit
  649037107316853458370078344020240) (nat_lit 51) .leaf)) (nat_lit
  649037107316853462872651508879633) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853462872656054456608) (nat_lit 51) .leaf) (nat_lit
  649037107316853462872720479949328) (nat_lit 51) .leaf) (nat_lit
  649037107316853462891343189709088) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853463155225979392528) (nat_lit 51) .leaf) (nat_lit
  649037107316853467676491093516833) (nat_lit 51) .leaf)))))))
theorem hP61 : tP61.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 32767) As61 tP61) =
  true :=
  by decide +kernel
theorem hQ61 : tQ61.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 143165576) (nat_lit
  84) Et61 tP61 tQ61) = true :=
  by decide +kernel
theorem class61 : PoleClass 3 6 A61 E61 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V61 (nat_lit 84) tP61 tQ61 p l :=
  poleClass_of_checks F61 (As := As61) (nz := (nat_lit 32767)) (Es := Es61)
    (Et := Et61) (C := C61) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP61 hQ61 (by decide +kernel)
theorem codes61 : codesOk 3 6 (nat_lit 79) A61 E61 tE61 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 61. -/
def tL61 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 1) .leaf)
  (nat_lit 1118482) (nat_lit 0) .leaf) (nat_lit 1118483) (nat_lit 0) (.node .leaf (nat_lit
  1118497) (nat_lit 0) .leaf)) (nat_lit 1118498) (nat_lit 0) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 0) .leaf) (nat_lit 1118737) (nat_lit 0) (.node .leaf (nat_lit 1118738) (nat_lit 0)
  .leaf))) (nat_lit 1118753) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118993)
  (nat_lit 0) .leaf) (nat_lit 1122577) (nat_lit 0) .leaf) (nat_lit 1122578) (nat_lit 0) (.node
  .leaf (nat_lit 1122593) (nat_lit 0) .leaf)) (nat_lit 1122833) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit 1184018) (nat_lit 0) (.node .leaf (nat_lit
  1184033) (nat_lit 0) .leaf)))) (nat_lit 1184273) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1188113) (nat_lit 0) .leaf) (nat_lit 1249553) (nat_lit 0) .leaf) (nat_lit
  2167057) (nat_lit 0) (.node .leaf (nat_lit 2167058) (nat_lit 0) .leaf)) (nat_lit 2167073)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2167313) (nat_lit 0) .leaf) (nat_lit 2171153) (nat_lit
  0) (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf))) (nat_lit 17895697) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 3) (.node
  .leaf (nat_lit 17895714) (nat_lit 0) .leaf)) (nat_lit 17895729) (nat_lit 2) (.node (.node .leaf
  (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17895954) (nat_lit 1) (.node .leaf (nat_lit
  17895969) (nat_lit 1) .leaf))))) (nat_lit 17896209) (nat_lit 2) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17899809) (nat_lit 1) .leaf)
  (nat_lit 17900049) (nat_lit 0) (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf)) (nat_lit
  17961234) (nat_lit 1) (.node (.node .leaf (nat_lit 17961249) (nat_lit 1) .leaf) (nat_lit
  17961489) (nat_lit 1) (.node .leaf (nat_lit 17965329) (nat_lit 1) .leaf))) (nat_lit 18944273)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 18944289) (nat_lit 1) .leaf) (nat_lit
  18944529) (nat_lit 1) .leaf) (nat_lit 18948369) (nat_lit 1) (.node .leaf (nat_lit 19009809)
  (nat_lit 0) .leaf)) (nat_lit 34672913) (nat_lit 3) (.node (.node .leaf (nat_lit 34672929)
  (nat_lit 3) .leaf) (nat_lit 34672930) (nat_lit 3) (.node .leaf (nat_lit 34672945) (nat_lit 3)
  .leaf)))) (nat_lit 34673169) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  34673170) (nat_lit 3) .leaf) (nat_lit 34673185) (nat_lit 3) .leaf) (nat_lit 34673425) (nat_lit
  3) (.node .leaf (nat_lit 34677009) (nat_lit 3) .leaf)) (nat_lit 34677025) (nat_lit 3) (.node
  (.node .leaf (nat_lit 34677265) (nat_lit 3) .leaf) (nat_lit 34738449) (nat_lit 3) (.node .leaf
  (nat_lit 34738450) (nat_lit 3) .leaf))) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit 34742545) (nat_lit 3) (.node .leaf (nat_lit
  35721489) (nat_lit 3) .leaf)) (nat_lit 35721505) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721745) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf))))))
theorem labs61 : tL61.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V61 (nat_lit 84) tP61 tQ61 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 61 with their checks. -/
noncomputable def cert61 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 79), A61, E61, tE61, tL61, _, class61, codes61, labs61⟩

/-- The orders for the states without numerators. -/
def tP62 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf))
  (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 512) (nat_lit 17)
  .leaf))) (nat_lit 513) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 4096) (nat_lit
  25) .leaf) (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit
  4113) (nat_lit 3) .leaf)) (nat_lit 4128) (nat_lit 10) (.node (.node .leaf (nat_lit 4352)
  (nat_lit 18) .leaf) (nat_lit 4353) (nat_lit 3) (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf)))) (nat_lit 8193) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 8208)
  (nat_lit 26) .leaf) (nat_lit 8209) (nat_lit 27) .leaf) (nat_lit 8224) (nat_lit 10) (.node .leaf
  (nat_lit 65536) (nat_lit 33) .leaf)) (nat_lit 65552) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 131072)
  (nat_lit 33) (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf))) (nat_lit 131104) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592)
  (nat_lit 10) .leaf) (nat_lit 1048608) (nat_lit 10) (.node .leaf (nat_lit 16777216) (nat_lit 49)
  .leaf)) (nat_lit 16777232) (nat_lit 10) (.node (.node .leaf (nat_lit 16777248) (nat_lit 10)
  .leaf) (nat_lit 16777472) (nat_lit 18) (.node .leaf (nat_lit 16781312) (nat_lit 26) .leaf)))))
  (nat_lit 16781328) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  16781344) (nat_lit 11) .leaf) (nat_lit 16781568) (nat_lit 19) .leaf) (nat_lit 16785408) (nat_lit
  26) (.node .leaf (nat_lit 16785409) (nat_lit 26) .leaf)) (nat_lit 16785424) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 16785425) (nat_lit 27) .leaf) (nat_lit 16785440) (nat_lit 11)
  .leaf) (nat_lit 16842752) (nat_lit 34) (.node .leaf (nat_lit 16842768) (nat_lit 11) .leaf)))
  (nat_lit 16842784) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 16843008) (nat_lit
  19) .leaf) (nat_lit 16908288) (nat_lit 34) .leaf) (nat_lit 16908304) (nat_lit 35) (.node .leaf
  (nat_lit 16908320) (nat_lit 11) .leaf)) (nat_lit 17825792) (nat_lit 42) (.node (.node .leaf
  (nat_lit 17825808) (nat_lit 11) .leaf) (nat_lit 17825824) (nat_lit 11) (.node .leaf (nat_lit
  33554448) (nat_lit 50) .leaf)))) (nat_lit 33558528) (nat_lit 50) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33558544) (nat_lit 51) .leaf) (nat_lit 33558560) (nat_lit 11) .leaf)
  (nat_lit 33562624) (nat_lit 26) (.node .leaf (nat_lit 33562640) (nat_lit 27) .leaf)) (nat_lit
  33562656) (nat_lit 11) (.node (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit
  33619984) (nat_lit 51) (.node .leaf (nat_lit 33620000) (nat_lit 11) .leaf))) (nat_lit 33624064)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 33624080) (nat_lit 51) .leaf) (nat_lit
  33624096) (nat_lit 11) .leaf) (nat_lit 33685504) (nat_lit 34) (.node .leaf (nat_lit 33685520)
  (nat_lit 35) .leaf)) (nat_lit 33685536) (nat_lit 11) (.node (.node .leaf (nat_lit 34603008)
  (nat_lit 50) .leaf) (nat_lit 34603024) (nat_lit 51) (.node .leaf (nat_lit 34603040) (nat_lit 11)
  .leaf))))))
/-- The orders for the states with numerators. -/
def tQ62 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781312) (nat_lit
  57) .leaf) (nat_lit 309485009821345068724781328) (nat_lit 57) (.node .leaf (nat_lit
  309485009821345068724781568) (nat_lit 57) .leaf)) (nat_lit 309485009821345068724781569) (nat_lit
  58) (.node (.node .leaf (nat_lit 309485009821345068724785408) (nat_lit 57) .leaf) (nat_lit
  309485009821345068724785409) (nat_lit 58) (.node .leaf (nat_lit 309485009821345068724785424)
  (nat_lit 58) .leaf))) (nat_lit 309485009821345068724785425) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 309485009821345068724785664) (nat_lit 58) .leaf) (nat_lit
  309485009821345068724785665) (nat_lit 59) (.node .leaf (nat_lit 309485009821345068724789505)
  (nat_lit 59) .leaf)) (nat_lit 309485009821345068724789521) (nat_lit 59) (.node (.node .leaf
  (nat_lit 309485009821345068724846848) (nat_lit 57) .leaf) (nat_lit 309485009821345068724846864)
  (nat_lit 58) (.node .leaf (nat_lit 309485009821345068724847104) (nat_lit 58) .leaf)))) (nat_lit
  309485009821345068724912384) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724912400) (nat_lit 58) .leaf) (nat_lit 309485009821345068725829888) (nat_lit
  57) (.node .leaf (nat_lit 309485009821345068725829904) (nat_lit 58) .leaf)) (nat_lit
  309485009821345068741562384) (nat_lit 59) (.node (.node .leaf (nat_lit
  309485009821345068741562624) (nat_lit 58) .leaf) (nat_lit 309485009821345068741562640) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068741562656) (nat_lit 59) .leaf))) (nat_lit
  309485009821345068741562880) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  309485009821345068741566480) (nat_lit 59) .leaf) (nat_lit 309485009821345068741566481) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068741566720) (nat_lit 58) .leaf)) (nat_lit
  309485009821345068741566721) (nat_lit 59) (.node (.node .leaf (nat_lit
  309485009821345068741566736) (nat_lit 59) .leaf) (nat_lit 309485009821345068741566737) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068741566752) (nat_lit 59) .leaf))))) (nat_lit
  309485009821345068741623824) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068741624064) (nat_lit 58) .leaf) (nat_lit 309485009821345068741624080) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068741624096) (nat_lit 59) .leaf)) (nat_lit
  309485009821345068741624320) (nat_lit 59) (.node (.node .leaf (nat_lit
  309485009821345068741627920) (nat_lit 59) .leaf) (nat_lit 309485009821345068741628160) (nat_lit
  58) (.node .leaf (nat_lit 309485009821345068741628176) (nat_lit 59) .leaf))) (nat_lit
  309485009821345068741628192) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  309485009821345068741628416) (nat_lit 59) .leaf) (nat_lit 309485009821345068741689360) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068741689600) (nat_lit 58) .leaf)) (nat_lit
  309485009821345068741689616) (nat_lit 59) (.node (.node .leaf (nat_lit
  309485009821345068741689632) (nat_lit 59) .leaf) (nat_lit 309485009821345068742606864) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068742607104) (nat_lit 58) .leaf)))) (nat_lit
  309485009821345068742607120) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068742607136) (nat_lit 59) .leaf) (nat_lit 309485009821345068758409248) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068758409488) (nat_lit 59) .leaf)) (nat_lit
  309485009821345068758409504) (nat_lit 59) (.node (.node .leaf (nat_lit
  309485009821345068758470688) (nat_lit 59) .leaf) (nat_lit 309485009821345068758470928) (nat_lit
  59) (.node .leaf (nat_lit 309485009821345068758470944) (nat_lit 59) .leaf))) (nat_lit
  309485009821345068759453728) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  309485009821345068759453968) (nat_lit 59) .leaf) (nat_lit 309485009821345068759453984) (nat_lit
  59) (.node .leaf (nat_lit 618970019642690137466413585) (nat_lit 59) .leaf)) (nat_lit
  618970019642690137466475024) (nat_lit 59) (.node (.node .leaf (nat_lit
  618970019642690137467458064) (nat_lit 59) .leaf) (nat_lit 618970019642690137484304928) (nat_lit
  59) .leaf)))))
theorem hP62 : tP62.all (stepPk (nat_lit 614891469123651720) (nat_lit 255) As62 tP62) = true :=
  by decide +kernel
theorem hQ62 : tQ62.all (stepQk (nat_lit 614891469123651720) (nat_lit 2290649224) (nat_lit 60)
  Et62 tP62 tQ62) = true :=
  by decide +kernel
theorem class62 : PoleClass 3 7 A62 E62 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V62 (nat_lit 60) tP62 tQ62 p l
  :=
  poleClass_of_checks F62 (As := As62) (nz := (nat_lit 255)) (Es := Es62)
    (Et := Et62) (C := C62) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP62 hQ62 (by decide +kernel)
theorem codes62 : codesOk 3 7 (nat_lit 64) A62 E62 tE62 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 62. -/
def tL62 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 1) .leaf)) (nat_lit 17895953)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17899793) (nat_lit 2) .leaf) (nat_lit 17961233)
  (nat_lit 1) .leaf)) (nat_lit 18944273) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 1) .leaf) (nat_lit 34673169) (nat_lit 1) .leaf) (nat_lit 35721489) (nat_lit 1) (.node
  (.node .leaf (nat_lit 286331153) (nat_lit 3) .leaf) (nat_lit 286331169) (nat_lit 2) .leaf)))
  (nat_lit 286331409) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 286335249) (nat_lit
  3) .leaf) (nat_lit 286396689) (nat_lit 3) .leaf) (nat_lit 287379729) (nat_lit 1) (.node (.node
  .leaf (nat_lit 303108369) (nat_lit 3) .leaf) (nat_lit 303108625) (nat_lit 2) .leaf)) (nat_lit
  303112465) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 304156945) (nat_lit 1) .leaf)
  (nat_lit 554832145) (nat_lit 3) .leaf) (nat_lit 571544081) (nat_lit 3) (.node (.node .leaf
  (nat_lit 571547921) (nat_lit 3) .leaf) (nat_lit 572592401) (nat_lit 3) .leaf))))
theorem labs62 : tL62.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V62 (nat_lit 60) tP62 tQ62 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 62 with their checks. -/
noncomputable def cert62 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 64), A62, E62, tE62, tL62, _, class62, codes62, labs62⟩

/-- The orders for the states without numerators. -/
def tP63 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)
  (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) (.node
  .leaf (nat_lit 4113) (nat_lit 3) .leaf))) (nat_lit 4352) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193)
  (nat_lit 26) (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8209) (nat_lit 27)
  .leaf)) (nat_lit 8448) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 27)
  .leaf) (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit 10) (.node .leaf (nat_lit
  69632) (nat_lit 26) .leaf)))) (nat_lit 69648) (nat_lit 11) (.node (.node (.node (.node (.node
  .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit
  1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit
  1052672) (nat_lit 26) .leaf)) (nat_lit 1052928) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2097408) (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit
  49) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))) (nat_lit 268439552) (nat_lit 26)
  (.node (.node (.node (.node .leaf (nat_lit 268500992) (nat_lit 34) .leaf) (nat_lit 268505088)
  (nat_lit 27) .leaf) (nat_lit 268566528) (nat_lit 34) (.node .leaf (nat_lit 268566544) (nat_lit
  34) .leaf)) (nat_lit 269484032) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 269488128)
  (nat_lit 27) .leaf) (nat_lit 270532608) (nat_lit 42) .leaf) (nat_lit 270532864) (nat_lit 42)
  (.node .leaf (nat_lit 285212672) (nat_lit 50) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ63 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596500992) (nat_lit
  57) .leaf) (nat_lit 4951760157141521099596500993) (nat_lit 58) .leaf) (nat_lit
  4951760157141521099596505088) (nat_lit 57) (.node (.node .leaf (nat_lit
  4951760157141521099596505089) (nat_lit 58) .leaf) (nat_lit 4951760157141521099596505105)
  (nat_lit 59) .leaf)) (nat_lit 4951760157141521099596505345) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 4951760157141521099596566528) (nat_lit 57) .leaf) (nat_lit
  4951760157141521099596566544) (nat_lit 58) .leaf) (nat_lit 4951760157141521099596566545)
  (nat_lit 59) (.node .leaf (nat_lit 4951760157141521099596570624) (nat_lit 58) .leaf))) (nat_lit
  4951760157141521099596570640) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596570641) (nat_lit 59) .leaf) (nat_lit 4951760157141521099596632080)
  (nat_lit 59) .leaf) (nat_lit 4951760157141521099597549568) (nat_lit 57) (.node .leaf (nat_lit
  4951760157141521099597549824) (nat_lit 58) .leaf)) (nat_lit 4951760157141521099597549825)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 4951760157141521099597553664) (nat_lit 58)
  .leaf) (nat_lit 4951760157141521099597553920) (nat_lit 59) .leaf) (nat_lit
  4951760157141521099597553921) (nat_lit 59) (.node .leaf (nat_lit 4951760157141521099598598400)
  (nat_lit 59) .leaf)))) (nat_lit 4951760157141521099613278208) (nat_lit 57) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521099864997888) (nat_lit 58) .leaf) (nat_lit
  4951760157141521099865001984) (nat_lit 58) .leaf) (nat_lit 4951760157141521099865063424)
  (nat_lit 58) (.node (.node .leaf (nat_lit 4951760157141521099865063440) (nat_lit 58) .leaf)
  (nat_lit 4951760157141521099865067520) (nat_lit 58) .leaf)) (nat_lit
  4951760157141521099865067536) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  4951760157141521099865980928) (nat_lit 58) .leaf) (nat_lit 4951760157141521099865985024)
  (nat_lit 58) .leaf) (nat_lit 4951760157141521099866046464) (nat_lit 58) (.node .leaf (nat_lit
  4951760157141521099866050560) (nat_lit 58) .leaf))) (nat_lit 4951760157141521099866054656)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 4951760157141521099867029504) (nat_lit
  58) .leaf) (nat_lit 4951760157141521099867029760) (nat_lit 58) .leaf) (nat_lit
  4951760157141521099867033600) (nat_lit 58) (.node .leaf (nat_lit 4951760157141521099867033856)
  (nat_lit 59) .leaf)) (nat_lit 4951760157141521099881709568) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 4951760157141521099881713664) (nat_lit 58) .leaf) (nat_lit
  9903520314283042199462617105) (nat_lit 59) .leaf) (nat_lit 9903520314283042199463600385)
  (nat_lit 59) (.node .leaf (nat_lit 9903520314283042199479328769) (nat_lit 58) .leaf)))))
theorem hP63 : tP63.all (stepPk (nat_lit 9838263505978427528) (nat_lit 511) As63 tP63) = true :=
  by decide +kernel
theorem hQ63 : tQ63.all (stepQk (nat_lit 9838263505978427528) (nat_lit 2290649224) (nat_lit 64)
  Et63 tP63 tQ63) = true :=
  by decide +kernel
theorem class63 : PoleClass 3 7 A63 E63 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V63 (nat_lit 64) tP63 tQ63 p l
  :=
  poleClass_of_checks F63 (As := As63) (nz := (nat_lit 511)) (Es := Es63)
    (Et := Et63) (C := C63) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP63 hQ63 (by decide +kernel)
theorem codes63 : codesOk 3 7 (nat_lit 66) A63 E63 tE63 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 63. -/
def tL63 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895953) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 18944273)
  (nat_lit 0) .leaf)) (nat_lit 18944529) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 2) .leaf) (nat_lit 35721489) (nat_lit 1) .leaf) (nat_lit 286331153) (nat_lit 3) (.node
  .leaf (nat_lit 286331409) (nat_lit 3) .leaf))) (nat_lit 286335249) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 287379729) (nat_lit 2) .leaf) (nat_lit 287379985) (nat_lit 3)
  .leaf) (nat_lit 287383825) (nat_lit 3) (.node .leaf (nat_lit 303108369) (nat_lit 2) .leaf))
  (nat_lit 304156945) (nat_lit 2) (.node (.node .leaf (nat_lit 555815441) (nat_lit 3) .leaf)
  (nat_lit 555819281) (nat_lit 3) (.node .leaf (nat_lit 572592401) (nat_lit 2) .leaf))))
theorem labs63 : tL63.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V63 (nat_lit 64) tP63 tQ63 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 63 with their checks. -/
noncomputable def cert63 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 66), A63, E63, tE63, tL63, _, class63, codes63, labs63⟩

end QED.FourLoop.SetThree.Num.PoleAll
