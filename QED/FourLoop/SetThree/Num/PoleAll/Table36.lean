/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone44

/-!
# Classes of faces: tables of the pole orders

For the classes 77 to 77 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP77 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 3)
  (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 256) (nat_lit 17) (.node (.node
  (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 512)
  (nat_lit 17) (.node (.node .leaf (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514) (nat_lit 2)
  .leaf))) (nat_lit 768) (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 769) (nat_lit 18)
  .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) (.node (.node .leaf
  (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 8192) (nat_lit 25) .leaf)) (nat_lit 8193) (nat_lit
  26) (.node (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 12288) (nat_lit 25)
  .leaf) (nat_lit 12289) (nat_lit 26) (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)))) (nat_lit
  65537) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf)
  (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65792) (nat_lit 18) (.node (.node .leaf (nat_lit
  65793) (nat_lit 3) .leaf) (nat_lit 65794) (nat_lit 3) .leaf)) (nat_lit 66048) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 66049) (nat_lit 19) .leaf) (nat_lit 66050) (nat_lit 3)
  .leaf) (nat_lit 66304) (nat_lit 18) (.node .leaf (nat_lit 66305) (nat_lit 19) .leaf))) (nat_lit
  69632) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 3) .leaf)
  (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) (.node (.node .leaf (nat_lit
  73729) (nat_lit 27) .leaf) (nat_lit 73730) (nat_lit 3) .leaf)) (nat_lit 77824) (nat_lit 26)
  (.node (.node (.node .leaf (nat_lit 77825) (nat_lit 27) .leaf) (nat_lit 131072) (nat_lit 33)
  .leaf) (nat_lit 131073) (nat_lit 34) (.node .leaf (nat_lit 131074) (nat_lit 2) .leaf)))))
  (nat_lit 131328) (nat_lit 34) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 131329)
  (nat_lit 35) .leaf) (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18) (.node
  (.node .leaf (nat_lit 131585) (nat_lit 19) .leaf) (nat_lit 131586) (nat_lit 3) .leaf)) (nat_lit
  131840) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 131841) (nat_lit 19) .leaf) (nat_lit
  135168) (nat_lit 34) .leaf) (nat_lit 135169) (nat_lit 35) (.node (.node .leaf (nat_lit 135170)
  (nat_lit 3) .leaf) (nat_lit 135424) (nat_lit 34) .leaf))) (nat_lit 135425) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 135426) (nat_lit 3) .leaf) (nat_lit 139264) (nat_lit 26)
  .leaf) (nat_lit 139265) (nat_lit 27) (.node (.node .leaf (nat_lit 139266) (nat_lit 3) .leaf)
  (nat_lit 143360) (nat_lit 26) .leaf)) (nat_lit 143361) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232)
  (nat_lit 10) (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf)))) (nat_lit 268435456) (nat_lit
  57) (.node (.node (.node (.node (.node .leaf (nat_lit 268435712) (nat_lit 18) .leaf) (nat_lit
  268435968) (nat_lit 18) .leaf) (nat_lit 268436224) (nat_lit 18) (.node (.node .leaf (nat_lit
  269484032) (nat_lit 42) .leaf) (nat_lit 285212672) (nat_lit 50) .leaf)) (nat_lit 301989888)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit
  4294967312) (nat_lit 10) .leaf) (nat_lit 8589934592) (nat_lit 65) (.node .leaf (nat_lit
  68719476736) (nat_lit 73) .leaf))) (nat_lit 68719480832) (nat_lit 26) (.node (.node (.node
  (.node .leaf (nat_lit 68719484928) (nat_lit 26) .leaf) (nat_lit 68719489024) (nat_lit 26) .leaf)
  (nat_lit 68719489025) (nat_lit 26) (.node (.node .leaf (nat_lit 68719554560) (nat_lit 26) .leaf)
  (nat_lit 68719554561) (nat_lit 27) .leaf)) (nat_lit 68720525312) (nat_lit 42) (.node (.node
  (.node .leaf (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 77309411328) (nat_lit 66) .leaf)
  (nat_lit 137438953472) (nat_lit 73) (.node .leaf (nat_lit 137438957568) (nat_lit 74) .leaf))))))
  (nat_lit 137438961664) (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 137438965760) (nat_lit 26) .leaf) (nat_lit 137440002048) (nat_lit 74) .leaf) (nat_lit
  141733920768) (nat_lit 74) (.node (.node .leaf (nat_lit 141733924864) (nat_lit 74) .leaf)
  (nat_lit 146028888064) (nat_lit 66) .leaf)) (nat_lit 1099511627776) (nat_lit 81) (.node (.node
  (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186044672) (nat_lit 18)
  .leaf) (nat_lit 17592186044928) (nat_lit 18) (.node (.node .leaf (nat_lit 17592186045184)
  (nat_lit 18) .leaf) (nat_lit 17592186045185) (nat_lit 18) .leaf))) (nat_lit 17592186110720)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 17592186110721) (nat_lit 19) .leaf)
  (nat_lit 17596481011712) (nat_lit 66) .leaf) (nat_lit 17600775979008) (nat_lit 66) (.node (.node
  .leaf (nat_lit 18691697672192) (nat_lit 82) .leaf) (nat_lit 35184372088832) (nat_lit 89) .leaf))
  (nat_lit 35184372089088) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 35184372089344)
  (nat_lit 18) .leaf) (nat_lit 35184372089600) (nat_lit 18) .leaf) (nat_lit 35188667056128)
  (nat_lit 90) (.node .leaf (nat_lit 35188667056384) (nat_lit 90) .leaf)))) (nat_lit
  35192962023424) (nat_lit 66) (.node (.node (.node (.node (.node .leaf (nat_lit 36283883716608)
  (nat_lit 90) .leaf) (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit 281474976714752)
  (nat_lit 26) (.node (.node .leaf (nat_lit 281474976718848) (nat_lit 26) .leaf) (nat_lit
  281474976722944) (nat_lit 26) .leaf)) (nat_lit 281474976722945) (nat_lit 26) (.node (.node
  (.node .leaf (nat_lit 281474976788480) (nat_lit 26) .leaf) (nat_lit 281474976788481) (nat_lit
  27) .leaf) (nat_lit 281474993487872) (nat_lit 50) (.node .leaf (nat_lit 281475010265088)
  (nat_lit 50) .leaf))) (nat_lit 282574488338432) (nat_lit 82) (.node (.node (.node (.node .leaf
  (nat_lit 562949953421312) (nat_lit 97) .leaf) (nat_lit 562949953425408) (nat_lit 98) .leaf)
  (nat_lit 562949953429504) (nat_lit 26) (.node (.node .leaf (nat_lit 562949953433600) (nat_lit
  26) .leaf) (nat_lit 562949970198528) (nat_lit 98) .leaf)) (nat_lit 562949970202624) (nat_lit 98)
  (.node (.node (.node .leaf (nat_lit 562949986975744) (nat_lit 50) .leaf) (nat_lit
  564049465049088) (nat_lit 98) .leaf) (nat_lit 4503599627370496) (nat_lit 105) (.node .leaf
  (nat_lit 4503599627370512) (nat_lit 10) .leaf))))) (nat_lit 4503599627370752) (nat_lit 18)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4503599627371008) (nat_lit 18) .leaf)
  (nat_lit 4503599627371264) (nat_lit 18) .leaf) (nat_lit 4503599627374592) (nat_lit 26) (.node
  (.node .leaf (nat_lit 4503599627378688) (nat_lit 26) .leaf) (nat_lit 4503599627382784) (nat_lit
  26) .leaf)) (nat_lit 4503599627436032) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  4503599627436048) (nat_lit 11) .leaf) (nat_lit 4503599627436288) (nat_lit 19) .leaf) (nat_lit
  4503599627436544) (nat_lit 19) (.node (.node .leaf (nat_lit 4503599627436800) (nat_lit 19)
  .leaf) (nat_lit 4503599627440128) (nat_lit 27) .leaf))) (nat_lit 4503599627444224) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 4503599627448320) (nat_lit 27) .leaf) (nat_lit
  4503599627501568) (nat_lit 34) .leaf) (nat_lit 4503599627501569) (nat_lit 34) (.node (.node
  .leaf (nat_lit 4503599627501570) (nat_lit 2) .leaf) (nat_lit 4503599627501824) (nat_lit 35)
  .leaf)) (nat_lit 4503599627501825) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  4503599627501826) (nat_lit 3) .leaf) (nat_lit 4503599627502080) (nat_lit 19) .leaf) (nat_lit
  4503599627502081) (nat_lit 19) (.node .leaf (nat_lit 4503599627502082) (nat_lit 3) .leaf))))
  (nat_lit 4503599627502336) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  4503599627502337) (nat_lit 19) .leaf) (nat_lit 4503599627505664) (nat_lit 35) .leaf) (nat_lit
  4503599627505665) (nat_lit 35) (.node (.node .leaf (nat_lit 4503599627505666) (nat_lit 3) .leaf)
  (nat_lit 4503599627505920) (nat_lit 35) .leaf)) (nat_lit 4503599627505921) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 4503599627505922) (nat_lit 3) .leaf) (nat_lit 4503599627509760)
  (nat_lit 27) .leaf) (nat_lit 4503599627509761) (nat_lit 27) (.node .leaf (nat_lit
  4503599627509762) (nat_lit 3) .leaf))) (nat_lit 4503599627513856) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 4503599627513857) (nat_lit 27) .leaf) (nat_lit 4503599644147712)
  (nat_lit 50) .leaf) (nat_lit 4503599644147728) (nat_lit 11) (.node (.node .leaf (nat_lit
  4503599660924928) (nat_lit 50) .leaf) (nat_lit 4503599895805952) (nat_lit 58) .leaf)) (nat_lit
  4503599895806208) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 4503599895806464) (nat_lit
  19) .leaf) (nat_lit 4503599895806720) (nat_lit 19) .leaf) (nat_lit 4503599895872000) (nat_lit
  19) (.node .leaf (nat_lit 4503599895872256) (nat_lit 19) .leaf))))))) (nat_lit 4503599912583168)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4503599929360384) (nat_lit 51) .leaf) (nat_lit 4503603922337792) (nat_lit 66) .leaf) (nat_lit
  4503603922337808) (nat_lit 11) (.node (.node .leaf (nat_lit 4503608217305088) (nat_lit 66)
  .leaf) (nat_lit 4503668346847232) (nat_lit 74) .leaf)) (nat_lit 4503668346851328) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 4503668346855424) (nat_lit 27) .leaf) (nat_lit
  4503668346859520) (nat_lit 27) .leaf) (nat_lit 4503668346920960) (nat_lit 27) (.node (.node
  .leaf (nat_lit 4503668346925056) (nat_lit 27) .leaf) (nat_lit 4503668346990592) (nat_lit 27)
  .leaf))) (nat_lit 4503668346990593) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4503668616331264) (nat_lit 43) .leaf) (nat_lit 4503672641814528) (nat_lit 67) .leaf) (nat_lit
  4503676936781824) (nat_lit 67) (.node (.node .leaf (nat_lit 4503737066323968) (nat_lit 74)
  .leaf) (nat_lit 4503737066328064) (nat_lit 75) .leaf)) (nat_lit 4503737066332160) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 4503737066336256) (nat_lit 27) .leaf) (nat_lit
  4503737066401792) (nat_lit 27) .leaf) (nat_lit 4503737067372544) (nat_lit 74) (.node .leaf
  (nat_lit 4503741361291264) (nat_lit 75) .leaf)))) (nat_lit 4503741361295360) (nat_lit 75) (.node
  (.node (.node (.node (.node .leaf (nat_lit 4503745656258560) (nat_lit 67) .leaf) (nat_lit
  4521191813414912) (nat_lit 90) .leaf) (nat_lit 4521191813415168) (nat_lit 19) (.node (.node
  .leaf (nat_lit 4521191813415424) (nat_lit 19) .leaf) (nat_lit 4521191813415680) (nat_lit 19)
  .leaf)) (nat_lit 4521191813480960) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  4521191813481216) (nat_lit 19) .leaf) (nat_lit 4521191813546752) (nat_lit 19) .leaf) (nat_lit
  4521191813546753) (nat_lit 19) (.node .leaf (nat_lit 4521192081851136) (nat_lit 19) .leaf)))
  (nat_lit 4521196108382208) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  4521200403349504) (nat_lit 67) .leaf) (nat_lit 4521269122826240) (nat_lit 67) .leaf) (nat_lit
  4538783999459328) (nat_lit 90) (.node (.node .leaf (nat_lit 4538783999459584) (nat_lit 91)
  .leaf) (nat_lit 4538783999459840) (nat_lit 19) .leaf)) (nat_lit 4538783999460096) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 4538783999525632) (nat_lit 19) .leaf) (nat_lit
  4538788294426624) (nat_lit 91) .leaf) (nat_lit 4538788294426880) (nat_lit 91) (.node .leaf
  (nat_lit 4538792589393920) (nat_lit 67) .leaf))))) (nat_lit 4539883511087104) (nat_lit 90)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4785074604081152) (nat_lit 98) .leaf)
  (nat_lit 4785074604085248) (nat_lit 27) .leaf) (nat_lit 4785074604089344) (nat_lit 27) (.node
  (.node .leaf (nat_lit 4785074604093440) (nat_lit 27) .leaf) (nat_lit 4785074604154880) (nat_lit
  27) .leaf)) (nat_lit 4785074604158976) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  4785074604224512) (nat_lit 27) .leaf) (nat_lit 4785074604224513) (nat_lit 27) .leaf) (nat_lit
  4785074620858368) (nat_lit 51) (.node (.node .leaf (nat_lit 4785074637635584) (nat_lit 51)
  .leaf) (nat_lit 4785074906071040) (nat_lit 51) .leaf))) (nat_lit 4785143323570176) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 4803766301753344) (nat_lit 83) .leaf) (nat_lit
  5066549580791808) (nat_lit 98) .leaf) (nat_lit 5066549580795904) (nat_lit 99) (.node (.node
  .leaf (nat_lit 5066549580800000) (nat_lit 27) .leaf) (nat_lit 5066549580804096) (nat_lit 27)
  .leaf)) (nat_lit 5066549580869632) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  5066549597569024) (nat_lit 99) .leaf) (nat_lit 5066549597573120) (nat_lit 99) .leaf) (nat_lit
  5066549614346240) (nat_lit 51) (.node .leaf (nat_lit 5067649092419584) (nat_lit 98) .leaf))))
  (nat_lit 9007199254740992) (nat_lit 105) (.node (.node (.node (.node (.node .leaf (nat_lit
  9007199254741248) (nat_lit 106) .leaf) (nat_lit 9007199254741504) (nat_lit 18) .leaf) (nat_lit
  9007199254745088) (nat_lit 106) (.node (.node .leaf (nat_lit 9007199254749184) (nat_lit 26)
  .leaf) (nat_lit 9007199254806528) (nat_lit 106) .leaf)) (nat_lit 9007199254806784) (nat_lit 107)
  (.node (.node (.node .leaf (nat_lit 9007199254807040) (nat_lit 19) .leaf) (nat_lit
  9007199254810624) (nat_lit 107) .leaf) (nat_lit 9007199254814720) (nat_lit 27) (.node .leaf
  (nat_lit 9007199254872064) (nat_lit 34) .leaf))) (nat_lit 9007199254872320) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 9007199254872576) (nat_lit 19) .leaf) (nat_lit
  9007199254872832) (nat_lit 19) .leaf) (nat_lit 9007199254876160) (nat_lit 35) (.node (.node
  .leaf (nat_lit 9007199254876416) (nat_lit 35) .leaf) (nat_lit 9007199254880256) (nat_lit 27)
  .leaf)) (nat_lit 9007199254884352) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  9007199271518208) (nat_lit 106) .leaf) (nat_lit 9007199288295424) (nat_lit 50) .leaf) (nat_lit
  9007199523176448) (nat_lit 106) (.node .leaf (nat_lit 9007199523176704) (nat_lit 107)
  .leaf)))))) (nat_lit 9007199523176960) (nat_lit 19) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 9007199523242240) (nat_lit 107) .leaf) (nat_lit 9007199523242496) (nat_lit
  19) .leaf) (nat_lit 9007199523242752) (nat_lit 19) (.node (.node .leaf (nat_lit
  9007199523308032) (nat_lit 19) .leaf) (nat_lit 9007199523308288) (nat_lit 19) .leaf)) (nat_lit
  9007199539953664) (nat_lit 107) (.node (.node (.node .leaf (nat_lit 9007199556730880) (nat_lit
  51) .leaf) (nat_lit 9007203549708288) (nat_lit 106) .leaf) (nat_lit 9007207844675584) (nat_lit
  66) (.node (.node .leaf (nat_lit 9007267974217728) (nat_lit 106) .leaf) (nat_lit
  9007267974221824) (nat_lit 107) .leaf))) (nat_lit 9007267974225920) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 9007267974287360) (nat_lit 107) .leaf) (nat_lit 9007267974291456)
  (nat_lit 27) .leaf) (nat_lit 9007267974295552) (nat_lit 27) (.node (.node .leaf (nat_lit
  9007267974356992) (nat_lit 27) .leaf) (nat_lit 9007267974361088) (nat_lit 27) .leaf)) (nat_lit
  9007268242653184) (nat_lit 106) (.node (.node (.node .leaf (nat_lit 9007272269185024) (nat_lit
  107) .leaf) (nat_lit 9007276564152320) (nat_lit 67) .leaf) (nat_lit 9007336693694464) (nat_lit
  74) (.node .leaf (nat_lit 9007336693698560) (nat_lit 75) .leaf)))) (nat_lit 9007336693702656)
  (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 9007336693706752) (nat_lit 27)
  .leaf) (nat_lit 9007336693768192) (nat_lit 27) .leaf) (nat_lit 9007336693772288) (nat_lit 27)
  (.node (.node .leaf (nat_lit 9007336693837824) (nat_lit 27) .leaf) (nat_lit 9007336963178496)
  (nat_lit 75) .leaf)) (nat_lit 9007340988661760) (nat_lit 75) (.node (.node (.node .leaf (nat_lit
  9007340988665856) (nat_lit 75) .leaf) (nat_lit 9007345283629056) (nat_lit 67) .leaf) (nat_lit
  9024791440785408) (nat_lit 106) (.node .leaf (nat_lit 9024791440785664) (nat_lit 107) .leaf)))
  (nat_lit 9024791440785920) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  9024791440851200) (nat_lit 107) .leaf) (nat_lit 9024791440851456) (nat_lit 19) .leaf) (nat_lit
  9024791440851712) (nat_lit 19) (.node (.node .leaf (nat_lit 9024791440916992) (nat_lit 19)
  .leaf) (nat_lit 9024791440917248) (nat_lit 19) .leaf)) (nat_lit 9024791709221376) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 9024791709221632) (nat_lit 19) .leaf) (nat_lit
  9024795735752704) (nat_lit 107) .leaf) (nat_lit 9024800030720000) (nat_lit 67) (.node .leaf
  (nat_lit 9024864455229440) (nat_lit 107) .leaf))))) (nat_lit 9024868750196736) (nat_lit 67)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 9024937469673472) (nat_lit 67) .leaf)
  (nat_lit 9042383626829824) (nat_lit 90) .leaf) (nat_lit 9042383626830080) (nat_lit 91) (.node
  (.node .leaf (nat_lit 9042383626830336) (nat_lit 19) .leaf) (nat_lit 9042383626830592) (nat_lit
  19) .leaf)) (nat_lit 9042383626895872) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  9042383626896128) (nat_lit 19) .leaf) (nat_lit 9042383626961664) (nat_lit 19) .leaf) (nat_lit
  9042383895266048) (nat_lit 19) (.node .leaf (nat_lit 9042387921797120) (nat_lit 91) .leaf)))
  (nat_lit 9042387921797376) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit
  9042392216764416) (nat_lit 67) .leaf) (nat_lit 9042460936241152) (nat_lit 67) .leaf) (nat_lit
  9288674231451648) (nat_lit 106) (.node (.node .leaf (nat_lit 9288674231455744) (nat_lit 107)
  .leaf) (nat_lit 9288674231459840) (nat_lit 27) .leaf)) (nat_lit 9288674231521280) (nat_lit 107)
  (.node (.node (.node .leaf (nat_lit 9288674231525376) (nat_lit 27) .leaf) (nat_lit
  9288674231529472) (nat_lit 27) .leaf) (nat_lit 9288674231590912) (nat_lit 27) (.node .leaf
  (nat_lit 9288674231595008) (nat_lit 27) .leaf)))) (nat_lit 9288674248228864) (nat_lit 107)
  (.node (.node (.node (.node (.node .leaf (nat_lit 9288674265006080) (nat_lit 51) .leaf) (nat_lit
  9288674516664320) (nat_lit 107) .leaf) (nat_lit 9288674533441536) (nat_lit 51) (.node (.node
  .leaf (nat_lit 9288742950936576) (nat_lit 27) .leaf) (nat_lit 9288742950940672) (nat_lit 27)
  .leaf)) (nat_lit 9288811670417408) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  9306266417496064) (nat_lit 106) .leaf) (nat_lit 9324958115168256) (nat_lit 91) .leaf) (nat_lit
  9570149208162304) (nat_lit 98) (.node .leaf (nat_lit 9570149208166400) (nat_lit 99) .leaf)))
  (nat_lit 9570149208170496) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  9570149208174592) (nat_lit 27) .leaf) (nat_lit 9570149208236032) (nat_lit 27) .leaf) (nat_lit
  9570149208240128) (nat_lit 27) (.node (.node .leaf (nat_lit 9570149208305664) (nat_lit 27)
  .leaf) (nat_lit 9570149224939520) (nat_lit 99) .leaf)) (nat_lit 9570149224943616) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 9570149241716736) (nat_lit 51) .leaf) (nat_lit
  9570149510152192) (nat_lit 51) .leaf) (nat_lit 9570217927651328) (nat_lit 27) (.node .leaf
  (nat_lit 9588840905834496) (nat_lit 99) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ77 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  83076749736557242056487941267521536) (nat_lit 56) .leaf) (nat_lit
  83076749736557242056487941267521537) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941267521552) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941267521792) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941267521793) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941267522048) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941267522049) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941267522304) (nat_lit 57) .leaf))) (nat_lit
  83076749736557242056487941267522305) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267525632) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941267525633) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941267529728) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941267529729) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941267533824) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941267533825) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941267587072) (nat_lit 57) .leaf)))) (nat_lit
  83076749736557242056487941267587073) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056487941267587088) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267587328) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267587329) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267587330) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941267587584) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941267587585) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267587586) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267587840) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056487941267587841) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267591168) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267591169) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267591170) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941267591424) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941267591425) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267591426) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267595264) (nat_lit 58) .leaf))))) (nat_lit
  83076749736557242056487941267595265) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242056487941267595266) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267599360) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267599361) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267652864) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941267652865) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941267653120) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267653121) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267653376) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056487941267653377) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267656704) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267656705) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267656960) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941267656961) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941267656962) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267657216) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941267657217) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242056487941267657218) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267660800) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267660801) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267661056) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941267661057) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941267661058) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267664896) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941267664897) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056487941284298752) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941284298768) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941301075968) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941535956992) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941535957248) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941535957504) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941535957760) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941537005568) (nat_lit 58) .leaf)))))) (nat_lit
  83076749736557242056487941552734208) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 83076749736557242056487941552734464) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941569511424) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487945562488832) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487945562488848) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487949857456128) (nat_lit 57) (.node (.node .leaf (nat_lit
  83076749736557242056488009986998272) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056488009987002368) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488009987006464) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056488009987010560) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242056488009987010561) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488009987076096) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488009987076097) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056488009988046848) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056488014281965568) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488014281969664) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488018576932864) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056488078706483200) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056488078706487296) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488078707527680) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488083001446400) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488083001450496) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056488087296413696) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056489040779149312) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056505533453565952) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056505533453566208) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056505533453566464) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242056505533453566720) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056505533453566721) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056505533453632256) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056505533453632257) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056505537748533248) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056505537748533504) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056505542043500544) (nat_lit 58) .leaf))))) (nat_lit
  83076749736557242056506632965193728) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242056523125639610880) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056523125639611136) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056523129934577920) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056523129934578176) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056523134229545216) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056524225151238400) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416244232192) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056769416244236288) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056769416244240384) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242056769416244244480) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416244244481) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056769416244310016) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056769416244310017) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056769416261009408) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416261013504) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056769416277786624) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056770515755859968) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242057050891220951040) (nat_lit 58) .leaf) (nat_lit
  83076749736557242057050891220955136) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242057050891237724160) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242057050891237728256) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242057050891254501376) (nat_lit 58) .leaf) (nat_lit
  83076749736557242057051990732574720) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242060991540894892032) (nat_lit 57) .leaf))) (nat_lit
  83076749736557242060991540894892288) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242060991540894892544) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991540894896128) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242060991540894900224) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242060991540894957568) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242060991540894957584) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540894957824) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540894958080) (nat_lit 59) .leaf))))))) (nat_lit
  83076749736557242060991540894958336) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 83076749736557242060991540894961664) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540894961920) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540894965760) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540894969856) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540895023360) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991540895023361) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540895023616) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540895023617) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991540895023872) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242060991540895023873) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540895027200) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540895027201) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540895027456) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991540895027457) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540895027458) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540895027712) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242060991540895027713) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242060991540895027714) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540895031296) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540895031297) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540895031552) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540895031553) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991540895031554) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540895035392) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540895035393) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991540911669248) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242060991540911669264) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540928446464) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242060991541163327488) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242060991541163327744) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991541163328000) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541163328256) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991541163393536) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242060991541163393792) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242060991541180104704) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541180104960) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541196881920) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991545189859328) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242060991545189859344) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991549484826624) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991609614368768) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242060991609614372864) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991609614376960) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242060991609614381056) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991609614442496) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991609614446592) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991609614512128) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991609614512129) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991609883852800) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991613909336064) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242060991613909340160) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991618204303360) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991678333853696) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991678333857792) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991678333923328) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991678334898176) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991682628816896) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991682628820992) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991686923784192) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242061009133080936448) (nat_lit 58) .leaf) (nat_lit
  83076749736557242061009133080936704) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009133080936960) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061009133080937216) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061009133081002496) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009133081002752) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009133081068288) (nat_lit 59) .leaf)))))) (nat_lit
  83076749736557242061009133081068289) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 83076749736557242061009133349372672) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009137375903744) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009137375904000) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009141670871040) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061009210390347776) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061026725266981376) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061026725266981632) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061026725267047168) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242061026729561948416) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242061026729561948672) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061026733856915712) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061027824778608896) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061273015871602688) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242061273015871606784) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015871610880) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061273015871614976) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242061273015871676416) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242061273015871680512) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015871746048) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061273015871746049) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061273015888379904) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061273015888384000) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015905157120) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061273016173592576) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242061273084591091712) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242061291707569274880) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061554490848321536) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061554490848325632) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061554490848391168) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061554490865094656) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061554490865098752) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061554490881871872) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242061555590359945216) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242065495140522262528) (nat_lit 57) .leaf) (nat_lit
  83076749736557242065495140522328064) (nat_lit 58) .leaf) (nat_lit
  83076749736557242065495140522328320) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140522332160) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495140522332416) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495140522393856) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495140522394112) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140522397696) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065495140522397952) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242065495140522398208) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495140522401792) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140522402048) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495140539039744) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242065495140539105280) (nat_lit 58) .leaf) (nat_lit
  83076749736557242065495140790698240) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140790763776) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242065495140790764032) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065495140790767872) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495140790829824) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140790833664) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495140807475200) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495140807475456) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495140807540992) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140824252416) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065495144817229824) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242065495144817295360) (nat_lit 58) .leaf) (nat_lit
  83076749736557242065495209241743360) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495209241808896) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495209241809152) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495209241812992) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495209241878528) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495209241878784) (nat_lit 59) .leaf)))))))) (nat_lit
  83076749736557242065495209241882624) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 83076749736557242065495209510174720) (nat_lit 58) .leaf)
  (nat_lit 83076749736557242065495209510174976) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495209510178816) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495209510244608) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495213536706560) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495213536710656) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495213536776192) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495217831673856) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065495277961224192) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242065495277961289728) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495277961293824) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495277961359360) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495278230704128) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495282256187392) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495282256191488) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495282256257024) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242065495286551154688) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242065512732708307200) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512732708372736) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512732708372992) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512732708376832) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065512732708438528) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065512732708438784) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512732708442624) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512732976742912) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065512732976808448) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242065512732976808704) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512737003274240) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512737003274496) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065512737003340032) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065512741298241536) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512805722751232) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512805722755072) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242065512805722820864) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242065512810017718272) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512878737199104) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065530324894351872) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065530324894417408) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065530324894417664) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065530324894483200) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065530325162787584) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065530329189318912) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065530329189319168) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242065530329189384704) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065530333484286208) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065530402203762944) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065776615498977280) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065776615499042816) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776615499043072) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776615499046912) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242065776615499112448) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065776615499112704) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776615499116544) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776615515750400) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065776615515754496) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065776615515820032) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776615532527616) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776615784186112) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065776615784189952) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242065776615784255744) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776615800963072) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776684218458112) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065776684218523648) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065776684218527744) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776752937938944) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065794207685017600) (nat_lit 58) .leaf)))))) (nat_lit
  83076749736557242065794207685017856) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 83076749736557242065794207685021696) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065794207685087488) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065812899382690048) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242066058090475692032) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242066058090475757568) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242066058090475761664) (nat_lit 59) .leaf) (nat_lit
  83076749736557242066058090475827200) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242066058090492465152) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242066058090492469248) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242066058090492534784) (nat_lit 59) .leaf) (nat_lit
  83076749736557242066058090509242368) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242066058090777677824) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242066058159195172864) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242066076782173360128) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882535043072) (nat_lit 56) (.node .leaf (nat_lit
  166153499473114484112975882535043328) (nat_lit 57) .leaf)))) (nat_lit
  166153499473114484112975882535043584) (nat_lit 57) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484112975882535043840) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975882535047168) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975882535047424) (nat_lit 57) (.node .leaf (nat_lit
  166153499473114484112975882535051264) (nat_lit 57) .leaf)) (nat_lit
  166153499473114484112975882535055360) (nat_lit 57) (.node (.node .leaf (nat_lit
  166153499473114484112975882535109120) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882535109121) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112975882535109376) (nat_lit 58) .leaf))) (nat_lit
  166153499473114484112975882535109377) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484112975882535112960) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882535112961) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112975882535113216) (nat_lit 58) .leaf)) (nat_lit
  166153499473114484112975882535113217) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112975882535116800) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882535116801) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112975882535117056) (nat_lit 58) .leaf))))) (nat_lit
  166153499473114484112975882535117057) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 166153499473114484112975882535120896) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882535120897) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882535178753) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112975882535179009) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975882535182593) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112975882535182849) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882535186689) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112975882551820288) (nat_lit 57) .leaf))) (nat_lit
  166153499473114484112975882551820544) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  166153499473114484112975882551824384) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975882551824640) (nat_lit 57) (.node .leaf (nat_lit
  166153499473114484112975886830010368) (nat_lit 57) .leaf)) (nat_lit
  166153499473114484112975886830010624) (nat_lit 57) (.node (.node .leaf (nat_lit
  166153499473114484112975886830014464) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975886830014720) (nat_lit 57) (.node .leaf (nat_lit
  166153499473114484112975891124977664) (nat_lit 57) .leaf)))) (nat_lit
  166153499473114484112975951254528000) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484112975951254532096) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975951254597632) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975951254597633) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975955549491200) (nat_lit 58) (.node (.node .leaf (nat_lit
  166153499473114484112975955549495296) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975959844458496) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112993474721088000) (nat_lit 58) .leaf))) (nat_lit
  166153499473114484112993474721088256) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  166153499473114484112993474721153792) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112993474721153793) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112993479016055040) (nat_lit 58) .leaf)) (nat_lit
  166153499473114484112993479016055296) (nat_lit 58) (.node (.node .leaf (nat_lit
  166153499473114484112993483311022336) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112994574232715520) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484113257357511761920) (nat_lit 58) .leaf))))))) (nat_lit
  166153499473114484113257357511766016) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 166153499473114484113257357511831552) (nat_lit 58) .leaf) (nat_lit
  166153499473114484113257357511831553) (nat_lit 59) .leaf) (nat_lit
  166153499473114484113257357528535040) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484113257357528539136) (nat_lit 58) .leaf)) (nat_lit
  166153499473114484113258457023385600) (nat_lit 58) (.node (.node .leaf (nat_lit
  166153499473114484117479482162417920) (nat_lit 58) .leaf) (nat_lit
  166153499473114484117479482162479616) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482162483456) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117479482162483712) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484117479482162487296) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482162487552) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482162549248) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479482162549249) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479482162549504) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482162549505) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482162553088) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484117479482162553089) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484117479482162553344) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482162553345) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482162553346) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482162557184) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479482162557185) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479482179191040) (nat_lit 58) .leaf) (nat_lit
  166153499473114484117479482179194880) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484117479482179260672) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117479482430849536) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484117479482430915328) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482430919168) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482447626496) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479482447626752) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479482447630592) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482447696384) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482464403712) (nat_lit 59) .leaf))))) (nat_lit
  166153499473114484117479486457381120) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 166153499473114484117479486457384960) (nat_lit 58) .leaf) (nat_lit
  166153499473114484117479486457450752) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479486474227984) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479550881898496) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479550881964288) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479550881968128) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479550882033920) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479550882033921) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117479551151378688) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484117479555176861696) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479555176861952) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479555176865792) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479555176931328) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479555176931584) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479559471828992) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479623896346624) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484117479623896412160) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484117479623897391104) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479628191309824) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117497074348458496) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117497074348524288) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117497074348528128) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117497074348593920) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117497074348593921) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117497074616894208) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484117497078643425536) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117497078643425792) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117497078643429632) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117497078643491328) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117497078643495424) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117497082938392832) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117497151657873664) (nat_lit 59) .leaf)))))) (nat_lit
  166153499473114484117514670829470464) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 166153499473114484117514670829536000) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117514675124437504) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117515770341097984) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117760957139132416) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117760957139198208) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117760957139202048) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957139267840) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117760957139267841) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117760957155905536) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484117760957155905792) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957155909632) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117760957155975168) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117760957155975424) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117760957172682752) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957441118464) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117761025858613248) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484117779648836800768) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484118042432132624384) (nat_lit 59) .leaf) (nat_lit
  166153499473114484118042432132689920) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484118042432149397504) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484118043531644248064) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484121983150777836032) (nat_lit 59) .leaf) (nat_lit
  166153499473114484121983154804367616) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484121983155089510656) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484121983223523848448) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484121983223793262848) (nat_lit 59) .leaf) (nat_lit
  166153499473114484121983227818745856) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122000674244399872) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122000678270931456) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122000678556074496) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122000746990412288) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122000747258778112) (nat_lit 59) .leaf))))) (nat_lit
  166153499473114484122000751285309696) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 166153499473114484122000820004790528) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122018270456976128) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122018270725341952) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122018274751873536) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122018343471354368) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122264556783411456) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122264557051847168) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122264557068554496) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484122264625486115072) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  166153499473114484122264625771258112) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122264629797789696) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122264698500493312) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122282148952678912) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122282149237821952) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122282153264353536) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122282221967057152) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484122282222252335616) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484122300844945248768) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122546031760126208) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122546031776833536) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122546032045269248) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122546100479537152) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122564723457728768) (nat_lit 59) (.node .leaf (nat_lit
  249230249209671726173967496444523009) (nat_lit 59) .leaf))) (nat_lit
  249230249209671726173985019911086849) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  249230249209671726173985092925465088) (nat_lit 59) .leaf) (nat_lit
  249230249209671726174248898423566849) (nat_lit 59) (.node .leaf (nat_lit
  249230249209671726174248971437945088) (nat_lit 59) .leaf)) (nat_lit
  249230249209671726174267594416136704) (nat_lit 59) (.node (.node .leaf (nat_lit
  249230249209671726178770236535353856) (nat_lit 59) .leaf) (nat_lit
  249230249209671726178788859512496896) (nat_lit 59) (.node .leaf (nat_lit
  249230249209671726179052738024976896) (nat_lit 59) .leaf)))))))))
theorem hP77 : tP77.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 32767) As77 tP77) =
  true :=
  by decide +kernel
theorem hQ77 : tQ77.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 2290649224)
  (nat_lit 88) Et77 tP77 tQ77) = true :=
  by decide +kernel
theorem class77 : PoleClass 3 7 A77 E77 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V77 (nat_lit 88) tP77 tQ77 p l
  :=
  poleClass_of_checks F77 (As := As77) (nz := (nat_lit 32767)) (Es := Es77)
    (Et := Et77) (C := C77) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP77 hQ77 (by decide +kernel)
theorem codes77 : codesOk 3 7 (nat_lit 101) A77 E77 tE77 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 77. -/
def tL77 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 1) (.node .leaf (nat_lit 17895713) (nat_lit 1) .leaf)) (nat_lit 17895714)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17895953) (nat_lit 0) .leaf) (nat_lit 17895954)
  (nat_lit 1) (.node .leaf (nat_lit 17895969) (nat_lit 1) .leaf))) (nat_lit 17896209) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 17899793) (nat_lit 0) .leaf) (nat_lit 17899794) (nat_lit 1)
  (.node .leaf (nat_lit 17899809) (nat_lit 1) .leaf)) (nat_lit 17961233) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17961234) (nat_lit 1) .leaf) (nat_lit 17961249) (nat_lit 1) (.node .leaf (nat_lit
  17965329) (nat_lit 0) .leaf)))) (nat_lit 18944273) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 18944274) (nat_lit 1) .leaf) (nat_lit 18944289) (nat_lit 1) (.node .leaf (nat_lit
  18944529) (nat_lit 0) .leaf)) (nat_lit 18948369) (nat_lit 0) (.node (.node .leaf (nat_lit
  19009809) (nat_lit 0) .leaf) (nat_lit 34672913) (nat_lit 1) (.node .leaf (nat_lit 34673169)
  (nat_lit 1) .leaf))) (nat_lit 35721489) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  286331153) (nat_lit 3) .leaf) (nat_lit 286331154) (nat_lit 3) (.node .leaf (nat_lit 286331169)
  (nat_lit 3) .leaf)) (nat_lit 286331409) (nat_lit 1) (.node (.node .leaf (nat_lit 286335249)
  (nat_lit 1) .leaf) (nat_lit 286335265) (nat_lit 2) .leaf)))) (nat_lit 286396689) (nat_lit 1)
  (.node (.node (.node (.node (.node .leaf (nat_lit 286396705) (nat_lit 2) .leaf) (nat_lit
  286400785) (nat_lit 0) (.node .leaf (nat_lit 287379729) (nat_lit 1) .leaf)) (nat_lit 287379745)
  (nat_lit 2) (.node (.node .leaf (nat_lit 287383825) (nat_lit 1) .leaf) (nat_lit 287445265)
  (nat_lit 0) (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf))) (nat_lit 554766609) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 554766610) (nat_lit 3) .leaf) (nat_lit 554766625)
  (nat_lit 3) (.node .leaf (nat_lit 554766865) (nat_lit 3) .leaf)) (nat_lit 554770705) (nat_lit 3)
  (.node (.node .leaf (nat_lit 554770721) (nat_lit 3) .leaf) (nat_lit 554832145) (nat_lit 3)
  (.node .leaf (nat_lit 554832161) (nat_lit 3) .leaf)))) (nat_lit 554836241) (nat_lit 1) (.node
  (.node (.node (.node .leaf (nat_lit 555815185) (nat_lit 3) .leaf) (nat_lit 555815201) (nat_lit
  3) (.node .leaf (nat_lit 555819281) (nat_lit 1) .leaf)) (nat_lit 555880721) (nat_lit 1) (.node
  (.node .leaf (nat_lit 571543825) (nat_lit 3) .leaf) (nat_lit 823206161) (nat_lit 3) (.node .leaf
  (nat_lit 823206177) (nat_lit 3) .leaf))) (nat_lit 823267601) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 823267617) (nat_lit 3) .leaf) (nat_lit 823271697) (nat_lit 3) (.node .leaf
  (nat_lit 824250641) (nat_lit 3) .leaf)) (nat_lit 824250657) (nat_lit 3) (.node (.node .leaf
  (nat_lit 824254737) (nat_lit 3) .leaf) (nat_lit 824316177) (nat_lit 3) .leaf)))))
theorem labs77 : tL77.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V77 (nat_lit 88) tP77 tQ77 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 77 with their checks. -/
noncomputable def cert77 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 101), A77, E77, tE77, tL77, _, class77, codes77, labs77⟩

end QED.FourLoop.SetThree.Num.PoleAll
