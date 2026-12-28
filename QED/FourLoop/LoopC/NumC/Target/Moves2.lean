/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public import QED.FourLoop.LoopC.NumC.Target.Changes
public meta import QED.FourLoop.LoopC.NumC.Target.Changes

/-!
# The table of moves for the target of group IV(c), part 2

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Target

/-- The changes whose number has the remainder 2 modulo 16. -/
noncomputable def mv2 : MTab := moves% moveTab 14 chOne "
2 - h hh hhh l hl hhl hhhl ll hll hhll lll hlll llll m hm hhm lm hlm llm hllm lllm mm hmm lmm mmm
n hn hhn ln hln lln llln mn hmn lmn mmn nn hnn lnn mnn nnn 18 - d dd ddd l ddl ll m dm lm mm dmm
lmm mmm n dn mn mmn nn 34 - g gg ggg l gl ggl ll gll lll m gm ggm lm glm llm mm gmm lmm mmm n gn
ggn ln gln lln mn gmn lmn mmn nn gnn lnn mnn nnn 50 - a aa aaa aaaa b ab aab aaab bb abb aabb bbb
abbb bbbb l al aal aaal bl abl aabl bbl bbbl ll all bll lll m am aam aaam bm abm aabm bbm lm alm
aalm blm llm mm amm aamm bmm mmm ammm n an aan aaan bn abn aabn bbn ln aln aaln bln lln mn amn
aamn bmn mmn nn ann aann 66 - d g gg l gl ll m gm lm mm mmm n gn ln mn mmn nn 82 - g gg ggg gggg i
gi ii l gl ggl il ll gll lll m gm ggm im lm mm gmm n gn ggn ln mn gmn 98 - d e l dl ll m lm n ln
114 - l m 130 - d dd ddd e de dde ddde ee dee ddee eee deee eeee l dl ddl dddl el del ddel eel
deel eeel ll dll ddll ell dell lll dlll elll llll m dm ddm em dem eem deem eeem lm dlm elm llm
ellm lllm mm dmm emm lmm elmm llmm mmm emmm lmmm mmmm n dn ddn en den een deen eeen ln dln deln
eeln lln dlln llln mn dmn emn demn lmn mmn mmmn nn dnn enn dlnn elnn mnn nnn mnnn 146 - c k n 162
- c cc d g cg gg h ch gh hh l cl gl ll m cm gm hm lm mm cmm n cn gn hn ln mn nn 178 - 194 - a aa
aaa c ac aac cc ccc h ah aah ch ach cch hh ahh chh j aj jj l al aal cl acl ccl hl ahl chl jl ll m
am aam cm acm hm ahm chm jm lm alm hlm mm n an aan hn ahn ln aln hln mn nn 210 - c j cj jj l cl jl
ll n cn mn nn 226 - 242 - h l 258 - a g gg i l m am mm n 274 - d l m dm dn 290 - 306 - 322 - d dd
ddd e de dde ee dee eee i di ddi ei ii dii l dl ddl el del eel il dil iil ll dll ell ill lll m dm
ddm em dem eem im dim iim lm dlm elm ilm llm mm dmm emm imm lmm mmm mmmm n dn ddn en den een in
din ln dln eln iln lln mn dmn emn imn lmn mmn mmmn nn dnn enn lnn mnn nnn 338 - 354 - c d h l m n
370 - a aa b d dd f af bf ff l al fl ll m am bm fm lm mm n 386 - d h l m n 402 - a aa aaa c ac aac
cc d ad cd acd dd h ah dh j aj cj dj adj jj l al aal cl acl dl jl m am cm dm hm jm lm mm n an cn
mn 418 - d dd g k l m dm mm n 434 - g i j l 450 - a aa d ad dd e j aj dj jj l al dl jl ll m am dm
lm n an dn jn ln mn nn 466 - l 482 - b bb e h j l m n 498 - 514 - a aa aaa aaaa c ac aac aaac cc
acc aacc ccc h ah aah aaah ch ach aach cch hh ahh chh hhh i ai aai aaai ci aci aaci cci hi ahi chi
hhi ii aii aaii cii hii iii l al aal cl acl aacl ccl hl ahl chl hhl il ail aail cil hil iil ll all
cll hll ill lll m am aam aaam cm acm aacm ccm hm ahm chm hhm im aim aaim cim him iim lm alm aalm
clm hlm ilm llm mm amm aamm cmm hmm imm lmm mmm n an aan aaan cn acn aacn hn ahn hhn in ain aain
cin hin iin ln aln aaln cln hln iln lln mn amn aamn cmn hmn lmn mmn nn ann aann hnn inn lnn mnn
nnn 530 - 546 - 562 denn"

theorem mv2_ok : mv2.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 6 modulo 16. -/
noncomputable def mv6 : MTab := moves% moveTab 14 chOne "
6 - j jj jjj l jl jjl ll jll lll llll m jm jjm lm jlm llm lllm mm jmm lmm llmm mmm lmmm mmmm n jn
jjn ln jln lln llln mn jmn lmn llmn mmn lmmn mmmn nn jnn lnn llnn mnn lmnn mmnn nnn lnnn mnnn 22 -
l ll m lm llm mm lmm n bn ln lln mn lmn mmn nn lnn mnn nnn 38 - d dd ddd h dh ddh hh dhh hhh l dl
ddl hl dhl hhl ll dll hll lll m dm ddm hm dhm hhm lm dlm hlm llm mm dmm hmm lmm mmm n dn ddn hn
dhn hhn ln dln hln lln mn dmn hmn lmn mmn nn dnn hnn lnn mnn nnn 54 - i ii iii l il iil ll ill lll
m im iim lm ilm llm mm imm lmm mmm n in iin ln iln lln mn imn lmn mmn nn inn lnn mnn nnn 70 - a aa
aaa e ae aae ee aee i ai aai ei ii aii l al aal el ael eel il ail ll all ell ill lll m am aam em
aem eem im aim lm alm elm ilm llm ellm lllm mm amm emm imm lmm llmm mmm emmm lmmm mmmm n an aan en
aen in ain ln aln eln lln mn amn emn lmn mmn nn ann enn lnn mnn nnn 86 - d dd l m n 102 - l m 118
- g l m n 134 - a aa aaa aaaa b ab aab aaab bb abb aabb bbb abbb bbbb i ai aai aaai bi abi aabi
bbi abbi bbbi ii aii aaii bii abii bbii iii aiii biii iiii l al aal aaal bl abl aabl bbl abbl bbbl
il ail aail bil abil bbil iil aiil biil iiil ll all aall bll abll bbll ill aill bill iill lll alll
blll illl llll m am aam aaam bm abm aabm bbm abbm bbbm im aim aaim bim abim bbim iim aiim iiim lm
alm aalm blm ablm bblm ilm ailm llm allm bllm lllm mm amm aamm bmm abmm bbmm imm aimm iimm lmm
almm blmm llmm mmm ammm immm lmmm mmmm n an aan aaan bn abn aabn bbn abbn bbbn in ain aain bin
abin bbin iin aiin iiin ln aln aaln bln abln bbln iln ailn biln lln alln blln llln mn amn aamn bmn
abmn bbmn imn aimn bimn iimn lmn almn blmn llmn mmn ammn bmmn immn lmmn mmmn nn ann aann bnn abnn
bbnn inn ainn binn iinn lnn alnn blnn llnn mnn amnn bmnn imnn lmnn mmnn nnn annn bnnn innn lnnn
mnnn nnnn 150 - d l n 166 - d l ll 182 - d dd ddd dddd g dg ddg gg l dl ddl dddl gl ll dll lll m
dm ddm dddm gm dgm ggm lm dlm ddlm glm llm mm dmm gmm lmm mmm dmmm mmmm n dn ddn dddn gn dgn ggn
ln dln ddln lln mn dmn ddmn gmn lmn mmn nn dnn lnn mnn nnn 198 - a j l 214 - m 230 - b bb bbb c bc
bbc cc bcc ccc e be ce bce ee l bl bbl cl bcl ccl el bel ll m bm n bn cn bcn ln 246 - a b m 262 -
a aa c ac cc f cf i l al cl fl ll m n 278 - 294 - a l 310 - 326 - 342 - i l m n 358 - b bb c bc cc
d bd bbd cd bcd dd l bl dl ll m bm bbm cm dm lm mm n bn dn mn 374 - b bb bbb bbbb c bc bbc bbbc cc
bcc bbcc ccc bccc cccc i bi bbi bbbi ci bci bbci cci bcci ccci ii bii bbii cii bcii ccii iii biii
ciii iiii l bl bbl bbbl cl bcl bbcl ccl bccl cccl il bil bbil cil bcil ccil iil biil ll bll bbll
cll bcll ccll ill bill cill iill lll blll clll illl llll m bm bbm bbbm cm bcm bbcm ccm bccm cccm
im bim bbim cim bcim ccim iim biim ciim iiim lm blm bblm clm bclm cclm ilm bilm llm bllm cllm illm
lllm mm bmm bbmm cmm bcmm ccmm imm bimm cimm iimm lmm blmm clmm llmm mmm bmmm cmmm immm lmmm mmmm
n bn bbn bbbn cn bcn bbcn ccn bccn cccn in bin bbin cin bcin ccin iin biin ciin iiin ln bln bbln
cln bcln iln biln lln blln clln illn llln mn bmn bbmn cmn bcmn ccmn imn bimn cimn iimn lmn blmn
clmn llmn mmn bmmn cmmn immn lmmn mmmn nn bnn bbnn cnn bcnn ccnn inn binn cinn iinn lnn blnn clnn
llnn mnn bmnn cmnn imnn lmnn mmnn nnn bnnn cnnn innn mnnn nnnn 390 - a aa aaa aaaa b ab aab bb abb
aabb bbb abbb bbbb k ak aak aaak bk abk bbk abbk bbbk kk akk aakk bkk bbkk kkk l al aal aaal bl
abl bbl abbl bbbl kl akl aakl bkl bbkl kkl ll all aall bll bbll kll lll m am aam aaam bm abm bbm
abbm bbbm km akm aakm bkm bbkm kkm lm alm aalm blm bblm klm llm mm amm aamm bmm bbmm kmm lmm mmm n
an aan aaan bn abn bbn abbn bbbn kn akn aakn bkn bbkn kkn ln aln bln bbln kln lln mn amn aamn bmn
bbmn kmn lmn mmn nn ann aann bnn bbnn knn lnn mnn nnn 406 - d f h hh l hl m hm lm mm 422 - a aa d
ad dd f i l m am n 438 - a l 454 - a aa aaa aaaa e ae aae aaae ee aee aaee eee aeee eeee i ai aai
aaai ei aei aaei eei ii aii aaii eii l al aal aaal el ael aael eel aeel eeel il ail aail eil iil
ll all aall ell aell eell ill iill lll alll elll illl llll m am aam aaam em aem eem im aim aaim
eim iim lm alm elm ilm llm mm amm emm lmm n an aan aaan en aen een in ain aain ein iin ln aln aaln
eln iln lln alln llln mn amn aamn imn lmn mmn nn ann enn inn lnn nnn 470 - 486 - 502 - d dd g k dk
l dl ll 518 - a aa c ac cc d ad cd dd e h ah dh l dl m am dm hm lm n 534 - 550 - b j k l m n 566
addd dddl"

theorem mv6_ok : mv6.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 10 modulo 16. -/
noncomputable def mv10 : MTab := moves% moveTab 14 chOne "
10 - k l m lm n mn nn 26 - b bb bbb c bc bbc bbbc cc bcc bbcc ccc bccc cccc l bl bbl bbbl cl bcl
bbcl ccl bccl cccl ll bll bbll cll bcll ccll lll blll clll llll m bm bbm bbbm cm bcm bbcm ccm bccm
cccm lm blm bblm clm bclm cclm llm bllm cllm lllm mm bmm bbmm cmm bcmm ccmm lmm blmm clmm llmm mmm
lmmm n bn bbn bbbn cn bcn bbcn ccn bccn cccn ln bln bbln cln bcln ccln lln blln clln llln mn bmn
bbmn cmn bcmn ccmn lmn blmn clmn llmn mmn lmmn mmmn nn bnn bbnn cnn bcnn ccnn lnn blnn clnn llnn
mnn lmnn mmnn nnn bnnn cnnn lnnn mnnn nnnn 42 - d dd ddd h dh ddh hh dhh hhh l dl ddl hl dhl hhl
ll dll hll lll m dm ddm hm dhm hhm hhhm lm dlm hlm llm mm dmm hmm lmm mmm n dn ddn hn dhn hhn hhhn
ln dln hln lln mn dmn hmn lmn mmn nn dnn hnn lnn mnn nnn 58 - c cc l cl m n 74 - d dd k l kl ll m
mm n ln 90 - a aa c ac cc i ai ci l al cl ll m am cm im lm mm n an cn in ln mn nn 106 - l m 122 -
g h l m gm hm lm mm mmm n hn ln mn nn nnn 138 - g gg ggg h gh ggh hh ghh hhh l gl ggl hl ghl hhl
ll gll hll lll m gm ggm hm ghm hhm lm glm hlm llm mm gmm hmm lmm mmm n gn ggn hn ln mn gmn hmn mmn
nn gnn hnn mnn nnn 154 - a aa c i l m n 170 - a c d l 186 - b bb bbb bbbb f bf bbf ff bff fff k bk
bbk bbbk fk bfk ffk kk bkk bbkk fkk kkk l bl bbl bbbl fl bfl ffl kl bkl fkl kkl ll bll bbll fll
kll lll blll m bm bbm bbbm fm bfm ffm km bkm fkm kkm lm blm bblm flm klm llm bllm mm bmm bbmm fmm
kmm lmm mmm n bn bbn fn bfn ffn kn bkn fkn kkn ln bln fln kln lln mn bmn fmn kmn lmn mmn nn bnn
fnn knn lnn mnn nnn 202 - i l il m n 218 - c cc ccc i ci cci ccci ii cii ccii iii ciii iiii l cl
ccl cccl il cil ccil iil ciil iiil ll cll ccll ill cill iill lll clll illl m cm ccm im cim iim lm
clm ilm llm mm cmm imm lmm mmm n cn ccn in cin ccin iin ciin iiin ln cln ccln iln ciln iiln lln
clln illn mn cmn imn lmn mmn nn cnn inn iinn lnn mnn nnn 234 - 250 - 266 - l 282 - 298 - b e be ee
l el m bm em lm mm lmm n bn en mn nn 314 - d dd h hh l dl m dm hm mm n dn 330 - d h l 346 - a e i
l m n 362 - b e l el ll m n 378 - d dd g dg l dl gl ll m dm gm lm n dn ln 394 - b bb c bc cc ccc g
bg cg gg k kk l bl cl gl ll m bm bbm cm gm km lm mm cmm n bn bbn cn ln mn nn 410 - 426 - a aa d ad
dd e i l m am dm n 442 - d e l m n 458 - b d e g h 474 - 490 - 506 - a aa aaa aaaa b d ad aad bd
dd add bdd ddd addd bddd dddd g dg ddg l al aal aaal adl ddl addl ll all aall lll alll m am bm dm
adm ddm lm alm llm mm n ln lln 522 - 538 - 554 - a b c d e h j l m 570 - i ii iii iiii m im iim
iiim mm imm iimm mmm immm mmmm"

theorem mv10_ok : mv10.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 14 modulo 16. -/
noncomputable def mv14 : MTab := moves% moveTab 14 chOne "
14 - d dd ddd l dl ll dll lll m dm ddm lm llm lllm mm dmm mmm n dn ln lln mn dmn mmn nn dnn lnn
mnn nnn 30 - l ll m n ln 46 - b j l m n 62 - b bb bbb d bd dd k bk bbk dk kk bkk l bl dl kl bkl ll
bll kll m bm bbm dm km lm blm llm mm bmm kmm mmm n bn kn ln mn nn 78 - b g l ll m n ln nn 94 - g l
fl gl ll gm lm n gn ln 110 - f l m n 126 - g l m gm lm mm lmm mmm n mn mmn mnn 142 - a aa aaa c ac
aac cc ccc h ah aah ch ach cch hh ahh chh hhh l al aal cl acl ccl hl ahl chl hhl ll all cll hll
lll m am aam cm acm ccm hm ahm chm hhm lm alm clm hlm llm mm amm cmm hmm lmm mmm cmmm mmmm n an
aan cn acn ccn hn ahn chn hhn ln aln cln hln lln mn amn cmn hmn lmn mmn cmmn mmmn nn ann cnn hnn
lnn mnn cmnn mmnn nnn cnnn mnnn 158 - b bb bbb f bf bbf ff bff fff k bk bbk fk bfk ffk kk bkk fkk
kkk kkkk l bl bbl fl bfl ffl kl bkl fkl kkl kkkl ll bll fll kll kkll lll blll klll llll m bm bbm
fm bfm ffm km bkm fkm kkm kkkm lm blm flm klm kklm llm lllm mm bmm fmm kmm kkmm lmm klmm llmm mmm
bmmm fmmm kmmm lmmm mmmm n bn bbn fn bfn ffn kn bkn fkn kkn ln bln fln kln kkln lln mn bmn fmn kmn
kkmn lmn mmn bmmn nn bnn fnn knn lnn mnn fmnn nnn fnnn 174 - c cc ccc g cg ccg gg cgg j cj ccj gj
cgj jj cjj gjj jjj k ck cck gk cgk ggk jk kk ckk gkk kkk l cl ccl cccl gl cgl ggl jl cjl gjl jjl
kl ckl gkl ll cll gll jll lll m cm ccm gm cgm ggm jm cjm gjm jjm km ckm gkm kkm lm clm glm jlm klm
llm mm cmm gmm jmm kmm lmm mmm n cn ccn gn cgn jn cjn jjn kn ckn gkn kkn ln cln gln jln kln lln mn
cmn gmn jmn kmn lmn mmn nn cnn jnn knn lnn 190 - 206 - a aa b ab bb e ae be ee f af bf ef ff l al
bl el fl ll m am bm em fm lm mm n an bn en fn ln mn nn 222 - a e l m 238 - 254 - 270 - l n 286 - d
dd h dh i l m dm n dn 302 - m 318 - g 334 - g l m n 350 - c m 366 - a aa c ac cc acc ccc f af cf
ccf cccf ff cff fff i ci fi ii cii l al cl ccl fl ll cll lll m am cm ccm fm im cim llm mm cmm fmm
mmm n an cn fn ffn in cin ln lln mn cmn fmn lmn mmn nn cnn fnn mnn nnn 382 - a aa aaa b ab bb bbb
j aj bj bbj jj k ak bk bbk jk kk l al bl jl kl ll m am bm bbm jm km bkm lm mm bmm kmm mmm n an bn
bbn jn kn ln mn bmn mmn nn bnn 398 - a aa e ae g ag m am em mm mmm n an 414 - 430 - 446 - a c f j
n 462 - l 478 - b 494 - 510 - d dd h dh ddh hh dhh hhh k dk ddk hk dhk hhk kk dkk hkk kkk l dl hl
dhl hhl kl hkl kkl ll dll hll lll m dm ddm hm dhm hhm km dkm hkm kkm lm hlm klm llm mm dmm hmm kmm
lmm mmm n dn hn dhn hhn kn dkn ln mn dmn hmn kmn mmn nn hnn knn mnn 526 - 542 - b c d dd e f k l
dl m dm n dn 558 - a c f ff g k ak ck fk kk al fl m cm km mm n an cn fn kn mn nn"

theorem mv14_ok : mv14.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
