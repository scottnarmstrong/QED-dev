/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public import QED.FourLoop.LoopD.NumD.Target.Changes
public meta import QED.FourLoop.LoopD.NumD.Target.Changes

/-!
# The table of moves for the target of group IV(d), part 0

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopD.NumD.Target

/-- The changes whose number has the remainder 0 modulo 16. -/
noncomputable def mv0 : MTab := moves% moveTab 14 chOne "
0 - l ll lll llll m lm llm lllm llllm mm lmm llmm lllmm mmm lmmm llmmm mmmm n ln lln llln mn lmn
llmn lllmn mmn lmmn llmmn mmmn lmmmn nn lnn llnn lllnn mnn lmnn llmnn mmnn lmmnn nnn lnnn llnnn
mnnn nnnn 16 - h hh hhh i hi ii l hl hhl il ll hll ill lll m hm hhm im lm hlm ilm llm mm hmm lmm
mmm n hn hhn in ln hln iln lln mn hmn lmn mmn nn hnn lnn mnn nnn 32 - f l ll lll m fm lm llm mm
fmm lmm mmm n fn ln lln mn fmn lmn mmn nn fnn lnn mnn nnn 48 - e ee g eg gg l el gl ggl ll gll lll
m em gm ggm lm mm gmm n en gn ln gln lln mn gmn mmn nn 64 - e ee eee g eg gg ggg l el gl egl ll m
em gm ggm lm mm n en gn ln eln mn gmn nn 80 - a aa c cc l al cl ll m am cm lm mm n an ln 96 - c cc
ccc d cd ccd dd cdd ddd g cg ccg dg cdg ddg gg cgg dgg ggg l cl ccl dl cdl ddl gl cgl dgl ggl ll
cll dll gll lll m cm ccm dm cdm ddm gm cgm dgm ggm lm clm dlm glm llm mm cmm dmm gmm lmm mmm n cn
ccn dn cdn ddn gn ln cln dln lln mn cmn lmn nn cnn dnn 112 - e h i l el hl il ll m lm n ln 128 - a
aa aaa d ad aad dd add e ae de ee l al aal dl adl el ll all dll lll m am aam dm em lm mm n an aan
dn adn en ln aln dln lln mn nn ann lnn 144 - e ee f ef ff g eg fg l el gl ll m em fm gm lm mm n en
fn gn ln mn nn 160 - e ee eee h eh hh k ek eek hk kk ekk kkk l el hl kl kkl ll m em eem hm km ekm
kkm lm elm mm emm kmm mmm n en hn kn ln mn emn lmn nn 176 - b bb c bc cc e be ce ee j cj ej jj l
bl cl el jl ll m bm cm em jm lm mm n 192 - a aa c ac cc f af cf ff h ah ch fh hh l al cl fl hl ll
m am cm fm hm lm mm n an cn fn hn ln mn nn 208 - a aa aaa b ab aab bb abb bbb d ad aad bd abd bbd
dd add bdd ddd l al bl abl bbl dl adl bdl ddl ll all bll dll m am bm abm bbm dm bdm ddm lm blm dlm
mm bmm dmm mmm n an aan bn abn bbn dn adn bdn ddn ln bln dln mn bmn dmn nn bnn dnn lnn mnn nnn 224
- l 240 - a c i l m n 256 - l m 272 - l 288 - a d e k l m n 304 - f h i l m n 320 - b bb bbb d bd
bbd dd bdd ddd g bg bbg dg bdg ddg gg bgg dgg h bh dh gh hh l bl bbl dl bdl ddl gl bgl dgl ggl hl
ll bll dll gll m bm bbm dm bdm ddm gm bgm dgm hm lm blm dlm glm llm mm bmm dmm n bn bbn dn bdn ddn
gn bgn dgn ggn hn ln bln dln gln lln mn bmn dmn gmn lmn mmn nn bnn 336 - b c f g l m n 352 - a b c
f l m n 368 - l m 384 - b bb bbb d bd bbd dd bdd ddd e be de ee eee k bk bbk dk bdk kk bkk kkk l
bl bbl dl ddl el del eel kl kkl ll bll dll ell kll lll m bm bbm dm bdm ddm eem km bkm dkm kkm lm
blm dlm elm klm llm mm bmm dmm emm kmm lmm mmm n bn dn en een kn kkn ln bln dln eln kln lln mn dmn
emn kmn lmn mmn nn bnn dnn enn knn lnn mnn nnn 400 - b d dd bl m dm ddm mm dmm n 416 - b hh n nn
432 - a aa c f ff fff l fl m am aam cm acm fm afm ffm lm alm flm llm mm amm fn ffn ln fmn cnn fnn
448 - a aa aaa b c l al aal bl bbl ll all bll m am alm llm mm amm n ln 464 - a aa aaa b ab aab bb
abb f af aaf bf abf bbf ff aff fff g ag aag bg abg bbg fg ffg gg agg fgg k ak aak bk abk bbk fk
ffk gk agk fgk ggk kk l al aal bl bbl fl ffl gl fgl ggl kl gkl ll fll gll kll lll m am aam bm abm
fm afm ffm gm fgm km lm flm klm llm mm amm fmm gmm n an bn fn gn agn bgn kn akn bkn ln aln bln mn
amn bmn nn 480 - b bb c bc cc e be ce ee h bh ch eh hh j bj cj ej hj jj l bl cl el hl jl m bm cm
em hm jm lm mm n bn cn en jn mn nn 496 - c d f g h l m n 512 - a e m 528 - 544 - 560 - a d e g l m
n 576 - c d f l m 592 - 608 - c h l m 624 - 640 - 656 - b d e g h l m n 672 - a aa c ac cc d ad cd
dd e ae ce de ee g ag cg dg eg gg l al cl dl el gl ll m am cm dm em gm lm mm n an cn dn en gn ln
mn nn 688 - a c cc e ce cce k ak ck kk akk ckk kkk l kl kkl ll kll m cm ccm em km ckm kkm lm klm
llm mm cmm emm kmm lmm mmm kn akn kkn kln mn emn kmn mmn knn lnn 704 - a aa aaa ad aad f df adf
ddf ff dff fff h dh adh ddh fh dfh ffh hh dhh fhh hhh l al aal adl fl hl dhl fhl hhl ll all hll
lll m am aam adm fm dfm hm dhm fhm hhm hlm mm amm fmm hmm n an aan adn fn dfn hn dhn fhn hhn ln
aln hln lln mn amn hmn mmn nn ann hnn 720 - h jj 736 - b bb m bm mm bmm abn 752 - a 768 - 784 - b
c e f k l m n 800 - 816 - f g l 832 - a b c f i l m n 848 - b 864 - 880 - 896 - d dd n dn jn nn
912 - 928 n 944 -"

theorem mv0_ok : mv0.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 4 modulo 16. -/
noncomputable def mv4 : MTab := moves% moveTab 14 chOne "
4 - i ii l il iil ll ill lll illl llll m im lm ilm llm illm lllm mm imm lmm llmm mmm lmmm n in ln
iln lln illn llln mn lmn ilmn llmn mmn lmmn nn lnn llnn mnn lmnn nnn 20 - a aa aaa c ac aac cc acc
ccc l al aal cl acl ccl ll all cll lll m am aam cm acm ccm lm alm clm llm mm amm cmm lmm mmm n an
cn acn ln aln cln lln mn amn cmn lmn mmn nn lnn mnn 36 - i ii iii k ik iik kk ikk kkk l il kl ll
ill kll lll m im iim km ikm kkm lm llm mm imm kmm mmm n in iin kn ikn kkn ln iln kln lln mn imn
lmn nn inn knn lnn mnn nnn 52 - b bb d bd dd ddd l bl dl ddl ll bll dll lll m bm bbm dm ddm lm dlm
llm mm bmm dmm lmm mmm n bn dn bdn ddn ln bln dln lln mn bmn dmn lmn mmn nn bnn dnn lnn mnn nnn 68
- b bbb c bbc bcc ccc l bbl bcl ccl bll cll lll m bm cm lm mm bmm cmm lmm mmm n bn cn ln mn bmn
cmn lmn mmn nn bnn cnn lnn mnn nnn 84 - k l kl ll m lm mm n ln mn 100 - a aa aaa d ad aad dd add
ddd e ae de ee l al aal dl adl ddl el ll all dll lll m am aam dm adm ddm em lm mm n an aan dn adn
ddn en ln aln dln lln mn nn 116 - a aa aaa c ac aac cc acc ccc i ai ci ii l al aal cl acl il ll m
am aam cm acm ccm im lm alm clm llm mm amm n an aan cn acn ccn in ln aln mn amn cmn lmn nn ann 132
- g gg i l gl ll m gm lm n gn 148 - a aa aaa c aal all m am aam amm n an 164 - a aa aaa c ac cc
ccc f af aaf cf ccf ff aff k ak aak ck cck fk afk cfk ffk kk akk ckk fkk kkk l al aal cl ccl fl
afl kl akl ckl ll m am aam cm ccm fm afm cfm ffm km akm ckm fkm kkm lm alm clm flm klm mm amm fmm
kmm mmm n an aan cn fn afn cfn ffn kn akn ln cln mn amn fmn nn ann 180 - a aa d ad h ah i l al ll
m am n an 196 - b d dd f df ff g dg fg gg l dl fl gl ll m dm fm gm lm mm n dn fn gn ln mn nn 212 -
l m 228 - f ff j fj jj l fl jl ll lll m fm jm lm llm mm lmm n fn jn ln mn nn 244 - a i l m 260 - a
aa d ad f af ff g l al fl ll m am fm lm n an fn ln mn nn 276 - l 292 - l m n 308 - b c g i l m n
324 - d h m n 340 - a aa d ad dd ddd g ag dg ddg gg dgg l al dl ddl gl dgl ggl ll m am dm ddm gm
dgm lm dlm glm mm dmm lmm n an dn ddn gn dgn ggn ln dln gln mn dmn gmn lmn mmn nn dnn gnn lnn mnn
nnn 356 - g k gk kk m gm km mm gmm n gn mn 372 - b bb bbb c h bh hh hhh k ck hk kk l hl ll hm km
lm n bn bbn cn hn kn ln mn kmn nn bnn cnn hnn 388 - e ee g eg gg h eh gh ggh hh j ej gj hj jj l el
gl hl ghl jl ll hll lll m em gm hm ghm jm lm mm hmm n en gn hn jn mn nn 404 - a l m am mm ln 420 -
c dl djl m cm mm cmm mmm 436 - a aa b l al all n an 452 - b bb c bc cc e be ce ee j bj cj ej jj k
l bl cl el jl ll m bm cm em jm lm mm n 468 - e f h i j l n 484 - b bb c bc cc e be ce g bg cg eg
gg j l bl cl el gl ll m bm cm em gm lm mm n bn cn en gn ln mn nn 500 - c d e g l m n 516 - a c e f
g l m n 532 - c d f h k l m n 548 - a aa aaa d ad aad dd g ag dg gg j aj aaj dj adj gj jj ajj l al
aal dl adl gl jl ajl ll all m am aam dm adm gm jm ajm lm alm llm mm n an aan dn gn jn ajn ln aln
mn amn lmn nn 564 - a d e f l m n 580 - 596 - 612 - 628 - c d h j l n 644 - 660 - 676 n en 692 bj
m mm 708 c cc ccc 724 - c h hh 740 - f l fl ffl alm n ln nn 756 - 772 - a aa aaa b ab aab bb d ad
aad bd dd add e ae aae be de ade ee aee j aj aaj bj dj adj ej aej jj ajj k ak bk dk ek jk ajk kk l
al bl dl el jl kl ll m am bm dm em jm km lm mm n an bn dn en jn kn ln mn nn 788 - 804 - c d f g h
l m n 820 - a b d e j k l m n 836 - 852 - 868 - b c d e g j l m n 884 - a aa aaa i ii j ij iij jj
bjj ijj jjj k ak aak ik iik jk ijk jjk kk ikk jkk l al aal il iil jl ijl jjl kl akl ikl kkl ll all
ill jll kll lll am aam bm bbm im bim iim jm ajm bjm akm bkm ikm jkm alm blm ilm bmm imm jmm n an
aan bn bbn in bin iin jn ijn jjn akn jkn ln aln bln iln jln nn ann bnn inn jnn 900 - b ah hh bm
916 - 932 - 948 -"

theorem mv4_ok : mv4.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 8 modulo 16. -/
noncomputable def mv8 : MTab := moves% moveTab 14 chOne "
8 - j jj l jl ll lll m jm lm jlm llm mm jmm lmm llmm mmm lmmm mmmm n jn jjn ln jln lln mn jmn lmn
jlmn llmn mmn lmmn mmmn nn jnn lnn llnn mnn jmnn lmnn mmnn nnn lnnn mnnn nnnn 24 - f ff fff h fh
hh l fl ffl hl ll fll lll m fm ffm hm lm flm llm mm fmm lmm mmm n fn ffn hn ln fln hln lln mn fmn
hmn lmn mmn nn fnn lnn mnn nnn 40 - e ee eee k ek eek kk ekk kkk l el eel kl ll ell kll lll m em
eem km ekm kkm lm elm llm mm emm kmm lmm mmm n en een kn ekn ln eln lln mn emn kmn mmn nn enn lnn
mnn 56 - b bb m bm mm bmm mmm n bn mn bmn mmn nn bnn 72 - h hh i hi ii j hj hhj ij jj hjj l hl il
jl ll hll jll lll m hm im jm hjm lm llm mm hmm lmm mmm n hn in jn ln mn nn 88 - e i j l el jl ll m
lm n ln 104 - g k l gl kl ll m lm n ln 120 - a aa c ac cc h ah ch hh l al cl hl ll m am cm hm lm
mm n an cn hn ln mn nn 136 - a aa aaa c ac cc l al ll m am cm lm mm n an cn ln mn nn 152 - a aaa b
aab bb abb bbb l al bl ll all bll lll m am bm lm alm blm llm mm amm bmm lmm mmm n aan bn abn bbn
ln bln lln mn lmn mmn nn ann bnn nnn 168 - e h i j l m n 184 - b c g i l m n 200 - a aa aaa b ab
aab bb abb bbb f af aaf bf ff aff fff g ag aag bg abg bbg fg afg ffg gg agg bgg fgg ggg l al aal
bl abl bbl fl afl ffl gl agl bgl fgl ggl ll all bll fll gll lll m am aam bm abm bbm fm afm ffm gm
agm bgm fgm ggm lm alm blm flm glm llm mm amm fmm lmm n an aan bn abn bbn fn afn gn agn bgn fgn
ggn ln aln bln gln lln mn amn bmn fmn gmn lmn mmn nn ann bnn fnn gnn lnn mnn nnn 216 - f h k l m
232 - b bb bbb c bc bbc cc bcc g bg cg gg l bl bbl cl gl ll m bm bbm cm gm lm mm n bn bbn cn gn ln
mn nn 248 - b bb c bc f bf bi l bl m bm n bn 264 - l 280 - c cc ccc d cd dd g cg dg gg k ck dk gk
kk l cl dl gl kl ll m cm dm gm km lm mm n cn dn gn kn ln mn nn 296 - c cc d cd ccd dd j cj dj jj l
cl dl jl ll m cm dm jm lm n cn dn jn ln mn nn 312 - b d e i l m n 328 - a d e h l m n 344 - a aa
aaa c ac aac cc acc ccc d ad aad cd acd ccd dd add g ag cg dg gg l al aal cl acl dl adl cdl gl ll
all dll m am aam cm acm dm adm gm lm alm mm n an aan cn acn ccn dn adn cdn gn ln aln cln dln lln
mn amn nn ann cnn lnn 360 - j kl m mm n ln 376 - a aa c cc l al aal cl ll n cn hn kn ln aln nn 392
- a aa d ad aad dh j adj jjj l al adl jjl ll jll jm lm an ln 408 b 424 - b f ff l fl dm 440 - c l
ll m cm ccm dm em lm mm emm cn dn 456 - a c h i l 472 - c cc e ce g cg eg gg j l cl el gl ll m cm
gm lm n cn gn ln 488 - b c d e j l m 504 - a aa aaa b ab aab bb abb bbb d ad bd dd g ag aag bg abg
bbg dg gg agg bgg h ah aah bh abh bbh dh gh agh bgh hh l al bl abl bbl dl gl agl bgl hl ahl bhl ll
bll m am aam bm abm bbm dm gm agm bgm hm lm alm blm mm n an aan bn abn dn gn hn ahn ln mn amn nn
520 - a 536 - 552 - a b f j l m n 568 - b bb c bc cc d bd cd dd e be de j dj l bl dl m bm dm n 584
- a c d e h l m n 600 - 616 - 632 - 648 - 664 - a b d e h l m n 680 - n nn 696 - g 712 - b aab bb
bbb bd bl bll m bm bbm mm bmm aan bn abn ann bnn 728 - c 744 - a 760 - 776 - k 792 - a aa aaa b ab
aab bb abb bbb e ae be ee h ah aah bh abh eh hh ahh j aj aaj bj abj bbj ej hj jj l al aal bl abl
el hl ahl jl ajl ll m am bm em hm jm lm mm n an bn mn 808 - a b d e g h m n 824 - 840 - b bb c bc
cc d bd cd dd e be ce h bh ch dh j bj l bl cl el hl ll m bm cm lm n cn ln 856 - 872 - a c d e g i
l m n 888 - a aa c cc i ci ii iii j cj ij jj al aal cl il ail cil iil jl ajl cjl ijl jjl ill jll m
am cm im jm alm clm mm amm cmm imm n cn ccn in jn cjn ijn ln cln iln mn mmn nn cnn inn jnn 904 -
920 - h l n hn 936 - 952 - a aa c i ii aj"

theorem mv8_ok : mv8.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 12 modulo 16. -/
noncomputable def mv12 : MTab := moves% moveTab 14 chOne "
12 - e ee l el eel ll ell lll llll m em eem lm elm llm ellm lllm mm emm lmm elmm llmm mmm lmmm n
en een ln eln lln llln mn emn lmn elmn llmn mmn lmmn mmmn nn enn lnn llnn mnn lmnn mmnn nnn lnnn
mnnn nnnn 28 - e ee k ek kk l el eel kl ekl kkl ll ell kll lll m em km lm elm klm llm mm lmm n en
kn ln eln kln lln mn lmn nn lnn 44 - f ff j fj jj jjj l fl jl jjl ll jll lll m fm ffm jm fjm jjm
lm mm fmm jmm lmm mmm n fn ffn jn fjn ln mn fmn jmn mmn nn fnn jnn lnn mnn nnn 60 - c cc ccc d cd
ccd cccd dd cdd ccdd ddd l cl dl ll cll dll lll dlll m cm dm lm clm dlm llm dllm lllm mm cmm dmm
lmm dlmm llmm mmm dmmm lmmm n ccn dn cdn ddn ln dln lln dlln mn lmn mmn nn cnn dnn lnn mnn nnn 76
- b bb bbb d bd bbd dd bdd ddd l bl bbl dl bdl ddl ll dll m bm bbm dm bdm ddm lm dlm mm dmm n bn
dn bdn ddn ln lln mn dmn nn 92 - b bb bbb d bd dd i bi di ii l bl bbl dl il ll m bm bbm dm im lm
mm n bn dn in ln mn nn 108 - f ff g gg l fl gl ll m fm gm lm mm n fn ln mn nn 124 - a aa aaa d ad
aad dd add f af df l al aal dl adl ddl ll all dll lll m am aam dm adm fm lm alm dlm llm mm n an
aan dn adn fn ln aln dln lln mn amn lmn nn 140 - a aa aaa d ad dd h ah aah dh ddh hh ahh dhh hhh l
al aal dl hl ahl dhl hhl ll all m am aam dm ddm hm ahm dhm hhm lm alm dlm hlm mm amm dmm hmm lmm
mmm n an aan dn hn ahn dhn hhn ln aln hln mn amn dmn hmn lmn nn 156 - f m cm n 172 - e ee f ef ff
h eh fh hh j ej fj hj jj l el fl hl jl ll m em fm hm jm mm n en fn hn jn ln nn 188 - f g gg ggg h
gh ggh hh ghh hhh l gl ggl hl ghl hhl ll gll hll lll m gm ggm hm ghm hhm lm glm hlm llm mm gmm hmm
n gn ggn hn ghn hhn ln gln hln lln mn gmn hmn lmn mmn nn 204 - a aa aaa b ab aab bb abb bbb e ae
be ee g ag aag bg abg bbg eg gg agg bgg l al aal bl abl bbl el gl agl bgl ggl ll all bll gll lll m
am aam bm em gm lm mm n an aan bn abn bbn en gn agn ggn ln aln gln lln mn nn ann 220 - a c e k l m
n 236 - b bb d bd dd e be de j bj l bl dl el ll m bm dm lm mm n bn dn jn ln 252 - a c g h l m n
268 - a c e f l m n 284 - a c g k l m n 300 - a d j l m n 316 - a b e i l m n 332 - e f g l m n
348 - d f l m n 364 - e ee i l il m em im n ln 380 - kk bkk l ll am amm bmm hn hhn hln hmn hnn 396
- a aa c ac cc acc d ad cd dd h dh hh l al aal cl acl ccl dl adl cdl ddl hl ahl chl ll all dll hll
m am dm mm cn ln cln dln lln 412 - l ll lll n hn jn ln nn 428 - 444 - g ggg m dnn 460 - b bb c bc
cc f bf cf ff h bh ch fh hh k bk ck fk hk kk l bl cl fl hl kl ll m bm cm fm hm km lm mm n bn cn fn
hn kn ln mn nn 476 - a aa aaa c ac cc g ag aag cg gg agg j aj cj gj jj l al aal cl gl agl jl ll m
am aam cm ccm gm agm cgm jm ajm lm alm clm glm llm mm amm n an aan cn gn jn ln aln mn nn 492 - b c
f h i l m n 508 - a c e f h l m n 524 - a c k l m n 540 - c d g i j l m n 556 - a c e h j l m n
572 - 588 - 604 - 620 - 636 - 652 - b d f g h l m n 668 - a b e g l m 684 - b d bd dd k kk kl km
kn 700 - nn ann 716 - a al 732 - c ac aac cc acc h ch cch hh chh hhh cl acl ccl dl cdl hl ahl chl
dhl hhl cll hll clm n ln 748 fn 764 - 780 - a b c bc f h k l m n 796 - a b c e g l m n 812 - 828 -
b d h i l m n 844 - 860 - c d e g h l m n 876 - 892 - f ff fff ffl dfm 908 - bl m 924 - n 940 -
956 hm"

theorem mv12_ok : mv12.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Target

end
