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
# The table of moves for the target of group IV(d), part 2

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopD.NumD.Target

/-- The changes whose number has the remainder 2 modulo 16. -/
noncomputable def mv2 : MTab := moves% moveTab 14 chOne "
2 - l ll lll llll m lm llm lllm mm lmm llmm lllmm mmm lmmm llmmm mmmm lmmmm n ln lln llln mn lmn
llmn lllmn mmn lmmn llmmn mmmn lmmmn nn lnn llnn lllnn mnn lmnn llmnn mmnn lmmnn mmmnn nnn lnnn
llnnn mnnn lmnnn mmnnn nnnn lnnnn mnnnn nnnnn 18 - e ee eee i ei ii l el eel il iil ll ell lll m
em eem im lm elm llm mm lmm mmm n en in ln mn emn lmn nn 34 - e f l m em fm lm mm n fn ln mn nn 50
- c cc ccc d cd dd ddd l cl ccl dl cdl ddl ll cll dll cdll ddll lll dlll m cm ccm dm ddm lm clm
dlm llm dllm mm cmm dmm lmm dlmm llmm mmm lmmm n cn ccn dn ddn ln cln dln lln llln mn cmn dmn lmn
llmn mmn lmmn nn lnn mnn 66 - a aa aaa d ad aad dd add ddd l al aal dl adl ddl ll all dll lll m am
aam dm adm ddm lm alm dlm llm mm amm dmm lmm mmm n an aan dn ddn ln aln lln mn amn lmn mmn nn ann
lnn mnn nnn 82 - h i k l ll m lm n ln 98 - a aa aaa c ac aac cc acc ccc l al aal cl acl ccl ll all
cll lll m am aam cm acm ccm lm alm clm llm mm n an aan cn ln aln cln lln mn amn lmn nn 114 - e ee
eee i l el eel ll m em eem lm elm mm emm lmm n en een ln mn emn lmn mmn nn mnn 130 - k gk ggk kk l
kl ll m km n gn ln 146 - c d l dl m dm mm ddn dnn 162 - e h i k l m n 178 - d dd g dg gg h dh gh
hh l dl gl hl ll m dm gm hm lm mm n dn gn ln 194 - a aa d ad e h ah l al dl ll m n an ln 210 - h j
k l m n 226 - a aa aaa d ad aad dd add ddd i ai di ii j aj aaj dj adj ddj ij jj ajj djj l al aal
dl adl ddl il jl ajl djl jjl ll all dll jll lll m am aam dm adm ddm im jm ajm djm lm alm dlm jlm
llm mm dmm n an dn adn ddn in jn ln aln mn nn ann 242 - 258 - e f g l m n 274 - 290 - l 306 - 322
- 338 - a aa aaa b ab aab bb abb bbb f af bf g ag aag bg abg bbg fg gg agg bgg ggg l al aal bl abl
bbl fl gl agl ggl ll m am aam bm abm bbm gm agm bgm ggm lm alm blm glm mm amm bmm gmm mmm n an aan
bn abn bbn gn agn bgn ggn ln aln bln gln mn amn bmn gmn mmn nn ann bnn 354 - a aa aaa c ac aac cc
acc ccc d ad aad cd acd ccd dd add cdd e ae ce de ee l al aal cl acl dl adl cdl ddl el ll all dll
m am aam cm acm ccm dm adm em lm alm mm n an aan cn acn ccn dn adn cdn en ln aln cln dln lln mn
amn nn ann cnn lnn 370 n 386 - a aa aaa b c cc cll m am mm mmm cn 402 - 418 - b c l n nn 434 - c d
f l ll m n nn 450 - f ff h fh hh j fj hj jj k fk hk jk kk l fl hl jl kl ll m fm hm jm km lm mm n
fn hn jn kn ln mn nn 466 - b bb d bd dd ddd e be de ee dee f bf df ef ff l bl dl el fl ll m bm dm
em dem fm lm mm n bn dn en fn ln mn nn 482 - a aa aaa b ab aab bb abb d ad bd dd h ah aah bh abh
bbh dh hh l al aal bl dl hl ahl ll m am aam bm abm bbm dm hm lm alm mm n an aan bn abn bbn dn ln
aln mn nn 498 - a aa d ad f af df ff g h ah dh fh l al dl hl ll m n an fn hn 514 - a aa d ad dd e
ae de ee f af df ef ff g ag dg eg fg gg l al dl el fl gl ll m am dm em fm gm lm mm n an dn en fn
gn ln mn nn 530 - 546 - 562 - a aa aaa b ab aab bb abb bbb d ad aad bd abd bbd dd add g ag bg dg
gg j aj aaj bj abj bbj dj adj gj jj l al bl abl bbl dl gl jl ll m am bm dm gm jm lm mm n an bn abn
bbn dn gn jn ln mn nn 578 - 594 - 610 - 626 - 642 - 658 - a b d g h l m n 674 - b c d e f l m n
690 - b bb j bj jj k bk jk kk bl jl kl jm jn kn 706 - a aa h 722 - c dl 738 - fn bnn 754 - 770 - a
aa aaa b ab bb e ae aae be ee aee eee j aj bj ej jj k ak bk ek jk kk l al bl el jl kl ll m am bm
em eem jm km lm mm n an bn en jn kn ln mn nn 786 - b c e f k l m n 802 - 818 - b d h j k l m n 834
- 850 - 866 - c d e g i j l m n 882 - b c d e g l m n 898 - f df ddf h dh ddh dfh dhh 914 - 930 -
946 - a"

theorem mv2_ok : mv2.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 6 modulo 16. -/
noncomputable def mv6 : MTab := moves% moveTab 14 chOne "
6 - e ee eee l el eel ll ell lll elll llll m em eem lm elm llm ellm lllm mm emm lmm llmm mmm lmmm
n en een ln eln lln llln mn emn lmn llmn mmn lmmn nn enn lnn llnn mnn lmnn nnn 22 - f ff fff j fj
jj jjj l fl ffl jl fjl jjl ll fll jll lll m fm ffm jm fjm jjm lm flm jlm llm mm fmm jmm lmm mmm n
fn ffn jn jjn ln fln jln lln mn fmn jmn lmn mmn nn fnn jnn lnn mnn nnn 38 - h hh hhh k hk hhk kk
hkk kkk l hl hhl kl kkl ll hll kll lll m hm hhm km hkm kkm lm klm llm mm hmm kmm mmm n hn hhn kn
hkn kkn ln hln kln lln mn hmn lmn mmn nn hnn knn lnn mnn nnn 54 - a aa aaa d ad aad dd l al aal dl
adl ll all m am aam dm lm alm llm mm amm lmm mmm n an aan dn ln aln lln mn amn nn ann 70 - h hh
hhh i hi ii iii k hk hhk ik iik kk ikk l hl hhl il iil kl hkl ikl ll m hm im iim km hkm ikm lm ilm
mm imm n hn hhn in kn ln kln mn kmn lmn mmn nn 86 - e l el ll m lm n ln 102 - h j k l ll m lm n ln
118 - e ee g eg gg h l el gl hl ll m em gm lm mm n en een gn egn ggn ln eln gln mn emn gmn lmn mmn
nn enn gnn lnn mnn 134 - f ff fff h fh hh hhh l fl hhl hll m fm ffm hm fhm hhm hlm mm hmm mmm n fn
hn mn nn 150 - b bb bbb d bd bbd dd bdd ddd j jj jjj l bl bbl dl bdl ddl jl bjl djl jjl ll bll dll
jll lll m bm bbm dm bdm ddm jm jjm lm blm dlm jlm mm bmm dmm jmm mmm n bn dn bdn jn bjn jjn ln bln
dln lln mn bmn jmn mmn nn bnn jnn lnn mnn nnn 166 - a aa c ac cc e ae ce ee k ak ck ek kk akk ckk
ekk l al cl el kl ll m am cm em km lm mm n an cn en kn ln mn nn 182 - b d g i l m n 198 - b bb bbb
c bc bbc cc bcc ccc f bf cf ff g bg bbg cg ccg fg gg l bl bbl cl bcl ccl fl gl bgl cgl ll bll m bm
bbm cm bcm ccm fm gm cgm lm blm mm n bn bbn cn ccn gn ln cln mn 214 - a c k l m n 230 - b bb d bd
dd g bg dg gg j bj dj gj jj l bl dl gl jl ll m bm dm gm jm lm mm n bn dn gn jn ln mn nn 246 - a i
l m 262 - a aa c ac aac cc acc f af aaf cf acf ff aff g ag cg fg gg l al aal cl acl fl afl gl ll
all m am cm fm gm lm mm n an aan cn acn fn afn gn ln aln mn nn 278 - b d h k l m n 294 - 310 - d i
m n 326 - a h m n 342 - a c g l m n 358 - f fg ffg gj l lm 374 - b c cc ccc l cm n cn ccn ln nn
cnn lnn nnn 390 - c d h l cl dl hl ll m cm lm n 406 - 422 - b bl bbl bdl bjl bll m mm n abn nn ann
438 - l ll m lm mm n ln lln mn lmn nnn 454 - e f h i l m n 470 - a c i j l m n 486 - a aa b ab aab
bb c ac bc cc g ag aag bg abg cg gg j aj aaj bj abj gj l al bl bbl cl gl ll m am aam bm abm cm gm
lm mm n an bn cn gn ln mn nn 502 - a aa d ad dd ddd e ae de dde ee dee eee g ag dg ddg eg deg eeg
gg h ah dh ddh eh deh eeh gh dgh egh ggh hh dhh ehh ghh hhh l al dl ddl el gl hl dhl ehl ghl hhl
ll m am dm ddm em dem eem gm dgm egm ggm hm dhm ehm ghm hhm lm dlm elm glm hlm mm dmm emm gmm hmm
lmm n an dn ddn en den gn hn dhn ehn ghn hhn ln hln mn dmn emn gmn hmn lmn nn 518 - a aa b ab bb c
ac f af ff g ag bg cg fg gg l al fl gl ll m am cm fm gm lm n an cn 534 - 550 - c cc ccc d cd ccd
dd cdd ddd f cf df ff j cj ccj dj cdj fj jj l cl ccl dl cdl fl jl ll m cm ccm dm cdm fm jm lm mm n
cn ccn dn cdn fn jn ln mn nn 566 - a b e f j l m n 582 - 598 - 614 - b d e g k l m n 630 - 646 - b
d e g i l m n 662 - 678 - a aa aaa ad aad i di adi ddi ii dii iii j dj adj ddj ij dij iij jj djj
ijj jjj k dk adk ddk ik dik iik jk djk ijk jjk kk dkk l al aal adl il dil iil jl djl ijl jjl kl
dkl ikl ll all ill lll m am aam adm im dim iim jm djm ijm jjm km dkm jkm lm alm ilm jlm llm mm amm
imm jmm lmm mmm n an aan adn in din iin jn djn ijn jjn kn dkn jkn ln aln iln jln lln mn amn imn
jmn lmn nn ann inn jnn lnn 694 - e f ff g fg i l el ll m fm lm mm 710 - a c l 726 - b bh dh l ll m
dm ddm 742 - a 758 - 774 - a aa b ab bb bbb f af bf ff g ag bg fg gg i ai bi bbi fi gi ii k ak bk
bbk fk gk ik kk l al bl fl gl il kl ll m am bm fm gm im km lm mm n an bn fn gn in kn ln mn nn 790
- c d cd dd ddd e ce de dde ee dee g cg dg ddg eg deg eeg gg dgg egg ggg h ch dh ddh eh deh eeh gh
dgh egh ggh hh dhh ehh ghh hhh j dj ej dej gj hj dhj ehj ghj hhj jj l dl ddl el del gl dgl egl ggl
hl dhl ehl hhl jl ll m dm ddm em dem eem gm dgm egm ggm hm dhm ehm ghm hhm jm djm lm dlm elm glm
hlm mm dmm emm gmm hmm mmm n cn dn en gn hn jn ejn hjn ln mn nn 806 - a aa aaa b ab aab bb abb c
ac aac bc abc bbc cc f af bf cf ff g ag aag bg abg cg fg gg l al aal bl abl cl fl gl ll m am aam
bm abm bbm cm fm gm lm mm n an aan bn abn cn fn ln nn 822 - 838 - b bb c bc cc d bd cd dd f bf cf
df ff h bh ch dh fh hh l bl cl dl fl hl ll m cm dm fm lm n bn cn fn hn ln mn 854 - a c d e f g l m
n 870 - b c d f g i l m n 886 - i ii iii dl ddl n bn nn 902 - 918 - b 934 - a c d e g h l m n 950
- a aa aaa b bb"

theorem mv6_ok : mv6.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 10 modulo 16. -/
noncomputable def mv10 : MTab := moves% moveTab 14 chOne "
10 - h hh hhh l hl hhl ll hll lll hlll llll m hm hhm lm hlm hhlm llm lllm mm hmm lmm hlmm llmm mmm
lmmm mmmm n hn hhn ln hln hhln lln hlln llln mn hmn lmn hlmn llmn mmn lmmn mmmn nn hnn lnn hlnn
llnn mnn hmnn lmnn mmnn nnn lnnn mnnn nnnn 26 - h hh l hl hhl ll hll lll m hm hhm lm hlm llm mm
hmm lmm mmm n hn hhn ln hln lln mn hmn lmn mmn nn hnn lnn mnn nnn 42 - h hh j hj jj jjj l hl jl ll
hll jll lll m hm jm jjm lm llm mm jmm mmm n hn jn ln hln lln mn lmn nn hnn lnn nnn 58 - h hh hhh j
hj hhj jj hjj jjj l hl jl jjl ll hll jll lll hlll llll m hm hhm jm hjm jjm lm hlm jlm llm jllm mm
hmm jmm lmm llmm mmm n hn jn ln hln jln lln llln mn lmn mmn nn hnn jnn lnn mnn nnn 74 - f ff h fh
hh i fi hi ii l fl hl il ll m fm hm im lm mm n fn hn in ln mn nn 90 - f h i l m n ln mn 106 - h i
j l ll m lm n ln 122 - a aa aaa c ac cc g ag aag cg gg agg l al aal cl gl agl ll m am aam cm gm
agm lm alm mm amm n an aan cn gn agn ln aln mn amn nn ann 138 - a aa aaa b ab aab bb abb bbb l al
bl bbl ll all bll lll m am bm lm alm blm llm mm amm bmm lmm mmm n an aan bn abn bbn ln lln mn lmn
mmn nn ann bnn nnn 154 - b f ff l m cm fm lm mm n bn fn ln mn nn 170 - c cc g cg gg j cj jj l cl
gl jl ll m cm gm jm lm mm n cn gn ln 186 - d m n 202 - b bb bbb c bc bbc cc bcc e be ce ee g bg
bbg cg bcg eg gg l bl bbl cl bcl ccl el gl ll bll m bm bbm cm em gm lm mm n bn bbn cn gn ln mn nn
218 - a aa c ac aac cc acc f af aaf cf acf ff k ak ck fk l al cl fl kl ll m am cm fm km lm mm n an
cn acn fn kn ln mn 234 - b bb c bc bbc cc bcc f bf cf ff j bj bbj cj fj jj l bl bbl cl fl jl ll m
bm bbm cm fm jm lm mm n bn cn fn jn ln mn nn 250 - 266 - b d e f l m n 282 - a d g k l m n 298 - b
c g j l m n 314 - b c e i l m n 330 - l 346 - a aa aaa b ab aab bb abb bbb c ac bc cc g ag aag bg
abg bbg cg gg agg bgg ggg l al aal bl abl bbl cl gl agl bgl ggl ll m am aam bm abm bbm cm gm agm
bgm ggm lm alm blm glm mm amm bmm gmm mmm n an aan bn abn bbn cn gn agn bgn ggn ln mn amn bmn gmn
mmn nn ann bnn gnn 362 - a aa b j jj jjj k ak aak jk kk l al jl kl akl ll all lll m am aam bm bbm
jm ajm bjm jjm km akm jkm lm blm jlm mm amm n an aan bn jn kn akn ln aln lln mn nn ann bnn jnn knn
mnn nnn 378 - ch n nn 394 - m 410 - c d h dh hh dhh hhh l dl hl dhl hhl ll dll hll lll m cm dm ddm
hm chm lm clm mm cmm n mn dmn 426 - d f m 442 - c g bg cg l ggl m mm n cn 458 - b c cc f cf i k bk
fk ik kk l cl kl m n 474 - 490 - 506 - a aa d ad e f af ff h ah fh hh l al hl ll m n 522 - a aa b
ab c ac cc e g ag cg l al gl ll m n an 538 - e f i l m n 554 - a aa aaa d ad aad dd add ddd e ae
de ee h ah aah dh adh ddh eh hh ahh j aj aaj dj ej hj ahj jj ajj l al aal dl adl el hl ahl jl ajl
ll all m am aam dm em hm ahm jm lm alm llm mm n an aan dn en hn jn ajn ln aln mn amn lmn nn 570 -
586 - 602 - 618 - 634 - b d e g j l m n 650 - a c d e i l m n 666 - 682 - n bn gn jjn gln nn 698 -
e 714 - a h hh j l hl jl ll m am bm bbm lm blm amm bmm 730 - a aa aaa c ac cc h hh l al aal cl ccl
hl ll all cll lll m lm n cn ln cln lln nn cnn 746 - f ffl 762 n 778 - b bb c bc cc d bd cd dd f bf
cf df ff h bh ch dh fh hh k bk ck dk fk hk kk l bl cl dl fl hl kl ll m bm cm dm fm hm km lm mm n
bn cn dn fn hn kn ln mn nn 794 - a d 810 - a e f h l m n 826 - a c f k l n 842 - 858 - 874 - 890 -
a d f j k am aam dm adm ddm fm amm 906 - a l bl 922 - m 938 - 954 - a aa"

theorem mv10_ok : mv10.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 14 modulo 16. -/
noncomputable def mv14 : MTab := moves% moveTab 14 chOne "
14 - f ff fff l fl ffl ll fll ffll lll flll m fm ffm lm flm fflm llm fllm mm fmm ffmm lmm flmm mmm
fmmm n fn ffn fffn ln fln ffln lln flln llln mn fmn ffmn lmn flmn llmn mmn fmmn lmmn nn fnn ffnn
lnn flnn mnn fmnn mmnn nnn fnnn lnnn mnnn 30 - h hh i hi ii l hl il ll hll ill lll m hm im lm hlm
ilm llm mm lmm n hn in ln hln iln lln mn lmn nn lnn mnn 46 - f ff fff h fh ffh hh fhh hhh l fl ffl
hl fhl hhl ll fll hll lll m fm ffm hm fhm hhm lm flm hlm llm mm fmm hmm lmm mmm n fn ffn hn fhn ln
fln mn fmn nn fnn hnn lnn mnn nnn 62 - e ee eee l el eel ll ell lll m em eem lm elm llm mm emm lmm
n en een ln eln lln mn emn lmn mmn nn enn lnn 78 - e ee f ef ff h eh fh hh l el fl hl ll m em fm
hm lm mm n en fn hn ln mn nn 94 - a aa c ac cc h ah ch hh l al cl hl ll m am cm hm lm mm n an cn
hn ln mn nn 110 - b bb bbb d bd bbd dd bdd ddd j bj dj jj l bl bbl dl bdl ddl jl ll dll m bm bbm
dm bdm ddm jm lm blm dlm llm mm bmm dmm lmm n bn bbn dn bdn jn ln bln mn bmn dmn nn 126 - a b f l
m am mm n an mn nn 142 - e f ef g eg fg l gl m fm mm gn 158 - c cc ccc d cd dd ddd g cg dg gg l cl
ccl dl ddl gl ll cll dll m gm lm llm mm n cn ccn dn gn ln cln dln lln mn cmn lmn nn cnn dnn lnn
mnn nnn 174 - b bb bbb c bc bbc cc bcc ccc g bg bbg cg bcg ccg gg bgg j bj cj gj bgj jj l bl bbl
cl bcl ccl gl bgl jl ll m bm bbm cm gm bgm jm lm blm mm n bn bbn cn ccn gn bgn jn ln cln mn nn 190
- c cc d cd dd f cf df ff h ch dh fh hh l cl dl fl hl ll m cm dm fm hm lm mm n cn dn fn hn ln mn
nn 206 - a aa aaa d ad aad dd add ddd e ae de ee dee f af aaf df adf ddf ef ff aff dff fff l al
aal dl adl ddl el fl afl ll all dll fll m am aam dm adm ddm em dem fm afm ffm lm alm mm amm fmm n
an aan dn adn ddn en fn afn dfn ln aln dln mn amn nn 222 - h i hi ii l hl il ll m im lm n hn in ln
mn nn 238 - a aa aaa b ab aab bb abb bbb e ae be ee j aj aaj bj abj bbj ej jj l al aal bl abl bbl
el jl ll m am aam bm bbm em jm lm mm n an bn abn bbn en jn ln mn nn 254 - b bb bbb c bc bbc cc ccc
f bf bbf cf ff cff fff h l bl bbl cl fl ffl ll m bm n bn bbn fn ffn 270 - l 286 - a k m n 302 - a
b j l m n 318 - l 334 - b bb bbb d bd bbd dd bdd ddd f bf df ff l bl bbl dl bdl ddl fl ll bll dll
m bm bbm dm bdm ddm fm lm blm dlm mm n bn bbn dn bdn ddn fn ln bln dln lln mn bmn dmn lmn nn 350 -
366 - m 382 - h hh k kk l hl hhl kl ll hll hm hhm km hlm amm hmm n ln hnn 398 - 414 - b c h hh l
hm lm n bn hn ln nn 430 - f 446 - g gg m mm n mn gnn 462 - a c e h l m n 478 - b bb d bd dd ddd e
be de dde ee dee eee h bh dh ddh eh deh eeh hh dhh ehh hhh j bj dj ddj ej dej hj dhj ehj hhj jj
djj hjj l bl dl ddl el del eel hl dhl ehl hhl jl ll m bm dm ddm em dem eem hm dhm ehm hhm jm djm
hjm lm dlm elm hlm mm dmm emm hmm mmm n bn dn en hn jn ejn hjn ln mn nn 494 - 510 - a b c f h l m
n 526 - 542 - a d g i j l m n 558 - b bb bbb d bd bbd dd bdd ddd h bh dh hh j bj bbj dj bdj ddj hj
jj bjj djj l bl bbl dl bdl ddl hl jl bjl djl ll m bm bbm dm bdm hm jm lm dlm llm mm lmm n bn bbn
dn bdn ddn hn jn bjn ln mn nn 574 - 590 - 606 - 622 - b l 638 - 654 - 670 - a b c f g l m n 686 -
km 702 - b d h dh hh l hl ll m bm bbm dm bdm ddm hm bhm dhm hhm lm mm bmm dmm n 718 - a aa 734 -
cl clm 750 - 766 - 782 - a aa b ab bb d ad bd dd e ae be de ee h ah bh dh eh hh k ak bk dk ek hk
kk l al bl dl el hl kl ll m am bm dm em hm km lm mm n an bn dn en hn kn ln mn nn 798 - b d g h i m
n 814 - a c d e f g l n 830 - b c d f i l m n 846 - a b e f j l m n 862 - 878 - b c d e f g l m n
894 - b d dd j dj jj bk bl bll 910 - d 926 - 942 -"

theorem mv14_ok : mv14.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Target

end
