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
# The table of moves for the target of group IV(d), part 3

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopD.NumD.Target

/-- The changes whose number has the remainder 3 modulo 16. -/
noncomputable def mv3 : MTab := moves% moveTab 14 chOne "
3 - k kk l kl kkl ll kll lll klll llll m km lm klm llm kllm lllm mm kmm lmm llmm mmm lmmm n kn ln
kln lln llln mn lmn klmn llmn mmn lmmn nn lnn llnn mnn lmnn nnn lnnn mnnn 19 - e ee eee f ef ff
fff l el eel fl ffl ll ell fll lll m em eem fm ffm lm elm flm llm mm emm fmm lmm mmm n en een fn
ffn ln eln fln lln mn emn fmn lmn mmn nn enn fnn lnn mnn nnn 35 - j jj jjj k jk jjk kk jkk kkk l
jl jjl kl kkl ll jll kll lll m jm jjm km jkm kkm lm llm mm jmm kmm lmm mmm n jn jjn kn jkn kkn ln
jln kln lln mn jmn lmn mmn nn jnn knn lnn mnn nnn 51 - b bb bbb d bd bbd dd bdd ddd l bl bbl dl
bdl ddl ll bll dll lll m bm bbm dm bdm ddm lm blm dlm llm mm bmm dmm lmm mmm n bn bbn dn ln bln
lln mn bmn dmn lmn mmn nn lnn 67 - b mm mmm n mn mmn nn mnn 83 - k l kl ll m lm 99 - b bb d dd l
dl ll m dm lm mm n dn ln nn 115 - f l m n 131 - f ff fff j fj ffj jj fjj jjj fk jk jjk jkk l jl
fjl jjl jll fm jm fjm jjm jkm jmm n fn ffn jn fjn jjn ln jmn nn jnn 147 - b bb c bc bbc cc ccc d
bd bbd cd dd bdd ddd l bl bbl cl ccl dl bdl cdl ll m bm bbm cm ccm dm bdm ddm lm clm mm n bn bbn
cn dn ln cln mn nn 163 - h hh hhh i hi ii k hk hhk ik kk l hl hhl il kl ll m hm im km lm mm n hn
in kn ln mn nn 179 - e f h i l m n 195 - a c e h l m n 211 - l 227 - e f ef ff h fh j ej fj hj jj
l el fl hl jl ll m fm jm lm n en fn hn jn ln mn nn 243 - b i l m 259 - b d f g l m n 275 - l 291 -
l 307 - c cc ccc d cd ccd dd g cg dg gg i ci di gi ii l cl dl gl il ll m cm dm gm im lm mm n cn dn
gn in ln mn nn 323 - d h m n 339 - b bb bbb d bd bbd dd bdd ddd e be de dde ee dee eee g bg bbg dg
bdg ddg eg deg eeg gg bgg dgg egg l bl bbl dl bdl ddl el del eel gl bgl dgl egl ll bll dll m bm
bbm dm ddm em dem eem gm dgm egm lm dlm elm glm mm dmm emm lmm n bn bbn dn bdn ddn en den een gn
bgn dgn egn ggn ln bln dln eln gln lln mn dmn emn gmn lmn mmn nn bnn dnn gnn lnn mnn 355 - f ff
fff g fg ffg j fj gj jj fk jk l fl gl ggl gkl ll fll lll m fm ffm jm fjm lm mm fmm jmm lmm 371 c f
h l 387 - ee eg eeg egg ggg j l egl ll m lm 403 - m 419 - l n 435 - c cc m dm fm lm llm mm mn 451
- a aa c ac cc h ah ch hh j aj cj hj jj k ak ck hk jk kk l al cl hl jl kl ll m am cm hm jm km lm
mm n an cn hn jn kn ln mn nn 467 - b bb c bc cc e be ce ee f bf cf ef ff k bk ck ek fk kk l bl cl
el fl kl ll m bm cm em fm km lm mm n bn cn en fn ln mn nn 483 - b bb d bd dd ddd e be de dde ee
dee g bg dg ddg eg deg eeg gg dgg l bl dl ddl el del eel gl dgl egl ggl ll ell gll m bm dm em dem
gm dgm lm mm n bn dn ddn en gn ln mn dmn emn gmn lmn mmn 499 - a aa aaa c ac cc f af cf g ag cg fg
gg l al cl fl gl ll m am cm fm gm lm mm n an aan cn gn ln mn nn 515 - b c e f g l m n 531 - 547 -
c cc ccc d cd ccd dd cdd g cg dg gg h ch cch dh cdh gh hh chh j cj ccj dj cdj gj hj chj jj l cl dl
gl hl jl ll m cm dm gm hm jm lm mm n cn dn gn hn jn ln mn nn 563 - b d e f j l m n 579 - 595 - 611
- 627 - 643 - 659 - 675 - a aa aaa b ab aab bb abb bbb c ac aac bc abc bbc cc acc d ad aad bd abd
bbd cd dd e ae be ce de ee l al aal bl bbl cl dl el ll m am aam bm abm cm dm em lm mm n an aan bn
abn bbn cn dn en ln mn nn 691 - b j k bk kk bl bm jm 707 c ac bc cc bcc bl ll cn 723 - c h hh dl n
hn ln nn 739 - b bb bn bnn 755 - m nn 771 - b bb c bc cc d bd cd dd e be ce de ee j bj cj dj ej jj
k bk ck dk ek jk kk l bl cl dl el jl kl ll m bm cm dm em jm km lm mm n bn cn dn en jn kn ln mn nn
787 - b d i j l n 803 - c d f g h l m n 819 - 835 - 851 - c d f g h l m n 867 - c d e g h j l m n
883 - l 899 - a aa b bm bhm bmm 915 - 931 - 947 - l cm"

theorem mv3_ok : mv3.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 7 modulo 16. -/
noncomputable def mv7 : MTab := moves% moveTab 14 chOne "
7 - k kk l kl kkl ll kll kkll lll klll llll m km kkm lm klm kklm llm kllm lllm mm kmm lmm klmm
llmm mmm lmmm mmmm n kn kkn ln kln kkln lln klln llln mn kmn kkmn lmn klmn llmn mmn lmmn mmmn nn
knn lnn klnn llnn mnn kmnn lmnn mmnn nnn lnnn mnnn nnnn 23 - g l gl ll gll lll m gm lm glm llm mm
lmm n ln lln mn lmn 39 - g gg ggg k gk ggk kk gkk kkk l gl ggl kl ll gll kll lll m gm ggm km gkm
kkm lm glm klm llm mm gmm kmm lmm n gn ggn kn gkn ln lln mn gmn kmn lmn mmn nn gnn knn mnn 55 - a
aa aaa d ad aad dd add ddd l al aal dl adl ddl ll all dll lll m am aam dm adm ddm lm alm dlm llm
mm amm dmm lmm mmm n an aan dn adn ddn ln aln dln lln mn amn dmn lmn mmn nn lnn mnn 71 - e ee eee
h eh hh hhh k ek eek hk hhk kk ekk kkk l el eel hl hhl kl ekl hkl kkl ll ell kll lll m em eem hm
km ekm kkm lm elm klm llm mm emm kmm lmm mmm n en een hn hhn kn ekn kkn ln eln kln lln mn emn kmn
lmn mmn nn enn knn lnn mnn nnn 87 - h hh hhh i hi ii l hl hhl il hil iil ll hll ill lll m hm hhm
im him iim lm hlm ilm llm mm hmm imm lmm n hn in ln hln iln lln mn hmn imn lmn mmn nn lnn mnn 103
- h i k l ll m lm n ln 119 - e l m n 135 - a aa aaa c ac aac cc acc ccc l al aal cl acl ccl ll all
cll lll m am aam cm acm ccm lm alm clm mm amm cmm mmm n an aan cn ln aln cln mn amn cmn nn ann 151
- b c ccc j bj cj ccj jj cjj jjj l jl jjl jll m bm cm jm cjm jjm lm mm cmm jmm lmm n bn cn jn bjn
cjn jjn ln mn bmn cmn jmn lmn nn bnn cnn jnn lnn mnn 167 - a aa aaa b ab aab bb abb bbb l al aal
bl abl bbl ll all bll lll m am aam bm bbm lm blm llm mm bmm lmm mmm n an aan bn abn bbn ln bln lln
mn bmn lmn mmn nn mnn nnn 183 - a d i l m n 199 - a aa aaa c ac cc f af aaf cf ff aff g ag aag cg
fg afg ffg gg agg fgg ggg l al aal cl fl gl agl ll all m am aam cm fm afm ffm gm agm fgm ggm lm
alm flm glm mm amm fmm lmm n an aan cn fn afn ffn gn agn fgn ggn ln aln lln mn fmn gmn mmn nn ann
gnn nnn 215 - 231 - a aa aaa d ad aad dd add ddd g ag dg gg j aj aaj dj adj ddj gj jj ajj l al aal
dl adl ddl gl jl ajl djl jjl ll all dll jll lll m am dm adm ddm gm jm lm dlm mm n an aan dn adn
ddn gn jn ajn djn jjn ln aln dln jln lln mn dmn nn 247 - d f l m n 263 - a b f g l m n 279 - a d h
l m n 295 - m n 311 - b c f l m n 327 - b d h l m n 343 - a aa aaa b ab aab bb abb bbb e ae be ee
g ag aag bg abg bbg eg gg agg bgg ggg l al aal bl abl bbl el gl agl ggl ll m am aam bm abm em gm
agm bgm lm mm amm bmm gmm n an aan bn abn bbn en gn agn bgn ggn ln aln bln gln mn amn bmn mmn nn
ann bnn gnn 359 - b bb d dd ddd j bj jj k bk jk kk bl bbl dl bdl ddl jl bjl djl jjl kl dkl jkl kkl
bll jll kll m bm dm ddm jm km blm dlm jlm klm mm dmm jmm n bn jn kn ln bln dln jln kln lln mn jmn
lmn mmn nn lnn 375 - h hh hhh k hk kk kkk cl hl hhl kl hkl kkl m am cm mm hn kn 391 - c cc d h l
cl dl ll cm dm 407 b 423 - b aab bb abb bbb bbc bcc bj bbj bcj bjj bbl m bm bbm bmm 439 n 455 - f
h i k l m n 471 - 487 - a aa d ad dd e ae de ee f af df ef ff j aj dj ej fj jj l al dl el fl jl ll
m am fm mm n an dn en fn jn ln mn nn 503 - a aa aaa c ac cc e ae ce ee g ag cg gg l al cl el gl ll
m am cm em gm lm mm n an aan cn en gn ln mn nn 519 - 535 - c d e f k l m n 551 - b bb c bc cc f h
bh hh l m n 567 - b bb c bc bbc cc bcc d bd bbd cd bcd dd f bf cf df ff j bj cj dj fj jj l bl cl
dl fl jl ll m bm bbm cm bcm dm fm jm lm mm n bn bbn cn dn fn jn ln mn nn 583 - a aa aaa b ab aab
bb abb bbb c ac bc bbc cc f af bf bbf cf ff h ah bh ch fh l al fl hl m am aam n an fn hn 599 - c d
i k l n 615 - 631 - 647 - 663 - 679 - b i bi ii j ij jj k ik jk kk l il ll im n bn in jn kn ln nn
695 - g fg gg l gl m gm mm 711 - a kl 727 - b l 743 - a 759 - 775 - b bb c bc cc ccc d bd cd dd f
bf cf df ff i bi ci di fi ii k bk ck cck dk fk ik kk l bl cl dl fl il kl ll m cm dm fm km mm n bn
cn dn fn in kn ln mn nn 791 - a c e g h j l m n 807 - a c d e g h l m n 823 - c d f h k l m n 839
- a b c f h l m n 855 - a b m 871 - 887 - b d dd di dii bk 903 - b 919 - n nn 935 - b c d e g j l
m n 951 -"

theorem mv7_ok : mv7.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 11 modulo 16. -/
noncomputable def mv11 : MTab := moves% moveTab 14 chOne "
11 - f ff fff l fl ffl ll fll lll llll m fm ffm lm flm llm lllm mm fmm lmm llmm mmm lmmm mmmm n fn
ffn ln fln lln llln mn fmn lmn llmn mmn fmmn lmmn mmmn nn fnn lnn llnn mnn fmnn lmnn mmnn nnn lnnn
mnnn nnnn 27 - g gg ggg k gk kk l gl ggl kl ll gll lll m gm ggm km lm glm klm llm mm gmm lmm mmm n
gn ggn kn ln gln lln mn gmn lmn mmn nn gnn mnn 43 - f ff fff j fj ffj jj fjj jjj l fl ffl jl fjl
jjl ll fll jll lll m fm ffm jm fjm jjm lm mm fmm jmm lmm mmm n fn jn ln mn fmn jmn lmn mmn nn fnn
jnn lnn mnn nnn 59 - h hh hhh j hj hhj jj hjj jjj l hl hhl jl hjl jjl ll hll jll lll hlll llll m
hm hhm jm hjm jjm lm hlm jlm llm hllm mm hmm hhmm jmm lmm mmm n hn hhn jn hjn jjn ln hln jln lln
hlln mn hmn jmn lmn mmn nn hnn jnn lnn hlnn mnn nnn 75 - e h i l el hl il ll m lm n ln 91 - l ll
lm 107 - e i j l m lm n 123 - c cc ccc d cd ccd dd cdd ddd l cl ccl dl cdl ddl ll cll dll lll m cm
ccm dm cdm ddm lm clm dlm llm mm cmm dmm lmm mmm n cn ccn dn cdn ddn ln cln dln lln mn cmn dmn lmn
mmn nn cnn 139 - a aa d ad dd add h dh adh hh dhh hhh l al aal adl hl ll all m am adm hm dhm hhm
lm mm amm hmm n an dn hn ln aln lln mn nn 155 - b bf m n mn nn 171 - e ee f ef ff i ei fi ii j ej
fj ij jj l el fl il jl ll m em fm im jm lm mm n en fn in jn ln mn nn 187 - d dd f df ff g dg fg gg
h dh fh gh hh l dl fl gl hl ll m dm fm gm hm lm mm n dn fn gn hn ln mn nn 203 - a c e g l m n 219
- c k l m 235 - a aa aaa b ab aab bb abb bbb f af bf ff j aj aaj bj abj bbj fj jj ajj l al aal bl
abl bbl fl jl ajl ll all m am aam bm abm bbm fm jm lm mm n an aan bn abn bbn fn jn ln mn nn 251 -
b h l m 267 - a aa d ad e l al m n an 283 - b g l m n 299 - a c g j l m n 315 - m 331 - e f g l m
n 347 - d m n 363 - k kk l kl ll lll m n jn kn jnn 379 - a aa c ac an cn 395 - a aa c d ad cd dd h
dh hh hl m n dn 411 - c ccc d dd h dh hh dhh hhh j l dl hl dhl hhl jl ll dll hll lll m cm ccm dm
cdm ddm hm chm dhm hhm jm djm hjm jjm lm clm dlm hlm jlm llm mm cmm dmm n cn ccn dn hn hhn jn ln
dln mn cmn nn cnn dnn nnn 427 - d n 443 - b l m lm mm 459 - c cc ccc d cd ccd dd f cf ccf df cdf
ff h ch dh fh hh k ck cck dk cdk ddk fk cfk hk kk dkk l cl ccl dl fl hl kl ll m cm ccm dm fm cfm
hm km lm mm n cn ccn dn fn hn kn ckn ln mn nn 475 - c cc d cd dd ddd g cg dg ddg gg dgg ggg h ch
cch dh ddh gh dgh hh dhh ghh hhh j cj dj gj cgj hj dhj hhj jj l cl dl ddl gl cgl dgl ggl hl chl
dhl ghl hhl jl ll gll hll m cm ccm dm ddm gm dgm ggm hm dhm ghm hhm jm lm clm dlm glm hlm llm mm
dmm gmm hmm lmm n cn dn gn hn jn hjn ln cln gln mn nn 491 - b d f h i l m n 507 - b c e f h l m n
523 - 539 - a c h i l m n 555 - b bb c bc cc e h bh j l bl ll m n 571 - 587 - 603 - 619 - 635 -
651 - l 667 - 683 - 699 - k gk kk gkk kl 715 - l ll am bm abm bbm ajm alm blm amm amn bmn 731 - h
ch aj l cl hl m ln 747 bn 763 n 779 - c cc d cd dd f cf df ff h ch dh fh hh k ck dk fk hk kk l cl
dl fl hl kl ll m cm dm fm hm km lm mm n cn dn fn hn kn ln mn nn 795 - b c d e g j l m n 811 - 827
- 843 - a b d e g j l m n 859 - 875 - a c d e g h l m n 891 - a d dd e de ee f ef ff fff l ffl am
dm ddm em dem fm dfm alm amm amn 907 - 923 - l n 939 - 955 - n nn"

theorem mv11_ok : mv11.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 15 modulo 16. -/
noncomputable def mv15 : MTab := moves% moveTab 14 chOne "
15 - g gg ggg gggg l gl ggl gggl ll gll ggll lll glll llll m gm ggm gggm lm glm gglm llm gllm lllm
mm gmm ggmm lmm glmm llmm mmm gmmm lmmm n gn ggn gggn ln gln ggln lln glln llln mn gmn ggmn lmn
glmn llmn mmn gmmn lmmn mmmn nn gnn lnn glnn llnn mnn gmnn lmnn mmnn nnn gnnn lnnn mnnn nnnn 31 -
g gg ggg i gi ii l gl ggl il gil iil ll gll ill lll m gm ggm im lm glm ilm llm mm gmm lmm mmm n gn
ggn in ln gln iln lln mn gmn lmn mmn nn gnn lnn mnn nnn 47 - f ff fff g fg ffg gg fgg ggg l fl ffl
gl fgl ggl ll fll gll lll m fm ffm gm fgm ggm lm flm glm llm mm fmm gmm lmm mmm n fn ffn gn fgn
ggn ln fln gln lln mn fmn gmn lmn mmn nn fnn gnn lnn mnn nnn 63 - e ee eee g l el eel ll ell gll
lll m gm lm mm n en gn ggn ln eln lln mn nn gnn 79 - a aa c ac cc l al cl ll m am cm lm mm n an cn
ln mn nn 95 - f g fg gg l fl gl ll m fm gm lm mm n fn gn ln mn nn 111 - a aa aaa c ac aac cc acc j
aj l al aal cl acl ll m am aam cm acm ccm jm lm alm clm mm amm n an aan cn acn jn ln aln mn amn nn
ann 127 - b bb bbb d bd bbd dd bdd ddd e be de ee l bl bbl dl bdl ddl el ll bll dll lll m bm bbm
dm bdm ddm em lm blm dlm llm mm n bn bbn dn bdn ddn en ln bln dln lln mn bmn dmn lmn nn bnn dnn
lnn 143 - e ee eee f ef ff fff l el fl ll m em fm ffm lm flm mm n en een fn ln lln lmn nn enn fnn
159 - b bb bbb d bd dd ddd g bg dg ddg gg dgg ggg l bl dl ddl gl dgl ggl ll bll dll gll lll m bm
bbm dm ddm gm bgm dgm ggm lm blm dlm glm llm mm bmm dmm gmm lmm mmm n bn bbn dn ddn gn bgn dgn ggn
ln bln dln gln lln mn bmn dmn gmn lmn mmn nn bnn dnn gnn lnn mnn nnn 175 - a aa aaa c ac cc g ag
aag cg gg agg ggg j aj aaj cj gj agj ggj jj ajj gjj jjj l al aal cl gl agl ggl jl gjl ll all gll m
am aam cm gm agm ggm jm ajm gjm jjm lm alm glm jlm llm mm amm n an aan cn gn agn ggn jn ajn jjn ln
aln lln mn amn gmn jmn lmn nn 191 - b bb d bd dd f bf df ff h bh dh fh hh l bl dl fl hl ll m bm dm
fm hm lm mm n bn dn fn hn ln mn nn 207 - a c e f l m n 223 - 239 - l 255 - d l m 271 - l m n 287 -
b d e k l m n 303 - 319 - c cc ccc d cd ccd dd g cg ccg dg gg h ch dh gh hh l cl dl gl hl ll m cm
dm gm hm lm mm n cn dn gn hn ln mn nn 335 - a d f g l m n 351 - b bb bbb c bc bbc cc bcc ccc d bd
bbd cd bcd ccd dd bdd cdd ddd f bf cf df ff l bl bbl cl bcl dl bdl cdl ddl fl ll bll dll lll m bm
bbm cm bcm dm bdm ddm fm lm blm dlm llm mm dmm n bn bbn cn bcn dn bdn fn ln mn nn 367 c 383 - k gk
n gn ggn ln lln mn mmn nnn 399 - l ll m n ln 415 - b h bm n nn 431 - c ac cc f cf cff cm acm ccm
cfm clm cmm cmn cnn 447 - bnn 463 - a aa b ab bb e h ah hh k ak bk kk l al hl kl m n bn 479 - a aa
d ad dd e ae de h ah dh hh j aj dj hj jj l al dl m am dm hm jm mm n an dn 495 - a b f g i m n 511
- a aa c ac cc d ad cd dd e ae ce de h ah ch dh eh l al cl dl el hl ll m am cm dm em lm n an cn dn
hn ln mn nn 527 - a c h j k l m n 543 - 559 - b d e g j l m n 575 - a c d g l m n 591 - a c d e g
l m n 607 - 623 - 639 - 655 - c cc d cd dd e ce de ee g cg dg eg gg h ch dh eh gh hh l cl dl el gl
hl ll m cm dm em gm hm lm n cn dn en gn hn ln mn nn 671 - b bb c bc cc d bd cd dd e be ce de ee g
bg cg dg eg gg l bl cl dl el gl ll m bm cm dm em gm lm mm n bn cn dn en gn ln mn nn 687 - a c cc
ccc k ck m am cm ccm mm amm cmm jn kkn jmn kmn jnn 703 - df adf ddf dff h dh adh ddh fh dfh ffh hh
dhh fhh hhh hl hll m am aam dfm hm dhm hhm hlm mm amm dmm hmm lmm dfn hn dhn hmn fnn hnn 719 - ad
h dh hh m am hm mm 735 - c ch dl hl n dln 751 - 767 m 783 - a aa b ab bb e ae be ee f af bf bbf ef
bef eef ff bff eff fff g ag bg bbg eg beg eeg fg efg ffg gg egg fgg k ak bk bbk ek eek fk efk ffk
gk egk ggk kk ekk fkk kkk l al bl bbl el eel fl bfl efl ffl gl egl fgl ggl kl ekl fkl gkl kkl ll
bll ell fll gll kll lll m am bm bbm em bem fm bfm efm ffm gm bgm egm fgm km bkm ekm fkm lm blm elm
flm glm klm llm mm bmm fmm gmm n bn en fn gn kn ln mn nn 799 - b c f h i l m 815 - 831 - b d f i j
l m n 847 - b c e f l m n 863 - b c d e g k l m n 879 - a c d e f g l m n 895 - b d dd j aj dj adj
jj ajj djj bl bbl bll bm dm ddm jm ajm bjm bkm dkm n an bn dn jn kkn aln bln nn ann 911 - 927 - j
jj 943 -"

theorem mv15_ok : mv15.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Target

end
