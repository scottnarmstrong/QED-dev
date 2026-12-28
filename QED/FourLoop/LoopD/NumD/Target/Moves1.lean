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
# The table of moves for the target of group IV(d), part 1

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopD.NumD.Target

/-- The changes whose number has the remainder 1 modulo 16. -/
noncomputable def mv1 : MTab := moves% moveTab 14 chOne "
1 - l ll lll llll lllll m lm llm lllm llllm mm lmm llmm lllmm mmm lmmm llmmm mmmm n ln lln llln
lllln mn lmn llmn lllmn mmn lmmn llmmn mmmn lmmmn nn lnn llnn lllnn mnn lmnn llmnn mmnn lmmnn nnn
lnnn llnnn mnnn lmnnn 17 - g gg ggg i gi ii l gl ggl il gil ll gll ill lll m gm ggm im lm glm ilm
llm mm gmm lmm mmm n gn ggn in ln gln lln mn gmn lmn mmn nn lnn 33 - e ee i ei ii l el il ll lll m
em im lm elm ilm llm mm lmm n en in ln lln mn lmn nn 49 - e ee eee g eg eeg gg egg ggg l el eel gl
egl ll ell gll lll m em eem gm egm ggm lm elm glm llm mm emm gmm lmm n en een gn ggn ln eln gln
lln mn lmn nn enn 65 - a aa aaa d ad aad ddd l al aal dl adl ddl ll all dll lll m am dm lm alm dlm
llm mm amm dmm lmm mmm n an dn ln dln lln mn amn dmn lmn mmn nn dnn lnn mnn nnn 81 - h hh j hj jj
k hk jk kk l hl hhl jl hjl jjl kl ll lll m hm hhm jm km lm hlm mm lmm n hn jn kn ln mn nn 97 - b
bb c bc g gg l bl cl ll m bm lm mm n bn cn gn ln mn nn 113 - f g i l m n 129 - a b e l m lm n 145
- e ee f ef ff g eg fg gg l el fl gl ll m em fm gm mm n en fn gn nn 161 - h hh hhh j hj jj jjj k
hk jk kk l hl jl kl ll m hm hhm jm jjm km lm jlm mm n hn hhn jn kn ln mn nn 177 - f g h i l m n
193 - a b f h l m n 209 - e h k l m n 225 - 241 - 257 - l m 273 - l m n 289 - b c e k l m n 305 -
321 - a d h l m n 337 - a c f g l m n 353 - b bb bbb c bc bbc cc bcc ccc d bd bbd cd bcd ccd dd
bdd cdd ddd e be ce de ee l bl bbl cl bcl dl bdl cdl ddl el ll bll cll m bm bbm cm bcm dm bdm cdm
ddm em lm dlm mm n bn bbn cn bcn dn bdn ddn en ln bln mn dmn nn 369 n 385 - a c l al aal cl acl ll
m am mm amm n aan aln ann 401 - b 417 - j bj jj n jn nn 433 - a f af ff l fl m am fm ffm mn 449 -
a aa b d ad l al aal bl bbl bcl adl ddl ll all bll dll lll m am dm lm alm blm llm mm amm lmm n ln
bln lnn 465 - c cc ccc d cd ccd dd e ce de ee f cf ccf df cdf ef ff k ck cck dk ek fk cfk kk ckk l
cl ccl dl el fl kl ll m cm ccm dm cdm em fm km ckm lm mm n cn dn en fn kn ln mn nn 481 - a b e j m
n 497 - b d f g h l m n 513 - c cc d cd dd e ce de ee f cf df ef ff g dg eg fg gg l dl el fl gl ll
m dm em fm gm lm mm n cn dn en fn gn ln mn nn 529 - a b e j k l m n 545 - a b f i j l m n 561 - a
b g l m n 577 - c d f g h l m n 593 - b bb c bc e ee f bf ff l m bm em fm lm n bn en nn 609 - b d
g h k l m n 625 - c i l m 641 - 657 - 673 - a aa aaa b ab aab bb abb bbb c ac aac bc abc bbc cc
bcc ccc d ad aad bd abd bbd cd ccd dd g ag bg cg bcg ccg dg gg l al aal bl bbl cl dl gl ll m am bm
cm dm gm lm mm n an aan bn abn bbn cn dn gn ln mn nn 689 - d dd j jj m dm mm 705 - a aa c ac cc
ccc h k l al cl ccl ll m 721 - 737 - m mm 753 - n 769 - b bb d bd dd h bh dh hh j bj dj hj k bk dk
hk kk l bl dl hl kl ll m bm dm hm jm km mm n bn dn hn kn mn nn 785 - a c e f l m n 801 - 817 - 833
- c d e g h j l m n 849 - a aa aaa b ab bb c bc f i l m am n 865 - 881 - 897 - a df 913 - 929 n
945 -"

theorem mv1_ok : mv1.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 5 modulo 16. -/
noncomputable def mv5 : MTab := moves% moveTab 14 chOne "
5 - g gg ggg l gl ggl ll gll lll llll m gm ggm lm glm llm gllm lllm mm gmm lmm llmm mmm lmmm n gn
ggn ln gln lln llln mn gmn lmn llmn mmn lmmn nn gnn lnn llnn mnn lmnn nnn 21 - i ii j ij jj jjj l
il jl jjl ll ill jll lll m im jm jjm lm jlm llm mm jmm lmm mmm n in jn jjn ln iln jln lln mn jmn
lmn mmn nn jnn lnn mnn nnn 37 - i iii l ll lll im n in ln nn 53 - b bb bbb d bd dd bdd ddd l bl
bbl dl ddl ll bll dll lll m bm bbm dm ddm lm dlm llm mm bmm dmm mmm n bn bbn dn ln mn bmn dmn mmn
nn bnn mnn 69 - h hh hhh j hj jj jjj k hk hhk jk jjk kk jkk kkk l hl hhl jl jjl kl jkl kkl ll hll
m hm hhm jm jjm km hkm jkm kkm lm jlm llm mm hmm jmm lmm mmm n hn hhn jn jjn kn jkn kkn ln jln mn
jmn kmn nn jnn 85 - e h k l el hl kl ll m lm n ln 101 - b bb c bc cc e l bl cl ll m bm cm lm mm n
bn cn ln nn 117 - g h l m n 133 - k gk ggk kk gkk kl kn gkn 149 - c cc m cm ccm mm 165 - b bb c bc
cc e be ce ee k bk ck ek kk l bl cl el kl ll m bm cm em km lm mm n bn cn en kn ln mn nn 181 - 197
- a aa aaa d ad dd f af aaf df ff aff fff g ag aag dg fg afg ffg gg agg fgg ggg l al aal dl fl afl
ffl gl agl fgl ggl ll all fll gll lll m am aam dm fm afm ffm gm agm fgm ggm lm alm flm glm llm mm
amm fmm lmm n an aan dn fn afn ffn gn agn fgn ggn ln aln fln gln lln mn amn fmn gmn lmn mmn nn ann
fnn gnn lnn nnn 213 - b d k l m n 229 - a aa aaa c ac aac cc acc ccc h ah ch cch hh chh j aj aaj
cj acj ccj hj chj hhj jj ajj cjj hjj jjj l al aal cl acl ccl hl chl jl ajl cjl hjl jjl ll all cll
hll jll lll m am aam cm acm ccm hm chm jm ajm cjm hjm jjm lm alm clm hlm jlm llm mm amm cmm jmm
lmm n an aan cn acn ccn hn chn jn ajn cjn hjn jjn ln aln cln hln jln lln mn amn cmn hmn jmn lmn nn
245 - b i l m 261 - b bb c bc f bf g l bl m n bn 277 - 293 - l 309 - a c g i l m n 325 - a h m n
341 - b c e g l m n 357 - f ff g fg k l fl gl ll m fm lm n 373 - ck kl n nn 389 - h l ll 405 - 421
- b j jj jjj l m jm jjm lm mm bjn jjn bnn jnn 437 - c l ll m mm n ln mn 453 - a aa aaa b ab bb e
ae aae be ee aee eee j aj aaj bj ej aej jj ajj k ak bk ek jk kk l al bl el jl kl ll m am bm em eem
jm km lm mm n an bn en jn kn ln mn nn 469 - f h i j n 485 - a aa c ac cc e ae ce ee g ag cg eg gg
l al cl el gl ll m am cm em gm lm mm n an cn en gn ln mn nn 501 - b d e g l m n 517 - a b e f g l
m n 533 - 549 - f j l n 565 - 581 - 597 - 613 - 629 - 645 - c cc d cd dd e ce de ee g cg dg eg gg
i ci di ei l cl dl el gl il ll m cm dm em gm lm mm n cn dn en gn in ln mn nn 661 - 677 - d dd ddd
i di ddi ii iii j ij iij jj cjj ijj jjj k ik jk ijk jjk kk ikk jkk kkk l dl ddl il dil iil jl ijl
jjl kl jkl kkl ll dll ill jll kll lll cm ccm dm ddm cim dim jm cjm djm ijm jjm km ckm ikm jkm kkm
clm dlm jlm klm cmm jmm kmm n cn ccn dn ddn din iin jn cjn ijn jjn kn ckn jkn kkn ln cln dln jln
kln lln cmn nn cnn dnn jnn knn lnn nnn 693 - 709 - k 725 - j jj 741 - b bb 757 - 773 - b bb d bd
dd h bh dh hh i bi hi k bk dk hk kk l bl hl ll m bm dm hm im km lm mm n bn dn hn ln mn 789 - 805 -
b d f g h l m n 821 - b 837 - a b c g h l m n 853 - 869 - 885 - a aa aaa ad aad f adf ff fff i di
adi ddi fi ffi ii dii fii iii j adj fj ffj ij fij iij jj fjj ijj jjj k dk adk ddk fk ffk ik dik
fik iik jk fjk ijk jjk kk dkk fkk ikk jkk l adl il iil jl jjl jll lll m am aam adm fm ffm im dim
fim iim jm fjm ijm jjm km dkm fkm ikm jkm kkm ilm mm amm fmm imm jmm kmm mmm n fn ffn fjn mn mmn
901 - a ddf 917 - d 933 - 949 - a aa jj al cm"

theorem mv5_ok : mv5.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 9 modulo 16. -/
noncomputable def mv9 : MTab := moves% moveTab 14 chOne "
9 - i ii l il iil ll ill iill lll illl llll m im iim lm ilm llm illm lllm mm imm lmm ilmm llmm mmm
lmmm mmmm n in iin ln iln iiln lln illn llln mn imn lmn ilmn llmn mmn lmmn mmmn nn inn lnn ilnn
llnn mnn imnn lmnn mmnn nnn lnnn mnnn nnnn 25 - e ee eee f ef eef ff eff fff l el eel fl efl ffl
ll ell fll lll m em eem fm efm ffm lm elm flm llm mm emm fmm lmm mmm n en een fn efn ffn ln eln
fln lln mn emn fmn lmn mmn nn enn fnn lnn mnn nnn 41 - h hh hhh j hj hhj jj hjj l hl hhl jl hjl
jjl ll hll jll lll m hm hhm jm hjm jjm lm hlm jlm llm mm hmm jmm lmm mmm n hn hhn jn ln hln jln
lln mn lmn mmn nn hnn jnn lnn mnn nnn 57 - b bb bbb c bc bbc cc bcc ccc l bl bbl cl bcl ccl ll bll
cll lll m bm bbm cm bcm lm mm bmm cmm lmm mmm n bn cn ln mn bmn cmn lmn mmn nn bnn cnn lnn mnn nnn
73 - f ff g fg ffg gg fgg ggg j fj gj ggj jj gjj jjj l fl gl fgl ggl jl gjl jjl ll gll jll lll m
fm ffm gm ggm jm gjm jjm lm flm glm jlm llm mm n fn ffn gn fgn ggn jn gjn jjn ln lln mn fmn gmn
jmn lmn mmn nn gnn nnn 89 - e ee h eh hh hhh j ej hj hhj jj ejj hjj jjj l el hl hhl jl ejl hjl jjl
ll ell hll jll lll m em hm hhm jm hjm jjm lm hlm jlm llm mm hmm jmm lmm mmm n en hn hhn jn ejn hjn
jjn ln eln hln jln lln mn hmn jmn lmn nn enn hnn jnn lnn mnn nnn 105 - e h k l el hl kl ll m lm n
ln 121 - a aa aaa d ad aad dd add ddd g ag aag dg ddg gg agg dgg ggg l al aal dl adl ddl gl agl
dgl ggl ll all dll gll lll m am aam dm ddm gm agm dgm ggm lm alm dlm glm llm mm amm dmm gmm lmm n
an aan dn adn ddn gn agn dgn ggn ln aln dln gln lln mn amn dmn gmn lmn mmn nn ann dnn gnn lnn mnn
nnn 137 - a aa aaa c ac cc acc l al cl ll m am cm ccm lm mm amm cmm lmm mmm n an aan cn ln mn amn
lmn nn ann cnn 153 - b bb c f bf l fl ll m bm n bn cn fn ln mn nn 169 - h i j l m n 185 - a aa c g
ag i l al m am n 201 - a aa d ad dd ddd e ae de dde ee dee eee g ag dg ddg eg deg eeg gg dgg l al
dl ddl el del eel gl dgl egl ggl ll ell gll m am dm ddm em dem eem gm dgm lm dlm elm glm llm mm
dmm lmm n an dn ddn en den een gn ln dln eln gln mn dmn emn lmn mmn nn 217 - b n 233 - 249 - 265 -
c cc ccc d cd ccd dd e ce de ee f cf ccf df cdf ddf ef ff cff l cl ccl dl cdl el fl cfl ll cll m
cm ccm dm cdm em fm lm clm mm n cn ccn dn en fn cfn dfn ln cln mn cmn nn 281 - b bb bbb d bd bbd
dd bdd ddd g bg bbg dg bdg ddg gg bgg k bk dk gk kk l bl bbl dl bdl ddl gl bgl kl ll bll m bm bbm
dm bdm ddm gm bgm km lm blm dlm glm llm mm n bn bbn dn bdn gn kn ln mn bmn dmn gmn lmn nn 297 - a
d j l m n 313 - a d e i l m n 329 - a c e h l m n 345 - a aa aaa b ab aab bb abb bbb d ad bd bbd
dd bdd ddd g ag aag bg abg bbg dg bdg ddg gg agg bgg dgg ggg l al aal bl abl bbl dl bdl ddl gl agl
bgl dgl ggl ll bll dll gll lll m am aam bm abm bbm dm bdm ddm gm agm bgm dgm ggm lm alm blm dlm
glm llm mm amm bmm dmm gmm mmm n an aan bn abn bbn dn bdn ddn gn agn bgn dgn ggn ln aln bln dln
gln lln mn amn bmn dmn gmn mmn nn ann bnn dnn gnn lnn 361 - a b bj k kk kkk l bl kl ll m bm jm km
mm n amn 377 - a aa c cc h ch hh k ak ck hk hl kl m am n an hn ln mn nn 393 - a aa d f af ff j fj
jj m am dm fm mm amm 409 - a m 425 - d f ff l ll m dm n 441 - l ll cll lll nn 457 - c cc e ce ee f
i k ck ek kk l cl el kl ll m cm em km lm mm n 473 - c g j l m 489 - h m 505 - b d e f l m n 521 -
a b d e g m n 537 - b bb c bc d bd k bk l bl ll m bm n bn 553 - b bb d bd dd e be de ee h bh dh eh
hh j bj dj ej hj jj l bl dl el hl jl ll m bm dm em hm jm lm mm n bn dn en hn jn ln mn nn 569 - a
aa aaa b ab aab bb abb bbb d ad bd abd dd e ae be de ee l al bl dl el ll m am bm dm em lm mm n an
bn dn en ln mn nn 585 - c d e f g l m n 601 - 617 - a b d g k l m n 633 - 649 - 665 - b d e f g l
m n 681 - n 697 - e ee ef l el m em 713 - a aa b bb l al bl ll all n ln ann 729 - n nn 745 - l 761
f fl n 777 - a aa b ab bb e ae be ee h ah bh hh k ak kk l al bl el hl ll m am bm hm n an bn ln 793
- a d 809 - b c e f h m 825 - b 841 - a aa b ab bb d ad e h ah bh hh l bl m bm n 857 - c d e g i l
m n 873 - b d f g h l m n 889 - c cc i ci cci ii cii cij cl acl ccl ail cll cm ccm cdm cim dim cjm
ckm cmm cin cmn 905 - 921 - h l ll 937 - d e m n 953 aa l n an aan bn nn ann bnn"

theorem mv9_ok : mv9.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 13 modulo 16. -/
noncomputable def mv13 : MTab := moves% moveTab 14 chOne "
13 - f ff fff ffff l fl ffl ll fll lll m fm ffm lm flm llm mm fmm lmm mmm n fn ffn ln fln lln mn
fmn lmn llmn mmn nn fnn lnn mnn nnn lnnn mnnn 29 - j jj l jl ll m jm lm jlm llm mm lmm mmm n jn
jjn ln jln lln mn jmn lmn mmn nn jnn lnn mnn nnn 45 - f ff fff h fh ffh hh fhh hhh l fl ffl hl fhl
hhl ll fll hll lll m fm ffm hm fhm hhm lm flm hlm llm mm fmm hmm lmm mmm n fn hn ln hln mn hmn nn
fnn hnn lnn mnn nnn 61 - g gg l gl ll m gm lm mm n gn ln mn nn 77 - f ff fff g fg ffg gg fgg ggg l
fl ffl gl fgl ggl ll fll gll lll m fm ffm gm fgm ggm lm flm llm mm fmm gmm n fn ffn gn fgn ggn ln
fln gln lln mn fmn gmn lmn mmn nn gnn lnn nnn 93 - f g l m n 109 - m n 125 - b bb bbb c bc bbc cc
f bf cf ff l bl bbl cl fl ll bll cll lll m bm bbm cm bcm fm lm blm llm mm cmm n bn cn fn ln mn nn
141 - e ee f ef ff fff g eg fg gg fgg l el fl ffl gl ggl ll m em fm gm lm mm n en fn ffn gn fgn
ggn ln fln gln mn fmn lmn nn 157 - c cc cd g l cl ccl gl ll cll lll m cm ccm dm cdm ddm gm cgm lm
clm dlm llm mm cmm dmm lmm n ln lln mn cmn nn 173 - a aa c ac cc h ah ch hh j aj cj hj jj l al cl
hl jl ll m am cm hm jm lm mm n an cn hn jn ln mn nn 189 - b bb bbb d bd dd g bg bbg dg gg bgg ggg
h bh bbh dh gh bgh ggh hh bhh ghh hhh l bl bbl dl gl bgl ggl hl bhl ghl hhl ll bll gll hll lll m
bm bbm dm gm bgm ggm hm bhm ghm hhm lm blm glm hlm llm mm bmm gmm hmm mmm n bn bbn dn gn bgn ggn
hn bhn ghn hhn ln gln hln lln mn bmn gmn hmn lmn mmn nn 205 - c cc d cd dd e ce de ee f cf df ff l
cl dl el fl ll m cm dm em fm lm mm n cn dn en fn ln mn nn 221 - e h i ei hi ii l el hl il ll m im
lm n en hn in ln mn nn 237 - b bb c bc cc e be ce ee j l bl cl m bm cm em mm n cn jn 253 - c cc
ccc d cd ccd dd cdd f cf ccf df cdf ff cff dff h ch dh fh hh l cl ccl dl cdl ddl fl cfl dfl hl ll
cll dll m cm ccm dm cdm fm cfm hm lm clm mm n cn ccn dn cdn fn cfn dfn hn ln cln dln mn cmn nn cnn
dnn 269 - a b e l m n 285 - 301 - b c e j l m n 317 - 333 - c cc d cd dd f cf df ff g cg dg fg gg
l cl dl fl gl ll m cm dm gm n cn dn fn gn ln mn nn 349 - b c e f l m n 365 - e g l mm n 381 - a aa
b bb bbb k bk bkk l al bl ll all bll n hn ann bnn lnn 397 - c d cl dl 413 - h dhh j bj hj jj l hl
jl bjl djl jjl ll dll jll jm lm jlm n jn ln jln nn 429 - b m 445 - c lm 461 - a c f h k l m n 477
- a e f j l m n 493 - 509 - 525 - 541 - 557 - a b e h l m n 573 - 589 - 605 - 621 - b c d e k l m
n 637 - b c d e j l m n 653 - 669 - c cc d cd dd f cf df ff l cl dl fl ll m cm fm lm mm n cn dn fn
ln nn 685 - e ee m bm dm em 701 - b d dd f h dh fh hh l m bm bbm dm bdm fm hm bhm dhm hhm mm bmm
dmm n bn dn fn hn ln mn bmn dmn nn dnn hnn mnn 717 - h 733 - n lln 749 - 765 - 781 - a aa c ac d
ad dd e ae de ee h ah dh eh hh k ak dk ek hk kk l al cl dl ll m am dm em hm km mm n an dn en hn kn
mn nn 797 - c d g h l m 813 - 829 - b d g i j l m n 845 - a c d e f j l m n 861 - 877 - 893 - d k
jk l ll lll m am dm lm llm mm 909 - b 925 - 941 -"

theorem mv13_ok : mv13.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Target

end
