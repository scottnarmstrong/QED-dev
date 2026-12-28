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
# The table of moves for the target of group IV(c), part 1

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Target

/-- The changes whose number has the remainder 1 modulo 16. -/
noncomputable def mv1 : MTab := moves% moveTab 14 chOne "
1 - e ee eee eeee l el eel ll ell lll llll m em eem lm elm llm mm emm lmm mmm n en een ln eln lln
mn emn lmn mmn nn enn lnn mnn nnn 17 - d dd ddd l m dm ddm lm mm dmm lmm mmm n dn mn mmn 33 - e ee
eee eeee l el eel eeel ll ell eell lll elll llll m em eem eeem lm elm eelm llm ellm lllm mm emm
eemm lmm elmm llmm mmm n en een eeen ln eln eeln lln elln llln mn emn eemn lmn elmn llmn mmn nn
enn eenn lnn elnn llnn mnn emnn lmnn nnn ennn lnnn nnnn 49 - b bbb c bbc bcc ccc l bl cl cccl ll
bll cll lll blll clll llll m bbm bcm ccm lm llm lllm bmm cmm mmm lmmm n bn cn cccn ln bln cln lln
blln clln llln mn ccmn lmn llmn nn bnn cnn lnn blnn clnn llnn mnn nnn bnnn cnnn lnnn 65 - b bb l
bl ll 81 - a l n 97 - d f l dl fl ll m lm n ln 113 - g l m n 129 - a aa aaa j aj aaj k ak aak kk l
al aal jl kl ll lll llll m am aam jm km lm alm llm mm amm lmm mmm n an aan jn kn ln aln lln mn lmn
mmn nn 145 - b n 161 - a d ad e ae ee l al dl el m am lm mm n ln mn nn 177 - a aa aaa b ab aab j
aj k aak l ll m am mm n an 193 - a d h l m n 209 - 225 - 241 - g gg ggg h gh ggh hh ghh hhh l gl
ggl hl ghl hhl ll gll hll lll m gm ggm hm ghm hhm lm glm hlm llm mm gmm hmm lmm mmm n gn ggn hn
ghn hhn ln gln hln mn gmn nn gnn lnn 257 - g l 273 - a b l m n 289 - l 305 - 321 - 337 - b m 353 -
b bb d bd dd bdd ddd f bf df ff h bh dh bdh ddh fh hh l bl dl fl hl m bm dm lm mm n bn mn nn 369 -
a aa aaa c ac aac cc acc ccc e ae aae ce ace cce ee aee cee eee f af cf acf ccf ef cef eef ff cff
l al aal cl acl ccl el ael cel eel fl cfl ll all cll m am aam cm acm ccm em aem cem eem fm cfm efm
lm alm clm elm flm mm amm cmm emm fmm lmm mmm n an aan cn acn ccn en aen cen een fn cfn ln cln eln
mn amn cmn emn fmn mmn nn cnn mnn 385 - c h i l m n 401 - c cc ccc d cd ccd dd cdd ddd cddd e ce
cce de cde ccde dde cdde ddde ee cee dee cdee ddee eee ceee deee eeee h ch cch dh cdh ddh eh ceh
deh eeh hh chh dhh ehh hhh l cl ccl dl cdl ddl el cel del eel hl chl dhl ehl hhl ll cll dll ell
hll lll m cm ccm dm cdm ccdm ddm dddm em cem dem cdem eem hm lm clm dlm elm llm mm cmm cdmm emm
lmm mmm n cn ccn dn cdn ccdn ddn cddn dddn en cen den een ceen hn dhn ehn ln cln dln cdln eln lln
mn cmn emn mmn nn cnn dnn enn eenn 417 - 433 - 449 l 465 - 481 - 497 - 513 - 529 - a aa c ac cc d
ad cd dd g ag cg dg gg h ah ch dh gh hh i ai ci di gi hi ii l al cl dl gl hl il ll m am cm dm gm
hm im lm mm n an cn dn gn hn in ln mn nn 545 - 561 a i ai ii aii am im aim iim aiim amm imm aimm
iimm ammm immm an in ain iin aiin amn imn aimn iimn ammn immn ann inn ainn iinn amnn imnn"

theorem mv1_ok : mv1.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 5 modulo 16. -/
noncomputable def mv5 : MTab := moves% moveTab 14 chOne "
5 - k kk kkk kkkk l kl kkl kkkl ll kll kkll lll klll llll m km kkm kkkm lm klm kklm llm kllm lllm
mm kmm kkmm lmm klmm llmm mmm kmmm lmmm mmmm n kn kkn kkkn ln kln kkln lln klln llln mn kmn kkmn
lmn klmn llmn mmn kmmn lmmn mmmn nn knn kknn lnn klnn llnn mnn kmnn lmnn mmnn nnn knnn lnnn mnnn
nnnn 21 - d dd ddd dddd l dl ddl dddl ll dll ddll lll dlll llll m dm ddm dddm lm dlm ddlm llm mm
dmm lmm mmm mmmm n dn ddn dddn ln dln lln mn dmn lmn mmn nn dnn lnn mnn nnn 37 - a aa aaa i ai ii
aii iii l al il ll all lll alll m am aam aaam im aim iim lm alm ilm llm allm lllm mm amm aamm imm
iimm lmm almm llmm mmm ammm immm lmmm mmmm n an aan aaan in ain ln aln mn amn aamn imn aimn lmn
mmn ammn immn mmmn nn ann aann inn lnn mnn amnn imnn mmnn nnn annn innn mnnn nnnn 53 - j jj l jl
ll m jm lm mm lmm n jn ln mn lmn nn 69 - d dd ddd dddd j dj ddj jj djj l dl ddl dddl jl djl jjl ll
dll jll lll llll m dm ddm dddm jm djm ddjm lm dlm jlm llm lllm mm dmm lmm dlmm n dn ddn jn djn
ddjn ln dln lln mn dmn lmn nn dnn ddnn lnn dlnn 85 - l m 101 - l m 117 - g l m mm n 133 - f ff fff
j ffj fjj jjj l ffl fjl jjl fll jll lll m fm ffm jm lm mm fmm jmm lmm mmm fmmm lmmm n fn jn ln mn
fmn jmn lmn mmn nn fnn lnn mnn nnn 149 - a c f ff fff l al cl fl ll all cll lll clll llll m lm llm
lllm mm mmm n an fn ffn ln lln llln mn lmn llmn mmn nn fnn lnn llnn mnn lmnn nnn lnnn 165 - a aa c
ac cc i ai ii l al cl il ll m cm im lm mm n in ln mn nn 181 - a aa aaa c ac aac cc acc ccc h ah
aah ch ach hh ahh k ck hk kk l al aal cl acl hl ahl ll all cll m am aam cm hm ahm km lm alm mm n
an aan hn ahn ln aln mn nn 197 - d g gg l gl ll gll lll m gm lm glm llm mm gmm lmm mmm lmmm n gn
ggn ln gln lln mn gmn lmn mmn nn mnn 213 - 229 - 245 - d h j l m dm mm n dn mn nn 261 - b bb bbb c
bc cc i bi ci ii l bl cl il ll m bm cm im lm mm n bn bbn cn in ln mn nn bnn 277 - 293 - a l 309 -
325 - h m 341 - h m 357 - m 373 - c cc g cg ccg gg ggg gggg j cj gj ggj jj k ck gk cgk jk kk l cl
gl ggl gggl jl kl ll gll ggll jll lll glll llll m cm gm cgm ggm jm gjm km gkm lm mm gmm jmm kmm
lmm mmm n cn gn jn kn ln lln mn nn lnn 389 - kkkk 405 - l m hm lm mm 421 - 437 - c i l 453 - 469 -
485 - 501 - c e h j k l m n 517 - b h 533 - 549 - 565 - d dd ddd dddd n dn ddn dddn nn dnn ddnn
nnn dnnn nnnn"

theorem mv5_ok : mv5.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 9 modulo 16. -/
noncomputable def mv9 : MTab := moves% moveTab 14 chOne "
9 - f ff fff ffff l fl ffl fffl ll fll ffll lll flll llll m fm ffm fffm lm flm fflm llm fllm lllm
mm fmm ffmm lmm flmm llmm mmm fmmm lmmm mmmm n fn ffn fffn ln fln ffln lln flln llln mn fmn ffmn
lmn flmn llmn mmn fmmn lmmn mmmn nn fnn ffnn lnn flnn llnn mnn fmnn lmnn mmnn nnn fnnn mnnn nnnn
25 - e ee eee eeee l el eel eeel ll ell eell lll elll llll m em eem eeem lm elm eelm llm ellm lllm
mm emm eemm lmm elmm llmm mmm emmm lmmm mmmm n en een eeen ln eln eeln lln elln llln mn emn eemn
lmn elmn llmn mmn emmn lmmn mmmn nn enn eenn lnn elnn llnn mnn emnn lmnn mmnn nnn ennn mnnn nnnn
41 - d dd h dh hh l hl ll m dm hm lm mm n dn hn ln mn nn 57 - g h gh l m gm hm lm mm n mn 73 - g
gg k l gl ggl gggl ll gll ggll lll glll llll m gm ggm lm llm mm n gn ggn gggn ln gln ggln lln glln
llln mn lmn nn gnn ggnn lnn glnn llnn nnn 89 - d i di l il ll m im lm mm n ln mn nn 105 - l m n
121 - c cc f cf i ci fi ii l cl il m cm fm im lm mm n cn in mn 137 - f h l m hm n 153 - a aa c ac
cc i ai ci ii l al cl il ll m am cm im lm mm n an cn in ln mn nn 169 - j m 185 - d e l ll m lm mm
n 201 - a aa aaa aaaa g ag aag aaag gg agg aagg ggg i ai aai aaai gi agi aagi ggi ii aii aaii gii
agii iii l al aal aaal gl agl aagl il ail iil ll all aall gll agll ill lll alll illl llll m am aam
aaam gm agm aagm ggm aggm im aim aaim agim iim aiim lm alm aalm glm aglm ilm llm allm illm lllm mm
amm aamm gmm agmm imm aimm iimm lmm almm ilmm llmm mmm ammm gmmm immm lmmm mmmm n an aan aaan gn
agn aagn ggn in ain aain iin ln aln aaln gln lln alln mn amn aamn gmn agmn imn aimn lmn almn mmn
ammn immn mmmn nn ann aann inn mnn amnn 217 - d h 233 - h hh hhh l hl hhl hhhl ll hll hhll lll
hlll llll m hm hhm lm hlm llm hllm lllm mm hmm lmm mmm n hn hhn ln hln lln llln mn hmn lmn mmn nn
hnn lnn mnn nnn 249 - 265 - 281 - 297 - d e l m n 313 - 329 - h l 345 - a b i l m n 361 - b bb e
be ee eee j bj ej eej jj l bl el eel eeel jl ll bll jll m bm em bem eem jm ejm lm eelm glm mm bmm
emm jmm lmm mmm n bn en jn ejn ln mn emn nn enn 377 - d dd ddd i di ddi ii dii iii j dj ddj ij jj
l dl ddl il dil iil jl djl ijl jjl ll dll ill jll lll m dm ddm im dim iim jm djm lm dlm ilm jlm
llm mm dmm imm jmm lmm mmm mmmm n dn ddn in din iin jn ln dln iln jln lln mn dmn imn jmn lmn mmn
nn dnn inn lnn mnn nnn 393 - 409 - a aa c d ad g l m am n 425 - b bb bbb bbbb f i fi ffi fffi ii
bii fii iii all m bm bbm bbbm fm bfm bbfm ffm bffm im mm bmm bbmm fmm bfmm mmm bmmm fmmm aln mn
mmn fnn mnn 441 - 457 - 473 - 489 - i m 505 - d dd ddd g dg ddg gg dgg i di ddi gi ii dii gii iii
l dl ddl dddl gl dgl ddgl ggl dggl il dil gil iil ll dll ddll gll dgll ill lll m dm ddm gm dgm ggm
im dim gim iim iiim lm dlm ddlm glm dglm ilm llm dllm mm dmm gmm imm lmm dlmm mmm immm n dn in ln
dln ddln dgln mn imn nn 521 - 537 - 553 - a aa aaa aaaa b ab aab aaab bb abb bbb abbb bbbb j aj
aaj aaaj bj abj bbj jj ajj bjj jjj l al aal aaal bl abl aabl bbl jl ajl aajl bjl jjl ll all bll
jll lll m am aam aaam bm abm aabm bbm jm ajm aajm bjm jjm lm alm aalm blm jlm llm mm amm aamm bmm
jmm lmm mmm n an aan bn abn bbn jn ajn bjn jjn ln aln bln jln lln mn amn bmn jmn lmn mmn nn ann
bnn jnn lnn mnn nnn 569 bbbb"

theorem mv9_ok : mv9.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 13 modulo 16. -/
noncomputable def mv13 : MTab := moves% moveTab 14 chOne "
13 - f ff fff l fl ffl ll fll ffll lll flll llll m fm ffm fffm lm flm fflm llm fllm mm fmm ffmm
lmm mmm n fn ffn ln fln ffln lln flln llln mn fmn ffmn lmn flmn mmn nn fnn ffnn lnn flnn llnn mnn
fmnn nnn fnnn lnnn nnnn 29 - d f l fl ll lll m n 45 - d dd j jj l jl ll m dm lm mm n dn jn ln mn
nn 61 - d i l il ll ill lll llll m n 77 - d dd ddd dddd g dg ddg dddg gg dgg ggg l dl ddl gl dgl
ggl ll dll gll lll m dm ddm dddm gm dgm ggm lm dlm glm llm mm dmm gmm lmm mmm n dn ddn gn dgn ggn
ln dln gln lln mn dmn gmn mmn nn dnn lnn nnn 93 - d h hh l hl ll m hm n hn ln 109 - m 125 - d dd
ddd e de dde ee l dl ddl el ll dll lll m dm ddm em dem eem lm dlm llm mm dmm emm lmm mmm n dn ddn
en den een ln dln eln lln mn dmn emn lmn mmn nn dnn enn lnn mnn nnn 141 - a aa aaa c aac h hh hhh
l al aal cl ccl hl hhl ll all cll hll lll m am aam hm hhm lm alm clm hlm llm mm amm hmm lmm mmm n
an hn ln aln mn amn hmn lmn mmn nn ann hnn mnn nnn 157 - i k l m n 173 - 189 - 205 - a aa d ad dd
e ae aae de ee f af aaf df ef ff l al dl el fl ll m am dm em fm lm mm fmm lmm mmm n an dn en fn ln
mn mmn nn 221 - 237 - m n 253 - h l 269 - e l n 285 - h k l ll m hm lm mm mmm n ln mn nn 301 - b
317 - c cc ccc g cg ccg gg cgg ggg i ci cci gi cgi ggi ii cii gii iii ciii giii iiii l cl ccl gl
cgl ggl il cil gil iil ll cll gll ill lll llll m cm ccm gm cgm ggm im cim gim iim lm clm glm ilm
llm mm cmm gmm imm lmm mmm n cn ccn gn cgn ggn in cin gin iin ciin iiin ln cln gln iln lln llln mn
cmn gmn imn lmn mmn nn cnn gnn inn lnn llnn mnn nnn 333 - 349 - e ee h eh l el m em mm mmm n en mn
mmn nn 365 - d dd e de ee dee eee h eh eeh eeeh hh ehh eehh hhh ehhh l dl ddl el del deel eeel hl
dhl ehl hhl ehhl ll dll dell eell dhll ehll dlll m dm em hm hhm hhhm lm elm hlm hhlm llm mm dmm
emm hmm ehmm hhmm lmm hlmm mmm emmm hmmm n dn dddn en deen eeen hn ehn eehn hhn ehhn ln dln eln
deln eeln hln ehln hhln lln dlln elln hlln llln mn hmn lmn mmn nn dnn enn hnn ehnn hhnn lnn dlnn
mnn nnn ennn 381 - d dd ddd e de dde ee dee eee l dl ddl el del eel ll dll ell lll elll llll m dm
ddm em dem eem lm dlm elm llm mm dmm emm lmm mmm n dn ddn en den een ln dln eln lln elln llln mn
dmn emn lmn mmn nn dnn enn lnn elnn llnn mnn nnn 397 - a aa aaa c ac aac cc acc ccc i ai ci ii j
aj cj ij jj l al aal cl acl ccl il jl ll all cll lll m am cm im jm lm mm n an cn in jn ln mn nn
413 - a aa b d dd e f ff l ll m n 429 - b 445 - 461 - 477 - 493 - 509 - c cc ccc cccc e ce cce
ccce ee cee ccee eee ceee eeee k ck cck ek cek eek kk ckk ekk kkk l cl ccl cccl el cel ccel eel
ceel eeel kl ckl ekl kkl ll cll ccll ell cell eell kll lll clll elll llll m cm ccm em cem eem km
ckm ekm kkm lm clm elm klm llm mm cmm emm kmm lmm mmm n cn ccn en cen een kn ckn ekn kkn ln cln
eln kln lln mn cmn emn kmn lmn mmn nn cnn enn knn lnn mnn nnn 525 - 541 - b bb c bc d bd dd e be g
bg k bk l bl dl m bm dm n bn dn 557 -"

theorem mv13_ok : mv13.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
