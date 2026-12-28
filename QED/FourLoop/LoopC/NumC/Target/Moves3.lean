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
# The table of moves for the target of group IV(c), part 3

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Target

/-- The changes whose number has the remainder 3 modulo 16. -/
noncomputable def mv3 : MTab := moves% moveTab 14 chOne "
3 - e ee eee eeee l el eel eeel ll ell eell lll elll llll m em eem eeem lm elm eelm llm ellm lllm
mm emm n en een eeen ln eln eeln lln elln llln mn emn eemn lmn llmn nn enn lnn elnn llnn mnn nnn
19 - g gg ggg gggg l gl ggl gggl ll gll ggll lll glll llll m gm ggm gggm lm glm llm mm gmm ggmm
lmm glmm llmm mmm gmmm lmmm mmmm n gn ggn ln gln lln mn gmn lmn mmn lmmn mmmn nn gnn lnn mnn nnn
35 - h hh hhh hhhh i iii l hl hhl hhhl hil ll hll hhll lll hlll llll m hm hhm iim lm hlm llm mm
hmm imm lmm mmm n hn hhn iin hln mn hmn imn mmn nn hnn inn mnn nnn 51 - c k ck cck ccck kk ckk kkk
ckkk kkkk l ckl m km ckm cckm kkm kkkm mm mmm n cn ccn kn ckn kkn cln clln mn kmn clmn mmn nn cnn
knn clnn mnn cmnn nnn cnnn 67 - m 83 - d l m n 99 - h j hj l jl ll m hm hhm lm hlm llm mmm n hn ln
mmn nn hnn mnn nnn 115 - e l m n 131 - c cc ccc e ce cce ee cee eee k ck ek kk l cl ccl el cel eel
ckl ll cll ell lll clll elll llll m cm ccm em km ckm lm clm elm llm lllm mm cmm emm lmm elmm llmm
mmm lmmm mmmm n cn en kn ln cln lln llln mn emn lmn mmn nn knn lnn mnn 147 - c h i hi l hl il m hm
im mm cn 163 - d dd ddd h dh ddh hh dhh hhh l dl ddl hl dhl hhl ll dll hll dhll lll dlll m dm ddm
dddm hm dhm hhm lm dlm hlm llm dllm mm dmm hmm dhmm lmm mmm dmmm n dn ddn dddn hn dhn hhn ln dln
hln lln mn dmn ddmn hmn lmn dlmn mmn dmmn nn dnn ddnn hnn lnn mnn nnn mnnn 179 - f ff l fl ll m fm
ffm lm flm mm fmm n fn ffn mn fmn nn fnn 195 - d dd ddd j dj jj l dl jl ll lll m dm jm lm mm n dn
jn ln mn nn 211 - k m 227 - k l 243 - 259 - i l il ll m n 275 - 291 - l 307 - 323 - a i j m 339 -
a d e j l m n 355 - a d e l m n 371 - a f h fh hh l al cl fl hl ll m n an hn ln 387 - c cc f g cg
k ck gk kk l cl fl gl kl ll m cm km lm mm n kn ln mn 403 - a h j l m 419 - 435 - 451 - a aa aaa
aaaa d ad aad dd add ddd g ag aag aaag dg adg ddg gg agg aagg dgg ggg aggg h ah aah aaah dh adh
ddh gh agh aagh dgh ggh aggh hh ahh aahh dhh ghh aghh hhh i ai aai aaai di adi ddi gi agi aagi dgi
ggi aggi gggi hi ahi aahi dhi ghi hhi ii aii aaii dii gii agii hii ahii iii l al aal aaal dl adl
ddl gl agl aagl dgl ggl aggl gggl hl ahl aahl dhl ghl aghl hhl ahhl il ail aail dil gil agil ggil
hil ahil iil aiil ll all aall dll gll agll ggll hll ahll hhll ill aill gill iill lll alll glll
hlll illl llll m am aam aaam dm adm ddm gm agm aagm dgm ggm aggm hm ahm dhm ghm hhm im aim dim gim
him iim lm alm dlm glm hlm ilm llm allm hllm lllm mm amm dmm gmm hmm imm lmm mmm n an aan aaan dn
adn ddn gn agn aagn dgn ggn aggn gggn hn ahn aahn dhn ghn hhn in ain aain din gin agin hin ahin
iin ln aln aaln dln gln agln ggln hln ahln iln ailn lln alln glln illn llln mn amn dmn gmn hmn imn
lmn mmn nn ann aann dnn gnn hnn inn lnn mnn nnn 467 - b c d l m 483 - 499 - 515 - d g h m n 531 -
547 - 563 dmm ddmm lmm dlmm llmm dmn ddmn lmn dlmn llmn dnn ddnn lnn dlnn llnn"

theorem mv3_ok : mv3.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 7 modulo 16. -/
noncomputable def mv7 : MTab := moves% moveTab 14 chOne "
7 - i ii iii iiii l il iil iiil ll ill lll illl llll m im iim iiim lm ilm iilm llm lllm mm imm
iimm lmm ilmm llmm mmm immm lmmm mmmm n in iin iiin ln iln iiln lln llln mn imn iimn lmn ilmn llmn
mmn lmmn mmmn nn inn lnn ilnn llnn mnn lmnn mmnn nnn lnnn mnnn 23 - d dd ddd dddd l dl ddl dddl ll
dll ddll lll dlll llll m dm ddm dddm lm dlm ddlm llm dllm lllm mm dmm ddmm lmm dlmm llmm mmm dmmm
lmmm mmmm n dn ddn dddn ln dln ddln lln dlln llln mn dmn ddmn lmn dlmn llmn mmn dmmn lmmn mmmn nn
dnn ddnn lnn dlnn llnn mnn dmnn lmnn mmnn nnn mnnn nnnn 39 - d l 55 - d i di l m im mm n dn ln mn
nn 71 - d dd ddd dddd e de dde ddde ee dee ddee eee deee eeee g dg ddg eg eeg gg egg ggg l dl ddl
dddl el del eel eeel gl dgl egl ggl ll dll ddll ell eell gll lll elll m dm ddm dddm em dem ddem
eem deem eeem gm egm ggm lm dlm ddlm elm eelm glm llm ellm mm dmm emm eemm gmm lmm elmm mmm emmm n
dn ddn en den een gn egn ggn ln dln eln gln lln mn dmn emn gmn lmn mmn nn dnn enn gnn lnn mnn 87 -
a e l m am n 103 - k l ll m mm n ln nn 119 - m 135 - a b bb l al bl bbl ll all bll lll alll llll m
an ann annn 151 a 167 - d g l m n 183 - e l m n 199 - a aa aaa aaaa h ah aah hh ahh hhh i ai aai
hi ahi hhi ahhi ii aii hii ahii iii aiii iiii l al aal hl ahl hhl il ail hil iil ll all hll ill
lll m am aam hm ahm hhm ahhm im aim him ahim iim aiim iiim lm alm hlm ilm llm mm amm hmm ahmm imm
aimm iimm lmm mmm ammm immm mmmm n an aan hn ahn hhn ahhn in ain hin ahin iin aiin iiin ln aln hln
iln lln mn amn hmn ahmn imn aimn iimn lmn mmn ammn immn mmmn nn ann hnn ahnn inn ainn iinn lnn mnn
amnn imnn mmnn nnn 215 - 231 - e m 247 - l 263 - c cc d e ce i ci ei ii l cl il ll m cm dm im lm
mm n cn dn en in ln mn nn 279 - 295 - 311 - 327 - 343 - c f h i l m n 359 - b bb bbb c cc ccc k ck
kk kkk l bl bbl cl kl ll bll cll kll lll clll m bm cm km ckm kkm kkkm lm blm clm klm llm mm bmm
cmm kmm kkmm lmm clmm mmm cmmm kmmm lmmm mmmm n bn cn kn ckn kkn kkkn ln bln cln kln lln mn bmn
cmn kmn kkmn lmn mmn cmmn kmmn lmmn mmmn nn bnn cnn knn kknn lnn mnn cmnn kmnn mmnn nnn cnnn knnn
mnnn nnnn 375 - d e h l m 391 - d dd h dl m n 407 - b d bd dd h dh l m bm n 423 - 439 - 455 - a b
l 471 - d dd ddd e de dde ee dee eee j dj k dk ddk dddk ek dek eek kk dkk ddkk ekk dekk kkk dkkk
ekkk l dl ddl el del eel kl dkl kkl ll dll ell kll lll m dm ddm em dem eem km dkm ddkm ekm kkm
dkkm kkkm lm dlm elm klm llm mm dmm emm kmm dkmm kkmm lmm mmm kmmm mmmm n dn ddn en kn dkn ekn kkn
ln dln kln lln mn dmn emn kmn kkmn lmn mmn kmmn mmmn nn dnn enn knn lnn mnn nnn 487 - 503 - c e ce
ee h eh hh i ei hi ii l cl el hl il ll m em hm im lm mm n en hn ln mn nn 519 - d dd g dg gg h dh
gh hh i di gi hi k hk l dl gl hl il ll m dm gm hm im km lm mm n dn gn hn ln mn 535 - 551 - a b bb
d dd k ak l ll m am dm mm n dn mn 567 dddd"

theorem mv7_ok : mv7.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 11 modulo 16. -/
noncomputable def mv11 : MTab := moves% moveTab 14 chOne "
11 - j jj l jl ll m jm lm mm n jn ln mn nn 27 - h hh l hl ll m hm lm mm n hn ln mn nn 43 - d dd
ddd dddd f df ddf ff dff fff l dl ddl dddl fl dfl ffl dffl fffl ll dll ddll fll lll dlll flll llll
m dm ddm fm dfm ffm lm dlm flm llm dllm fllm lllm mm dmm ddmm fmm lmm dlmm flmm llmm mmm dmmm fmmm
lmmm mmmm n dn ddn fn dfn ffn ln dln fln ffln lln llln mn dmn ddmn fmn dfmn ffmn lmn dlmn llmn mmn
lmmn mmmn nn dnn ddnn fnn lnn dlnn flnn mnn dmnn fmnn nnn lnnn mnnn 59 - f ff l fl ll m mm n mn nn
75 - d k l kl ll m n kn ln 91 - a aa aaa b ab aab bb abb i ai aai bi abi ii aii iii l al bl abl il
ail iil ll all lll m am aam bm abm im aim iim lm blm llm mm amm bmm imm lmm n an aan bn abn in ain
iin ln bln lln mn amn bmn nn ann bnn 107 - g l m lm mm n mn 123 - d f h m mm 139 - d h l m hm mm n
hn mn 155 - b c g l cl ll m cm gm lm mm n cn mn 171 - b d g m 187 - a aa aaa b ab aab bb bbb e ae
aae be bbe ee aee bee eee l al aal bl bbl el ael bel eel ll all bll ell lll m am aam bm abm bbm em
aem bem eem lm alm blm elm llm mm amm bmm emm lmm mmm n an aan bn abn bbn en aen ben een ln aln
bln eln lln mn amn bmn emn lmn mmn nn ann 203 - c cc ccc g cg ccg gg cgg ggg i ci cci gi cgi ggi
ii cii gii iii giii l cl ccl gl cgl ggl il cil gil iil giil ll cll gll ill gill lll glll illl llll
m cm ccm gm cgm ggm im cim gim iim giim iiim lm clm glm ilm gilm iilm llm gllm illm lllm mm cmm
gmm imm gimm iimm lmm glmm ilmm llmm mmm gmmm immm lmmm mmmm n cn ccn gn cgn ggn in cin gin iin ln
cln gln iln lln illn llln mn cmn gmn imn iimn lmn ilmn llmn mmn immn lmmn mmmn nn cnn gnn inn lnn
mnn 219 - c cc ccc i ci cci ii iii l cl ccl il cil iil iiil ll cll ill iill lll illl llll m cm ccm
im cim iim lm clm ilm llm illm lllm mm cmm imm lmm mmm n cn ccn in cin iin ln cln iln lln illn
llln mn cmn imn lmn mmn nn cnn inn lnn mnn nnn 235 - 251 - a aa d e j l al n 267 - 283 - 299 - d h
k l m n 315 - 331 - b c h l 347 - a i 363 - a aa e ae ee g ag eg gg j aj gj jj l al ll m am em gm
jm lm mm amm emm gmm lmm mmm n an en gn jn ln mn gmn mmn nn 379 - 395 - 411 - a aa d dd f af ff h
ah fh hh l m am fm hm lm mm n an fn hn ln mn nn 427 - 443 - 459 - 475 - 491 - 507 - a aa aaa c ac
aac cc acc ccc h ah aah ch ach cch hh ahh chh hhh i ai aai ci aci cci hi ahi chi hhi ii aii cii
hii iii iiii l al aal cl acl ccl hl ahl chl hhl il ail cil hil iil ll all cll hll ill lll m am aam
cm acm ccm hm ahm chm hhm im aim cim him iim iiim lm alm clm hlm ilm llm mm amm cmm hmm imm iimm
lmm mmm immm mmmm n an aan aaan cn acn ccn hn ahn chn hhn in ain cin hin iin iiin ln aln aaln cln
hln iln lln alln llln mn amn cmn hmn imn iimn lmn mmn ammn immn lmmn mmmn nn ann cnn hnn inn lnn
mnn nnn annn innn mnnn 523 - 539 - 555 - b c d e f h m n 571 dddd"

theorem mv11_ok : mv11.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 15 modulo 16. -/
noncomputable def mv15 : MTab := moves% moveTab 14 chOne "
15 - k kk kkk l kl kkl ll kll lll llll m km kkm lm klm llm lllm mm kmm lmm mmm n kn kkn ln kln lln
llln mn kmn lmn mmn nn knn lnn mnn nnn 31 - d dd j l dl jl ll m dm jm lm mm n ln mn 47 - f ff fff
i l fl il lll m fm ffm fffm flm mm fmm mmm n fmn 63 - d k l ll m mm n 79 - f l m n 95 - d dd ddd
dddd g dg ddg dddg gg dgg ddgg ggg l dl ddl gl dgl ggl ll dll gll lll m dm ddm dddm gm dgm ggm lm
dlm glm llm mm dmm gmm lmm n dn ddn gn dgn ggn ln dln gln lln mn dmn gmn mmn nn gnn 111 - d k l ll
m dm mm n 127 - m 143 - b bb c bc cc ccc g bg cg ccg gg cgg ggg l bl cl gl ll bll cll gll lll blll
clll llll m bm cm gm lm clm glm llm mm bmm cmm gmm lmm mmm mmmm n bn cn gn ln bln cln gln lln mn
bmn cmn gmn lmn mmn mmmn nn bnn cnn gnn lnn mnn cmnn mmnn nnn mnnn nnnn 159 - d dd k dk l dl kl ll
m dm km lm mm n dn kn ln mn nn 175 - d k dk l m dm lm n dn 191 - g gg h l m gm hm jm mm n mn 207 -
g gg ggg j gj ggj jj gjj l gl ggl gggl jl gjl ll gll ggll lll glll llll m gm ggm jm gjm jjm lm glm
jlm llm mm gmm jmm lmm mmm n gn ggn gggn jn gjn ln gln ggln lln glln llln mn gmn jmn lmn mmn nn
gnn ggnn lnn glnn llnn mnn nnn 223 - 239 - b c l m 255 - c cc h ch hh i ci hi ii l cl hl il ll m
cm mm n cn in mn nn 271 - f l m n 287 - 303 - b g m 319 - 335 - d l m 351 - e ee f h eh l el m em
mm n en fn ln mn nn 367 - a aa b ab bb h ah bh hh l al aal bl hl ahl ll all m am bm hm lm alm mm
amm mmm ammm mmmm n an bn hn ln aln mn amn mmn mmmn nn ann mnn mmnn nnn annn mnnn 383 - c cc ccc
cccc g cg ccg cccg gg cgg ccgg ggg cggg j cj ccj cccj gj cgj ccgj ggj cggj jj cjj ccjj gjj cgjj
jjj cjjj gjjj jjjj k ck cck ccck gk cgk ccgk ggk cggk gggk jk cjk gjk jjk kk ckk cckk gkk cgkk
ggkk jkk kkk ckkk gkkk kkkk l cl ccl cccl gl cgl ccgl ggl cggl jl cjl ccjl gjl cgjl jjl cjjl gjjl
jjjl kl ckl cckl gkl cgkl ggkl jkl kkl ckkl gkkl kkkl ll cll ccll gll cgll ggll jll cjll gjll jjll
kll lll clll glll jlll llll m cm ccm cccm gm cgm ccgm ggm cggm jm cjm ccjm gjm jjm cjjm gjjm jjjm
km ckm cckm gkm cgkm ggkm jkm kkm ckkm gkkm kkkm lm clm cclm glm cglm gglm jlm cjlm gjlm jjlm klm
cklm gklm kklm llm cllm gllm jllm lllm mm cmm ccmm gmm cgmm ggmm jmm cjmm gjmm jjmm kmm ckmm gkmm
kkmm lmm clmm glmm jlmm klmm llmm mmm cmmm gmmm jmmm kmmm lmmm mmmm n cn ccn cccn gn cgn ccgn ggn
cggn jn cjn ccjn gjn cgjn jjn cjjn gjjn jjjn kn ckn cckn gkn cgkn ggkn jkn kkn ckkn gkkn kkkn ln
cln ccln gln cgln jln cjln gjln jjln kln ckln gkln kkln lln clln glln jlln llln mn cmn ccmn gmn
cgmn jmn cjmn gjmn jjmn kmn ckmn gkmn kkmn lmn clmn glmn jlmn klmn llmn mmn cmmn gmmn jmmn kmmn
lmmn mmmn nn cnn ccnn gnn cgnn jnn cjnn jjnn knn cknn gknn kknn lnn clnn jlnn klnn llnn mnn cmnn
jmnn lmnn mmnn nnn cnnn jnnn knnn 399 - h hl hm lm mm 415 - 431 - b bb c bc cc d bd cd dd e ce l
bl cl el m lm n cn ln 447 - 463 - b c h 479 - d l 495 - m 511 - b c g j jj k l m jm mm n jn mn nn
527 - 543 - 559 k dk ddk kk dkk ddkk kkk dkkk kkkk km dkm ddkm kkm dkkm kkkm kmm dkmm kkmm kmmm kn
dkn kkn dkkn kkkn kmn dkmn kkmn kmmn knn kknn kmnn"

theorem mv15_ok : mv15.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
