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
# The table of moves for the target of group IV(c), part 0

The moves of labels to another sector and the symmetries of the sectors which the certificate of
the target uses, for each change of the momenta with the powers of the numerators that occur.
This file was written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Target

/-- The changes whose number has the remainder 0 modulo 16. -/
noncomputable def mv0 : MTab := moves% moveTab 14 chOne "
0 - g gg ggg l gl ggl ll gll lll glll llll m gm ggm lm glm llm gllm lllm mm gmm lmm glmm llmm mmm
lmmm mmmm n gn ggn ln gln lln llln mn gmn lmn llmn mmn lmmn mmmn nn gnn lnn mnn mmnn nnn 16 - i l
il ll ill m lm llm n ln mnn 32 - h hh hhh hhhh l hl hhl hhhl ll hll hhll lll hlll llll m hm hhm lm
hlm llm mm hmm lmm mmm n hn hhn hhhn ln hln hhln lln hlln llln mn hmn lmn mmn nn hnn hhnn lnn hlnn
llnn mnn nnn 48 - f g l m n 64 - 80 - b k l m n ln nn 96 - e l ll m n ln 112 - a aa aaa aaaa b ab
aab aaab bb abb aabb bbb abbb bbbb l al aal aaal bl abl aabl bbl abbl bbbl ll all aall bll abll
bbll lll alll blll llll m am aam bm abm bbm lm alm blm llm mm amm bmm lmm mmm n an aan bn abn bbn
ln aln bln lln mn amn bmn lmn mmn nn ann bnn lnn mnn nnn 128 - a b ab bb c bc cc bcc ccc l al bl
cl bcl ccl ll m bm cm lm mm n an bn cn ln mn nn 144 - b bb bbb bbbb c bc bbc bbbc cc bcc bbcc ccc
bccc e be bbe ce bce cce ee bee cee eee l bl bbl bbbl cl bcl ccl el bel cel eel ll bll cll ell lll
llll m bm bbm bbbm cm bcm bbcm ccm bccm em bem cem eem lm blm bblm clm elm llm bllm mm bmm cmm
bcmm emm lmm mmm n bn bbn cn bcn ccn en ben cen een ln bln cln eln lln mn bmn cmn emn lmn mmn nn
bnn cnn enn lnn mnn nnn 160 - c cc ccc g cg ccg gg cgg i ci cci gi cgi ggi ii cii gii iii iiii l
cl ccl gl cgl ggl il cil gil iil ll cll gll ill lll llll m cm ccm gm cgm ggm im cim gim iim lm clm
glm ilm llm mm cmm gmm imm lmm mmm n cn ccn gn cgn in cin gin iin iiin ln cln gln iln lln mn cmn
gmn imn lmn mmn nn cnn inn lnn mnn nnn 176 - 192 - b bb d h bh hh j bj hj l bl hl jl ll m bm hm jm
lm mm n 208 - d h hh l hl ll lll m n 224 - a l n 240 - a b i l m n 256 - d h hh l hl ll m n ln 272
- 288 - b 304 - b 320 - 336 - b c g l ll m lm mm n 352 - c m 368 - b bb c cc ccc h hhh l bl hl ll
m bm bbm cm hm lm mm cmm mmm n bn bbn cn hn ln mn mmn nn mnn nnn 384 - 400 - 416 - d dd h i l m dm
mm n 432 - 448 - 464 - a l 480 - b 496 - 512 - b bb c bc cc h ch hh k ck hk kk l cl ll m cm lm mm
n cn ln mn nn 528 - 544 - 560 dn nn dnn"

theorem mv0_ok : mv0.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 4 modulo 16. -/
noncomputable def mv4 : MTab := moves% moveTab 14 chOne "
4 - l ll lll llll m lm llm lllm mm lmm llmm mmm lmmm mmmm n ln lln llln mn lmn llmn mmn lmmn mmmn
nn lnn llnn mnn lmnn mmnn nnn lnnn mnnn nnnn 20 - f ff fff l fl ffl ll fll lll llll m fm ffm lm
flm llm lllm mm fmm lmm llmm mmm lmmm mmmm n fn ffn ln fln lln mn fmn lmn mmn mmmn nn fnn lnn mnn
nnn 36 - a aa aaa aaaa i ai aai ii aii aaii iii iiii l al aal il ail iil iiil ll all ill iill lll
alll illl llll m am aam im aim iim iiim lm alm ilm ailm iilm llm allm illm mm amm imm iimm lmm
almm ilmm mmm ammm immm n an aan in ain aain iin aiin ln aln iln ailn iiln lln llln mn amn imn
iimn lmn almn llmn mmn immn lmmn mmmn nn ann aann inn ainn lnn alnn llnn mnn amnn imnn mmnn nnn
annn innn mnnn nnnn 52 - c cc ccc cccc k ck cck kk ckk kkk l cl ccl ckl cll ccll clll m cm ccm
cccm km ckm kkm clm mm cmm ccmm kmm mmm cmmm mmmm n cn ccn kn ckn kkn ln cln kln lln mn cmn kmn
lmn mmn cmmn kmmn lmmn mmmn nn cnn knn lnn mnn nnn 68 - d dd j l dl ll m dm lm mm n nn 84 - l 100
- f l m fm lm mm n mn 116 - b h hh j l hl ll m bm hm lm mm lmm mmm n bn hn mn nn 132 - c cc ccc
cccc e ce cce ccce ee cee ccee eee ceee eeee k ck cck ccck ek cek ccek eek ceek eeek kk ckk cckk
ekk cekk eekk kkk ckkk ekkk kkkk l cl ccl cccl el cel ccel eel ceel eeel kl ckl cckl ekl cekl eekl
kkl ckkl ekkl kkkl ll cll ccll ell cell eell kll ckll ekll kkll lll clll elll klll llll m cm ccm
cccm em cem ccem eem ceem eeem km ckm cckm ekm cekm eekm kkm ckkm ekkm kkkm lm clm cclm elm celm
eelm klm cklm eklm kklm llm cllm ellm kllm lllm mm cmm ccmm emm cemm eemm kmm ckmm ekmm kkmm lmm
clmm elmm klmm llmm mmm cmmm emmm kmmm lmmm n cn ccn cccn en cen ccen een ceen eeen kn ckn cckn
ekn cekn eekn kkn ckkn ekkn kkkn ln cln ccln eln celn eeln kln ckln ekln kkln lln clln elln klln
mn cmn ccmn emn cemn eemn kmn ckmn ekmn kkmn lmn clmn elmn klmn mmn cmmn emmn kmmn lmmn mmmn nn
cnn ccnn enn cenn eenn knn cknn eknn lnn clnn elnn mnn cmnn emnn lmnn mmnn nnn 148 - a f ff fff l
al fl ll all fll lll alll flll llll m ffm lm fmm n an fn ffn ln aln fln lln alln flln llln mn fmn
nn ann fnn lnn alnn flnn llnn mnn nnn annn fnnn lnnn nnnn 164 - 180 - c cc e ce ee cee eee h ch eh
ceh eeh hh chh ehh hhh k kk l cl el eel hl chl ehl hhl ll cll ell m cm em eem hm chm ehm hhm km lm
elm hlm llm mm cmm emm hmm lmm mmm n cn en cen een hn ehn ln eln lln mn cmn emn hmn lmn mmn nn lnn
mnn 196 - b d dd g dg gg l ll m mm n 212 - 228 - c d k l n 244 - h l 260 - a aa d ad f af ff i ai
fi ii l al fl il ll m am n an in ln nn 276 - 292 - d dd e de l m dm ddm dem mm n dn 308 - d dd ddd
k dk ddk dddk kk dkk ddkk kkk dkkk l dl ddl kl dkl kkl ll dll kll lll m dm ddm km dkm ddkm kkm
dkkm kkkm lm dlm klm llm mm dmm kmm dkmm kkmm lmm mmm kmmm mmmm n dn ddn kn dkn kkn ln dln kln lln
mn dmn kmn kkmn lmn mmn kmmn mmmn nn dnn knn lnn mnn nnn 324 - 340 - 356 - a m 372 - a c e l cl el
ll n 388 - b bb h bh hh k bk bbk hk bhk hhk kk bkk hkk kkk l bl hl kl bkl hkl kkl ll kll m bm hm
km lm klm mm kmm n bn hn kn ln kln mn kmn nn knn 404 - c cc ccc h ch cch hh chh hhh i ci cci hi
chi hhi ii cii hii iii l cl ccl hl chl hhl il cil hil iil ll cll hll ill lll m cm ccm hm chm hhm
im cim him iim lm clm hlm ilm llm mm cmm hmm imm lmm mmm n cn ccn hn chn hhn in cin hin iin ln cln
hln iln lln mn cmn hmn imn lmn mmn nn cnn inn lnn mnn 420 - 436 - 452 - d dd g dg ddg gg ggg i di
ddi gi dgi ggi ii dii gii iii l dl ddl gl dgl il dil gil iil ll gll ill lll m dm gm dgm ggm im dim
gim iim lm dlm glm ilm mm gmm imm lmm n dn gn dgn ggn in din gin iin ln dln gln iln lln mn gmn imn
lmn nn gnn inn lnn 468 - c cc ccc f cf ccf cccf ff cff ccff fff cfff ffff j cj ccj fj cfj jj k ck
cck fk cfk ffk kk l cl ccl fl cfl jl cjl kl ckl ll cll fll jll kll lll m cm ccm fm cfm ffm jm cjm
fjm km ckm fkm lm clm mm cmm fmm jmm kmm lmm mmm n cn ccn fn cfn jn kn ln cln mn cmn mmn nn 484 -
h m 500 - 516 - 532 - 548 - 564 - i ii iii iiii m im iim iiim mm imm iimm mmm immm mmmm"

theorem mv4_ok : mv4.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 8 modulo 16. -/
noncomputable def mv8 : MTab := moves% moveTab 14 chOne "
8 - h hh hhh hhhh l hl hhl hhhl ll hll hhll lll hlll llll m hm hhm hhhm lm hlm hhlm llm hllm lllm
mm hmm hhmm lmm hlmm llmm mmm hmmm lmmm mmmm n hn hhn hhhn ln hln hhln lln hlln llln mn hmn hhmn
lmn hlmn llmn mmn hmmn lmmn mmmn nn hnn hhnn lnn hlnn llnn mnn hmnn lmnn mmnn nnn hnnn lnnn mnnn
nnnn 24 - d dd i di ii l dl il iil ll ill m dm im lm ilm mm n dn in ln iln lln mn mmn nn 40 - d dd
ddd l dl ddl ll dll lll llll m dm ddm dddm lm dlm llm mm dmm ddmm lmm dlmm mmm dmmm mmmm n dn ddn
dddn ln dln lln mn dmn ddmn lmn mmn dmmn mmmn nn dnn ddnn lnn mnn dmnn mmnn nnn dnnn mnnn nnnn 56
- d dd i di ii l dl il ll m im lm n dn in ln mn nn 72 - a aa aaa d ad aad dd add e ae aae de ade
ee aee l al dl el ll m am aam dm adm ddm em aem dem eem lm alm dlm elm mm amm dmm emm lmm mmm n an
aan dn adn ddn en aen den een ln aln dln eln mn amn dmn emn lmn mmn nn ann dnn enn lnn mnn nnn 88
- d i ii l il ll m im lm mm n ln mn nn 104 - h l hl ll hll m hm lm n hn ln hln 120 - b bb bbb c bc
bbc cc bcc ccc l bl bbl cl bcl ccl ll bll cll lll m bm bbm cm bcm ccm lm blm clm llm mm bmm cmm
lmm mmm n bn bbn cn bcn ccn ln cln lln mn bmn cmn lmn mmn nn bnn cnn lnn mnn nnn 136 - g gg ggg h
gh ggh hh ghh hhh l gl ggl hl ghl hhl ll gll hll lll m gm ggm hm ghm hhm lm glm hlm llm mm gmm hmm
lmm mmm n gn ggn hn ghn ln gln hln lln mn gmn hmn lmn mmn nn gnn hnn lnn mnn nnn 152 - d j l m jm
lm mm 168 - 184 - g gg l gl ll m lm mm n mn nn 200 - d dd ddd g dg ddg gg dgg ggg l dl ddl gl dgl
ggl dggl gggl ll dll gll lll dlll glll llll m dm ddm dddm gm dgm ggm lm dlm ddlm glm llm dllm gllm
lllm mm dmm ddmm gmm lmm dlmm glmm llmm mmm dmmm gmmm lmmm mmmm n dn ddn gn dgn ggn ln dln gln
dgln lln llln mn dmn gmn dgmn lmn llmn mmn dmmn lmmn mmmn nn dnn gnn lnn dlnn glnn llnn mnn dmnn
lmnn mmnn nnn dnnn lnnn mnnn nnnn 216 - a n nn 232 - 248 - a d ad dd j dj l al dl jl ll m am dm lm
mm n an dn jn ln mn nn 264 - a c e i ai ci ii l al cl il ll m n 280 - 296 - d f h l m n 312 - 328
- b h bh l bl m lm mm lmm mmm n bn mn mmn nn 344 - a e g i l m n 360 - b bb bbb c ccc k kk bkk l
bl bbl cl kl ll bll lll m lm llm lllm mm mmm lmmm n ln lln 376 - c cc ccc h ch cch hh chh j cj hj
jj k ck cck hk chk jk kk ckk l cl ccl hl chl hhl jl kl ckl hkl kkl ll cll lll m cm ccm hm chm jm
km ckm lm clm hlm klm mm cmm lmm n cn ccn hn chn jn kn ckn ln cln mn cmn nn 392 - c l 408 a 424 -
440 - 456 - a aa f af ff aff g ag fg afg gg agg h ah fh gh hh ahh l al fl gl hl ll all m am fm gm
hm lm mm n an fn gn hn ahn ln aln mn nn 472 - 488 - b 504 - b c j n 520 - 536 - 552 - a aa aaa c
ac cc e ae aae ce ee h ah ch eh hh ehh hhh l al aal cl acl ccl el ael cel eel hl ahl chl ehl ll
all cll ell hll lll alll clll elll llll m am aam aaam cm ccm em aem cem eem hm ahm chm ehm hhm lm
alm clm elm hlm llm allm ellm lllm mm amm cmm emm hmm lmm almm elmm llmm mmm ammm cmmm emmm lmmm
mmmm n an aan cn en aen een hn ahn ehn ln aln cln eln hln lln clln elln llln mn amn cmn emn hmn
lmn elmn llmn mmn cmmn emmn lmmn mmmn nn ann cnn enn lnn clnn elnn llnn mnn cmnn emnn lmnn mmnn
nnn cnnn ennn lnnn mnnn nnnn 568 - i ii iii iiii m im iim iiim mm imm iimm mmm immm mmmm"

theorem mv8_ok : mv8.ok 14 8 false chOne = true := by
  decide +kernel

/-- The changes whose number has the remainder 12 modulo 16. -/
noncomputable def mv12 : MTab := moves% moveTab 14 chOne "
12 - i ii iii l il iil ll ill lll m im iim iiim lm iilm llm illm lllm mm imm lmm mmm immm lmmm n
in iin ln iln lln mn iimn lmn ilmn mmn nn inn lnn mnn imnn lmnn nnn 28 - h hh hhh l hl hhl ll hll
lll m hm hhm lm hlm llm lllm mm hmm lmm mmm n hn hhn ln hln lln mn hmn lmn mmn nn hnn lnn mnn 44 -
a aa aaa b ab aab bb abb l al aal bl abl bbl ll all bll lll m am aam aaam bm abm bbm lm blm lllm
mm amm bmm lmm mmm ammm bmmm lmmm mmmm n an aan aaan bn ln lln alln llln mn amn bmn lmn mmn ammn
bmmn lmmn mmmn nn ann bnn lnn mnn amnn bmnn lmnn mmnn nnn annn bnnn lnnn mnnn nnnn 60 - d dddd j l
jl ll m mm n 76 - f ff fff g fg ffg gg fgg ggg l fl ffl gl fgl ggl ll fll gll lll m fm ffm gm fgm
ggm lm flm glm llm mm fmm gmm lmm mmm n fn ffn gn fgn ggn ln fln gln lln mn fmn gmn lmn mmn nn fnn
gnn lnn mnn nnn 92 - 108 - e f l m lm mm n 124 - d dd ddd h dh ddh hh dhh l dl ll m dm ddm hm dhm
lm mm n dn hn ln mn nn 140 - b bb c bc cc ccc h bh ch hh hhh l bl cl hl ll cll hll lll hlll m bm
cm hm chm lm clm hlm llm mm bmm cmm hmm lmm clmm hlmm llmm mmm lmmm n bn cn hn chn ln cln hln lln
mn bmn cmn lmn clmn llmn mmn lmmn nn bnn cnn lnn clnn llnn mnn lmnn nnn 156 - a c d l dl m cm dm
lm n mn 172 - h hh hhh hhhh k hk hhk hhhk kk hkk hhkk kkk hkkk kkkk l hl hhl hhhl kl hkl hhkl kkl
hkkl kkkl ll hll hhll kll hkll kkll lll hlll klll llll m hm hhm hhhm km hkm hhkm kkm hkkm kkkm lm
hlm hhlm klm hklm kklm llm hllm kllm lllm mm hmm hhmm kmm hkmm kkmm lmm hlmm klmm llmm mmm hmmm
kmmm lmmm mmmm n hn hhn hhhn kn hkn hhkn kkn hkkn kkkn ln mn hmn hhmn kmn hkmn kkmn mmn hmmn kmmn
mmmn nn hnn hhnn knn hknn kknn mnn hmnn kmnn mmnn nnn hnnn knnn mnnn 188 - l ll 204 - a aa d e h l
m n 220 - f m 236 - a m am 252 - a b e ee l m n 268 - b bb bbb d bd bbd dd bdd ddd e be de ee h bh
dh ddh eh hh l bl dl el ll m bm dm em hm mm n hn ln 284 - 300 - b h l m mm n 316 - l ll 332 - 348
- b c i l m n 364 - d dd ddd dddd f df ddf dddf ff dff fff l dl ddl dddl fl dfl ddfl ffl dffl fffl
ll dll ddll fll dfll ffll lll dlll flll llll m dm ddm dddm fm dfm ffm dffm fffm lm dlm ddlm flm
fflm llm dllm fllm lllm mm dmm ddmm fmm dfmm ffmm lmm dlmm flmm llmm mmm dmmm fmmm lmmm mmmm n dn
ddn fn dfn ffn ln dln fln lln llln mn dmn ddmn fmn dfmn lmn llmn mmn fmmn lmmn mmmn nn dnn fnn lnn
mnn dmnn fmnn lmnn mmnn nnn mnnn 380 - d dd ddd g dg ddg gg dgg ggg l dl gl dgl ggl ll dll gll lll
glll llll m dm ddm gm dgm ggm lm dlm glm llm lllm mm dmm gmm lmm mmm n dn gn ggn ln lln llln mn nn
lnn llnn mnn nnn 396 - h hh hhh hhhh j hj jj hjj l hl hhl hhhl jl hjl jjl ll hll jll lll m hm hhm
hhhm jm lm hlm hhlm jlm llm mm hmm hhmm lmm hlmm mmm hmmm lmmm n hn hhn jn ln hln jln lln mn hmn
lmn mmn nn mnn nnn 412 - d dd l dl m dm mm n ln mn 428 - h l 444 - l 460 - 476 - b bb bbb e be bbe
ee bee h bh bbh eh beh hh bhh ehh hhh k bk bbk ek bek hk bhk hhk kk bkk l bl bbl el bel hl bhl kl
bkl ll bll kll lll m bm bbm em bem hm bhm ehm hhm km bkm hkm kkm lm blm klm llm mm bmm emm hmm kmm
lmm mmm n bn bbn en ben hn bhn kn bkn ln bln kln lln mn bmn kmn lmn mmn nn bnn lnn mnn 492 - 508 -
c cc ccc d cd ccd g cg ccg j cj dj k ck cck dk cdk gk cgk jk kk ckk dkk gkk l cl dl gl kl m cm ccm
dm cdm gm cgm jm km ckm dkm gkm kkm lm mm cmm dmm gmm kmm mmm n cn ccn jn kn ckn kkn ln mn cmn kmn
mmn 524 - 540 - a d ad dd e i di ii k dk l dl il ll m dm im lm mm n dn in ln mn nn 556 - c h m 572
- m mm mmm mmmm"

theorem mv12_ok : mv12.ok 14 8 false chOne = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
