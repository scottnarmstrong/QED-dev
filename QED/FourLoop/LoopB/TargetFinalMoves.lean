/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public import QED.FourLoop.LoopB.MoveRows
public import QED.FourLoop.LoopB.TargetFinalMaps
public meta import QED.FourLoop.LoopB.TargetFinalMaps

/-!
# The table of moves for the final list at t = 1

The moves of labels to another sector and the symmetries of the sectors which the final list of
relations for the sum of the graphs at `t = 1` uses, for each change of the momenta with the powers
of the numerators that occur.
-/

@[expose] public section

open QED.DimReg.GaussCert hiding Tab
open QED.Algebra.RowCert

namespace QED.FourLoop.LoopB.Families

/-- Part 0 of the table. -/
noncomputable def targetFinalMoves0 : MTab := moves% moveTab 14 targetFinal "
0 - a aa c ac cc h ah ch hh hhh k ak ck hk kk l al cl acl hl hhl kl ll all cll kll m am cm acm
hm km lm alm clm mm lmm n an cn ccn hn kn ln aln cln kln lln mn cmn lmn mmn nn ann cnn hnn 8 - d
dd e de ee eee k dk ek kk l dl el kl ll m dm em km lm mm n dn en kn ln mn nn 16 - m n nn 24 - b
bb d bd dd e be de ee i bi di ii l bl dl el ll m bm dm em lm mm n dn en in nn 32 - a aa aaa j jj
k ak aak bk jk bjk jjk kk akk bkk jkk kkk l al aal jl kl akl jkl kkl ll all jll kll m am aam bm
bbm jm ajm bjm jjm km akm bkm lm alm blm jlm llm mm bmm n an kn ln lln mn amn bmn 40 - f ff h fh
hh l fl hl ll m fm hm lm hlm mm n fn hn ln mn lmn nn 48 - l ll lll m lm llm mm lmm mmm n ln lln
mn lmn mmn nn lnn mnn lmnn mmnn nnn mnnn 56 - b bb d dd f bf df ff g fg gg k dk l dl fl gl ll m
bm dm fm gm lm mm n gn ln mn 64 - g gg ggg l gl ggl ll gll lll m gm lm glm llm mm n gn ln gln
lln mn gmn lmn mmn nn lnn mnn 72 - f ff h fh hh l fl hl ll m hm lm mm n fn hn ln mn nn 80 - l n
88 - a aa b ab f l al bl ll m am lm mm n an ln mn 96 - j l m n 104 - g l m n 112 - h hh l hl ll
lll m hm hhm lm hlm llm mm hmm hhmm n hn ln lln mn hmn lmn mmn hmmn nn lnn mnn mmnn 120 - a aa e
h ah eh hh l hl m am hm n an en hn ln mn nn 128 - l ll m lm mm 136 - d dd g dg gg j dj gj jj l
dl gl jl ll m dm gm jm gjm lm mm jmm n dn gn mn 144 - a aa aaa d ad dd e ae aae de ee j aj aaj
dj ej jj l al aal dl el jl ll m am aam dm em aem jm lm mm amm n an aan dn en jn ln mn nn 152 - c
d cd dd f df k ck fk l cl dl kl m dm fm km n dn 160 - a d e g k m 168 - 176 - 184 - b d h 192 -
m 200 - 208 - a n 216 - b 224 - a c j m 232 - 240 - 248 -"

theorem targetFinalMoves0_ok : targetFinalMoves0.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 1 of the table. -/
noncomputable def targetFinalMoves1 : MTab := moves% moveTab 14 targetFinal "
1 - a aaa b bbb h hh l al hl ll all lll m am hm lm alm hlm llm mm amm hmm lmm mmm n an aan ln
lln mn lmn nn ann 9 - e g eg gg h eh gh hh l gl hl m gm hm n en gn hn ln mn nn 17 - a aa c ac cc
d ad cd dd l al cl dl adl ll all m am cm dm lm mm n an aan cn acn ccn dn ln aln mn amn cmn nn
ann cnn dnn 25 - b bb bbb d bd bbd dd bdd e be bbe de bde ee h bh dh eh hh k bk bbk dk bdk ek hk
kk l bl bbl dl bdl el bel hl kl bkl ll bll m bm bbm dm bdm em hm km lm blm mm n bn bbn dn bdn en
hn kn ln bln mn nn 33 - a c d ad dd f df l dl fl ll m lm n dn ln 41 - b f h l m bm n 49 - g gg l
gl ll m gm lm mm n gn ln mn nn 57 - b bb bbb d bd dd f bf df ff j bj dj fj jj l bl dl fl jl ll m
bm dm fm jm lm mm n bn mn 65 - h hh hhh j hj hhj jj hjj jjj k hk jk hjk jjk l hl hhl jl hjl jjl
kl jkl ll hll jll lll m hm hhm jm hjm jjm jkm lm hlm jlm llm mm hmm jmm lmm mmm n hn hhn jn hjn
jjn ln hln jln lln mn jmn lmn nn hnn jnn lnn mnn nnn 73 - c d f g k l dl ll m lm n 81 - e l m n
en ln mn nn enn lnn mnn 89 - a aa aaa c ac aac cc acc ccc f af cf ff l al aal cl fl ll all m am
cm fm lm alm mm n an cn fn ln mn 97 - g l m n 105 - a c e i l m n 113 - j jj k jk kk l jl jjl kl
jkl ll jll kll m jm jjm km jkm lm jlm klm mm jmm kmm n jn kn ln jln lln mn jmn lmn mmn nn lnn
121 - a aa b ab e j l al m n 129 - d dd ddd l dl ddl ll dll lll m dm ddm lm dlm llm mm dmm lmm
mmm n dn ddn ln dln lln mn mmn nn lnn mnn 137 - d dd g dg gg i gi l dl gl il ll m dm gm im lm mm
n mn 145 - d g i l m n 153 - a aa b bb e ae j aj k ak ek jk kk l al m am bm em km mm n an en jn
kn nn 161 - a b g k l m n 169 - 177 - a c f i l m n 185 - a c h l m n 193 - 201 - d dd g dg gg l
dl gl ll m dm gm lm mm n dn gn ln mn nn 209 - c d cd f i ci l dl ll m dm im n 217 - d 225 - 233
- b c d l m n 241 - 249 -"

theorem targetFinalMoves1_ok : targetFinalMoves1.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 2 of the table. -/
noncomputable def targetFinalMoves2 : MTab := moves% moveTab 14 targetFinal "
2 - a aa aaa c ac aac cc acc ccc j aj aaj cj acj jj k ak aak ck ack cck jk kk akk ckk l al aal
cl acl ccl jl kl ll all jll m am aam cm acm ccm jm km akm lm clm klm mm amm mmm n an aan cn jn
kn ln mn nn mnn 10 - e j ej jj l jl m jm jjm lm n en jn ln mn jmn nn mnn 18 - a aa c ac cc d ad
cd dd l al cl dl ll m am cm dm ddm lm mm amm dmm mmm n an cn dn ln mn dmn nn 26 - b e j l bl jl
m bm jm n bn jn mn nn 34 - a aa b ab bb c ac bc cc j k ak bk jk kk jkk l al cl jl kl jkl ll cll
lll m n an bn jn kn kkn ln cln mn nn 42 - c cc ccc f cf l cl ccl fl ll lll m cm fm lm llm mm lmm
n cn ccn fn ln cln lln mn lmn nn 50 - a aa e ee l al aal el ael eel ll all ell lll m am em lm
alm elm mm amm emm lmm mmm n an aan en ln aln mn amn lmn mmn nn ann 58 - b bb f i bi fi ii l bl
il m bm im n bn fn in ln mn nn 66 - g gg ggg l gl ggl ll gll lll m gm ggm lm glm llm mm gmm lmm
mmm n gn ggn ln gln lln mn lmn nn gnn lnn mnn 74 - b c cc d dd k kk l kl ll m bm cm dm lm mm cmm
dmm mmm n bn cn ccn dn cdn kn ln mn dmn nn bnn cnn dnn mnn 82 - 90 - a aa aaa c ac aac cc f af
cf ff l al aal cl acl fl ll m am aam cm fm lm mm n an aan cn fn ln mn nn 98 - g gg l gl ggl ll m
gm ggm lm glm mm gmm n gn ln gln mn gmn lmn mmn nn mnn 106 - a c d e h l m n 114 - d i ii l dl
ll lll m dm im lm llm mm imm n dn ln lln mn lmn mmn nn 122 - a aa aaa c ac aac cc l al aal cl
acl ll all cll lll m am aam cm ccm lm alm clm mm amm cmm n an aan cn ln aln lln mn amn lmn nn
lnn 130 - k kk l kl kkl ll kll m km kkm lm klm mm n kn ln lln mn kmn lmn mmn nn lnn mnn 138 - d
dd h dh hh l dl hl ll m dm hm lm mm n dn ln mn 146 - c cc d f cf ff i l cl dl fl ll m cm fm lm
mm n cn fn ln mn 154 - d i k l m n 162 - b bb d bd dd e be de f bf df k bk dk ek fk l bl dl kl m
bm dm km n bn dn en fn ln 170 - 178 - 186 - 194 - 202 - d g dg gg h gh l gl m dm gm ggm hm ghm
lm mm gmm hmm n gn mn gmn mmn 210 - b d bd i l m dm n mn 218 - d 226 - 234 - 242 - 250 -"

theorem targetFinalMoves2_ok : targetFinalMoves2.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 3 of the table. -/
noncomputable def targetFinalMoves3 : MTab := moves% moveTab 14 targetFinal "
3 - a aa aaa c ac cc d ad cd ccd dd cdd l al cl ccl dl adl cdl ll all cll lll m am cm dm cdm ddm
lm clm llm mm dmm lmm n an cn acn ccn dn adn cdn ln aln cln dln lln mn cmn dmn lmn nn ann cnn
dnn 11 - e g gg i gi ii l gl il m gm im n gn in ln mn nn 19 - b c e l m 27 - b bb d bd dd e be
de j bj dj ej jj l bl dl jl ll m bm dm jm n bn dn en jn ln mn nn 35 - a aa aaa b ab aab bb abb
bbb c ac aac bc abc bbc cc acc bcc ccc f af bf cf ff l al aal bl cl acl ccl fl ll all m am aam
bm abm bbm cm acm bcm ccm fm lm alm mm n an aan bn abn bbn cn acn bcn ccn fn ln aln cln mn nn 43
- d dd ddd l dl ddl ll dll lll m dm ddm lm dlm llm mm dmm lmm mmm n dn ddn ln dln lln mn dmn lmn
mmn nn dnn lnn 51 - a aa aaa c cc ccc e ee aee eee l al aal cl ccl el eel ll cll ell lll m am
aam cm ccm em aem cem eem lm alm clm elm mm amm cmm emm n en een ln lln amn cmn 59 - b d dd f df
ff i l dl fl ll m dm fm lm mm n 67 - d dd ddd i di ii iii l dl ddl il iil ll dll ill lll m dm
ddm im iim lm dlm ilm llm mm imm lmm n dn in iin ln iln lln mn imn lmn mmn nn inn lnn 75 - b c d
cd dd k bk ck dk kk dkk kkk l cl dl kl dkl kkl ll dll m dm km kkm mm n bn cn dn bdn cdn ddn kn
bkn ckn dkn ln cln dln kln mn nn dnn 83 - l m n 91 - a c f i l m 99 - i ii j ij jj l il jl ll
jll lll m im jm lm ilm jlm llm mm imm jmm n in jn ln iln jln lln mn imn jmn lmn mmn nn lnn mnn
107 - e ee l el ll lll m em lm mm n en ln lln mn nn enn lnn mnn 115 - h 123 - j jj l jl jjl ll
jll jjll lll m jm jjm lm jlm jjlm llm mm jmm jjmm lmm mmm n jn jjn ln jln jjln lln mn jmn jjmn
lmn mmn nn jnn lnn jlnn mnn jmnn 131 - k kk l kl kkl ll kll m km lm klm mm n ln lln mn lmn mmn
nn mnn 139 - d dd j dj jj djj jjj k dk ddk jk jjk kk jkk kkk l dl jl jjl kl dkl jkl kkl ll dll
jll kll lll m dm ddm jm djm jjm km dkm lm dlm jlm llm mm dmm jmm kmm lmm mmm n dn jn jjn kn ln
dln jln lln mn dmn jmn lmn mmn nn dnn jnn knn lnn mnn 147 - a aa aaa d ad e ae aae de ee aee eee
i ai aai di ei aei eei ii aii iii l al aal el ael eel il ail ll all ell m am aam em aem eem im
aim lm alm elm mm amm emm n an aan en aen in ain iin ln aln iln mn amn nn ann 155 - c cc e ce f
cf k ck cck ek cek fk kk ckk ekk l cl kl ckl kkl m cm km ckm n cn en fn kn ckn ekn ln kln mn kmn
nn 163 - a aa d ad dd e f l al dl m n an dn ln 171 - a c e l m n 179 - c d f g h l m 187 - a c d
e l m n 195 - 203 - d g dg h l gl m dm gm hm lm mm n mn 211 - a d ad e i l m dm n an mn 219 -
227 - a c g k l m n 235 - 243 - a b d i l m 251 -"

theorem targetFinalMoves3_ok : targetFinalMoves3.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 4 of the table. -/
noncomputable def targetFinalMoves4 : MTab := moves% moveTab 14 targetFinal "
4 - a c d l m n 12 - e ee eee k ek eek kk ekk kkk l el eel kl ekl kkl ll ell kll lll m em eem km
ekm kkm lm elm klm llm mm emm kmm lmm mmm n en kn kkn ln eln kln lln mn kmn lmn mmn nn enn lnn
mnn nnn 20 - b bb bbb c bc bbc cc bcc e be bbe ce bce ee bee g bg cg eg gg l bl bbl cl bcl el
bel gl ll bll m bm bbm cm bcm em bem gm lm blm mm n bn bbn cn bcn en gn ln mn nn 28 - a aa aaa c
cc ccc f af cf ccf ff aff cff fff l al cl ccl fl afl ffl ll all fll lll m am aam cm acm ccm fm
afm cfm ffm lm alm clm flm mm amm cmm n an cn ccn fn cfn ffn ln aln fln lln mn amn cmn fmn mmn
nn ann fnn lnn nnn 36 - b bb e ee eee h j bj bbj jj bjj jjj l bl bbl el eel hl ehl hhl jl bjl
ejl jjl bll ell jll lll m bm bbm em eem hm hhm jm jjm lm blm hlm jlm llm mm emm hmm jmm mmm n en
een hn ln mn emn hmn mmn nn enn hnn 44 - d dd k dk kk l dl kl ll m dm km lm mm n dn kn ln mn 52
- b bb bbb c bc bbc cc bcc ccc k bk bbk ck bck cck kk bkk ckk kkk l bl bbl cl bcl ccl kl bkl ckl
kkl ll bll cll kll lll m bm bbm cm km bkm ckm kkm lm blm clm klm llm mm bmm cmm kmm lmm mmm n bn
bbn cn bcn ccn kn bkn ln bln cln kln lln mn bmn cmn kmn lmn mmn nn bnn cnn knn lnn mnn nnn 60 -
d dd l dll m mm n 68 - d dd ddd k dk ddk kk dkk kkk l dl kl ll dll kll lll m dm ddm km dkm kkm
lm mm dmm kmm mmm n dn kn ln lln mn dmn kmn lmn mmn nn dnn knn mnn nnn 76 - c cc ccc f cf ccf ff
l cl ccl fl ll cll fll lll m cm ccm fm lm clm llm mm cmm n cn ccn fn ffn ln cln fln lln mn fmn
lmn nn fnn lnn 84 - b e l bl m bm n en ln mn 92 - a c d f h l m 100 - h hh l hl ll lll m hm hhm
lm mm hmm n hn ln lln mn hmn lmn mmn nn lnn mnn 108 - b d bd f h bh l m dm hm n 116 - f i fi ii
fii l il ll m im iim lm n in ln mn imn 124 - i ii l il ll m im iim lm ilm mm imm n in ln lln mn
imn lmn mmn immn nn lnn mnn mmnn 132 - d dd ddd j dj djj jjj l dl ddl jl djl ll dll jll lll m dm
ddm jm djm jjm lm dlm llm mm dmm jmm mmm n dn ln dln jln mn dmn lmn dnn mnn 140 - d f df ff j fj
jj l dl fl jl ll m dm fm jm lm n fn ln 148 - a aa aaa b ab aab bb abb bbb i ai aai bi abi bbi ii
aii bii l al aal bl abl il ail bil iil ll all ill lll m am aam bm im aim lm alm llm mm amm lmm n
an bn abn in bin iin ln iln lln mn nn 156 - c cc d cd dd f cf df ff h ch dh fh hh k ck dk fk hk
kk l cl dl fl hl kl ll m cm dm fm hm km lm mm n cn dn hn kn 164 - a aa aaa c ac aac cc acc ccc k
ak aak ck ack cck kk akk l al aal cl acl kl akl ll m am aam cm acm km akm lm mm n an aan cn acn
kn akn ln aln mn amn nn 172 - a aa b d f af ff j l al dl fl ll m am fm lm mm n 180 - b d dd f ff
g dg fg gg h l dl fl gl ll m dm fm gm lm mm n dn gn ln mn 188 - b bb c bc cc bcc d bd bbd cd bcd
dd bdd e be ce de bde ee j bj cj dj ej jj l bl cl bcl dl bdl el jl ll m bm cm dm bdm em jm lm mm
n bn cn dn en jn ln mn nn 196 - b 204 - a aa aaa b ab bb c ac k ak kk l al bl cl kl ll m am bm
cm km lm mm n an ln mn 212 - n 220 - b c d e l bl m n ln 228 - 236 - 244 -"

theorem targetFinalMoves4_ok : targetFinalMoves4.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 5 of the table. -/
noncomputable def targetFinalMoves5 : MTab := moves% moveTab 14 targetFinal "
5 - a aaa b aab bb abb bbb i ai bi ii iii l al bl bbl il ail iil ll all bll ill lll m am bm im
lm alm blm ilm llm mm amm bmm imm lmm mmm n an aan bn abn bbn ain bin ln aln bln lln mn amn bmn
nn ann bnn inn 13 - d e ee k kk l el kl m dm n 21 - b bb bbb c bc bbc cc bcc ccc e be ce ee l bl
bbl cl bcl ccl el ll bll cll lll m bm bbm cm ccm em lm blm llm mm n bn bbn cn en ln cln lln mn
nn 29 - a aa b ab bb f af l al m am n an 37 - f ff g fg gg k fk gk kk l fl gl kl ll m fm gm km
lm mm n fn gn kn ln mn nn 45 - d dd h l dl ll lll m dm lm llm mm n dn ln nn 53 - b c g bg cg gg
bgg cgg ggg i gi cgi ii l cl gl cgl ggl il ll cll gll ill m bm cm gm bgm cgm im cim iim lm blm
ilm llm mm bmm cmm n cn gn cgn ln mn nn 61 - d dd ddd l dl ddl ll dll lll m dm ddm lm dlm llm mm
dmm lmm mmm n dn ddn ln dln lln mn dmn mmn nn dnn lnn 69 - d g ddg gg dgg ggg l gl ll gll m gm
dgm mm dmm gmm n gn mn nn 77 - a aa aaa d ad dd e ae aae de f af df j aj aaj dj ej aej fj afj jj
ajj ejj fjj jjj l al aal dl jl ajl m am aam dm jm ajm jjm n an dn en fn jn ajn ln mn nn 85 - b d
e h l m dm hm n mn 93 - a aa aaa c ac aac cc acc ccc e ae ce ee l al aal cl acl el ll m am aam
cm em lm mm n an aan cn acn en ln aln mn nn 101 - g gg h gh hh l gl hl ll m gm hm lm mm n gn hn
ln mn nn 109 - b d bd i l m dm im n 117 - f j fj jj l fl jl jjl ll m fm jm jjm lm mm n fn jn jjn
ln jln mn jmn lmn nn jnn mnn 125 - m n 133 - f l ll m lm mm n ln mn nn 141 - d dd f df h dh fh
hh l dl fl hl ll m dm hm lm n dn ln 149 - c h l m n 157 - b bb d bd dd f bf df ff h bh bbh dh fh
hh k bk dk hk l bl dl fl hl kl ll m bm dm fm hm km lm mm n bn bbn dn ln 165 - h l m 173 - b bb c
bc bbc cc d bd bbd cd dd e be ce de ee j bj cj dj ej jj l bl cl dl el jl ll m bm bbm cm dm em jm
lm mm n en ln 181 - 189 - a c d dd g k dk l m n 197 - 205 - d f i l m n 213 - c d cd f h l dl ll
m dm hm n 221 - 229 - 237 - 245 -"

theorem targetFinalMoves5_ok : targetFinalMoves5.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 6 of the table. -/
noncomputable def targetFinalMoves6 : MTab := moves% moveTab 14 targetFinal "
6 - a b c f l m n 14 - a aa aaa c ac aac cc h ah aah hh k ak aak hk kk akk kkk l al aal cl hl kl
akl kkl ll all m am aam cm hm km akm lm alm llm mm amm lmm n an aan cn hn ahn kn ckn ln aln mn
amn nn ann cnn 22 - b bb bbb e be bbe ee eee k bk bbk ek kk bkk l bl bbl el bel eel kl bkl kkl
ll bll ell kll m bm bbm em eem km kkm lm blm elm klm llm mm bmm emm lmm n bn bbn en een kn ln
bln eln kln lln mn bmn emn kmn lmn mmn nn bnn enn lnn 30 - a aa aaa b ab aab bb abb bbb f af bf
ff l al aal bl abl bbl fl ll all bll lll m am aam bm abm fm lm alm blm llm mm amm bmm n an aan
bn abn bbn fn ln aln bln lln mn amn lmn mmn nn ann 38 - f ff i fi ffi ii fii l fl il iil ll ill
m fm im iim lm ilm llm mm imm lmm mmm n fn in fin ln mn imn mmn nn 46 - g gg ggg l gl ggl ll gll
lll m gm ggm lm glm llm mm gmm lmm mmm n gn ggn ln gln lln mn gmn lmn mmn nn mnn 54 - b bb bbb c
j bj cj jj l bl cl jl ll bll cll jll m bm cm jm lm clm mm cmm mmm n bn cn jn mn cmn nn 62 - d dd
ddd k dk ddk kk dkk l dl ddl kl dkl kkl ll dll kll lll m dm km lm dlm klm llm mm lmm mmm n dn kn
ln dln kln lln mn dmn lmn nn lnn 70 - f ff fff i fi ffi ii fii iii l fl ffl il fil iil ll fll
ill lll m fm im fim iim lm ilm llm mm fmm imm lmm mmm n fn ffn in fin iin ln fln iln lln mn lmn
mmn nn fnn inn lnn mnn 78 - a c d e f l m n 86 - a b h l m 94 - f i fi ii l il m im n in ln mn
102 - d dd h dh hh l dl ddl hl ll lll m dm hm lm llm mm hmm n dn hn ln lln mn lmn mmn nn lnn 110
- g gg ggg l gl ggl gggl ll gll ggll lll m gm ggm gggm lm glm gglm mm gmm ggmm n gn ggn ln gln
ggln lln glln mn gmn ggmn lmn glmn mmn gmmn nn gnn lnn glnn mnn gmnn lmnn mmnn 118 - b c i l m
126 - b c l bl cl ll cll lll m bm cm lm clm llm mm n ln lln mn 134 - d f l dl ll m dm n ln 142 -
d g dg j gj l gl m dm jm lm n mn 150 - c cc d cd dd e ce de f cf df l cl dl m cm dm n cn dn ln
158 - a e h k m 166 - 174 - a c h l m 182 - 190 - a c d e g l m n 198 - 206 - d e i l m n 214 -
a d e h l m dm hm n mn 222 - 230 - 238 - a d e g j l m n 246 -"

theorem targetFinalMoves6_ok : targetFinalMoves6.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- Part 7 of the table. -/
noncomputable def targetFinalMoves7 : MTab := moves% moveTab 14 targetFinal "
7 - b bb bbb c bc bbc cc bcc ccc e be bbe ce bce cce ee bee cee i bi bbi ci bci cci ei cei eei
ii cii eii iii l bl bbl cl bcl ccl el bel cel il cil eil iil ll cll ill m bm bbm cm bcm ccm em
bem cem im cim eim iim lm clm ilm mm cmm imm n bn bbn cn bcn ccn en ben cen een in cin ein iin
ln cln eln iln mn cmn emn imn lmn mmn nn cnn inn lnn 15 - a aa b h l al ll all m am lm alm amm n
an nn ann 23 - b bb e be ee k bk ek l bl el kl ll m bm em km lm mm n bn en ln mn nn 31 - a aa c
ac cc f af cf ff l al cl fl cfl ll all cll fll lll m am cm ccm fm afm cfm ffm lm alm mm amm cmm
fmm n an cn fn ln cln fln mn cmn nn ann cnn 39 - f ff g fg gg j fj gj jj l fl gl jl ll m fm gm
jm lm mm n fn gn jn ln mn nn 47 - g gg ggg l gl ggl ll gll lll m gm ggm lm glm llm mm gmm lmm
mmm n gn ggn ln gln lln mn gmn lmn mmn nn gnn lnn mnn 55 - b bb f j l bl jl m bm jm 63 - g gg l
gl ggl ll gll lll m gm lm glm llm mm gmm n gn ln gln lln mn gmn lmn mmn nn lnn mnn 71 - f ff j
fj ffj jj jjj k fjk jjk fkk jkk kkk l fl jl kl ll fll jll kll lll m fm jm km lm flm jlm klm llm
mm fmm jmm kmm lmm mmm n fn jn kn ln fln jln kln mn fmn kmn nn fnn jnn knn lnn mnn 79 - a aa e l
al ll m am em lm mm n an en ln mn nn 87 - a l m 95 - f g fg gg h fh gh hh l gl hl m gm hm n gn
hn ln mn 103 - d dd i l dl il ll m dm im lm mm dmm imm n dn ln lln mn lmn mmn nn 111 - i ii k ik
kk l il kl ikl ll kll m im iim km ikm lm ilm klm mm imm n in kn ln mn imn lmn mmn nn 119 - b bb
c f j l bl cl jl ll m cm n ln 127 - b c d j l m 135 - d dd g dg gg k dk gk kk l dl gl kl ll m dm
gm km lm mm n dn gn kn ln mn nn 143 - c cc d cd f cf ff j cj fj jj l cl fl jl ll m cm dm fm jm
lm mm n cn ln mn 151 - a d ad dd e f af df l al dl m dm n fn ln 159 - b bb d bd dd e be de ee g
bg dg eg gg k bk dk ek l bl dl el gl ll m bm dm gm lm n bn dn en gn ln mn nn 167 - a e f j ej l
al jl ajl m am 175 - 183 - 191 - b bb c bc bbc cc bcc d bd bbd cd bcd dd bdd cdd e be ce de ee f
bf cf df ef ff k bk bbk ck bck dk bdk cdk ek fk kk l bl bbl cl bcl dl bdl el fl kl bkl ll m bm
cm dm em fm km lm n bn cn bcn dn bdn en kn ln bln mn nn 199 - 207 - 215 - b g l m n 223 - 231 -
239 - 247 -"

theorem targetFinalMoves7_ok : targetFinalMoves7.ok 14 8 false targetFinal = true := by
  decide +kernel

/-- **The table.** The lowest bits of the number of a relation are the number of the part. -/
noncomputable def targetFinalMoves : MTab :=
  (.nd (.nd (.nd targetFinalMoves0 targetFinalMoves4) (.nd targetFinalMoves2
    targetFinalMoves6)) (.nd (.nd targetFinalMoves1 targetFinalMoves5) (.nd targetFinalMoves3
    targetFinalMoves7)))

theorem targetFinalMoves_ok : targetFinalMoves.ok 14 8 false targetFinal = true :=
  have andT {a b : Bool} (h : a = true) (h' : b = true) : (a && b) = true := by rw [h, h']; rfl
  (andT (andT (andT targetFinalMoves0_ok targetFinalMoves4_ok) (andT targetFinalMoves2_ok
    targetFinalMoves6_ok)) (andT (andT targetFinalMoves1_ok targetFinalMoves5_ok) (andT
    targetFinalMoves3_ok targetFinalMoves7_ok)))

/-- **The relations of the table satisfy the conditions at `t = 1`.** -/
theorem targetFinalMoves_all {P : QED.Algebra.RowCert.Box} :
    (targetFinalMoves.tab 56).All (OpOne P) :=
  moves_one targetFinal_good targetFinalMoves_ok

end QED.FourLoop.LoopB.Families
