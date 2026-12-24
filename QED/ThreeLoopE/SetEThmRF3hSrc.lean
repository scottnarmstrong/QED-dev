/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hSharpDefs
public import QED.ThreeLoopE.SetEThmRDec
public import QED.ThreeLoopE.SetEThmREx

/-!
# Source of the certificate of f3h for Theorem R

The numerators are expressions in the tables of `SetEF3hSharpDefs`. The packed numbers are made by
`plans/m3/lean/f3h/enc.py`; `SetEThmRDec` rebuilds the certificate from them.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3h.R

open QED.Algebra.IBPCert ThmR ThmR.Ex

/-! ### Numerators

The variables are `w₁ / 2, x₁, w₂ / 2, x₂, r / 2, y, δ₁, δ₂`, and `9` is `d`. -/

/-- `(a + s) (a + s + 2) ⋯` with `m` factors. -/
def xRis (a : Ex) (s : ℤ) : ℕ → Ex
  | 0 => c 1
  | m + 1 => xRis a s m * (a + c (s + 2 * m))

/-- `fhGauss`. -/
def xGauss (m l : ℕ) : Ex :=
  if l % 2 = 0 then c ((-1) ^ (l / 2)) * pw (v 4) (m + l / 2) * xRis (c 1) 0 (l / 2) *
    xRis (v 9) (2 * (l / 2 : ℕ)) m else c 0

/-- `fhMomA`. -/
def xMomA : ℕ → ℕ → ℕ → ℕ → Ex
  | 0, 0, m, l => xGauss m l
  | 0, j + 1, m, l => xMomA 0 j (m + 1) l + (c 2 - c 2 * v 5) * xMomA 0 j m (l + 1) +
      (c 2 * v 5 - v 5 * v 5) * xMomA 0 j m l
  | i + 1, j, m, l => xMomA i j (m + 1) l - c 2 * v 5 * xMomA i j m (l + 1) -
      v 5 * v 5 * xMomA i j m l

/-- `fhMom`. -/
def xMom (i j : ℕ) : Ex := xMomA i j 0 0

/-- Twice `fhMomC`. -/
def xMomC (δ : Ex) (i j : ℕ) : Ex :=
  (if 2 * i + j ≤ 2 then c 2 * xMom i j else c 0) -
    (if 2 * i + j ≤ 1 then c 2 * δ * xMom i (j + 1) else c 0) +
    if 2 * i + j = 0 then δ * δ * xMom i (j + 2) else c 0

/-- The variables of the blocks, exchanged for `s`. -/
def bv (s : Bool) (i : ℕ) : Ex := v (if s then (i + 2) % 4 else i)

/-- A polynomial in `d`. -/
def xPoly : QED.Algebra.IBPCert.Poly → Ex
  | [] => c 0
  | a :: p => c a + v 9 * xPoly p

/-- `fhEv`. -/
def xEv (s : Bool) (M : ℕ → ℕ → Ex) : LinComb → Ex
  | [] => c 0
  | t :: T => (match t.1 with
    | [a, k, b, l, i, j] => c (2 ^ (a.toNat + b.toNat)) * pw (bv s 0) a.toNat *
        pw (bv s 1) k.toNat * pw (bv s 2) b.toNat * pw (bv s 3) l.toNat * xPoly t.2 *
        M i.toNat j.toNat
    | _ => c 0) + xEv s M T

/-- `w * fhF`. -/
def xF (s : Bool) : Ex := bv s 0 * (c 4 + (v 9 * v 9 - c 4) * bv s 1)

/-- `fhH`. -/
def xH (s : Bool) : Ex := xF s + bv s 1 * (c 2 - bv s 1) * (c 2 + (v 9 - c 2) * bv s 1)

/-- `fhNumUv`. -/
def xUv (S : FHUv) (p q : Bool) (M : ℕ → ℕ → Ex) : Ex :=
  let N := xEv false M
  let N' := xEv true M
  match S, p, q with
  | .one, true, true => N fhTabN
  | .a, true, true => xH false * N fhTabA
  | .a, false, true => N (fhTop₁ fhTabN) - xF false * N fhTabA
  | .b, true, true => xH true * N' fhTabA
  | .b, true, false => N (fhTop₂ fhTabN) - xF true * N' fhTabA
  | .ab, true, true => xH false * xH true * N fhTabAB
  | .ab, true, false => xH false * (N (fhTop₂ fhTabA) - xF true * N fhTabAB)
  | .ab, false, true => xH true * (N' (fhTop₂ fhTabA) - xF false * N fhTabAB)
  | .ab, false, false => N (fhTop₁ (fhTop₂ fhTabN)) - xF false * N (fhTop₂ fhTabA) -
      xF true * N' (fhTop₂ fhTabA) + xF false * xF true * N fhTabAB
  | _, _, _ => c 0

/-- `fhNumD` if `p` holds, with the blocks exchanged for `s`. -/
def xD (s p q : Bool) (M : ℕ → ℕ → Ex) : Ex :=
  let w := bv s 2
  let x := bv s 3
  let u := bv s 1
  let d := v 9
  if p then (if q then c 64 * (d - c 1) * (c 2 * (d * d - c 4) * w * x - c 8 * (d - c 2) * w -
      c 2 * (d - c 2) * pw x 3 + c 8 * x)
    else c (-128) * (d - c 1) * (d - c 2) * w * ((d + c 2) * x - c 4)) *
    ((c 1 - u) * (c 1 - u) * M 0 2 + (d * bv s 0 + c 2 * u - u * u) * M 0 1) else c 0

/-- Twice the numerator of the terms with the blocks `s`, `t` in the outer loop, and the blocks on
shell for `p`, `q`; without the factor `d - 2`. -/
def xNum (s t p q : Bool) : Ex :=
  match s, t with
  | true, true => c 2 * xUv .one p q xMom
  | false, true => c (-2) * (xUv .a p q xMom + xD true q p xMom)
  | true, false => c (-2) * (xUv .b p q xMom + xD false p q xMom)
  | false, false => c 2 * xUv .ab p q xMom - xUv .one p q (xMomC (v 6 + v 7)) +
      xUv .a p q (xMomC (v 7)) + xUv .b p q (xMomC (v 6)) - xUv .ab p q (xMomC (c 0)) +
      xD false p q (xMomC (v 6)) + xD true q p (xMomC (v 7))

/-! ### Polynomials and atoms -/

/-- The variable `αᵢ`. -/
def al (i : ℕ) : ThmR.Poly := [((List.range 6).map fun j => if j = i then 1 else 0, 1)]

/-- `α₁ + α₄` or `α₂ + α₅`, or `1`. -/
def pB (s : Bool) (i : ℕ) : ThmR.Poly :=
  if s then al i ++ al (i + 3) else [(List.replicate 6 0, 1)]

/-- The numerator of `b` over `pB s 1 * pB t 2`. -/
def pb (s t : Bool) : ThmR.Poly := pmul (pmul (pB s 1) (pB t 2)) (al 3) ++
  (if s then pmul (pmul (al 1) (al 4)) (pB t 2) else []) ++
  if t then pmul (pmul (al 2) (al 5)) (pB s 1) else []

/-- The pairs `(s, t)`. -/
def bts : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

/-- For each pair: `U`, the numerator of `α₀ + b`, and the exponent; then the exponents of the
blocks. -/
def polys : List ThmR.Poly := (bts.flatMap fun b =>
    let P := pmul (pB b.1 1) (pB b.2 2)
    let V := pmul P (al 0) ++ pb b.1 b.2
    [pmul (pmul (pB (!b.1) 1) (pB (!b.2) 2)) V, V, pmul (pb b.1 b.2) (pb b.1 b.2), pmul P V]) ++
  [pB true 1, pB true 2, pmul (al 4) (al 4), pmul (al 5) (al 5), al 1, al 2, pB false 0]

/-- `w₁, x₁, w₂, x₂, δ₁, δ₂`, then `r` and `y` for each pair, and `α₃² / (α₀ + α₃)`. -/
def atoms : List (ThmR.Poly × ℕ) :=
  [(pB false 0, 16), (al 4, 16), (pB false 0, 17), (al 5, 17), (pmul (al 1) (al 4), 16),
    (pmul (al 2) (al 5), 17)] ++ (bts.zipIdx.flatMap fun b =>
    [(pmul (pB b.1.1 1) (pB b.1.2 2), 4 * b.2 + 1), (pb b.1.1 b.1.2, 4 * b.2 + 1)]) ++
  [(pmul (al 3) (al 3), 1)]

/-- The nine terms: the pair, and which blocks are on shell. -/
def kinds : List (ℕ × Bool × Bool) := [(3, true, true), (1, true, true), (1, true, false),
  (2, true, true), (2, false, true), (0, true, true), (0, true, false), (0, false, true),
  (0, false, false)]

/-- The certificate data, as computed. -/
def dataD : Data := ⟨polys.map col, atoms.map fun a => (col a.1, a.2), [1, 1, 1, 4, 2, 2],
  kinds.map fun k => ⟨4 * k.1, [(4 * k.1 + 2, 4 * k.1 + 3), if k.2.1 then (18, 16) else (20, 22),
    if k.2.2 then (19, 17) else (21, 22)], (xNum (bts.getD k.1 default).1
      (bts.getD k.1 default).2 k.2.1 k.2.2).toNum [(0, 2), (1, 1), (2, 2), (3, 1),
        (6 + 2 * k.1, 2), (7 + 2 * k.1, 1), (4, 1), (5, 1)] 1⟩⟩

/-! ### Packed certificate -/

/-- The rays, 239 digits per number. -/
def rays : List ℕ := List.map num [
  "VaaWWLB4vGn?=/4LUY[mu80#BqBN+]4-_6K3_T]+x%o@EpI'19s'J)21QRG27^Jv'6h-5T_wT-w)$Bm80I-tEw(Wr'%#]GH",
  "eME;tU&O)J:%I?>D$B/lg#^2)H8.tQ8wg-GC8bh#3FYm`{Uj9[@HZFV^EpVY~AY<^w<9tbu%UsH&]KtD&Ai#h:6:|oEyH8X",
  ";arNWbNzlbH<1"]

/-- The forms of the tree, 195 digits per number. -/
def forms : List ℕ := List.map num [
  "8UHt]sj=0uoAO>ZFN}5f.~F=L2I^1i'(}S<>%6]3jsl?_.xUG+0sg>5j?w5J}xk9K[-dQ`lja{zy;k+7i<C<fPaO~G,5R-M",
  "K8xL3Hon'(`5e<yl_Q$D@]<BWiw3':4u&O_'Zacgd|uN9P$V8y%m9'rNx9P9]R{)$x85GV%gt@laL_9uN.E?5+eI6K=$:^h",
  "MI/F_Zs4&o$&q8@edh8)p5{iT~yq_$.>NLIp^xH<%B]T(T(nN58B&m5_m7F*wwE#d#2e*r|-g=/3AbD#nR-S@1giKqS177f",
  "VWHs{/gJ16Z[z6lxL0#&|1.beP`&gpV&Hs^M'dIG<6u[jt'-wH$7yL]_w+>wt(084[}pr9Un5b&Vc~95Bu[Z+#7=y+Q1rm|",
  "NA2(6GhYa}%i|qXE^b/7oM[IxMGU-ok%2Wn{MES2FNP7wm=.t_pvH@MF==5KXw4yLV;l4y2AxO5J]m<2Wfb<{zn4~W8=Jv1",
  "6@e$Q@#(VaTFoJU7qY0s,H2*]^H*uFd:6|+ZHbsB#COx`<bf)afR,1,1d??GG11wyZS47I:j_;9*rB{rRYifD+_-0G?@&rf",
  "LNWU}9vnw1pWYtRi/#fb8J-%vggm`o$q,i<V#9Q9si7cUjx0/2wv$]e^.K8E>)m^>uh6V?<)E?=n)rO-4Vl~o)UuPJF?d]M",
  "$pUjGrqAL3_VA?@AXz2%Y?a6b9D[@ULV?|Sxx^G`5SmHHik-je/+Dy)yRc}a{<6l$$Vlo_~bXy-#%ngn:{0$vJI"]

/-- The shape of the tree, 618 digits per number. -/
def shape : List ℕ := List.map num [
  "R/8v?I:K]v7ZP<&c&8bee|SX]iTb<GGV2CJ=)Muu;I:A^wP|}7YvP%?eBCyrdw`u3>gl]sz'FybCn-rvq|yR`9*p[g(WWrG",
  "M;9@GBtT=E#([<j(jfu8a7hbIWWmi``=ST`qh<;a/e2gwo:P%y`mV3%RG8Z'^Jh9/n7nMev|YrKm{QG/&Ng#kW'Od_n%_F6",
  ".vY>epEPt.=in1'5?5N6G-o=R3_ZAz#DxEi[H*4h_wB-J3kEp0p@56nwXUy-ftWMWgW'<$KST4`kROK&m6L{f-vs{Sc<t8A",
  "HQ$q05#8+{urxJyCIL~XBs1bYm_ph4jvpr3db1j},4ppzks30@gy0;et>PzMoQR?5_iNh>si&():5HO?F,L(?x<~SBtrmI>",
  "b&xulg_$I-)d]]3@WT_=iREXm~.2b$.jN1;oiovVM6p'ZWY9w+f~}`q:1[6S#nwB3BW.Zy't^@gg#m|LY#}$%]%vZQ_QEva",
  "9rr+,Z1_+2HT+FSt@O@%17C1Yz_ZcM?>,<w~f5[ppc.#7_B.*&Svu^=ypo#*Y(D><IH38HF{]q=~_Vwmqn6L`2HHl4oS-TX",
  "A<n;JJ,>4tmA)S8o`TO/MHc{-97(-#N+W(`'e#Nl:8HCJ5+nn;1XRMX$duwN'`l$,oEsOiY,2+ddDu6|7f~^pbqigvNN(=V",
  ":S0$p6:u'w/9Hn,VgPE:_JsjEq8FW4m+iXOHlV/5{gv$NP<ebW;a)iZJ*i]-]&_GtCg?DgQN#VYVcO.fs)~q@&v5v{%oIBI",
  "a.Uek)r2uPt6[UZJbSmp>d3p{^BoGLAg%VBFO/LjXEt|aXqwv.1,'8~;S5?-uR{nis<JZ3iSt2'I>2T]X6[O2RAwEr3Or=h",
  "$V:$fZ8tgQf<$bz+[2"]

/-- The numbers of the forms, 77 digits per number. -/
def idx : List ℕ := List.map num [
  "QIl[tKmdn(s+o*dilp.lKKSAAa/p[76zUv42qFdgZ|j5}l#x9QEFT[>1@w`^{c46#EmC=bAj#%5ZLKQ$wc8*g-wMr@.7t<",
  "(2[6NeJMWhlCv5UFU~%WAd[XboF}o~J@t@{ycZV'Bf&PjN(_i:<JOXi)5:=Y&4f'8g8o*4xrx-|K}(pGH3_*gh2(:tnVn4'",
  "?;-+Tq0X4XJSEgEZwI3fW{vwRfMZX$/}(pD}A@T8C`oenjB8+|0DhjQZrf.WrkjazE}UGp9yYo4k+,v/h=)UK.jfW(.jC>",
  "'CJN/AI^aOt@|GPd88`H{COx#Qtje5lzP+ix.Oy&9bW@j|`(I:4T{pZ99X'#(XWN>bynX[DjB.n+OH^8F0}?x@v/aHMT5M>",
  "HAIC8=N]lXHc$vpNnxvc2/mD~$J=L<dn7AJ,F#J_u=5XD{/xVY$y.&V12KtdX+'c~]S^3EOLmh[D,=*On9D2%d<.P-{8{1",
  "6${<PzX>r_9R<e1-[X2q]c']I/v2i.+WC7/ItmjPDLlR>)OJ9S9eSRDdW_#kV`KPkMBv29an`JKx%YB5_J&&pUL)kM'jJ_",
  "5fuFNpVt@TX8(}j[*|7DX]uVk3kFb0JM-dJT>Is|+Qy5BW|%0Wpv%#xutWyl=pCm1X:U[REn`4^{WjUoU=MmMS1I8Go`~?",
  "+P}.CQ_yh|woWR$)kyB&<-[@Yp?k56wAyV{kXJ?x$=[uw|*;OC*%?%:`vJW`[tmlk2vf]:@_&NVI'4T~9@XyT|nlK5ce17g",
  "$RXvGX#|U#OM`d5BX;%#'0zRjCX<tl`JdzQrE{mNeNuWv>8W7$}@G$N@,V_Gp{x:k0m3Lwibq;9Rx;]MfcUk7%4T~|WtM.g",
  "$-D~^`pU@aTI=22d4jnDz4OGGZ8sw>y(&Pe[3L0qv8Hdzub>;ltCiRy>elx'[X;Xau(sSa.$>]8%4rXKXy'*E^CX^15N'Dd",
  ")WQ,A*j=_i4DCb@{E7$H=woxheOkz?]4aL-)g&6A<',`&E(DZc#iYPgHD<LuBg=GqPu]U?IuI9DhD/}Z8*d,dn@mT_H{(+P",
  "mysS7fLC(;ju[#t5|5vWPQmmNo3cW->T:Sz(m}7Dch,Rt3QORHHbG|qRIw9}W>in6h<dw%]'v]`q)7-SoL_GYq+nj{XwMm",
  "$S(?'T||FW=cPg(.gi`ZaXx-4T/wbMHM-27E8`8)d(xO(ScM}oCcX9GIdGv)#yiI>o/d:J}I#SiMXlCS*'XZ+M2ttb{StvU",
  "/~>Ijf'^:[dGX0s]=]'Z6st6JzA<G/r;$cvTrL2gRl+1jC_I3MOAb=Y(g2`~8#=p_*YF0z3Jd%He<VKFlMoO0SmRz4p,Q*C",
  "$I0d?(JD=iLfK:e&7?-RwAkO?0o{r^6ih4sNxVsp?{VVz_:3l@?Mf^5c8@Qtw5(M0b^#>;8AJ<&Iz4Cai<R&}^WDbwC3Rjy",
  "dc*xNQlyYmN*@(iurfw>cdApuY>iO%fBehme.Vr8Jj0Fy6IJ0Hqa6v,%(K.zg0wUY|&16;s&?gv+k`IR[`(y'k]GgZM`GI",
  "(7ExSbz3/S>sEv`b%,/B4O>?a:[$SV<Hy/A,r'/T%Em=g&r?~L($.WXH>&<WnR#lF^^xr(g=+ntdZMgH[{&_,77M`^GpIO<",
  ".8E3.Q}f@NxYv++mQFBA}47++.hBZ`x>t{GV$RoLWJbdTB#h^l6'IEK4Qipbyz@lAEU`w70$dtbi`&q0]Zh%]LVGO,0;OxZ",
  "5nbY*/71~9D0;xf<,_8z[>_F{^cNLNO,f4gedQhi`60n:t#[^$<D}@E{T2tDh(ILI.M]qY2sTvPM{$fm_lq:>L|~.y+~E&F",
  "(8I1rT+TXmo?3j4$MrT7#tPp3;~[rcy:Tt|'BE'6IM`C^~Ea;-OQ3Id?Obt2^Jn^t]G}jt$FZ_^a{L`|-57+]cC@]PeM+71",
  "1|ngWGSD`rz;{#fm/L#p>%CyVA5];>Qe`4;Xs_#k5M:{5`AB()pdFK0k%43I;0KB_n%c>vNkai:QN_.6RWI,Xy5vE~:V=r^",
  ".4#|wWQi43IbE2nD+.$=p[5kz}?:q[SLmEpp{AKDj/?]@</vrU;CV:Xcv_tSQ@Z]oT(IWnnNMZ'jC@G0r.3$v`%0uR4GIPv",
  ".}UZoy5u0ph5a-yZK.m_'bw=sZehU~LWf)1{L@0&h_3_2Qol5^jiihb=4~PerZ~>QoyrCqUegd~qe#X+n5hjN%ryU>=g(-p",
  "%.b|Cp49Geq`7tp6)/9$NXvlKjf133oa_Da<qv6-ID'jC]gvZWv5o><9r]'<a6ce$R(D?O&6uiD.Jr^f5>:b:BiY7`;;jWA",
  ")kK>$c8q9Ft23D3^2J`,GgN,:F7ae+_;6oVG/GTzpRR_WQJJda;g_LxYEtMpC)ZI9i<amZ)ARAVHK``0*<|lS+j7_2f84RG",
  "ZBG1)D#)Ze)xK?7I=Sh#:x,Xr-M8~]XqscpW7fh5w_P)y;0q4Qv564g<m?4{dfXf}tB'VNV5~=WF%y'tBG.y$V_x{=a:uu",
  "3Br2|~E?#QAVAVMUMM+?c_Yt`9^_H_F;iq.P(2JV;x4yXVCnqFJ8YyI)zM$mGj6zx~)O[#.:(=RVzGO6/)N0h}NKm5~tw}}",
  "$x.q5#8KwSBQKd;>eQfg58e]hYicY%*KdvnE1%|-Dh#*kuk7*HFAk|=:RS]P,N:fbCX3/G}zV%Em}.&&g3d?$v69831Y#(F",
  "4x.3T]$?GE9v%1;bD9J[>+kN#A8ERgIWz$GO2X[gRnf]t*3C>C%XG@b2>ED*M#%+.@'AJ~~Mi}OU;W+.<kn>#RIReu^2&Kb",
  ")m%A#?b4I,j?`Z*CD7BPs5_4Cj:+=O5nyQ0l%KCHk`)^|{v-e=Lw$R95hoVQS&)fR(T|a:Ge%;]&1)Lx}jfG#cIwQSwHQE<",
  "wSnzeWYcDn&q~WN~hFE:b;IIk0($d/qf$y4{/:m`8o9B#93sk,Fp#mS)k>j=%&8hIPIKjC*_tt6K*/7E9#Ra#3>x+mrLoY",
  "$ILn_o@kWl%p{Cx,4O;c*n+`~p?0oGHCw])wp&^1dpkB:z.(,|3*`*@U2ySqspprd^,P;P:mM~I|jeWVgeS7.kry(ib7<mk",
  "$]b}CHCcrX}}HZ|w<,yUK073|(`ekj><ooyrI4F0[7Z*L##t*z%v>|L}{QD*50yHC9>^<GR&)PKFDiHCc+p2suZMg%%(q82",
  "%y1%8H$#m2r]D3l2A.|,xP{Xf|=ly7Lv`F$&+7b((63C8=FRues#hftrk#jM`9}V.Jhu;%E398kh~>rfef>0</aPSU|C0vf",
  "+[:eUl439z(ef6)BbxhkkoVE9{h:]gR93*Yi#nv8#HB5WpL3L/=8Az+fL@fcf:J8}RCmU~(W}>2h'0FcgvD(}c<Nxj]KPy[",
  ":/].>_$;+B$Z{]MnK^Eb.|]Fa?^^f4),KT`U5HTV<Xl/Ax*IAN$L$%ALk>TW>rqpc^I/pZ-XGKJY{TKW++48vgZ*5Ix8<'X",
  "%8I{OWk;9onv>.'P0l+~g@>@YWP$iEDc0OT4IpC~Y($O3^fxMH#nHj~BK=Qi:ha5yp&/g`K^3%}G{[iVO$"]

/-- The exceptional simplices, 96 digits per number. -/
def exc : List ℕ := List.map num [
  "-L-hDd=(<ob>LBx3K~JsX$Z.qE)3^hOQ?J3Y0lvwlSv%'z7a4Om,#-EFjEebe<dI#.N4MSE_7^Rec:d6Af5u'pD9<H_Y[1D",
  "-dgnMd^j*?xtz@h9~fq',INw_e=P5F8l>W{Q_',}V:g4C$=XT0<{-xQ?W-1=mumi)w7N+n$oocfxMv1JPv{OOiE3*7JDq6P",
  "-=N$ESt+o2gqM>fDV9LjHv9<o,ij.`1h:+Z[4]tiAw.%muwLt^(?:nh5dN3YcWnG|*_0WV{->1?l8h>Q/4%A#r+g]jx/]g#",
  "-#['0@F=ALj*ZR>,s>ws|i26&^~foTgW?~?%T3+z%@fXc@/T&C]dkkV6kQUr2wcia0``,Ur+.8v(1j(rcZ`YE^i2XZ|dZXW",
  "-qtYv.hFjWK1|b$:.$jgIrE`p+zp4<q`}se::0:@un0.L<$'dXEm5kxiQ*@H3>~;b?TOHX@UalVo4^RZonjVvy@*~XfK#hI",
  "-%:|s]q^HSjt5sWi&Vn+8%n1ie0Gp2TtkDy-hAf)GA|`kqP}p=rjZDEZ,t1_z?x9f8&zq+}l?cbgMd4iot2|cVKELZr9Kxf",
  ".0AnT}3b><qy:*mAxJzA|a*7s*NwQ5h4@r4/&]EoD0Jzukxo[xy&yp{bS(o`a<r`;ni$I4xUWV5.ay{AW1MTJBFNL^0.TN#",
  ",rvl~zof_Xb^^TWugkv(or|k+u[D&<-#Bp4[x~<vnMDRvz05EL{)]Mo$iy6DDI.JK;1&8k/?TrKf^LzE]$VI59_1.';Z*S0",
  ".rU&w|BK{.I[xNHU2dE,Mluh5zQ7o$MZ}Y7?WW4bBAG,u=7Jo0]4-ZX2,j}_^:*XmGQp[s%7a-4utq^oUvxBBspY#x#sT|z",
  ",Y,CSZv;NdIj/Gg`t}6EC5HHHwze-xvCCi6)-lmBa3Q)_Tx$~M8yhIEBm9&Hd)#USs[}o4U5u@r:Ud[>Y/zi(7)q^59a$`5",
  "-fE];BoC/J]FbZCVlV^M*k04grKBK.RqrCD`{pksnXq#g'aMAd'zbV,'BdG`&%1hfOJ}5D8&h?[K|oXmsBF2-0h]hx4*2g#",
  ",qU)jQBVn7zl-2rnkR{j*s.uh)G|XH^e<G+P/NNm^Y.X2l3ybp64[E#a]4h;uc=`YUDRn~/#>lZDM/a0|Si'CLh+p(6Ugu#",
  "9~uHI}#X^HMI,K+9rn5NT1>KST/w31Q6I7?$t&|PjCG#6F9f%F`UZJwNL@Q$HXodS'<ZM6Bih|[ipMcr9;0"]


/-- The classes of the terms on the rays. -/
def classes : List ℕ := List.map num [
  "&o7%@M}Ll|HByW7YZ+hF-#.gm1l@&#Sufj;b/Q.&6JGnvxyW'+E2zcN$kah):)X>,:@l3z(&@",
  "(&}}Et<d(t]|~e-Qc*6.h,kan:,NwQ30j~)r%0#`R,s&h&5IEG][~[M@F0S1.0/>^;v0^d_Vf(B:,C=d<N1#",
  ":Rs}yI3N+ww5lO8F68k[#oKI+zx7,L7u'jhrJA^sPF=)3M)kFe]_5o5,F/Z]&VpEdBkB?A$arqFNr^$|#=#PFCW`8`S%w91",
  "IMNrnPk:<*&WRs##&P#}CO{rbD-GQNguD',p2cA4,KDXnuxvNYc%AF:~bsE}xCF7_'~ebBoNF=S?,AnbS|U.c[MHpqu.k''",
  ".HVNgE0lX(,"]

/-! ### The certificate, as computed -/

/-- The rays. -/
def vsD : List (List ℤ) := (rows 6 85 (unpack 6 239 rays)).map (·.map fun x => (x : ℤ) - 4)

/-- The rays with their tables. -/
def raysD : List Ray := List.zipWith (fun v l => mkRay dataD v ((List.range 9).filterMap fun k =>
  let c := (List.range 9).filter fun i => l.getD i 0 == k + 1
  if c.isEmpty then none else some c)) vsD (rows 9 85 (unpack 10 186 classes))

/-- The tree. -/
def treeD : Tree := ((build vsD ((rows 6 257 (unpack 9 195 forms)).map (·.map fun x => (x : ℤ) - 4))
  [] (List.range 85) 40 (unpack 2 618 shape) (unpack 257 77 idx)
  (rows 6 206 (unpack 85 96 exc))).map (·.1)).getD (.leaf 0 [] 0 [])

/-- Part `k` of the tree: its path, the subtree and the cones of its leaves. -/
def cutD (k : ℕ) : List (List ℤ) × Tree × List Cone :=
  let p := (treeD.parts 550 []).getD k ([], .leaf 0 [] 0 [])
  (p.1, p.2.numb 0, p.2.sxs.map (mkCone dataD raysD))

/-- The first-order coefficients on the ray 28, the only one with terms of order `-1`. -/
def fstD : Fst :=
  let m (l : List ℕ) : List ℕ := (List.range (l.foldl max 0 + 1)).map fun i => l.count i
  let yy : ThmR.Poly := [(m [7, 7], -1)]
  let ry : ThmR.Poly := [(m [6, 7], -1)]
  let a : ThmR.Poly := [(m [4, 6], 1)]
  let b : ThmR.Poly := [(m [5, 6], 1)]
  ⟨[[], [], [], [], [], [], ry, yy, ry, a ++ yy, ry, b ++ yy, ry, a ++ b ++ yy, [(m [14, 7], -1)]],
    List.replicate 9 [(m [7], 1)], [(1, 1), (1, 0), (1, 0), (0, 1), (0, 1), (0, 0), (0, 0), (0, 0),
      (0, 0)].map fun p => [(m [14, 7], -1) :: (List.replicate p.1 (m [4, 7], 2) ++
        List.replicate p.2 (m [5, 7], 2)), [], []]⟩

end QED.ThreeLoopE.SetEF3h.R
