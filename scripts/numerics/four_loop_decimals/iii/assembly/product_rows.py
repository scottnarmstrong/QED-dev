"""ProductRows.lean: fifteen products of integrals as rows. After counterterms/certificates.py, counterterms/products.py and factors.py."""
import sys,re,pickle
from place import *
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'counterterms'))
from generate import *
import certificates as A_
STORE=paths.WORK/'assembly'
PR=[((0,(0,1)),(0,(0,0,1,0,1))),((1,(1,0)),(0,(0,0,1,0,1))),((1,(1,1)),(0,(0,0,1,0,1))),((0,(0,1)),(0,(0,0,1,1,1))),((0,(0,1)),(0,(1,1,0,1,0))),((1,(1,0)),(0,(0,0,1,1,1))),((1,(1,1)),(0,(0,0,1,1,1))),((1,(1,0)),(0,(1,1,0,1,0))),((1,(1,1)),(0,(1,1,0,1,0)))]+[((0,(0,1)),(1,tuple(map(int,x)))) for x in ('10011','10111','11010','11020','12010','21010')]
REP=[27504637542,27504633447,27504637543,27505686118,27504572278,27774051943,27774056039,27504568183,27504572279,27505682023,27505686119,27504633463,27504698999,508525241976,27504633464]
L14=[1745525249638,1745525237353,1745525245543,1745475770230,1745475757945,1745475766135,1745493726822,1745493714537,1745493722727,1814213072518,1814196295558,1814196295574,1814197344134,1814213138038]
unpack=lambda q:(q//16**9,tuple((q>>4*i&15)-6 for i in range(9)))
glue=lambda a,b:(a[0],b[0],b[1],a[1],b[2],b[3],b[4],0,0)
norm=lambda p:{tuple(map(int,m)):int(c) for m,c in p.items()}
def mulp(a,b):
    o={}
    for (i,j),x in a.items():
        for (k,l),y in b.items(): o[i+k,j+l]=o.get((i+k,j+l),0)+x*y
    return {m:c for m,c in o.items() if c}
def main():
    X2=pickle.load(open(STORE/'factors.pkl','rb')); O.update(X2)
    # the massless one-loop label in the sector with a massive photon line (power 0)
    M1=Model(ONE); k=pkey(M1,P1x_:=[(1,(3,0)),(1,(1,2)),(1,(0,3)),(0,(0,3))]); rl=relations(M1,(1,),4,2,()); rl.sort(key=lambda r:(max(map(k,r[1])),len(r[1]))); E=Elim(M1,rl,k); t={(1,(0,1)):{(0,0):1}}; O['M1J01']=A_.pack(M1,E,t,E.cert(t),'one',kind='L'); print(O['M1J01'])
    # names of the relations in Lean
    mv=open(paths.SRC/'CtRed/Moves.lean').read(); mv=re.sub(r'\s+',' ',mv)
    for m in re.finditer(r'def (m[ot]\d+) : (\w+)\.Mov := ⟨⟨(\d+), (\d+), (\d+), ',mv): USED['one' if m[2]=='probOne' else 'two']['mov',(int(m[3]),int(m[4]),int(m[5]))]=m[1]
    zl={}
    for m in re.finditer(r'def (z[ot]\d+) : (\w+)\.Zer := ⟨⟨(\d+), (\d+), (\[.*?\]), (\[.*?\]), (\[.*?\]), (-?\d+), (.*?)⟩, by decide',mv): zl[m[2],re.sub(' ','',','.join(m.groups()[2:]))]=m[1]
    rt=re.findall(r'def (r[ot]\d+) : (\w+)\.Route := ⟨⟨(\d+), (\d+), (.*?)⟩, by decide',mv); print(len(zl),rt[:2],len(rt))
    rl_={re.sub(' ','',f'{r[1]}|{r[2]},{r[3]},{r[4]}'):r[0] for r in rt}
    M=MOD['two']
    for k in (0,3):
        for k2 in (0,3):
            for ri,((es,src,A,B,pul),I) in enumerate(routes(M,k,k2)):
                e=li(f'.kept {x[1]}' if x[0]=='k' else f'.lin {linS(x[1])}' for x in es); z=re.sub(' ','',f'probTwo|{k},{k2},{e},{li(src)},{li(map(li,A))},{li(map(li,B))},{li(f"({li(u)}, {li(u)})" for u in pul)}')
                if z in rl_: USED['two']['sym',(k,k2,ri)]=rl_[z]
    known={P:dict(USED[P]) for P in USED}
    class Num(dict): pass
    names=['M1J01','N1J01','M1J10','M1J11','L0_00101','L0_00111']; new=[]
    # steps with zero sets named by content
    def fixz(P,a):
        M=MOD[P]; k,i,J,rest,w,D,C=zero(M,*a); s=re.sub(' ','',f'{k},{i},{li(J)},{li(rest)},{li(w)},{D},{li(map(li,C))}'); return zl.get((PROB[P],s)),(k,i,J,rest,w,D,C)
    for n in names:
        c=O[n]; P=c['P']; M=MOD[P]; ls=set(c['target'])|set(c['v'])
        for tag,x in c['mult']:
            if tag[0]=='ibp':
                _,k,e,i,j=tag; ls|=set((k,l) for l in M.ibp(k,e,i,j))
            else: print('SYM',n,tag)
        for k,e in ls:
            if iszero(M,k,e):
                a=(k,tuple(i for i in range(M.S[k][0]) if e[i]>0)); nm,_=fixz(P,a)
                if nm: USED[P]['zer',a]=nm
    def nx(P,t):
        b={'mov':'m','sym':'r','zer':'z'}[t]+P[0]; return b
    pre={P:set(USED[P]) for P in USED}
    defs=[]
    for n in names: defs.append(cert_items(n))
    mvs=[]
    for P in ('one','two'):
        M=MOD[P]
        for (t,a),nm in list(USED[P].items()):
            if (t,a) in pre[P]: continue
            nn=f'pr{nm[:2].upper()}{len(mvs)}'; print('new move',t,a,nm,nn); ren.append((nm,nn))
            if t=='mov': mvs.append('/-- A relation by integration by parts. -/\n'+wrap(f'def {nn} : {PROB[P]}.Mov := ⟨⟨{a[0]}, {a[1]}, {a[2]}, {li(map(linS,M.mov(*a)))}⟩, by~decide~+kernel⟩'))
            elif t=='zer':
                k,i,J,rest,w,D,C=zero(M,*a); mvs.append('/-- A set of vanishing labels. -/\n'+wrap(f'def {nn} : {PROB[P]}.Zer := ⟨⟨{k}, {i}, {li(J)}, {li(rest)}, {li(w)}, {D}, {li(map(li,C))}⟩, by~decide~+kernel⟩'))
            else: raise Exception(('route',a))
    its=list(mvs)
    for a,b,c in defs:
        for y in a+b+[c]:
            for o,nn in ren: y=re.sub(rf'\b{o}\b(?= \[)',nn,y)
            its.append(docs('x',y))
    # labels lists
    YN={}
    def ylab(n):
        if n in YN: return
        YN[n]=1; its.append('/-- A reduced combination, as labels. -/\n'+wrap(f'def y{n} : LabList := '+li(f'({polS(p)}, {li(m[1])})' for m,p in sorted(O[n]['v'].items(),key=lambda x:key(*x[0])))))
        c=O[n]; P=c['P']; (l,_),=c['target'].items(); good='goodOne' if P=='one' else 'goodTwo'; N=2 if P=='one' else 5
        its.append(wrap(f'theorem val{n} {{d t : ℝ}} (h : Gen d t) : facs (d : ℂ) (t : ℂ) q{n} * LabList.val {PROB[P]} d t {l[0]} [(fc 1, {li(l[1])})] = LabList.val {PROB[P]} d t {l[0]} y{n} := red_val ({good} h) chk{n} (K := {N}) rfl (by~decide) (by~decide~+kernel) (by~decide~+kernel)'))
    pm={}; rows=[]; neg={(0,0):-1}
    LB=[unpack(q) for q in L14]
    def perm(a,c):
        if (a,c) in pm: return pm[a,c]
        nm='prE%d_%s'%(a[0],''.join(map(str,a[1]))); its.append(wrap(f'theorem {nm} {{d t : ℝ}} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC {key(*a)} {key(*c)}) = 0 := eqC_zero (goodProb h) {permS(M3,a,c)} (by~decide~+kernel) (by~decide) (by~decide~+kernel)')); pm[a,c]=nm; return nm
    def canon(l):
        if l in LB: return l
        for c in LB:
            if sorted(x for x in l[1] if x)!=sorted(x for x in c[1] if x): continue
            try: permS(M3,l,c); return c
            except Exception as e: pass
        raise Exception(('no canonical label',l))
    for i,((a,b),rp) in enumerate(zip(PR,REP)):
        sec=25 if b[0]==0 else 26; k1=1 if sec==25 else 0
        n1={(1,(0,1)):'M1J01',(0,(0,1)):'N1J01',(1,(1,0)):'M1J10',(1,(1,1)):'M1J11'}[k1,a[1]]; ylab(n1)
        if b==(0,(1,1,0,1,0)): n2=None; y2=[(b,{(0,0):1})]; q2=one_; Y2='[(fc 1, [1, 1, 0, 1, 0])]'; Q2='[]'; V2='(n₂ := [1, 1, 0, 1, 0]) (one_mul _)'
        else: n2='L%d_%s'%(b[0],''.join(map(str,b[1]))); ylab(n2); y2=list(sorted(O[n2]['v'].items(),key=lambda x:key(*x[0]))); q2=pol(O[n2]['q']); Y2='y'+n2; Q2='q'+n2; V2=f'(val{n2} h)'
        E=[((sec,glue(u[1],v[1])),mulp(norm(p),norm(q))) for u,p in sorted(O[n1]['v'].items(),key=lambda x:key(*x[0])) for v,q in y2]
        q0=pol(O[n1]['q'])*q2; g=q0; out={}; du={}
        for l,p in E:
            c=canon(l); out[c]=out.get(c,one_*0)+pol(p)
            if c!=l: du[l,c]=du.get((l,c),one_*0)+pol(p)
        out={c:x for c,x in out.items() if x}
        for x in out.values(): g=g.gcd(x)
        if int(g.factor()[0])<0: g=-g
        if int(dv(q0,g).factor()[0])<0: g=-g
        R2=sorted(((c,norm(dv(x,g).to_dict())) for c,x in out.items()),key=lambda x:key(*x[0])); qr=facnames(dv(q0,g)); kk=facnames(g)
        em=Emu(); em.comb([{(0,0):1}],E); em.comb([neg]+facVal(*kk),R2); Z=[]; hz='List.forall_mem_nil _'; hl=[]
        for (l,c),x in sorted(du.items()):
            nm=perm(l,c); y=(-x).to_dict(); yn=f'prX{i}_{"".join(map(str,l[1]))}'; its.append('/-- The coefficient of an equality of two labels. -/\n'+wrap(f'def {yn} : PolyXY := {polS(y)}')); Z.append(f'([{yn}], eqC {key(*l)} {key(*c)})'); hl.append(nm); em.comb([y],[(l,UNIT),(c,neg)])
        for nm in reversed(hl): hz=f'List.forall_mem_cons.2 ⟨{nm} h, {hz}⟩'
        g0=glue(a[1],b[1]); r=unpack(rp); nr=perm(r,(sec,g0)); s=f'{r[0]}_{"".join(map(str,r[1]))}'
        its.append('/-- The denominator of a product, as a list of factors. -/\n'+wrap(f'def prD{s} : List PolyXY := {facS(*qr)}'))
        its.append('/-- A product by the fourteen labels. -/\n'+wrap(f'def prR{s} : CombL := {polyk(R2)}'))
        its.append('/-- The equalities used for a product, with their factors. -/\n'+wrap(f'def prZ{s} : List (List PolyXY × List (List PolyXY × CombL)) := {li(Z)}'))
        its.append('/-- The labels of a check, as a tree. -/\n'+wrap(f'def prT{s} : T := {treeS([key(*l) for l in em.n])}'))
        its.append(wrap(f'theorem prC{s} : checkI {em.W()} {em.D} prT{s} (([], keys {sec} (prodLabs pat25 y{n1} {Y2})) :: (fc (-1) :: {facS(*kk)}, prR{s}) :: flatC prZ{s}) = true := by~decide~+kernel'))
        its.append(f'/-- **A product of integrals**, the label `{"".join(map(str,r[1]))}` of the sector {r[0]}. -/\n'+wrap(f"theorem product{s} {{d t : ℝ}} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD{s} * prob.value d t {rp} = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR{s} := reduce_sound (Z := prZ{s}) h prC{s} (q := q{n1} ++ {Q2}) (W' := 100) (D' := {facdeg(q0)+2}) (by~rw~[product{sec}~h~(val{n1}~h)~{(V2.replace(' ','~') if n2 else V2)} (κ'~:=~{key(sec,g0)}) (by~decide~+kernel) (by~decide~+kernel) ({nr}~h)]; simp~[evL_fc]) ({hz}) (by~decide~+kernel) (by~isFacs)"))
        rows.append((rp,s)); print(i,r,sec,g0,'den',qr,'K',kk,'labels',[(l[0],''.join(map(str,l[1]))) for l,_ in R2],'terms',sum(len(p) for _,p in R2))
    its.append('/-- **The rows of the products of integrals**: fifteen labels by the fourteen labels of the\nsectors 25 and 26. The relations are exact, so that the order can be any number. -/\n'+wrap('noncomputable def productRows (w : ℤ) : List Row := '+li(f'.ofLabel {q} (polyComb 1 prD{s} prR{s}) w' for q,s in rows)))
    pf='List.forall_mem_nil _'
    for q,s in reversed(rows): pf=f'List.forall_mem_cons.2 ⟨holds_red product{s} (by~unfold~prD{s};~isFacs) w, {pf}⟩'
    its.append(wrap(f'theorem productRows_holds (w : ℤ) : ∀ r ∈ productRows w, r.Holds prob badSet := {pf}'))
    H=r'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyBad
public import QED.FourLoop.SetThree.Num.AssemblyParts
public import QED.FourLoop.SetThree.Num.CtRed.Limit

/-!
# The products of integrals

Fifteen labels of the bare families are products of an integral of one loop and an integral of two
loops: the tadpole of the electron or of the photon, or the massive bubble without external
momentum, times a massless or a massive integral of two loops. Each one is a combination of the
fourteen labels of the sectors 25 and 26 which occur in the counterterms, exactly in `d` and `T`.
`productRows` is the list of these rows in the form for the assembly, `productRows_holds` the
proof.

The reductions of the factors are certificates for relations by integration by parts, checked by
the kernel (`red_val`); the product of two reduced factors is `product25` and `product26`.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

open CtRed

/-! ### General statements -/

/-- The certificate of a label as an equation between values of labels. -/
theorem red_val {P : Prob} {d t : ℝ} (hP : P.Good d t) {W D : ℕ} {S : T} {κ : ℕ}
    {q : List PolyXY} {V : CombL} {l : List (Stp P)}
    (hc : checkC W D S [(q, [(κ, fc 1)]), ([fc (-1)], V)] l = true) {k K : ℕ}
    (hK : (P.sec k).N + (P.sec k).M = K) (h9 : K ≤ 9) {n : List ℤ} {y : LabList}
    (hy : (decide (V = keys k y) && labOk K y) = true)
    (hn : (decide (packLab k n = κ) && labOk K [(fc 1, n)]) = true) :
    facs (d : ℂ) (t : ℂ) q * LabList.val P d t k [(fc 1, n)] = LabList.val P d t k y := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hn
  have h1 := checkC_sound hP hc
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, facs_nil, evL_fc, add_zero] at h1
  push_cast at h1
  rw [val_keys hK h9 hn.2, val_keys hK h9 hy.2, ← hy.1]
  simp only [keys, List.map_cons, List.map_nil, cmb_cons, cmb_nil, evL_fc, hn.1]
  push_cast
  linear_combination h1

/-- Two labels with vanishing difference have the same value. -/
theorem value_of_eqC {d t : ℝ} {κ κ' : ℕ}
    (he : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0) :
    prob.value d t κ = prob.value d t κ' := by
  simp only [eqC, cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_nil, evL_fc] at he
  push_cast at he
  linear_combination he

section Products

variable {d t : ℝ} (h : Gen d t) {n₁ n₂ : List ℤ} {q₁ q₂ : List PolyXY} {y₁ y₂ : LabList}

include h

/-- A label which is the product of a massive one-loop and a massless two-loop label. -/
theorem product25
    (h₁ : facs (d : ℂ) (t : ℂ) q₁ * LabList.val probOne d t 1 [(fc 1, n₁)] =
      LabList.val probOne d t 1 y₁)
    (h₂ : facs (d : ℂ) (t : ℂ) q₂ * LabList.val probTwo d t 0 [(fc 1, n₂)] =
      LabList.val probTwo d t 0 y₂) {κ κ' : ℕ}
    (hm : (decide (packLab 25 (glueLab pat25 n₁ n₂) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)])) = true)
    (hp : labOk 9 (prodLabs pat25 y₁ y₂) = true)
    (he : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0) :
    facs (d : ℂ) (t : ℂ) (q₁ ++ q₂) * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 y₁ y₂)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have h4 := val_mul25 (l₁ := [(fc 1, n₁)]) (l₂ := [(fc 1, n₂)]) h.irr h.posT
  have h5 : keys 25 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)]) = [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [val_keys (P := prob) (k := 25) rfl le_rfl hm.2, h5, cmb_cons, cmb_nil, evL_mulL,
    evL_fc] at h4
  push_cast at h4
  rw [← piece25 h h₁ h₂ hp, h4, value_of_eqC he]
  ring

/-- A label which is the product of a massless one-loop and a massive two-loop label. -/
theorem product26
    (h₁ : facs (d : ℂ) (t : ℂ) q₁ * LabList.val probOne d t 0 [(fc 1, n₁)] =
      LabList.val probOne d t 0 y₁)
    (h₂ : facs (d : ℂ) (t : ℂ) q₂ * LabList.val probTwo d t 1 [(fc 1, n₂)] =
      LabList.val probTwo d t 1 y₂) {κ κ' : ℕ}
    (hm : (decide (packLab 26 (glueLab pat25 n₁ n₂) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)])) = true)
    (hp : labOk 9 (prodLabs pat25 y₁ y₂) = true)
    (he : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0) :
    facs (d : ℂ) (t : ℂ) (q₁ ++ q₂) * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 26 (prodLabs pat25 y₁ y₂)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have h4 := val_mul26 (l₁ := [(fc 1, n₁)]) (l₂ := [(fc 1, n₂)]) h.irr h.posT
  have h5 : keys 26 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)]) = [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [val_keys (P := prob) (k := 26) rfl le_rfl hm.2, h5, cmb_cons, cmb_nil, evL_mulL,
    evL_fc] at h4
  push_cast at h4
  rw [← piece26 h h₁ h₂ hp, h4, value_of_eqC he]
  ring

end Products

/-- The conditions of the exact relations hold near each mass which is not exceptional. -/
theorem near_gen : Near badSet Gen := fun _ h0 hS =>
  eventually_gen (l := toFour) nhdsWithin_le_nhds (toFour_dims.mono fun _ h => irr_of_dims h) h0
    (fun e => hS (by simp [badSet, e])) (fun e => hS (by simp [badSet, e]))

/-- An exact relation for a label is a row of each order. -/
theorem holds_red {κ : ℕ} {q : List PolyXY} {R : CombL}
    (h : ∀ {d t : ℝ}, Gen d t → facs (d : ℂ) (t : ℂ) q * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) R) (hq : ∀ f ∈ q, IsFac f) (w : ℤ) :
    (Row.ofLabel κ (polyComb 1 q R) w).Holds prob badSet :=
  Row.holds_polyComb w (near_gen.mono fun _ _ hg => ⟨facs_ne_zero hg hq, h hg⟩)

/-! ### Certificates and rows -/

'''; txt=H+'\n\n'.join(its)+'\n\nend QED.FourLoop.SetThree.Num\n\nend\n'
    for l in txt.split('\n'): assert len(l)<=100,l
    print('lines',txt.count('\n')); open(paths.OUT/'ProductRows.lean','w').write(txt)
ren=[]
if __name__=='__main__': main()
