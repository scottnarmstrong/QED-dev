"""Writes CtRed/ from certificates.pkl and products.pkl."""
from emit import *
TAIL=r'''theorem okB_all : (okB 3 2 (f2bV1pTarget ++ ctF2bV1pRem) &&
    (okB 2 1 (f2bV0pTarget ++ ctF2bV0pRem) && (okB 2 1 (f2bV0tTarget ++ F2bBare.v0tCompletion) &&
      okB 1 0 (f2bS0Target ++ F2bBare.s0Completion)))) = true := by
  decide +kernel

/-- `64 ctVal` is the sum of the products. -/
theorem ctVal_sum {d t : ℝ} (h : Gen d t) :
    ((lTot d t).map fun u => (u.1.c : ℂ) * u.2).sum = 64 * ctVal d t := by
  have hB := okB_all
  simp only [Bool.and_eq_true] at hB
  simp only [ctVal, ctLabs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ← oneTwo_val h.irr h.posT hB.1, ← oneTwo_val h.irr h.posT hB.2.1,
    ← oneTwo_val h.irr h.posT hB.2.2.1, ← oneTwo_val h.irr h.posT hB.2.2.2,
    ← oneOneOne_val h.irr h.posT]
  simp only [lTot, iTot, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, wN, wM]
  push_cast
  ring

/-- **The counterterms by fourteen products**, exactly in the dimension and the squared mass. -/
theorem ctVal_eq {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qTot * (64 * ctVal d t) =
    cmb (prob.value d t) (d : ℂ) (t : ℂ) rTot := by
  rw [← ctVal_sum h]
  exact sumTot h'''
ROWS=r'''/-- A reduction of a label of one loop, times a label of two loops. -/
theorem rowOne {d t : ℝ} (h : Gen d t) {W D : ℕ} {S : T} {κ : ℕ} {q : List PolyXY} {V : CombL}
    {l : List (Stp probOne)}
    (hc : checkC W D S [(q, [(κ, fc 1)]), ([fc (-1)], V)] l = true)
    {n : List ℤ} {m : List ℤ} {y : LabList} {κ' : ℕ}
    (hy : (decide (V = keys 1 y) && labOk 2 y) = true)
    (hn : (decide (packLab 1 n = κ) && labOk 2 [(fc 1, n)]) = true)
    (hm : (decide (packLab 25 (glueLab pat25 n m) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, n)] [(fc 1, m)])) = true)
    (hp : labOk 9 (prodLabs pat25 y [(fc 1, m)]) = true) :
    facs (d : ℂ) (t : ℂ) q * prob.value d t κ' =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 y [(fc 1, m)])) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hn hm
  have h1 := checkC_sound (goodOne h) hc
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, facs_nil, evL_fc, add_zero] at h1
  push_cast at h1
  have h2 : facs (d : ℂ) (t : ℂ) q * LabList.val probOne d t 1 [(fc 1, n)] =
      LabList.val probOne d t 1 y := by
    rw [val_keys (P := probOne) (k := 1) rfl (by decide) hn.2,
      val_keys (P := probOne) (k := 1) rfl (by decide) hy.2, ← hy.1]
    simp only [keys, List.map_cons, List.map_nil, cmb_cons, cmb_nil, evL_fc, hn.1]
    push_cast
    linear_combination h1
  have h3 := piece25 h (q₂ := []) (l₂ := [(fc 1, m)]) h2 (one_mul _) hp
  have h4 := val_mul25 (l₁ := [(fc 1, n)]) (l₂ := [(fc 1, m)]) h.irr h.posT
  rw [val_keys (P := prob) (k := 25) rfl (by decide) hm.2] at h4
  have h5 : keys 25 (prodLabs pat25 [(fc 1, n)] [(fc 1, m)]) =
      [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [h5, cmb_cons, cmb_nil, evL_mulL, evL_fc] at h4
  push_cast at h4
  rw [← h3, h4, List.append_nil]
  ring

/-- A massless one-loop label, times a reduction of a label of two loops. -/
theorem rowTwo {d t : ℝ} (h : Gen d t) {W D : ℕ} {S : T} {κ : ℕ} {q : List PolyXY} {V : CombL}
    {l : List (Stp probTwo)}
    (hc : checkC W D S [(q, [(κ, fc 1)]), ([fc (-1)], V)] l = true)
    {n : List ℤ} {m : List ℤ} {y : LabList} {κ' : ℕ}
    (hy : (decide (V = keys 1 y) && labOk 5 y) = true)
    (hn : (decide (packLab 1 n = κ) && labOk 5 [(fc 1, n)]) = true)
    (hm : (decide (packLab 26 (glueLab pat25 m n) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, m)] [(fc 1, n)])) = true)
    (hp : labOk 9 (prodLabs pat25 [(fc 1, m)] y) = true) :
    facs (d : ℂ) (t : ℂ) q * prob.value d t κ' =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 26 (prodLabs pat25 [(fc 1, m)] y)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hn hm
  have h1 := checkC_sound (goodTwo h) hc
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, facs_nil, evL_fc, add_zero] at h1
  push_cast at h1
  have h2 : facs (d : ℂ) (t : ℂ) q * LabList.val probTwo d t 1 [(fc 1, n)] =
      LabList.val probTwo d t 1 y := by
    rw [val_keys (P := probTwo) (k := 1) rfl (by decide) hn.2,
      val_keys (P := probTwo) (k := 1) rfl (by decide) hy.2, ← hy.1]
    simp only [keys, List.map_cons, List.map_nil, cmb_cons, cmb_nil, evL_fc, hn.1]
    push_cast
    linear_combination h1
  have h3 := piece26 h (q₁ := []) (l₁ := [(fc 1, m)]) (one_mul _) h2 hp
  have h4 := val_mul26 (l₁ := [(fc 1, m)]) (l₂ := [(fc 1, n)]) h.irr h.posT
  rw [val_keys (P := prob) (k := 26) rfl (by decide) hm.2] at h4
  have h5 : keys 26 (prodLabs pat25 [(fc 1, m)] [(fc 1, n)]) =
      [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [h5, cmb_cons, cmb_nil, evL_mulL, evL_fc] at h4
  push_cast at h4
  rw [← h3, h4, List.nil_append]
  ring'''
EMIT=len(sys.argv)<2 or sys.argv[1]!='dry'
def mulp(a,b):
    o={}
    for (i,j),x in a.items():
        for (k,l),y in b.items(): o[int(i+k),int(j+l)]=o.get((int(i+k),int(j+l)),0)+int(x)*int(y)
    return o
norm=lambda p:{tuple(map(int,m)):int(c) for m,c in p.items()}
def glue(a,b): return (a[0],b[0],b[1],a[1],b[2],b[3],b[4],0,0)
def total_items():
    """pieces of the sum: (c, denominator lists, Lean value, Lean combination, proof, [(key label, poly)])"""
    out=[]
    for t in TERMS:
        if isinstance(t[2],tuple):
            x,w=t[1],t[2][0]
            for a,b,sec,lem in (('M1','N',25,'piece25'),('N1','M',26,'piece26')):
                X,W=a+x,b+w; E=[((sec,glue(u[1],v[1])),mulp(norm(p1),norm(p2))) for u,p1 in REL[X][1] for v,p2 in REL[W][1]]; k=1 if a=='M1' else 0
                out.append((t[0],[X,W],f'd{X} ++ d{W}',f'LabList.val probOne d t {k} ({"oneM" if k else "oneP"} {LTAB[x]}) * {"wN" if k else "wM"} {LA[w]} {LB[w]} d t',f'keys {sec} (prodLabs pat25 w{X} w{W})',f'{lem} h (val{X} h) (val{W} h) (by~decide~+kernel)',E))
        else:
            for i in (1,2,3):
                r=[t[j] for j in (1,2,3) if j!=i]; X='M1'+t[i]; Y,Z='N1'+r[0],'N1'+r[1]; y,z=(REL[n][1][0][1] for n in (Y,Z)); assert all(len(REL[n][1])==1 for n in (Y,Z)); yz=mulp(norm(y),norm(z))
                E=[((25,glue(u[1],TT0[1])),mulp(norm(p1),yz)) for u,p1 in REL[X][1]]; v=lambda n:f'LabList.val probOne d t 0 (oneP {LTAB[n]})'
                out.append((t[0],[X,Y,Z],f'd{X} ++ (d{Y} ++ d{Z})',f'LabList.val probOne d t 1 (oneM {LTAB[t[i]]}) * ({v(r[0])} * {v(r[1])})',f'keys 25 (prodLabs pat25 w{X} (tads w{Y} w{Z}))',f'piece25 h (val{X} h) (tads_eq h (val{Y} h) (val{Z} h)) (by~decide~+kernel)',E))
    return out
DOC=[(r'm[ot]\d','A relation by integration by parts.'),(r'r[ot]\d','A change of the momenta.'),(r'z[ot]\d','A set of vanishing labels.'),('yTot|y[MN]|xL','The coefficient of an equality of two labels.'),('yL|yM1J','A reduced combination, as labels.'),
 ('qTot','The common denominator, as a list of factors.'),('iTot','The products with their integers and denominators.'),('q|dS|d[MN]','The denominator of a reduction, as a list of factors.'),('v|rS','A reduced combination.'),('c[MN]','A coefficient of a reduced combination.'),
 ('t|u','The labels of a check, as a tree.'),('s','The steps of a check: relations and vanishing labels with their multipliers.'),('z','The relations used in an elimination, with their factors.'),('w','The labels of a reduced factor.')]
def docs(fn,y):
    m=re.match(r'(?:noncomputable )?def (\S+)',y)
    if not m: return y
    n=m.group(1)
    if fn=='Rows' and n[0]=='y': return '/-- '+dict(DOC)['yL|yM1J']+' -/\n'+y
    for p,s in DOC:
        if re.match(p,n): return f'/-- {s} -/\n{y}'
    raise Exception(n)
def pname(l): return 'p%d_%s'%(l[0],''.join(map(str,l[1])))
def main():
    small=[]; tot=0; rep=[]
    # ---- moves are known only after all certificates
    names=[n for n in O]; items={n:cert_items(n) for n in names}
    imp=[NS+'Moves']; files=[]
    def group(fn,doc,its,imps,opens=OPENS):
        nonlocal tot
        its=[docs(fn,y) for y in its]
        fs=[[]]; z=0
        for y in its:
            c=y.count('\n')+2
            if z+c>1400 and fs[-1]: fs.append([]); z=0
            fs[-1].append(y); z+=c
        last=imps
        for i,f in enumerate(fs):
            nm=fn if i==len(fs)-1 else f'{fn}Data{i}'
            if EMIT: tot+=write(nm,last,doc,opens,f)
            files.append(nm); last=[NS+nm]
    L=[n for n in names if n[0]=='L']; one=[n for n in names if n[1]=='1' and n[0]!='L']; N=[n for n in names if n[0]=='N' and n[1]!='1']; Mm=[n for n in names if n[0]=='M' and n[1]!='1']
    its=[]
    for n in L: a,b,c=items[n]; its+=a+b+[c]
    group('Labels','# Reductions of labels of two loops\n\nEach theorem `chkL...` is a reduction of one label with a massive photon to thirteen labels.',its,imp)
    for l,m in CAN.items(): pass
    its=[]
    for n in one: a,b,c=items[n]; its+=a+b+[c]
    for n in one:
        if n[2]!='J': its+=reduce_item(n)
    group('OneLoop','# The one-loop factors\n\nThe seven one-loop factors with a massless photon (`valN1...`) and with a massive photon\n(`valM1...`), and the reductions of two labels for the derivatives of the masters.',its,imp)
    its=[]
    for l1,l2 in CAN.items(): nm,t=ptheorem(M7,'probTwo',l1,l2,'goodTwo'); CANP['two',l1]=nm; its.append(t)
    nm,t=ptheorem(M7,'probTwo',(6,(0,0,3,3)),(0,(0,0,3,0,3)),'goodTwo'); its.append(t); tadp=nm
    its.append(TADS%tadp)
    perms=its
    for n in N+Mm:
        a,b,c=items[n]; its=a+b+[c]+reduce_item(n)
        group('Fac'+n,f'# The two-loop factor {n[1:]} with {"massless photons" if n[0]=="N" else "each photon massive in turn"}\n\n`val{n}` is the reduction to the masters.',its,[NS+'Labels',NS+'Perms'] if n[0]=='M' else [NS+'Moves',NS+'Perms'])
    # ---- total
    Q,PF=pickle.load(open(STORE/'products.pkl','rb')); Q=pol(Q); PF={l:norm(p) for l,p in PF.items()}; g=0
    from math import gcd
    ps=total_items(); den=[]
    for p_ in ps:
        q=one_
        for n in p_[1]:
            for f in facVal(*REL[n][0]): q=q*pol(f)
        den.append(q)
    big=Q
    for q in den: big=lcm(big,q)
    if int(big.factor()[0])<0: big=-big
    K=dv(big,Q); em=Emu(); neg={(0,0):-1}; R_=sorted(PF.items(),key=lambda x:key(*x[0])); fv=lambda q:facVal(*facnames(q)); fs=lambda q:facS(*facnames(q))
    em.comb([neg]+fv(K),R_); dup={}; IT=[]; VALS=[]; PRF=[]
    for (c,ns,qs,val,E,prf,EL),q in zip(ps,den):
        a=dv(big,q); em.comb([{(0,0):c}]+fv(a),EL); IT.append(f'⟨{c}, {fs(a)}, {qs}, {E}⟩'); VALS.append(val); PRF.append(prf)
        for l,x in EL:
            s,n=l; m=canon(1 if s==25 else 0,(n[0],n[3]),(n[1],n[2],n[4],n[5],n[6]))
            if m!=l: dup[l,m]=dup.get((l,m),one_*0)+pol(x)*a*c
    Z=[]; hz=[]; pt=[]
    for (l,m),x in sorted(dup.items()):
        nm,t=ptheorem(M3,'prob',l,m,'goodProb'); pt.append(t); y=(-x).to_dict(); yn='yTot_%d%s'%(l[0],''.join(map(str,l[1]))); pt.append(wrap(f'def {yn} : PolyXY := {polS(y)}')); Z.append(f'([{yn}], eqC {key(*l)} {key(*m)})'); hz.append(f'{nm} h'); em.comb([y],[(l,UNIT),(m,neg)])
    # labels of the products in the bare family a0
    for n0,n1 in (((0,2,1,3,0,2,0,0,0),(2,1,0,0,2,0,3,0,0)),((0,3,1,3,0,2,0,0,0),(3,1,0,0,2,0,3,0,0)),((0,2,1,3,0,3,0,0,0),(2,1,0,0,3,0,3,0,0))):
        nm,t=ptheorem(M3,'prob',(26,n0),(0,n1),'goodProb'); pt.append(t.replace('theorem '+nm,'theorem '+nm.replace('pa26','pa0')))
    # rows of the derivatives
    dr=[]; tts=[((0,0,3,0,3),'tt'),((1,1,0,1,0),'S0'),((0,0,2,2,1),'S3')]
    for n,l in (('M1J40',(4,0)),('M1J22',(2,2))):
        q=REL_L(n)
        for b,_ in tts:
            dr.append(wrap(f'/-- A row of the derivatives of the masters. -/ theorem der{l[0]}{l[1]}_{"".join(map(str,b))} {{d t : ℝ}} (h : Gen d t) : facs (d : ℂ) (t : ℂ) q{n} * prob.value d t {key(25,glue(l,b))} = cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 y{n} [(fc 1, {li(b)})])) := rowOne h chk{n} (n := {li(l)}) (by~decide~+kernel) (by~decide~+kernel) (by~decide~+kernel) (by~decide~+kernel)').replace('-/ theorem','-/\ntheorem'))
    for n in ('L1_30021','L1_20121'):
        l=tuple(map(int,n[3:])); REL_L(n)
        dr.append(wrap(f'/-- A row of the derivatives of the masters. -/ theorem der{n[3:]} {{d t : ℝ}} (h : Gen d t) : facs (d : ℂ) (t : ℂ) q{n} * prob.value d t {key(26,glue((0,3),l))} = cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 26 (prodLabs pat25 [(fc 1, [0, 3])] y{n})) := rowTwo h chk{n} (n := {li(l)}) (by~decide~+kernel) (by~decide~+kernel) (by~decide~+kernel) (by~decide~+kernel)').replace('-/ theorem','-/\ntheorem'))
    ys=[wrap(f'def y{n} : LabList := '+li(f'({polS(p)}, {li(m[1])})' for m,p in YL[n])) for n in YL]
    group('Rows','# The derivatives of the masters\n\nThe labels which occur in the derivatives of the masters of the counterterms with respect to the\nsquared mass, by the masters. In `der40_...` and `der22_...` the numbers after the bar are the\npowers of the two-loop factor.',[ROWS]+ys+dr,[NS+'OneLoop',NS+'Labels'])
    X=[wrap(f'def qTot : List PolyXY := {fs(Q)}'),*[wrap(f'/-- The numerator of a product. -/ def {pname(l)} : PolyXY := {polS(p)}').replace('-/ def','-/\ndef') for l,p in R_],wrap('/-- The combination of the fourteen products. -/ def rTot : CombL := '+li(f'({key(*l)}, {pname(l)})' for l,_ in R_)).replace('-/ def','-/\ndef'),
       wrap(f'noncomputable def iTot : List Item := {li(IT)}'),wrap(f'def zTot : List (List PolyXY × List (List PolyXY × CombL)) := {li(Z)}'),wrap(f'def tTot : T := {treeS([key(*l) for l in em.n])}'),
       wrap(f'theorem chkTot : checkI {em.W()} {em.D} tTot ((fc (-1) :: {fs(K)}, rTot) :: (iTot.map fun u => (fc u.c :: u.a, u.E)) ++ flatC zTot) = true := by~decide~+kernel')]
    hzs='List.forall_mem_nil _'
    for x in reversed(hz): hzs=f'List.forall_mem_cons.2 ⟨{x}, {hzs}⟩'
    prs='List.forall_mem_nil _'
    for x in reversed(PRF): prs=f'List.forall_mem_cons.2 ⟨{x}, {prs}⟩'
    X.append(wrap(f'/-- The products with their values. -/ noncomputable def lTot (d t : ℝ) : List (Item × ℂ) := iTot.zip {li(VALS)}').replace('-/ non','-/\nnon'))
    e2=facdeg(big)+2
    X.append('theorem lTot_fst (d t : ℝ) : (lTot d t).map Prod.fst = iTot := rfl')
    X.append(wrap('/-- **The sum of the products of the reduced factors.** -/ theorem sumTot {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qTot * ((lTot d t).map fun u => (u.1.c : ℂ) * u.2).sum = cmb (prob.value d t) (d : ℂ) (t : ℂ) rTot := by').replace('-/ theorem','-/\ntheorem')+'\n'+
      wrap(f"  refine total_sound (L := lTot d t) (Z := zTot) h (by~rw~[lTot_fst];~exact~chkTot) ?_ ?_ (W' := 100) (D' := {e2}) (by~rw~[lTot_fst];~decide~+kernel) (by~isFacs)")+'\n'+wrap(f'  · exact {prs}')+'\n'+wrap(f'  · exact {hzs}'))
    X.append(TAIL)
    group('Total','# The counterterms by fourteen products\n\n`ctVal_eq` is the reduction of the counterterms: a polynomial times `64 ctVal` is a combination of\nfourteen labels of the sectors 25 and 26, exactly in `d` and `T`.',pt+X,[NS+'Fac'+n for n in N+Mm]+[NS+'OneLoop'])
    # ---- derivatives of the masters
    sl=[]; doc='/-- The derivative of a master in the squared mass. -/ '
    def slp(k,n,z,q,R,pr): sl.append(wrap(f'{doc}theorem slope{k}_{"".join(map(str,n))} {{d t : ℝ}} (h : Gen d t) : HasDerivAt (fun t => prob.value d t {key(k,n)}) (-(({z} : ℤ) : ℂ) * (cmb (prob.value d t) (d : ℂ) (t : ℂ) {R} / facs (d : ℂ) (t : ℂ) {q})) t := slope_red h (k := {k}) (j := {k-25}) (κ\' := {key(k,tuple(x+(i==k-25) for i,x in enumerate(n)))}) {li(n)} (by~decide~+kernel) {pr}').replace('-/ theorem','-/\ntheorem'))
    for b,_ in tts:
        bb=''.join(map(str,b))
        for x,z,n in (((3,0),3,'M1J40'),((1,2),1,'M1J22')):
            slp(25,glue(x,b),z,f'q{n}',f'(keys 25 (prodLabs pat25 y{n} [(fc 1, {li(b)})]))',f'(by~unfold~q{n};~isFacs) (der{n[3:]}_{bb} h)')
        n=glue((0,3),b); sl.append(wrap(f'{doc}theorem slope25_{"".join(map(str,n))} {{d t : ℝ}} (h : Gen d t) : HasDerivAt (fun t => prob.value d t {key(25,n)}) 0 t := slope_zero h {li(n)} (by~decide~+kernel)').replace('-/ theorem','-/\ntheorem'))
    pm=set()
    for n,l,z in (('L1_30021',(2,0,0,2,1),2),('L1_20121',(1,0,1,2,1),1)):
        out={}; du={}; E=[]
        for m,p in O[n]['v'].items():
            a=glue((0,3),m[1]); c=canon(0,(0,3),CAN.get(m,m)[1]); out[c]=out.get(c,one_*0)+pol(p); E.append(((26,a),norm(p)))
            if c!=(26,a): du[(26,a),c]=pol(p)
        out={c:x for c,x in out.items() if x}; g_=pol(O[n]['q']); q0=g_
        for x in out.values(): g_=g_.gcd(x)
        for f_,e_ in g_.factor()[1]: assert str(f_) in BASE or str(-f_) in BASE
        if int(g_.factor()[0])<0: g_=-g_
        R2=sorted(((c,norm(dv(x,g_).to_dict())) for c,x in out.items()),key=lambda x:key(*x[0])); qr=facnames(dv(q0,g_)); kk=facnames(g_); em2=Emu(); em2.comb([{(0,0):1}],E); em2.comb([neg]+facVal(*kk),R2); Z2=[]; hz2=[]
        for (a,c),x in sorted(du.items()):
            nm='pa26_'+''.join(map(str,a[1]))
            if (a,c) not in dup and nm not in pm: nm,tt=ptheorem(M3,'prob',a,c,'goodProb'); sl.append(tt); pm.add(nm)
            y=(-x).to_dict(); yn=f'x{n}_{"".join(map(str,a[1]))}'; sl.append(wrap(f'def {yn} : PolyXY := {polS(y)}')); Z2.append(f'([{yn}], eqC {key(*a)} {key(*c)})'); hz2.append(f'{nm} h'); em2.comb([y],[(a,UNIT),(c,neg)])
        s_=n[3:]; hs='List.forall_mem_nil _'
        for x in reversed(hz2): hs=f'List.forall_mem_cons.2 ⟨{x}, {hs}⟩'
        sl.append(wrap(f'def dS{s_} : List PolyXY := {facS(*qr)}')); sl.append(wrap(f'def rS{s_} : CombL := {polyk(R2)}')); sl.append(wrap(f'def zS{s_} : List (List PolyXY × List (List PolyXY × CombL)) := {li(Z2)}')); sl.append(wrap(f'def tS{s_} : T := {treeS([key(*l_) for l_ in em2.n])}'))
        y_=f'(keys 26 (prodLabs pat25 [(fc 1, [0, 3])] y{n}))'
        sl.append(wrap(f'theorem chkS{s_} : checkI {em2.W()} {em2.D} tS{s_} (([], {y_}) :: (fc (-1) :: {facS(*kk)}, rS{s_}) :: flatC zS{s_}) = true := by~decide~+kernel'))
        sl.append(wrap(f"theorem red{s_} {{d t : ℝ}} (h : Gen d t) : facs (d : ℂ) (t : ℂ) dS{s_} * prob.value d t {key(26,glue((0,3),tuple(map(int,s_))))} = cmb (prob.value d t) (d : ℂ) (t : ℂ) rS{s_} := reduce_sound (Z := zS{s_}) h chkS{s_} (q := q{n}) (W' := 100) (D' := {facdeg(q0)+2}) (by~rw~[der{s_}~h];~simp~[evL_fc]) ({hs}) (by~decide~+kernel) (by~isFacs)"))
        slp(26,glue((0,3),l),z,f'dS{s_}',f'rS{s_}',f'(by~unfold~dS{s_};~isFacs) (red{s_} h)')
    n=glue((0,3),(2,1,0,2,0)); m=glue((0,3),(3,1,0,2,0)); slp(26,n,2,'[]',f'[({key(26,m)}, fc 1)]','(List.forall_mem_nil _) (by~simp~[evL_fc])')
    group('Slopes','# The derivatives of the masters of the counterterms\n\nThe derivatives in the squared mass `T`, exactly in `d` and `T`, of twelve of the fourteen masters:\nall except the labels `031302000` and `021303000` of the sector 26.',sl,[NS+'Slope',NS+'Total'])
    # ---- moves
    mvs=[]
    for P in ('one','two'):
        M=MOD[P]; U=USED[P]
        for (t,a),nm in sorted(U.items(),key=lambda x:x[1]):
            if t=='mov': mvs.append(wrap(f'def {nm} : {PROB[P]}.Mov := ⟨⟨{a[0]}, {a[1]}, {a[2]}, {li(map(linS,M.mov(*a)))}⟩, by~decide~+kernel⟩'))
            elif t=='sym':
                k,k2,ri=a; (es,src,A,B,pul),I=routes(M,k,k2)[ri]; e=li(f'.kept {x[1]}' if x[0]=='k' else f'.lin {linS(x[1])}' for x in es)
                mvs.append(wrap(f'def {nm} : {PROB[P]}.Route := ⟨⟨{k}, {k2}, {e}, {li(src)}, {li(map(li,A))}, {li(map(li,B))}, {li(f"({li(u)}, {li(u)})" for u in pul)}⟩, by~decide~+kernel⟩'))
            else:
                k,i,J,rest,w,D,C=zero(M,*a); mvs.append(wrap(f'def {nm} : {PROB[P]}.Zer := ⟨⟨{k}, {i}, {li(J)}, {li(rest)}, {li(w)}, {D}, {li(map(li,C))}⟩, by~decide~+kernel⟩'))
    group('Moves','# Relations of the sectors of the factors\n\nThe relations by integration by parts (`mo`, `mt`), the changes of the momenta (`ro`, `rt`) and\nthe sets of vanishing labels (`zo`, `zt`), for the sectors of `probOne` and `probTwo`.',mvs,[NS+'Basic'])
    group('Perms','# Equal labels of the two-loop factors',perms,[NS+'Basic'])
    print('files',files,'bytes',tot); print('K',facnames(K),'Q',facnames(Q),'W',em.W(),'D',em.D)
YL={}
def REL_L(n):
    """the reduction of a single label with canonical signs: the labels as lists"""
    YL[n]=sorted(O[n]['v'].items(),key=lambda x:key(*x[0])); return None
TADS='''/-- The product of two reduced massless one-loop factors, as a label of two loops. -/
def tads (l l' : LabList) : LabList :=
  l.flatMap fun u => l'.map fun v => (mulL u.1 v.1, [0, 0, 3, 0, 3])

/-- **The product of two massless one-loop factors.** -/
theorem tads_eq {d t : ℝ} (h : Gen d t) {q q' : List PolyXY} {p p' : PolyXY} {Y Z : ℂ}
    (hy : facs (d : ℂ) (t : ℂ) q * Y = LabList.val probOne d t 0 [(p, [0, 3])])
    (hz : facs (d : ℂ) (t : ℂ) q' * Z = LabList.val probOne d t 0 [(p', [0, 3])]) :
    facs (d : ℂ) (t : ℂ) (q ++ q') * (Y * Z) =
      LabList.val probTwo d t 0 (tads [(p, [0, 3])] [(p', [0, 3])]) := by
  have h1 := %s h
  simp only [eqC, cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_nil, evL_fc] at h1
  have h2 := value_packLab_le (P := probTwo) (d := d) (t := t) (k := 6) (K := 4) rfl (by norm_num)
    (n := [0, 0, 3, 3]) rfl (by decide)
  have h3 := value_packLab_le (P := probTwo) (d := d) (t := t) (k := 0) (K := 5) rfl (by norm_num)
    (n := [0, 0, 3, 0, 3]) rfl (by decide)
  have h4 : packLab 6 [0, 0, 3, 3] = KEYA := by decide +kernel
  have h5 : packLab 0 [0, 0, 3, 0, 3] = KEYB := by decide +kernel
  rw [h4] at h2
  rw [h5] at h3
  have h6 := val_mul11 (l₁ := [(p, [0, 3])]) (l₂ := [(p', [0, 3])]) h.irr h.posT
  have h7 : prodLabs pat11 [(p, [0, 3])] [(p', [0, 3])] = [(mulL p p', [0, 0, 3, 3])] := rfl
  have h8 : tads [(p, [0, 3])] [(p', [0, 3])] = [(mulL p p', [0, 0, 3, 0, 3])] := rfl
  have h9 : LabList.val probTwo d t 6 [(mulL p p', [0, 0, 3, 3])] =
      evL (mulL p p') (d : ℂ) (t : ℂ) * probTwo.value d t KEYA := by
    rw [LabList.val_cons, LabList.val_nil, add_zero, h2]
  have h10 : LabList.val probTwo d t 0 [(mulL p p', [0, 0, 3, 0, 3])] =
      evL (mulL p p') (d : ℂ) (t : ℂ) * probTwo.value d t KEYB := by
    rw [LabList.val_cons, LabList.val_nil, add_zero, h3]
  rw [h7, h9] at h6
  rw [h8, h10, facs_append]
  push_cast at h1
  linear_combination (facs (d : ℂ) (t : ℂ) q' * Z) * hy +
    (LabList.val probOne d t 0 [(p, [0, 3])]) * hz + h6 +
      (evL (mulL p p') (d : ℂ) (t : ℂ)) * h1'''.replace('KEYA',str(key(6,(0,0,3,3)))).replace('KEYB',str(key(0,(0,0,3,0,3))))
if __name__=='__main__': main()
