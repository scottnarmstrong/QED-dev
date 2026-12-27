"""The orders of the poles of the labels of the sector 15 (pair h0), in the older form with a list of labels.

usage: pole_h0.py     writes PoleH0/{Cone1,Table1,Table2,Table3,Sector15}.lean
The labels are read from PoleH0/Sector15.lean of the repository; everything else is computed, by the functions of poles.py.
"""
from poles import *
def labels(k):
    t=(paths.SRC/f'PoleH0/Sector{k}.lean').read_text()
    return [int(x) for b in re.findall(rf'def labels{k}_\d+ : List \(ℕ × ℕ\) := (.*?)(?=\n\n)',t,re.S) for x in re.findall(r'\(\(nat_lit\s+(\d+)\)',b)]
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
# %s

%s
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.%s

"""
def emit_class(o,c,k,X,L):
    cod=lambda a:sum(x*16**i for i,x in enumerate(a));n=len(k[0]);A=sorted(k,key=cod);rows,fa,w0,P,Q,lab=tables(k,X,L);K=n+1;deg=((-1,)*n,-4)
    full=[u for u in rows]+[u for u in fa if u not in rows]
    u0,st,_=cert(n,4,A,[tuple(mu)+(-m,) for mu,m in full]);have=set(full)
    full+=[(u[:-1],-u[-1]) for u in u0 if (u[:-1],-u[-1]) not in have]
    w={u:0 for u in full};w.update(zip(rows,w0));R=len(full);U=[list(mu)+[-m,w[(mu,m)]] for mu,m in full];pos=[full.index(u) for u in rows]
    short={tuple(u[:-1]):u if u[-1] else u[:-1] for u in U};nz=sum(1<<i for i,u in enumerate(U) if u[n])
    rowF=lambda u,a:sum(p*q for p,q in zip(u,a))+u[n];dg=lambda i,v:0 if full[i]==deg else v
    def state(v):
        d=[0]*R
        for i,q in zip(pos,v):d[i]=q
        return enc(d)
    EE=sorted([(a,0) for a in A]+[(a,e) for e,a in X],key=lambda z:cod(z[0]+(z[1],)));As=[enc([dg(i,rowF(u,a)) for i,u in enumerate(U)]) for a in A];Es=[]
    for a,e in EE:
        ra=[e*u[n+1]+rowF(u,a) for u in U];assert min(ra)>=0
        Es.append((e*16**n,enc([dg(i,q) for i,q in enumerate(ra)])))
    PP=[(state([1-q for q in v]),p+8*(0 if j is None else pos[j])) for v,(p,j) in P.items()]
    QQ=[(r*16**n*2**(4*R)+state([1+r*z-q for q,z in zip(v,w0)]),p+8*n) for (r,v),p in Q.items()]
    cols=[]
    for b,f in ((1024,lambda u:1),(16,lambda u:0 if tuple(u[:n])==deg[0] and u[n]==4 else 1)):
        cc=[sum(f(u)*u[i]*b**j for j,u in enumerate(U)) for i in range(n+2)];cols+=[li(nl(max(q,0)) for q in cc),li(nl(max(-q,0)) for q in cc)]
    def vp(u):
        p,q,z=([0]*n+[1],[],0) if tuple(u[:n])==deg[0] and u[n]==4 else ([max(q,0) for q in u[:n+1]],[max(-q,0) for q in u[:n+1]],u[n+1])
        return f'({li(map(nl,p))}, {li(map(nl,q))}, {nl(z)})'
    H,HK,mk=(nl(v) for v in (sum(8*16**i for i in range(R)),sum(8*16**i for i in range(K)),sum(1016*1024**i for i in range(R))))
    gl=li(map(nl,range(n)));bs=li([nl(0)]*n+[nl(1)]);ws=[sum(a[i] for a in A) for i in range(n)];Et=[x for x in Es if x[0]]
    o+=[f'/-! ### The class {c}: {n} lines -/','',
      f'noncomputable def A{c} : List (List ℕ) := '+wrap(li(nl(cod(a)) for a in A)+f'.map (digsK {n})'),
      f'def tE{c} : LineCont.Pack.Tab := '+wrap(tab([(cod(a+(e,)),0) for a,e in EE])),f'noncomputable def E{c} : List (List ℕ) := (keysK tE{c}).map (digsK {n+1})',
      f'def U{c} : List (List ℤ) := '+wrap(li(li(u) for u in short.values())),
      f'def S{c} : List (List ℤ × List (List ℤ)) := '+wrap(li(f'({li(short[tuple(p)])}, {li(map(li,W))})' for p,W in st)),
      f'theorem ok{c} : FacetFamily.Ok {n} (A{c}.map fun a => (a, 1)) U{c} ![{", ".join(map(str,ws))}] {len(A)} 4 S{c}'+ck,
      f'noncomputable def F{c} : FacetFamily {n} := FacetFamily.ofCheck (A{c}.map fun a => (a, 1)) U{c} _ _ 4 S{c} ok{c}',
      f'def As{c} : List ℕ := '+wrap(li(map(nl,As))),
      f'def Es{c} : List (ℕ × ℕ) := '+wrap(li(f'({nl(a)}, {nl(b)})' for a,b in Es)),
      f'def Et{c} : List (ℕ × ℕ) := '+wrap(li(f'({nl(a)}, {nl(b)})' for a,b in Et)),
      f'def V{c} : List (List ℕ × List ℕ × ℕ) := '+wrap(li(map(vp,U))),f'def C{c} : Cols := '+wrap('⟨'+', '.join(cols)+'⟩'),
      f'def tP{c} : LineCont.Pack.Tab := '+wrap(tab(PP)),f'def tQ{c} : LineCont.Pack.Tab := '+wrap(tab(QQ)),
      f'theorem hP{c} : tP{c}.all (stepPk {H} {nl(nz)} As{c} tP{c}) = true'+ck,
      f'theorem hQ{c} : tQ{c}.all (stepQk {H} {HK} {nl(4*R)} Et{c} tP{c} tQ{c}) = true'+ck,
      f'theorem class{c} : PoleClass 3 {n} A{c} E{c} fun p l => labK {gl} {bs} V{c} {nl(4*R)} tP{c} tQ{c} p l :=',
      f'  poleClass_of_checks F{c} (As := As{c}) (nz := {nl(nz)}) (Es := Es{c})',f'    (Et := Et{c}) (C := C{c}) (mk := {mk})',
      '    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)','    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)','    (by decide +kernel) (by decide +kernel)',
      f'    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP{c} hQ{c} (by decide +kernel)',
      f'theorem codes{c} : codesOk 3 {n} {nl(len(A))} A{c} E{c} tE{c} := by\n  unfold codesOk\n  decide +kernel',
      f'def tL{c} : LineCont.Pack.Tab := '+wrap(tab([(sum(x*16**i for i,x in enumerate(nu))+r*16**n,p) for (r,nu),p in lab.items()])),
      f'theorem labs{c} : tL{c}.all (fun y v => labK {gl} {bs} V{c} {nl(4*R)} tP{c} tQ{c} (v % 8) (decL {n} y)) = true'+ck,'']
    return n,gl,bs,R,lab,len(P),len(Q)
if __name__=='__main__':
    NAME,k='PoleH0',15;OUT=str(paths.OUT/NAME);MOD='QED.FourLoop.SetThree.Num.'+NAME;SEC=sectors();cl={};JOB=[]
    os.makedirs(OUT,exist_ok=True)
    if True:
        U,F=tau(SEC[k],-1,0);U,F=({a:z[a] for a in sorted(z)} for z in (U,F));G=sorted(set(U)|set(F));by=defaultdict(list)
        for x in labels(k):
            assert x//16**9==k,(k,x);by[tuple(i for i in range(9) if x//16**i%16>6)].append(tuple(x//16**i%16-6 for i in range(9)))
        fs=[]
        for S,ls in sorted(by.items(),key=lambda z:(len(z[0]),z[0])):
            off=[i for i in range(9) if i not in S];E=sorted({tuple(a[i] for i in S) for a in G if all(a[i]==0 for i in off)})
            assert S and S[-1]<SEC[k][0],('positive power off the lines',S);assert any(sum(a)==3 for a in E) and any(sum(a)==4 for a in E),('vanishing sector',S)
            for a in E:
                assert sum(a)!=3 or U[[b for b in G if tuple(b[i] for i in S)==a and sum(b)==3][0]]>0
            X={(sum(a[i] for i in off),tuple(a[i] for i in S)) for a in G if any(a[i] for i in off)};ky,o=canon(E);c=cl.setdefault(ky,[set(),set()])
            c[0]|={(e,tuple(a[i] for i in o)) for e,a in X};c[1]|={(sum(max(0,-n[i]) for i in off),tuple(n[S[i]] for i in o)) for n in ls};fs.append((ky,[S[i] for i in o],sorted(set(ls))))
        JOB.append((k,U,F,fs))
    order=sorted(cl,key=lambda k:(len(k[0]),len(k)));num={k:i for i,k in enumerate(order)};info={};A_=[];B_=[]
    for i,k in enumerate(order):
        o=[];n,gl,bs,R,lab,a,b=emit_class(o,i,k,*cl[k]);j=[q for q,l in enumerate(o) if l.startswith(f'def As{i} ')][0];info[k]=(gl,bs,R,lab,n,len(k))
        d=lambda x,t:[f'/-- {t} -/',x];oo=[]
        DOC={'A':'The exponents of the class %d.','tE':'The exponents of the class %d with the total power of the variables off the face, packed.','E':'The same exponents as lists.','U':'The rows of the class %d, with the losses.','S':'The completeness of the rows of the class %d.','F':'The facet family of the class %d.','As':'The packed raises of the exponents.','Es':'The packed raises of all exponents.','Et':'The packed raises of the exponents of numerators.','V':'The rows as pairs of natural numbers.','C':'The columns of the rows.','tP':'The orders for the states without numerators.','tQ':'The orders for the states with numerators.','tL':'The orders of the labels of the class %d.'}
        for l in o:
            m=re.match(r'(noncomputable )?def ([A-Za-z]+)%d '%i,l)
            if m:q=DOC[m.group(2)];oo.append(f'/-- {q%i if "%d" in q else q} -/')
            oo.append(l)
        j=[q for q,l in enumerate(oo) if l.startswith(f'def As{i} ')][0]-1;A_.append((i,fmt(oo[:j])));B_.append((i,fmt(oo[j:])));print('class',i,'lines',n,'exponents',len(k),'P',a,'Q',b,'labels',len(lab),'orders',sorted(Counter(lab.values()).items()),flush=True)
    def pack(X,lim):
        out=[]
        for i,t in X:
            n=t.count('\n')+2
            if out and out[-1][0]+n<=lim:out[-1][0]+=n;out[-1][1].append(i);out[-1][2].append(t)
            else:out.append([n,[i],[t]])
        return out
    pa,pb=pack(A_,700),pack(B_,900);files={}
    for q,(_,ii,t) in enumerate(pa):files[f'Cone{q+1}']=HEAD%('public import QED.DimReg.GaussCert.PoleCodes','Classes of faces: exponents and rows','For the classes %d to %d of faces of the sectors, the exponents of the two polynomials and\nthe rows of the cone that they span, with a certificate that the rows are complete.'%(ii[0],ii[-1]),NAME)+'\n'.join(t)
    for q,(_,ii,t) in enumerate(pb):
        im='\n'.join(f'public import {MOD}.Cone{r+1}' for r,x in enumerate(pa) if set(x[1])&set(ii))
        files[f'Table{q+1}']=HEAD%(im,'Classes of faces: tables of the pole orders','For the classes %d to %d of faces, a bound for the order of the pole at `d = 4` for\nevery power of the lines and every total power of the numerators that occurs in the labels.'%(ii[0],ii[-1]),NAME)+'\n'.join(t)
    C=Counter()
    for k,U,F,fs in JOB:
        g=sorted({num[f[0]] for f in fs});im='\n'.join([f'public import {MOD}.Table{r+1}' for r,x in enumerate(pb) if set(x[1])&set(g)]+[f'public import QED.FourLoop.SetThree.Num.Exist{fams[k//3].upper()}'])
        o=[f'/-- The two polynomials of the sector {k} in all nine variables. -/',f'def tau{k} : GaussCert.Tab := ⟨'+wrap(li(f'({li(map(nl,a))}, {c})' for a,c in U.items())+', '+li(f'({li(map(nl,a))}, {x}, {y})' for a,(x,y) in F.items()))+'⟩','',
            f'theorem full{k} : tau{k}.fullOk prob {k} = true'+ck,'',f'/-- The packed monomials of the sector {k}. -/',
            f'def Ds{k} : List (ℕ × ℕ) := '+wrap(li(f'({nl(cod9(a))}, {nl(v)})' for a,v in [(a,3+8*(c>=1)) for a,c in U.items()]+[(a,4+8*(x>=0 and y>=0 and x+y>=1)) for a,(x,y) in F.items()])),'',
            f'theorem sec{k} : tau{k}.sectorOk 9 Ds{k} := by\n  unfold GaussCert.Tab.sectorOk\n  decide +kernel','']
        for j,(ky,g,ls) in enumerate(fs):
            gl,bs,R,lab,n,na=info[ky];c=num[ky];OL=[]
            for nn in ls:p=lab[sum(max(0,-x) for x in nn),tuple(nn[i] for i in g)];OL.append((k*16**9+sum((x+6)*16**i for i,x in enumerate(nn)),p));C[p]+=1
            f=li(map(nl,g));o+=[f'theorem mem{k}_{j} : memberK tE{c} {n} {SEC[k][0]} {nl(na)} Ds{k}\n    {f} = true'+ck,'',
              f'/-- Labels with positive powers on the lines {", ".join(map(str,sorted(g)))}, and their orders. -/',f'def labels{k}_{j} : List (ℕ × ℕ) := '+wrap(li(f'({nl(x)}, {nl(p)})' for x,p in OL)),'',
              f'theorem lab{k}_{j} : allK (fun u => labelK {nl(n)} {nl(k)} {f}\n    {li(nl(i) for i in range(9) if i not in g)} tL{c} u.1 u.2) labels{k}_{j} = true'+ck,'']
        o+=['variable {l : Filter ℝ} {t₀ : ℝ}','']
        ST='    ∀ u ∈ %s, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]\n      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2'
        for j,(ky,g,ls) in enumerate(fs):
            c=num[ky];o+=[f'theorem isBigO{k}_{j} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :\n'+ST%f'labels{k}_{j}'+' :=',
              f'  fun u hu => Prob.isBigO_value_of_codes class{c} labs{c} (fun _ _ hd ht => fine{k} hd ht) full{k}',f'    (Tab.member_of_codes full{k} codes{c} sec{k} mem{k}_{j}) (by decide +kernel)',f'    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab{k}_{j}) u hu) hl hi ht₀','']
        m=len(fs);pf=f'isBigO{k}_{m-1} hl hi ht₀'
        body=[f'  List.forall_mem_append.2 ⟨isBigO{k}_{j} hl hi ht₀,' for j in range(m-1)]
        o+=[f'/-- Labels of the sector {k} and their orders. -/',f'def labels{k} : List (ℕ × ℕ) := '+wrap(' ++ ('.join(f'labels{k}_{j}' for j in range(m))+')'*(m-1)),'',
          f'/-- **The pole orders of the labels of the sector {k}**, for `d → 4` and locally uniformly in `t > 0`. -/',
          f'theorem isBigO{k} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :\n'+ST%f'labels{k}'+' :=']+body+[wrap('  '+pf+'⟩'*(m-1)),'']
        files[f'Sector{k}']=HEAD%(im,f'The pole orders of labels of the sector {k}','The file lists %d labels of the sector with a bound `p` for the order of the pole at `d = 4`,\nand proves that the value is `O((d - 4)⁻ᵖ)`, for `d → 4` and locally\nuniformly in the parameter `t > 0`.'%sum(len(f[2]) for f in fs),NAME)+fmt(o)
    for f,t in files.items():
        t=t.rstrip('\n')+f'\n\nend QED.FourLoop.SetThree.Num.{NAME}\n';L=t.split('\n');bad=[i for i,l in enumerate(L,1) if len(l)>99];print(f'{f}.lean','lines',len(L),'bytes',len(t.encode()),'too long',bad[:5]);open(f'{OUT}/{f}.lean','w').write(t)
    print('classes',len(cl),'labels by order',sorted(C.items()))
