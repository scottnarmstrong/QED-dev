"""The parts of the Lean files of CtRed/."""
import re,os
from products import *
OUT=str(paths.OUT/'CtRed')+'/'; os.makedirs(OUT,exist_ok=True)
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s
/-!
%s
-/

@[expose] public section

%s
namespace QED.FourLoop.SetThree.Num.CtRed

'''
FOOT='\n\nend QED.FourLoop.SetThree.Num.CtRed\n'
goodProbDummy=None
MOD={'one':Model(ONE),'two':Model(TWO)}; PROB={'one':'probOne','two':'probTwo'}
li=lambda l:'['+', '.join(map(str,l))+']'
def wrap(s,n=98,ind='  '):
    lead=s[:len(s)-len(s.lstrip(' '))]; out=[]; cur=''; s=s.lstrip(' '); ind=lead+ind
    if lead: s=lead.replace(' ','~')+s
    for w in s.split(' '):
        if cur and len(cur)+len(w)+1>n: out.append(cur); cur=ind+w
        else: cur=(cur+' '+w) if cur else w
    return '\n'.join(out+[cur]).replace('~',' ')
def key(k,n): return (k<<36)+sum((x+6)<<(4*j) for j,x in enumerate(n))
def polS(p): return li(f'({a}, {b}, {c})' for (a,b),c in sorted((tuple(map(int,m)),int(c)) for m,c in p.items()))
def linS(l): return f'⟨{li(f"({b}, {c})" for b,c in l[0])}, {l[1]}, {l[2]}, {l[3]}⟩'
def nrm(p): return sum(abs(int(c)) for c in p.values())
def deg(p): return max([int(m[0]) for m in p]+[0])
# ---- factored polynomials
BASE={}
def bpol(name,p,doc): BASE[str(pol(p))]=(name,p,doc)
bpol('ft~0',{(0,1):1},'`T`'); bpol('ft~2',{(0,1):1,(0,0):-2},'`T - 2`'); bpol('ft~4',{(0,1):1,(0,0):-4},'`T - 4`')
for i in range(1,7): bpol('fd~%d'%i,{(1,0):1,(0,0):-i},'`d - %d`'%i)
bpol('f3~8',{(1,0):3,(0,0):-8},'`3 d - 8`'); bpol('f3~10',{(1,0):3,(0,0):-10},'`3 d - 10`'); bpol('fm',{(1,1):1,(1,0):-2,(0,1):-4,(0,0):6},'`(d - 4) (T - 2) - 2`')
BP={v[0]:v[1] for v in BASE.values()}
def facnames(q):
    """integer constant and list of names"""
    c,f=q.factor(); o=[]; c=int(c)
    for x,m in f:
        s=str(x)
        if s in BASE: o+=[BASE[s][0]]*m
        else: assert str(-x) in BASE,(s,); o+=[BASE[str(-x)][0]]*m; c*=(-1)**m
    return c,sorted(o)
def facS(c,names): return li((['fc~(%d)'%c] if c!=1 else [])+names)
def facVal(c,names): return [{(0,0):c}]*(c!=1)+[BP[n] for n in names]
# ---- trees
def treeS(ks):
    ks=sorted(set(ks)); assert ks
    if len(ks)==1: return f'.lf {ks[0]} 0 0'
    m=(len(ks)+1)//2; a,b=ks[:m],ks[m:]
    s=lambda l: f'(.lf {l[0]} 0 0)' if len(l)==1 else '('+treeS(l)+')'
    return f'.nd {a[-1]} {s(a)} {s(b)}'
class Emu:
    """bounds of the coefficients, all labels, degrees"""
    def __init__(s): s.n={}; s.D=1
    def add(s,l,n): s.n[l]=s.n.get(l,0)+n
    def comb(s,facs,E):
        n=1; g=0
        for f in facs: n*=nrm(f); g+=deg(f)
        for l,p in E: s.add(l,n*nrm(p)); s.D=max(s.D,g+deg(p)+1)
    def app(s,k,l,n,b):
        for c,x in l[0]: m=list(n); m[c]-=1; s.add((k,tuple(m)),b*abs(x))
        s.add((k,tuple(n)),b*(abs(l[1])+abs(l[2])+abs(l[3])+1))
    def W(s): return max(s.n.values()).bit_length()+3
USED={'one':{},'two':{}}
def zero(M,k,I):
    V=M.S[k][2]; L=M.L; N=M.S[k][0]; dot=lambda a,b:sum(x*y for x,y in zip(a,b)); us=[V[i][2][:L] for i in range(N)]
    ws=[[1]] if L==1 else [[1,0],[0,1],[1,1],[1,-1]]
    for w in ws:
        c=[i for i in I if dot(us[i],w)]
        if len(c)>1 or (len(c)==1 and V[c[0]][:2]!=(0,0)): continue
        cand=[c[0]] if c else [i for i in range(N) if i not in I and dot(us[i],w)]
        for i in cand:
            J=[j for j in I if j!=i]; g=[i]+J
            for j in range(N):
                if rank([us[a] for a in g])<L and j not in g and not dot(us[j],w): g.append(j)
            if rank([us[a] for a in g])<L: continue
            J=g[1:]; rest=[h for h in range(N+M.S[k][1]) if h not in g]
            if V[i][:2]!=(0,0): rest=sorted(rest+[i])
            D,C=span([us[j] for j in g],L); return (k,i,J,rest,w,D,C)
    raise Exception(('zero',k,I))
def det(A): return A[0][0] if len(A)==1 else A[0][0]*A[1][1]-A[0][1]*A[1][0]
def span(us,L):
    for c in itertools.combinations(range(len(us)),L):
        A=[us[i] for i in c]; D=det(A)
        if D: break
    adj=[[1]] if L==1 else [[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
    C=[[adj[a][c.index(i)] if i in c else 0 for i in range(len(us))] for a in range(L)]
    for a in range(L):
        for b in range(L): assert sum(C[a][t]*us[t][b] for t in range(len(us)))==D*(a==b)
    return D,C
def mulS(p):
    p={tuple(map(int,m)):int(c) for m,c in p.items()}; a=max(m[0] for m in p)+1; b=max(m[1] for m in p)+1; H=max(abs(c) for c in p.values()).bit_length()+1; g=0
    for i in range(a):
        for j in range(b): g|=(p.get((i,j),0)+(1<<(H-1)))<<(H*(a*(b-1-j)+(a-1-i)))
    return f'⟨{H}, {a}, {b}, {hex(g) if g>10**12 else g}⟩',a*b<<(H-1),a
def steps(c,em):
    """the relations with the multipliers -mult, then the vanishing labels"""
    P=c['P']; M=MOD[P]; mv={}; sy={}; U=USED[P]
    for tag,x in c['mult']:
        x={m:-int(y) for m,y in x.items()}; s,n,a=mulS(x); em.D=max(em.D,a+2)
        if tag[0]=='ibp':
            _,k,e,i,j=tag; mv.setdefault((k,i,j),[]).append(f'({key(k,e)}, {s})')
            for h,l in enumerate(M.mov(k,i,j)):
                if e[h]: f=list(e); f[h]+=1; em.app(k,l,f,n*abs(e[h]))
            em.add((k,tuple(e)),n)
        else:
            _,k,k2,ri,e=tag; r,I=routes(M,k,k2)[ri]; m=[0]*M.nv(k2)
            for h,z in enumerate(r[0]):
                if z[0]=='k': m[z[1]]=e[h]
            sy.setdefault((k,k2,ri),[]).append(f'({key(k,e)}, {key(k2,m)}, {s})'); em.add((k,tuple(e)),n); o={tuple(m):n}
            for h,z in enumerate(r[0]):
                if z[0]=='l':
                    for _ in range(-e[h]):
                        q={}
                        for t,b in o.items():
                            for cc,xx in z[1][0]: f=list(t); f[cc]-=1; q[tuple(f)]=q.get(tuple(f),0)+b*abs(xx)
                            q[t]=q.get(t,0)+b*(abs(z[1][1])+abs(z[1][2])+abs(z[1][3])+1)
                        o=q
            for t,b in o.items(): em.add((k2,t),b)
    out=[]; num=lambda t,a:U.setdefault((t,a),'%s%s%d'%({'mov':'m','sym':'r','zer':'z'}[t],P[0],sum(1 for x in U if x[0]==t)))
    for a,v in sorted(mv.items()):
        for i in range(0,len(v),150): out.append(f'.mov {num("mov",a)} '+li(v[i:i+150]))
    for a,v in sorted(sy.items()): out.append(f'.sym {num("sym",a)} '+li(v))
    zs={}
    for k,n in em.n:
        if iszero(M,k,n): zs.setdefault((k,tuple(i for i in range(M.S[k][0]) if n[i]>0)),[]).append(key(k,n))
    for a,v in sorted(zs.items()): out.append(f'.zer {num("zer",a)} '+li(sorted(v)))
    return out
def permS(M,l1,l2):
    """change of the momenta between two labels with positive powers"""
    (k,n),(k2,n2)=l1,l2; N,N2=M.S[k][0],M.S[k2][0]; I=[i for i in range(N) if n[i]]; J0=[i for i in range(N2) if n2[i]]; L=M.L; V,W=M.S[k][2],M.S[k2][2]
    for J in itertools.permutations(J0):
        if len(J)!=len(I) or any(V[h][:2]!=W[b][:2] or n[h]!=n2[b] for h,b in zip(I,J)): continue
        for sg in itertools.product((1,-1),repeat=len(I)):
            for ex in (1,-1):
                A=[]
                for c in M.R:
                    x=solve([[W[b][2][a] for b in J] for a in range(L)],[g*V[h][2][c]-(ex*W[b][2][L] if c==L else 0) for g,h,b in zip(sg,I,J)])
                    if x is None: break
                    A.append(x)
                else:
                    if any(x.denominator!=1 for r in A for x in r): continue
                    Mx=[[int(A[c][a]) for c in M.R] for a in range(L)]+[[0]*L+[ex]]; B=[r[:L] for r in Mx[:L]]; iv=inverse(B)
                    if iv is None: continue
                    D1,C1=spanL([V[h][2][:L] for h in I],L); D2,C2=spanL([W[b][2][:L] for b in J],L)
                    return f'⟨{k}, {k2}, {li(f"({h}, {b})" for h,b in zip(I,J))}, {li(map(li,Mx))}, {li(map(li,iv))}, ({D1}, {D2}), ({li(map(li,C1))}, {li(map(li,C2))})⟩'
    raise Exception(('perm',l1,l2))
def inverse(B):
    L=len(B); r=[solve([[B[i][a] for i in range(L)] for a in range(L)],[int(i==j) for i in range(L)]) for j in range(L)]
    if any(x is None for x in r) or any(y.denominator!=1 for x in r for y in x): return None
    return [[int(r[j][a]) for j in range(L)] for a in range(L)]
def spanL(us,L):
    from math import lcm
    r=[solve(us,[int(a==b) for b in range(L)]) for a in range(L)]; D=1
    for x in r:
        for y in x: D=lcm(D,y.denominator)
    return D,[[int(y*D) for y in x] for x in r]
def write(fn,imp,doc,opens,items):
    t=HEAD%(''.join(f'public import {i}\n' for i in imp),doc,opens)+'\n\n'.join(items)+FOOT
    for l in t.split('\n'): assert len(l)<=100 or re.fullmatch(r'\s*\S+',l) or re.search(r'0x[0-9a-f]{40,}',l),l[:300]
    assert t.count('\n')<1500,(fn,t.count('\n')); open(OUT+fn+'.lean','w').write(t); return len(t)
TWO7=(2,TWO[1]+[(4,0,[(0,0,[1,0,0]),(0,0,[0,1,0]),(1,0,[1,0,1]),(1,0,[0,1,1])])]); M7=Model(TWO7)
def prob3():
    t=(paths.SRC/'Sectors.lean').read_text(); t=t[t.index('def prob'):]; t=t[t.index('['):t.index(']⟩\n\ntheorem')+1]
    S=eval(re.sub(r'\s+',' ',t).replace('⟨','(').replace('⟩',')')); return Model((3,[(N,Mm,[(a,b,u) for a,b,u,v in vs]) for N,Mm,vs in S]))
M3=prob3(); TB=tables()
NS='QED.FourLoop.SetThree.Num.CtRed.'
LTAB={'S0':'(f1aS0Target ++ ctF1aS0Rem)','S1':'f1aS1Target','V0t':'(f1aV0tTarget ++ ctF1aV0tRem)','V1t':'f1aV1tTarget','V0p':'(f1aV0pTarget ++ ctF1aV0pRem)','V1p':'f1aV1pTarget','V2p':'f1aV2pTarget'}
LA={'S0':'(f2aS0Target ++ ctF2aS0Rem)','V0t':'(f2aV0tTarget ++ ctF2aV0tRem)','V0p':'(f2aV0pTarget ++ ctF2aV0pRem)','V1p':'(f2aV1pTarget ++ ctF2aV1pRem)'}
LB={'S0':'(f2bS0Target ++ F2bBare.s0Completion)','V0t':'(f2bV0tTarget ++ F2bBare.v0tCompletion)','V0p':'(f2bV0pTarget ++ ctF2bV0pRem)','V1p':'(f2bV1pTarget ++ ctF2bV1pRem)'}
OPENS='''open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert
'''
UNIT={(0,0):1}; P1x={(0,0):1}
def rawplain(k,tab): return [((k,tuple(n)),{(i,0):x for i,x in enumerate(c)}) for n,c in tab]
def rawshift(k,q,tab):
    o=[]
    for n,c in tab:
        a=1-n[q]
        for j in range(a+1): m=list(n); m[q]=1-j; o.append(((k,tuple(m)),{(i,a-j):comb(a,j)*x for i,x in enumerate(c)}))
    return o
def rawF(name):
    f=name.lstrip('MN'); 
    if name[1]=='1': f=name[2:]; return (rawplain(0,TB[f]),f'keys 0 (oneP {LTAB[f]})') if name[0]=='N' else (rawshift(1,0,TB[f]),f'keys 1 (oneM {LTAB[f]})')
    f=name[1:]; A,B=TB['a'+f],TB['b'+f]
    if name[0]=='N': return rawplain(0,A)+rawplain(3,B),f'kN {LA[f]} {LB[f]}'
    return rawshift(1,0,A)+rawshift(4,0,B)+rawshift(2,1,A)+rawshift(5,1,B),f'kM {LA[f]} {LB[f]}'
polyk=lambda E: li(f'({key(*l)}, {polS(p)})' for l,p in E)
FACQ={}   # name -> (const,names)
def cert_items(name):
    """definitions and the theorem of one certificate; returns (preamble, steps, theorem)"""
    c=O[name]; em=Emu(); q=facnames(pol(c['q'])); FACQ[name]=q; nm=name; Vl=sorted(c['v'].items(),key=lambda x:key(*x[0]))
    if c['kind']=='F': raw,lhs=rawF(name)
    else: (l,_),=c['target'].items(); raw=[(l,UNIT)]; lhs=f'[({key(*l)}, fc 1)]'
    em.comb(facVal(*q),raw); em.comb([{(0,0):-1}],Vl); st=steps(c,em); it=[]
    it.append(wrap(f'def q{nm} : List PolyXY := {facS(*q)}'))
    if c['kind']=='F' and len(Vl)>14:
        for l,p in Vl: it.append(wrap(f'def c{nm}_{l[0]}{"".join(map(str,l[1]))} : PolyXY := {polS(p)}'))
        it.append(wrap(f'def v{nm} : CombL := '+li(f'({key(*l)}, c{nm}_{l[0]}{"".join(map(str,l[1]))})' for l,_ in Vl)))
    else: it.append(wrap(f'def v{nm} : CombL := {polyk(Vl)}'))
    if c['kind']=='L': it.append(wrap(f'/-- The reduction of a label. -/ def e{nm} : List (List PolyXY × CombL) := [(q{nm}, {lhs}), ([fc~(-1)], v{nm})]').replace('-/ def','-/\ndef',1))
    it.append(wrap(f'def t{nm} : T := {treeS([key(*l) for l in em.n])}'))
    parts=[[]]; z=0
    for y in st:
        if z+len(y)>60000 and parts[-1]: parts.append([]); z=0
        parts[-1].append(y); z+=len(y)
    P=PROB[c['P']]
    sd=[wrap(f'def s{nm}_{i} : List (Stp {P}) := '+li(p)) for i,p in enumerate(parts)]
    sm=' ++ '.join(f's{nm}_{i}' for i in range(len(parts)))
    if len(parts)>2: sm=''.join(f's{nm}_{i} ++ (' for i in range(len(parts)-2))+f's{nm}_{len(parts)-2} ++ s{nm}_{len(parts)-1}'+')'*(len(parts)-2)
    C=f'e{nm}' if c['kind']=='L' else f'[(q{nm}, {lhs}), ([fc~(-1)], v{nm})]'
    th=wrap(f'theorem chk{nm} : checkC (P := {P}) {em.W()} {em.D} t{nm} {C} ({sm}) = true := by~decide~+kernel')
    return it,sd,th
CANP={}
def ptheorem(M,P,l1,l2,good):
    nm='p%s%d_%s'%(P[4:5].lower() if P!='prob' else 'a',l1[0],''.join(map(str,l1[1]))); 
    return nm,wrap(f'theorem {nm} {{d t : ℝ}} (h : Gen d t) : cmbs ({P}.value d t) (d : ℂ) (t : ℂ) (eqC {key(*l1)} {key(*l2)}) = 0 := eqC_zero ({good} h) {permS(M,l1,l2)} (by~decide~+kernel) (by~decide) (by~decide~+kernel)')
def lcm(a,b): return divmod(a*b,a.gcd(b))[0]
def dv(a,b): q,r=divmod(a,b); assert not r; return q
REL={}   # reduced factor: name -> (q const,names, list of (label,poly))
def reduce_item(name):
    """F = V/q1 -> R/q' with the canonical masters"""
    c=O[name]; q1=pol(c['q']); fr=frac(name); qf=one_
    for x in fr.values(): qf=lcm(qf,x.d)
    if int(qf.factor()[0])<0: qf=-qf
    R_=sorted(((m,dv(x.n*qf,x.d)) for m,x in fr.items()),key=lambda x:key(*x[0])); A=dv(qf,qf.gcd(q1)); Ls=[]
    for l,x in c['v'].items():
        ln='L%d_%s'%(l[0],''.join(map(str,l[1])))
        if ln in O: Ls.append((l,x,ln)); A=lcm(A,pol(O[ln]['q']))
    if int(A.factor()[0])<0: A=-A
    K=dv(A*q1,qf); em=Emu(); fv=lambda q:facVal(*facnames(q)); fs=lambda q:facS(*facnames(q)); neg={(0,0):-1}
    em.comb(fv(A),list(c['v'].items())); em.comb([neg]+fv(K),[(m,x.to_dict()) for m,x in R_]); dup={}; Z=[]; hz=[]; PRE=[]
    def dadd(l,x):
        if l in CAN: dup[l]=dup.get(l,one_*0)+x
    for l,x in c['v'].items(): dadd(l,pol(x)*A)
    for l,x,ln in sorted(Ls,key=lambda y:key(*y[0])):
        co=dv(A,pol(O[ln]['q'])); cn,cf=facnames(co); cn=-cn; cv=f'c{name}_{l[0]}{"".join(map(str,l[1]))}'
        Z.append(f'(fc~({cn}) :: {li(cf+[cv])}, e{ln})'); hz.append(f'checkC_sound (goodTwo h) chk{ln}')
        fcv=facVal(cn,cf)+([{(0,0):1}] if cn==1 else [])+[x]
        em.comb(fcv+facVal(*FACQ[ln]),[(l,UNIT)]); em.comb(fcv+[neg],list(O[ln]['v'].items()))
        for m,y in O[ln]['v'].items(): dadd(m,pol(y)*co*pol(x))
    for l,x in sorted(dup.items(),key=lambda y:key(*y[0])):
        if not x: continue
        P=c['P']; pn=CANP[P,l]; y=(-x).to_dict(); yn=f'y{name}_{l[0]}{"".join(map(str,l[1]))}'; PRE.append(wrap(f'def {yn} : PolyXY := {polS(y)}')); Z.append(f'([{yn}], eqC {key(*l)} {key(*CAN[l])})'); hz.append(f'{pn} h'); em.comb([y],[(l,UNIT),(CAN[l],neg)])
    q2=facnames(qf); REL[name]=(q2,[(m,x.to_dict()) for m,x in R_]); it=[]; P=c['P']; sec=R_[0][0][0]; assert all(m[0]==sec for m,_ in R_)
    it.append(wrap(f'def w{name} : LabList := '+li(f'({polS(x.to_dict())}, {li(m[1])})' for m,x in R_)))
    it.append(wrap(f'def d{name} : List PolyXY := {facS(*q2)}'))
    it+=PRE
    CH=[list(range(i,min(i+12,len(Z)))) for i in range(0,len(Z),12)]; good='goodOne' if P=='one' else 'goodTwo'
    for i,ch in enumerate(CH):
        it.append(wrap(f'def z{name}_{i} : List (List PolyXY × List (List PolyXY × CombL)) := {li(Z[j] for j in ch)}'))
        pr='List.forall_mem_nil _'
        for j in reversed(ch): pr=f'List.forall_mem_cons.2 ⟨{hz[j]}, {pr}⟩'
        it.append(wrap(f'theorem hz{name}_{i} {{d t : ℝ}} (h : Gen d t) : ∀ z ∈ z{name}_{i}, cmbs ({PROB[P]}.value d t) (d : ℂ) (t : ℂ) z.2 = 0 := {pr}'))
    zz=f'z{name}_{len(CH)-1}' if CH else '[]'; hh=f'hz{name}_{len(CH)-1} h' if CH else 'List.forall_mem_nil _'
    for i in reversed(range(len(CH)-1)): zz=f'z{name}_{i} ++ ({zz})' if '++' in zz else f'z{name}_{i} ++ {zz}'; hh=f'List.forall_mem_append.2 ⟨hz{name}_{i} h, {hh}⟩'
    it.append(wrap(f'def z{name} : List (List PolyXY × List (List PolyXY × CombL)) := {zz}'))
    it.append(wrap(f'def u{name} : T := {treeS([key(*l) for l in em.n])}'))
    it.append(wrap(f'theorem red{name} : checkI {em.W()} {em.D} u{name} (({fs(A)}, v{name}) :: (fc (-1) :: {fs(K)}, keys {sec} w{name}) :: flatC z{name}) = true := by~decide~+kernel'))
    f=name[2:] if P=='one' else name[1:]
    if P=='one': val=f'LabList.val probOne d t {sec} ({"oneP" if name[0]=="N" else "oneM"} {LTAB[f]})'; ex=f'val_keys (P := probOne) (k := {sec}) rfl (by~decide) (l := {"oneP" if name[0]=="N" else "oneM"} {LTAB[f]}) (by~decide~+kernel)'; good='goodOne'
    else: val=f'{"wN" if name[0]=="N" else "wM"} {LA[f]} {LB[f]} d t'; ex=f'{"wN" if name[0]=="N" else "wM"}_eq (A := {LA[f]}) (B := {LB[f]}) (by~decide~+kernel)'; good='goodTwo'
    e2=2+max(facdeg(A)+facdeg(q1),1); hzs=hh
    PR=PROB[P]
    it.append(wrap(f'/-- The reduced factor. -/ theorem val{name} {{d t : ℝ}} (h : Gen d t) : facs (d : ℂ) (t : ℂ) d{name} * {val} = LabList.val {PR} d t {sec} w{name} := by').replace('-/ theorem','-/\ntheorem')+'\n'+
      wrap(f'  rw [val_keys (P := {PR}) (k := {sec}) rfl (by~decide) (l := w{name}) (by~decide~+kernel), {ex}]')+'\n'+
      wrap(f'  have h1 := checkC_sound ({good} h) chk{name}')+'\n  simp only [cmbs_cons, cmbs_nil, add_zero] at h1\n'+
      wrap(f'  refine reduce_sound (Z := z{name}) h red{name} (q := q{name}) (W\' := 100) (D\' := {e2}) ?_ ?_ (by~decide~+kernel) (by~isFacs)')+'\n'+
      '  · simp only [cmbs_cons, cmbs_nil, add_zero]\n    rw [add_comm]\n    exact h1\n'+wrap(f'  · exact {hzs}'))
    return it
def facdeg(q): return sum(deg(f) for f in facVal(*facnames(q)))+1
