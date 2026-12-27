"""OUT/FinStep/SpecRows.lean, SpecRed.lean, SpecSlope.lean: masters and slopes without a certified row.

usage: special_rows.py     reads files of FinStep and System of the repository
"""
import re, sys, textwrap
from collections import defaultdict
from math import comb
import paths
rd=lambda f:(paths.SRC/f).read_text()
(paths.OUT/'FinStep').mkdir(exist_ok=True)
def pack(p):   # p: list over t-powers of lists over T-powers
    k=len(p); n=max(len(r) for r in p); p=[r+[0]*(n-len(r)) for r in p]
    w=1
    while any(not(-2**(w-1)<=x<2**(w-1)) for r in p for x in r): w+=1
    v=0
    for i,x in enumerate(x for r in p for x in r): v|=(x+2**(w-1))<<(w*i)
    return hex((v<<24)|(k<<16)|(n<<8)|w), p
def tolist(d): # dict (i,j)->c
    d={k:v for k,v in d.items() if v}
    I=max(i for i,_ in d); J=max(j for _,j in d)
    return [[d.get((i,j),0) for j in range(J+1)] for i in range(I+1)]
def shift(l):  # [(i,j,c)] in d -> dict in t
    r=defaultdict(int)
    for i,j,c in l:
        for a in range(i+1): r[a,j]+=c*comb(i,a)*4**(i-a)
    return r
def mulL(a,b): return [(i+k,j+l,c*e) for i,j,c in a for k,l,e in b]
S=rd('FinStep/Red.lean')
cols=list(map(int,re.search(r'def cols : List ℕ := \[(.*?)\]',S,re.S)[1].replace('\n',' ').split(',')))
def lst(name,S): return list(map(int,re.search(r'def %s : List ℕ := \[(.*?)\]'%name,S,re.S)[1].replace('\n',' ').split(',')))
prec=lst('prec',S); ords=lst('ords',S); depths=lst('depths',rd('System/Data.lean'))
def prow(kind,a):
    s=rd('FinStep/%s.lean'%('Red' if kind=='red' else 'Slopes'))
    m=re.search(r'def %s%d : PRow := ⟨(\d+), \[(.*?)\], \[(.*?)\]⟩'%(kind,a),s,re.S)
    L=lambda x:[int(y,0) for y in x.replace('\n',' ').split(',') if y.strip()]
    return int(m[1]),L(m[2]),L(m[3])
# raised labels
def listdef(f,n):
    s=rd(f); m=re.search(r'def %s : \w+ := (\[.*?\)\]\)\]|\[.*?\], \[[\d, ]*\]\)\])'%n,s,re.S)
    return eval(m[1])
pat25=[(0,0),(1,0),(1,1),(0,1),(1,2),(1,3),(1,4),(2,0),(2,0)]
def keys25(l1,n2):
    r=[]
    for c,u in l1:
        n=[(u,n2,[0]*9)[a][b] if a<2 else 0 for a,b in pat25]
        r.append((25*16**9+sum((x+6)*16**i for i,x in enumerate(n)),c))
    return r
y40=listdef('CtRed/Rows.lean','yM1J40'); y22=listdef('CtRed/Rows.lean','yM1J22')
fm=21
def ex(**k):
    e=[0]*22
    for a,b in k.items(): e[int(a[1:])]=b
    while e and e[-1]==0: e.pop()
    return e
RA=[]
for nm,y,q,s,con,exq in (('40',y40,'qM1J40',-1,6,ex(e1=1)),('22',y22,'qM1J22',1,1,ex(e0=1,e1=1,e4=1))):
    for n2,k in (([0,0,3,0,3],{'40':1745525237354,'22':1745525245544}),([1,1,0,1,0],{'40':1745475757946,'22':1745475766136}),([0,0,2,2,1],{'40':1745493714538,'22':1745493722728})):
        t=''.join(map(str,n2)); RA.append((k[nm],'der%s_%s'%(nm,t),q,s,con,exq,keys25(y,n2)))
RA.append((1814213072534,'red30021','dS30021',1,2,ex(e0=1,e1=1,e4=1,e16=1,e21=1),listdef('CtRed/Slopes.lean','rS30021')))
RA.append((1814213138054,'red20121','dS20121',-1,2,ex(e0=1,e1=1,e4=1,e17=1,e21=1),listdef('CtRed/Slopes.lean','rS20121')))
def wrap(s,ind='  '):
    out=[]
    for a in ('(by decide +kernel)','(by decide)','List.forall_mem_nil _'): s=s.replace(a,a.replace(' ','\x01'))
    for l in s.split('\n'):
        pre=re.match(r' *',l)[0]
        out+=textwrap.wrap(l,99,initial_indent='',subsequent_indent=pre+ind,break_long_words=False,break_on_hyphens=False) or ['']
    return '\n'.join(out).replace('\x01',' ')
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
# %s

Generated file.

%s
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

'''
TAIL='\nend QED.FourLoop.SetThree.Num.FinStep\n\nend\n'
exact={}   # label -> (row text, theorem, con, exp)
out=HEAD%('public import QED.FourLoop.SetThree.Num.CtRed.Rows\npublic import QED.FourLoop.SetThree.Num.CtRed.Slopes\npublic import QED.FourLoop.SetThree.Num.FinStep.SpecBase',
 'The raised labels in the derivatives of the masters','''Eight labels with a raised massive line in the derivatives of the masters, each with
its exact relation, with the coefficients in `t = d - 4`.''')
out+='open CtRed\n'
for k,th,q,s,con,e,R in RA:
    num=[0]*87; acc=defaultdict(lambda:defaultdict(int))
    for l,p in R:
        for ij,c in shift(p).items(): acc[l][ij]+=s*c
    for l,d in acc.items():
        num[cols.index(l)]=pack(tolist(d))[0]
    while num[-1]==0: num.pop()
    out+=wrap('\n/-- The exact row of the label `%d`, in `t = d - 4`. -/\ndef ex%d : PRow := ⟨%d, %s, [%s]⟩\n'%(k,k,con,e,', '.join(map(str,num))))
    out+=wrap('\n\n/-- The label `%d` by the independent integrals. -/\ntheorem lab%d : LabEq %d ex%d :=\n  .of_rel (%d) %s (by unfold %s; isFacs) (by decide +kernel)\n'%(k,k,k,k,s,th,q))+'\n'
    exact[k]=('ex%d'%k,'lab%d'%k,con,e)
open(str(paths.OUT)+'/FinStep/SpecRows.lean','w').write(re.sub(r'\n\n\n+','\n\n',out+TAIL))
def lab(k):
    if k in exact: return exact[k]
    m=cols.index(k); return ('unitRow %d'%m,'.unit (m := %d) (by decide)'%m,1,[])
key=re.search(r'def keyLab.*?:= \[(.*?)\]',rd('AssemblyKeys.lean'),re.S)
tab=re.findall(r'\.(inl|inr)\s+(?:\((-?\d+),\s*(\d+)\)|(\d))',re.search(r'def keyTab.*?:= \[(.*?)\]\n',rd('AssemblyKeys.lean'),re.S)[1]); assert len(tab)==91
# special combinations: coefficient as (dict, con, exp)
P={(0,0):1}
def pm(a,b):
    r=defaultdict(int)
    for (i,j),c in a.items():
        for (k,l),e in b.items(): r[i+k,j+l]+=c*e
    return r
h=pm(pm({(0,0):1,(1,0):1},{(0,0):4,(1,0):3}),{(0,0):2,(1,0):3})
T1={(0,1):1}
sc=lambda c,p:{k:c*v for k,v in p.items()}
def E(p,con,t,l=0): return (p,con,[t] if not l else [t,0,0,0,0,0,1])
A,B,C,D,F,G,H,I,J=1745525237353,1745525249638,1745475770230,1745475757945,1745475766135,1745525245543,1745493726822,1745493714537,1745493722727
Th=pm(T1,h)
spec=[[(E(sc(2,T1),1,1),A),(E(sc(-2,P),1,1),B)],
 [(E(sc(-1,h),8,0,1),C),(E(sc(-8,P),1,2),B)],
 [(E(sc(-1,Th),32,1,1),D),(E(h,32,1,1),C),(E(sc(-2,T1),1,3),A),(E(sc(2,P),1,3),B)],
 [(E(sc(-1,h),32,0,1),F),(E(sc(-2,P),1,2),G)],
 [(E(sc(-2,P),1,1),H),(E(sc(-1,h),16,1,1),C),(E(sc(-4,P),1,3),B)],
 [(E(sc(-1,T1),2,2),I),(E(P,2,2),H),(E(sc(-1,Th),64,2,1),D),(E(h,64,2,1),C),(E(sc(-1,T1),1,4),A),(E(P,1,4),B)],
 [(E(sc(-1,P),2,1),J),(E(sc(-1,h),64,1,1),F),(E(sc(-1,P),1,3),G)]]
def dT(p): return {(i,j-1):j*c for (i,j),c in p.items() if j}
def slope(j):
    r=[]
    for (p,c,e),k in spec[j]:
        if dT(p): r.append(((dT(p),c,e),k))
        n=(k%16)-6
        if n: r.append(((sc(-n,p),c,e),k+1))
    return r
from math import lcm
def add(a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b)); return [x+y for x,y in zip(a,b)]
def mx(a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b)); return [max(x,y) for x,y in zip(a,b)]
SIMP='Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labSum'
def t0(kind,a,pre,dl,J,K,EE):
    t='\n/-- The derivative of the master %d, which is zero. -/\n'%a+dl+'\n  bigO_of_labs (L := [])'+wrap('\n    (fun d T => by\n      %s'%pre)
    t+='\n      simp [Comb.val, labSum])\n    (fun _ h => absurd h List.not_mem_nil)'
    return t+wrap('\n    (W := 120) (D := 24) (J := %d) (K := %d) (E := %s) (by decide +kernel)\n'%(J,K,EE))
def thm(kind,a,L,pre,w):
    con,e,_=prow(kind,a); K=con; EE=e
    for (p,c,x),k in L:
        _,_,c2,x2=lab(k); K=lcm(K,c*c2); EE=mx(EE,add(x,x2))
    if not EE: EE=[0]
    ents=[];vals=[]
    for (p,c,x),k in L:
        v,pl=pack(tolist(p)); ents.append('(⟨%s, %d, %s⟩, %d, %s)'%(v,c,x,k,lab(k)[0])); vals.append('entVal %s (n := %s) (by decide +kernel)'%(pl,v))
    J=max(ords)+w+EE[0]
    dl='theorem %s%d_holds : %s %d :='%(kind if kind=='red' else 'slope',a,'RedHolds' if kind=='red' else 'SlopeHolds',a)
    t='\n/-- %s %d. -/\n'%('The reduction of the master' if kind=='red' else 'The derivative of the master',a)+dl
    t+=wrap('\n  bigO_of_labs (L := [%s])'%', '.join(ents))
    t+=wrap('\n    (fun d T => by\n      %s'%pre)
    t+=wrap('\n      simp only [%s, %s]'%(SIMP if 'val_slope' not in pre else SIMP[10:],', '.join(dict.fromkeys(vals))))
    t+='\n      entry_ring d)'
    if not L: return t0(kind,a,pre,dl,J,K,EE)
    t+=wrap('\n    (by simp only [List.forall_mem_cons]\n        exact ⟨%s, List.forall_mem_nil _⟩)'%', '.join(lab(k)[1] for _,k in L))
    t+=wrap('\n    (W := 120) (D := 24) (J := %d) (K := %d) (E := %s) (by decide +kernel)\n'%(J,K,EE))
    return t
reds=list(range(12))+[35,38,48,54,62,63,70,71,76,77,80,81,83,86,87,88,89,90]
o=HEAD%('public import QED.FourLoop.SetThree.Num.FinStep.SpecBase','The reductions of the masters without a certified row',
 'The masters which are multiples of the independent integrals, and the seven combinations\n`special`: each reduction `RedHolds` with its finite check.')
for a in reds:
    y=tab[a]
    if y[0]=='inl': L=[(({(0,0):int(y[1])},1,[]),int(y[2]))]; pre='rw [show key %d = [(fun _ _ => %s, %s)] from rfl]'%(a,y[1],y[2])
    else: L=spec[int(y[3])]; pre='rw [show key %d = special %s from rfl, special_eq_slope]\n      special_open'%(a,y[3])
    o+=thm('red',a,L,pre,prec[a])
AGG=lambda n,P,l:wrap('\n/-- The statements of this file together. -/\ntheorem %s : ∀ x ∈ ([%s] : List (Fin 91)), %s x := by'%(n,', '.join(map(str,l)),P))+wrap('\n  simp only [List.forall_mem_cons]\n  exact ⟨%s, List.forall_mem_nil _⟩\n'%', '.join('%s%d_holds'%('red' if P=='RedHolds' else 'slope',a) for a in l))
o+=AGG('redHolds_special','RedHolds',reds)
open(str(paths.OUT)+'/FinStep/SpecRed.lean','w').write(re.sub(r'\n\n\n+','\n\n',o.replace('namespace QED.FourLoop.SetThree.Num.FinStep\n','namespace QED.FourLoop.SetThree.Num.FinStep\n\nopen QED.FourLoop.SetThree.Num.System (key special)\n',1)+TAIL))
o=HEAD%('public import QED.FourLoop.SetThree.Num.FinStep.SpecRows','The derivatives of the masters without a certified row',
 'The derivatives of the masters whose raised label is one of the independent integrals or\nhas an exact relation, and the derivatives which are zero: each reduction `SlopeHolds` with its\nfinite check.')
sl=list(range(14))+[17,34,48,49,50,51,60,61,62,63,71,76,83]
for a in sl:
    y=tab[a]
    if y[0]=='inl':
        k=int(y[2]); ml=1 if k//16**9 in(1,7,26) else 0; n=(k//16**ml%16)-6; c=int(y[1])
        h='(c := %d) (κ := %d) rfl'%(c,k)
        if n==0:
            o+='\n/-- The derivative of the master %d. -/\ntheorem slope%d_holds : SlopeHolds %d :=\n'%(a,a,a)+wrap('  slopeHolds_zero %s (by decide +kernel) (by decide +kernel)\n'%h); o+='\n'; continue
        L=[(({(0,0):-n*c},1,[]),k+16**ml)]
        pre='rw [val_slope %s (%d) (by decide +kernel),\n        show %d + 16 ^ massLine %d = %d by decide +kernel]'%(h,n,k,k,k+16**ml)
    else:
        L=slope(int(y[3])); pre='rw [show masterSlope %d = slopeComb (specialSlope %s) from rfl]\n      special_open'%(a,y[3])
    o+=thm('slope',a,L,pre,depths[a]+1)
o+=AGG('slopeHolds_special','SlopeHolds',sl)
open(str(paths.OUT)+'/FinStep/SpecSlope.lean','w').write(re.sub(r'\n\n\n+','\n\n',o+TAIL))
