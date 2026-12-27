"""Lean files with RedHolds b and SlopeHolds a from the rows: the certificate of the label times the reductions `lev`.
python gen_red.py WORKTREE plan [sector tags]        list of the rows, sizes
python gen_red.py WORKTREE write tag group ...       writes FinStep/Red<Tag>/G<group>.lean, for example: write c0 1 2 3
The environment variable DQ names a file with the higher orders of the common denominators, for the rows which need them.
All data are read from the Lean files of the worktree (Red, Slopes, Lev, AssemblyKeys, System/Data, Rows??)."""
import re,sys,glob,math,os,json
DQ=json.load(open(os.environ['DQ'])) if 'DQ' in os.environ else {}      # {'red50': [[power of T, power of d - 4, integer], ...]}: higher orders of the denominators; 'red84x': [[label, terms], ...]: higher orders of the coefficients of masters, times the factor of the label
sys.set_int_max_str_digits(0)
WT=sys.argv[1]; NUM=WT+'/QED/FourLoop/SetThree/Num/'
rd=lambda f: open(NUM+f).read()
SEC=lambda t:3*'abcdghij'.index(t[0])+int(t[1])
pack=lambda k,n:(k<<36)+sum((x+6)<<4*i for i,x in enumerate(n))
ints=lambda s:[int(x) for x in re.findall(r'-?\d+',s)]
def prows(f):
    o={}
    for m in re.finditer(r'def (\w+) : PRow := ⟨(\d+),\s*\[([^\]]*)\],\s*\[([^\]]*)\]⟩',rd(f)): o[m[1]]=(int(m[2]),ints(m[3]),[int(x,0) for x in re.split(r',\s*',m[4].strip()) if x])
    return o
def natlist(t,name): return ints(re.search(r'def %s : List ℕ := \[(.*?)\]'%name,t,re.S)[1])
RED=prows('FinStep/Red.lean'); SLO=prows('FinStep/Slopes.lean'); L=rd('FinStep/Lev.lean'); CLS=prows('FinStep/Lev.lean')
LEV={int(a):(int(b),CLS[c],c) for a,b,c in re.findall(r'\((\d+),\s*(\d+),\s*(cls\d+)\)',L[L.index('def lev '):])}
R=rd('FinStep/Red.lean'); PREC=natlist(R,'prec'); ORDS=natlist(R,'ords'); COLS=natlist(R,'cols'); DEP=natlist(rd('System/Data.lean'),'depths')
K_=rd('AssemblyKeys.lean'); K_=K_[K_.index('def keyTab'):]; K_=K_[:K_.index(')]\n')+2]
KEY=[(int(m[1]),int(m[2])) if m[1] else None for m in re.finditer(r'\.inl\s+\(([-\d]+),\s*(\d+)\)|\.inr\s+\d',K_)]
assert len(RED)==91 and len(SLO)==91 and len(PREC)==91 and len(KEY)==91 and len(DEP)==91 and len(ORDS)==87 and len(COLS)==87
FACS=[[[0],[1]],[[0,1]],[[-1,1]],[[-2,1]],[[-4,1]],[[-16,1]],[[1],[2]],[[-6,1]],[[-10,3]],[[-4,3]],[[2,1]],[[4,1]],[[1,2]],[[6,-1,1]],[[-4,5]],[[8,-4,1]]]
nrm=lambda p: sum(abs(c)<<i for r in p for i,c in enumerate(r)); ln=lambda p: max((len(r) for r in p),default=0)
def loadn(x):       # bound and length of loadN
    if x==0: return 0,0
    w,n,k=x&255,x>>8&255,x>>16&255; return k*(1<<(w-1+n))+(1<<31),n
class Cert:
    def __init__(s,f):
        t=open(f).read(); s.f=f; s.mod=f[len(WT)+1:-5].replace('/','.'); s.ns=s.mod.split('.Num.')[1]
        m=re.search(r'theorem row : BigO (∅|\{[^}]*\}) (\d+) fun d T =>\s*labelVal prob d T \(packLab (\d+) \[([^\]]*)\]\)',t); s.S=m[1]; s.w0=int(m[2]); s.k=int(m[3]); s.n=ints(m[4]); s.lab=pack(s.k,s.n)
        s.box=ints(re.search(r'def box : Box := ⟨([^⟩]*)⟩',t)[1]); assert s.box[4]==1
        s.q=[tuple(int(y,0) for y in x.split(',')) for d in re.findall(r'def q\d* : Poly3 := (\[.*?\])\n',t,re.S) for x in re.findall(r'\(([^)]*)\)',d)]; assert s.q and all(u[2]==0 for u in s.q)
        s.v=int(re.search(r'\(r := (\d+)\)',t)[1]); b=t.split('def masters',1)[1].split('\n\n')[0]; s.ms=[ints(x) for x in re.findall(r'\(\[([-\d, ]+)\], coeff',b)]; assert s.ms
        assert all(len(n)==9 for n in s.ms)
CERT={}
for t in ('A0','A1','C0','C1'):
    for f in sorted(glob.glob(NUM+'Rows%s/G*/L*.lean'%t)):
        if f.endswith('Link.lean'): continue
        c=Cert(f); c.tag=t; c.g=int(re.search(r'/G(\d+)/',f)[1]); CERT[c.lab]=c
massline=lambda κ:1 if κ>>36 in (1,7,26) else 0
def items():
    """(kind, number, factor, certificate, order, row, reason)"""
    for b,k in enumerate(KEY):
        if k and k[1] in CERT and PREC[b]<9: yield 'red',b,k[0],CERT[k[1]],PREC[b],RED['red%d'%b]
        elif k: miss.append(('red',b,k[1]))
        if not k: continue
        l=massline(k[1]); e=(k[1]>>4*l&15)-6; κ=k[1]+16**l
        if κ in CERT and e: yield 'slope',b,-e*k[0],CERT[κ],DEP[b]+1,SLO['slope%d'%b]
        else: miss.append(('slope',b,κ))
miss=[]
def sizes(c,C,w,r,dq=(),ex=()):
    """exact bounds of the numbers in the kernel: W, D, J, K, E"""
    W_,H,D_,E_,_=C.box; tab=[]
    for n in C.ms:
        κ=pack(C.k,n)
        if κ not in LEV: raise ValueError('label not in lev',C.lab,n)
        tab.append(LEV[κ])
    rows=[x[1] for x in tab]+[r]; K=math.lcm(*[x[0] for x in rows]); E=[max((x[1][i] if i<len(x[1]) else 0) for x in rows) for i in range(max(len(x[1]) for x in rows))]
    pn=E_*(1<<(H-1+D_))+(1<<31); pe=D_+1; tot=[0]*87; dg=[0]*87; top=pe
    q={}
    for i,j,_,x in C.q: q[i,j]=q.get((i,j),0)+x
    for i,j,x in dq: q[i,j]=q.get((i,j),0)+x
    qn=sum(abs(x)<<i for (i,j),x in q.items()); qe=max(i for i,j in q)+1
    # `listOf` gives zeros below the largest power, so the length is the largest power plus one
    J=max(ORDS)+w+C.v+(E[0] if E else 0); need=0
    for (n0,e0),x in [((pn*abs(c),pe),x) for x in rows[:-1]]+[((qn,qe),r)]:
        n1=n0*(K//x[0]); e1=e0
        for i,y in enumerate(E):
            y-=x[1][i] if i<len(x[1]) else 0; n1*=nrm(FACS[i])**y; e1+=ln(FACS[i])*y
        for m,z in enumerate(x[2]):
            b,l=loadn(z)
            if b: tot[m]+=n1*b; dg[m]=max(dg[m],e1+l)
            else: dg[m]=max(dg[m],e1)
    for κ,y in ex:
        x=LEV[κ][1]; n0=sum(abs(z)<<i for i,j,z in y); e0=max(i for i,_,_ in y)+1; n1=n0*(K//x[0]); e1=e0
        for i,y in enumerate(E):
            y-=x[1][i] if i<len(x[1]) else 0; n1*=nrm(FACS[i])**y; e1+=ln(FACS[i])*y
        for m,z in enumerate(x[2]):
            b,l=loadn(z); tot[m]+=n1*b; dg[m]=max(dg[m],e1+(l if b else 0))
    for o,_,_ in tab: need=max(need,w+C.v-o)
    W=max((2*max(tot)).bit_length(),(2*pn).bit_length()); return W,max(dg+[pe])+1,max(J,need),K,E,need
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `%d`, group %d

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

'''
def wrap(s,ind='    '):
    o=[]; cur=''
    for w_ in s.split(' '):
        if cur and len(cur)+1+len(w_)>98: o.append(cur); cur=ind+w_
        else: cur=cur+' '+w_ if cur else w_
    return '\n'.join(o+[cur])
def text(it):
    kind,b,c,C,w,r=it; dq=DQ.get('%s%d'%(kind,b)); ex=DQ.get('%s%dx'%(kind,b)); assert not ex or dq; W,D,J,K,E,need=sizes(c,C,w,r,dq or (),ex or ()); assert w<=C.w0,(kind,b,w,C.w0); s='%d * powSign %s'%(c,C.n); κ=KEY[b][1]
    N=kind.capitalize(); what='master %d'%b if kind=='red' else 'derivative of the master %d'%b
    t='' if not dq else wrap('/-- Terms of higher order in `d - 4` of the denominator for the %s. -/'%what,'')+'\n'+wrap('def den%s%d : Poly3 := ['%(N,b)+', '.join('(%d, %d, 0, %d)'%tuple(u) for u in dq)+']','  ')+'\n\n'
    if dq: assert min(u[1] for u in dq)>=w+C.v+3
    if ex:
        assert min(u[1] for _,y in ex for u in y)>=w+C.v+3
        t+=wrap('/-- Terms of higher order in `d - 4` of the coefficients for the %s. -/'%what,'')+'\n'+wrap('def extra%s%d : List (ℕ × Poly3) := ['%(N,b)+', '.join('(%d, ['%κ+', '.join('(%d, %d, 0, %d)'%tuple(u) for u in y)+'])' for κ,y in ex)+']','  ')+'\n\n'
    Q='(%s.q ++ den%s%d)'%(C.ns,N,b) if dq else C.ns+'.q'
    t+=wrap('theorem cert%s%d : certOk%s lev %d %d %d %d %s %s.box %s %d (%s) %d %s.masters %s%d %s%d = true := by'%(N,b,'X' if ex else '',W,D,J,K,E,C.ns,Q,C.v,s,C.k,C.ns,'extra%s%d '%(N,b) if ex else '',w,kind,b))+'\n  decide +kernel\n\n'
    t+=wrap('/-- The reduction of the %s, `%d` times the label `%s` of the sector `%d`. -/'%(what,c,C.n,C.k),'').replace('/-- -','/-- -')+'\n'
    t+='theorem %sHolds_%d (hL : LevHolds) : %sHolds %d :=\n'%(kind,b,N,b)
    e=(κ>>4*massline(κ)&15)-6; sub='(Finset.empty_subset _)' if C.S=='∅' else '(by simp [badSet, Finset.insert_subset_iff])' if ',' in C.S else '(by simp [badSet])'
    a='%sHolds_of (b := %d) (c := %d) rfl (by norm_num) (by decide +kernel)'%(kind,b,c) if kind=='red' else '%sHolds_of (a := %d) (c := %d) (e := %d) rfl (by decide +kernel) (by norm_num)\n    (by decide +kernel)'%(kind,b,c,e)
    t+='  '+a+'\n'+'    (bigO_label%s (w := %d) cert%s%d %s.row'%('_extra (p := 3)' if ex else '_den (p := 3)' if dq else '',w,N,b,C.ns)+'\n      %s (by norm_num) hL\n      %s.q_low %s.q_ne%s)\n\n'%(sub,C.ns,C.ns,'\n      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num)'+('\n      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel))' if ex else '') if dq else '')
    return t,(W,D,J,K,E,need,len(C.ms))
def main():
    its=list(items())
    if sys.argv[2]=='plan':
        for it in its:
            C=it[3]
            if len(sys.argv)>3 and C.tag.lower() not in sys.argv[3:]: continue
            try: z=sizes(it[2],C,it[4],it[5])
            except ValueError as x: z=x
            print(it[0],it[1],'factor',it[2],C.ns,'order',it[4],'<=',C.w0,'v',C.v,'box',C.box,'masters',len(C.ms),'sizes',z,flush=True)
        print('without a certificate',len(miss),miss); return
    tag=sys.argv[3]
    for g in map(int,sys.argv[4:]):
        l=[it for it in its if it[3].tag.lower()==tag and it[3].g==g]; l.sort(key=lambda x:(x[0],x[1]))
        if not l: print('nothing for',tag,g); continue
        out=[text(it) for it in l]; d=NUM+'FinStep/Red%s/'%tag.upper(); os.makedirs(d,exist_ok=True)
        open(d+'G%d.lean'%g,'w').write((HEAD%(SEC(tag),g)).replace('FinStep.Cert\n','FinStep.CertExtra\n' if any(DQ.get('%s%dx'%(it[0],it[1])) for it in l) else 'FinStep.CertDen\n' if any(DQ.get('%s%d'%(it[0],it[1])) for it in l) else 'FinStep.Cert\n').replace('namespace QED.FourLoop.SetThree.Num.FinStep\n','open QED.Algebra.CompactCert (Poly3)\n\nnamespace QED.FourLoop.SetThree.Num.FinStep\n' if any(DQ.get('%s%d'%(it[0],it[1])) for it in l) else 'namespace QED.FourLoop.SetThree.Num.FinStep\n')+''.join(t for t,_ in out)+'end QED.FourLoop.SetThree.Num.FinStep\n\nend\n')
        for it,(_,z) in zip(l,out): print(tag,g,it[0],it[1],it[3].ns,z)
main()
