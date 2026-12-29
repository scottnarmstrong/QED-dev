"""textgen.py OUT.lean NAME LIM EVALS REP=WORD:g:start:rv ...: words in the form of the text (text/Read.lean):
the run in parts, then the change to labels.  All switches of the file stand in one number, registers at the cuts are dense numbers."""
import sys,time,math; sys.dont_write_bytecode=True
import numpy as np
from labgen import *
from lab2 import labels2,take,need
W_=296
def flat(bl): return [((c<<EX)+k,x) for c,l in bl for k,x in l]
def runs(m):
    o=[]; i=0
    while m>>i:
        if m>>i&1:
            j=i
            while m>>j&1: j+=1
            o.append((i,j-i)); i=j
        else: i+=1
    return o
def six(b):
    """bytes, the lowest first -> characters '0'..'o' with 6 bits each"""
    a=np.frombuffer(bytes(b)+bytes(-len(b)%3),np.uint8).astype(np.uint32).reshape(-1,3); x=a[:,0]|a[:,1]<<8|a[:,2]<<16
    s=(np.stack([x&63,x>>6&63,x>>12&63,x>>18&63],1).astype(np.uint8)+48).tobytes().decode().rstrip('0'); return s or '0'
class File:
    def __init__(s): s.regs=[]; s.id={}; s.parts=[]; s.items=[]; s.sizes=dict(lanes=0,extra=0); s.log=[]; s.notes=[]
    def reg(s,key,bl,b,D):
        """a stored register: its blocks; the lanes stand in one dense number, the heads and lengths in the program"""
        if key not in s.id: s.id[key]=len(s.regs); s.regs.append(([z for _,l in bl for z in l],b,D,[(c,len(l)) for c,l in bl]))
        return s.id[key]
    def dense(s,rec):
        OFF=sum(1<<(B_*k+B_-1) for k in range(ND)); M=(1<<B_)-1; mx=[0]*ND; orr=0
        for k,x in rec:
            orr|=k; y=x+OFF
            for j in range(ND): mx[j]=max(mx[j],abs((y>>(B_*j)&M)-(1<<(B_-1))))
        wd=[z.bit_length()+1 if z else 0 for z in mx]; pos=0; vs=[]; ks=[]; o=0
        for j,z in enumerate(wd):
            if z: vs.append((((1<<z)-1)<<pos,1,B_*j-pos)); o+=1<<(B_*j+z-1); pos+=z
        kr=[]
        for i,l in runs(orr): ks.append((((1<<l)-1)<<pos,1,V_+i-pos)); kr.append((i,l,pos)); pos+=l
        big=0; p=max(0,(len(rec)-1).bit_length()); out=[]
        for k,x in rec:
            y=(x+o)%MOD; v=0
            for m,_,sh in vs: v|=y>>sh&m
            for i,l,q in kr: v|=(k>>i&((1<<l)-1))<<q
            assert sum((v&m)<<sh for m,_,sh in vs)==y; out.append(v)
        def join(a,b):
            if b-a==1: return out[a]
            c=(a+b)//2; return join(a,c)|join(c,b)<<(pos*(c-a))
        x=join(0,len(out)); return (len(rec),pos,p,vs,ks,o),x.to_bytes((x.bit_length()+7)//8,'little')
    def step(s,g,b,D,terms,m,sw,ns,R):
        it=None
        if ns: it=dict(m=m,sw=np.array(sw,np.uint64),ns=ns); s.items.append(it)
        s.sizes['lanes']+=m; return ('st',g,b,D,max(len(z[2]) for z in R)-1 if R else 0,terms,m,it,R)
    def one(s,b,D,idx,R): m=sum(sum(r[2]) for r in R); s.sizes['extra']+=m; return s.step(0,b,D,[(1,0,('mon',0,0,0,0),idx)],m,None,0,R)
    def program(s,tag,A,ops,given,last,lim):
        """ops: (new register, 'st', g, terms with registers, hint, lanes) or (new register, 'rel', register, moves), in order; given: registers
        that are stored already (register -> number); last: registers of the end.  Cut where few records must be stored."""
        n=len(ops); made={o[0]:i for i,o in enumerate(ops)}; use=lambda o:[o[2]] if o[1]=='rel' else [t[3] for t in o[3]]
        size={r:sum(len(l) for _,l in A.regs[r]) for r in [*made,*given]}; lu={r:n for r in last}
        for i,o in enumerate(ops):
            for r in use(o): lu[r]=max(lu.get(r,-1),i)
        w=[size[o[2]]*4 if o[1]=='rel' else o[5]*(o[4][1]+4) for o in ops]; flat0=lambda r:True     # no copies at the cuts
        best=[(0,None)]+[None]*n
        for b in range(1,n+1):
            for a in range(b-1,-1,-1):
                if a<b-1 and sum(w[a:b])>lim: break
                new=[ops[i][0] for i in range(a,b) if lu.get(ops[i][0],-1)>=b]; old={r for i in range(a,b) for r in use(ops[i]) if made.get(r,-1)<a}
                c=best[a][0]+sum(size[r]*(2 if flat0(r) else 3) for r in new)+sum(0 if flat0(r) else size[r] for r in old)
                if best[b] is None or c<best[b][0]: best[b]=(c,a)
        cut=[n]
        while cut[-1]: cut.append(best[cut[-1]][1])
        cut=cut[::-1]; ids=dict(given)
        for a,b in zip(cut,cut[1:]):
            old=sorted({r for i in range(a,b) for r in use(ops[i]) if made.get(r,-1)<a}); env=[]; O=[]; at=lambda r:len(env)-1-env.index(r)
            for r in old: env.append(r if flat0(r) else ('f',r))
            note=getattr(A,'note',None); C={}; tags=[]
            if note:
                src=lambda i:[(x[:-1] if x[0]!='all' else ('all',note[ops[i][0]][0]),x[-1]) for x in note[ops[i][0]][1]]
                for r in old: C[r if flat0(r) else ('f',r)]=need(note[r][0],[u for i in range(a,b) for u,q in src(i) if q==r])
                st0=[C[e] for e in env[::-1]]
            def nt(new,us):
                for u,r in us: C[r]=take(C[r],u)
                return new,[(u,at(r)) for u,r in us]
            for r in old:
                if flat0(r): continue
                mus=s.masks(A,r); O.append(s.one(*A.bd[r],at(('f',r)),[(c,mus[c],[len(l)]) for c,l in A.regs[r]]))
                if note: c=C['f',r]; tags.append(nt(c,[(('all',),('f',r))])); C[r]=c
                env.append(r)
            for o in ops[a:b]:
                if o[1]=='rel': O.append(('rel',at(o[2]),o[3]))
                else: sw,ns,R=o[4]; O.append(s.step(o[2],*A.bd[o[0]],[(p,q,ins,at(r)) for p,q,ins,r in o[3]],o[5],sw,ns,R))
                if note:
                    c=note[o[0]][0]; us=[(x[:-1],x[-1]) for x in note[o[0]][1]]
                    if us[0][0][0]=='lay': c=c[:4]+(('opn',tuple(q for q in C[us[0][1]][2][1] if q)),) if c[4][0]=='opn' else c
                    tags.append(us[0][0][0] if o[1]=='rel' else nt(c,us))
                    if o[1]=='rel': nt(c,us)
                    C[o[0]]=c
                env.append(o[0])
            new=[ops[i][0] for i in range(a,b) if lu.get(ops[i][0],-1)>=b]; en=[]
            for r in new:
                ids[r]=s.reg((tag,r),A.regs[r],*A.bd[r])
                if not flat0(r): O.append(s.one(*A.bd[r],at(r),[(0,0,[size[r]])]))
                if note and not flat0(r): c=C[r]; tags.append(nt(c,[(('all',),r)])); C['e',r]=c
                if not flat0(r): env.append(('e',r))
            s.parts.append(([ids[r] for r in old],O,[(at(r if flat0(r) else ('e',r)),ids[r]) for r in new]))
            if note: s.notes.append((len(s.parts)-1,A,st0,tags,[C[e] for e in env[::-1]],[C[r if flat0(r) else ('e',r)] for r in new]))
            s.log.append((tag,a,b,sum(o[5] for o in ops[a:b] if o[1]=='st'),'%.0f'%(sum(w[a:b])/1e6)))
        return ids
    def masks(s,A,r):
        if A.hint.get(r) is None: return {0:2047}
        return {c:mu for c,mu,_ in A.hint[r][2]}
    def pack(s,ratio=2.0):
        """places of the switches.  A stage copies its number from its place on, so the numbers are made for steps of similar size;
        stages with the same gap 2^e share the lanes; large ones stand at the lane 0, small ones at the upper end.
        Returns [(planes, lanes, bytes with `planes` bits a lane)]"""
        its=sorted(s.items,key=lambda z:-z['m']); cl=[]
        for it in its:
            if cl and cl[-1][0]['m']<=ratio*it['m'] and sum(z['ns']*z['m']*.62 for z in cl[-1])<250*cl[-1][0]['m']: cl[-1].append(it)
            else: cl.append([it])
        out=[]; copied=0
        for c,l in enumerate(cl):
            P=[]
            for it in l:
                m,ns=it['m'],it['ns']; it['sh']=[None]*ns
                for q in range((ns+1)//2): P.append((m+(1<<q),it,q,ns-1-q) if q!=ns-1-q else (m,it,q,None))
            P.sort(key=lambda z:-z[0]); L=P[0][0]; free=[]
            for wd,it,q,q2 in P:
                for f in free:
                    if f[1]-f[0]>=wd: break
                else: f=[0,L,len(free)]; free.append(f)
                if wd*2>L or f[0]==0 and wd*4>L: a=f[0]; f[0]+=wd
                else: a=f[1]-wd; f[1]=a
                it['sh'][q]=(q,a,f[2]); copied+=L-a
                if q2 is not None: it['sh'][q2]=(q,a+(1<<q),f[2]); copied+=L-a
            n=len(free); assert n<=W_,n; bits=np.zeros((n,L),np.uint8)
            for it in l:
                m=it['m']; it['c']=c; ix=np.arange(m)
                for q,(e,a,b) in enumerate(it['sh']):
                    w=(it['sw']>>np.uint64(q)&np.uint64(1)).astype(np.uint8); assert not w[(ix>>e&1)==1].any() and not w[max(0,m-(1<<e)):].any(); bits[b,a:a+m]|=w
            out.append((n,L,np.packbits(bits.T.reshape(-1),bitorder='little').tobytes()))
        st=sum(z['m']*z['ns'] for z in s.items); s.info=('numbers',[(n,L) for n,L,_ in out],'place in lanes',sum(z[1] for z in out),'copied/stages %.2f'%(copied/st),'planes a lane %.1f'%(sum(z[0]*z[1] for z in out)/s.sizes['lanes']))
        return out
    def cleanN(s,r):
        for j,_,st0,*_ in s.notes:
            st,ops,_=s.parts[j]
            if any(c[0]=='start' and q==r for c,q in zip(st0,reversed(st))): mm=max([op[6] for op in ops if op[0]=='st']+[len(s.regs[i][0]) for i in st]); return 1<<max(1,(mm-1).bit_length())
    def lean_notes(s,name):
        """the notes for the parts of the change to labels, in the constructors of PMLabel.lean"""
        if not s.notes: return ''
        nl=lambda l:'['+', '.join(map(str,l))+']'; pr=lambda l:'['+', '.join('(%d, %d)'%tuple(x) for x in l)+']'
        tl=lambda t:'.one' if t[0]=='one' else '(.vec %d)'%t[1] if t[0]=='vec' else '(.opn %s)'%nl(t[1])
        def cl(c):
            k=c[0]
            if k in ('dead','waste','fin'): return '.'+k
            if k=='start': return '.start %s %s'%(pr(c[1]),tl(c[2]))
            if k=='fld': return '.fld %d %s %s %s'%(c[1],pr(c[2]),'none' if c[3] is None else '(some %s)'%nl(c[3]),tl(c[4]))
            return '.%s %s'%(k,tl(c[1]))
        us=lambda u:'.'+' '.join(map(str,u)); o=[]; par={}
        for j,A,st0,tags,fin,en in s.notes:
            if id(A) not in par:
                par[id(A)]=q='%s.par_%d'%(name,len(par)); W=[[(l,c) for l,c in w] for w in A.W]
                o.append('/-- The scalar products of the momenta as sums of labels. -/\ndef %s.products : List (List (List (Nat × Int))) :=\n  [%s]\n'%(name,',\n    '.join('['+', '.join(pr(x) for x in r)+']' for r in A.G)))
                o.append('/-- The scalar products, the transfer and the labels of the lines. -/\ndef %s : Par where\n  G := PackedSound.tab %s.products\n  W q := ([%s] : List (List (Nat × Int))).getD q []\n  ls := %s\n'%(q,name,', '.join(pr(x) for x in W),nl(A.ls)))
                m=s.meta; o.append('/-- The widths of the exponents in the register `r_%d`. -/\ndef %s.FY : List (Nat × Nat) := %s\n/-- The widths of the exponents in the register `r_%d`. -/\ndef %s.FX : List (Nat × Nat) := %s\n'%(m['Y'],name,pr(m['FY']),m['X'],name,pr(m['FX'])))
            q=par[id(A)]
            o.append('/-- The tags of the operations of the part %d. -/\ndef %s.tags_%d : List Tag := [%s]\n'%(j,name,j,',\n  '.join('.'+t if isinstance(t,str) else '.st (%s) [%s]'%(cl(t[0]),', '.join('(%s, %d)'%(us(u),i) for u,i in t[1])) for t in tags)))
            for nm,l in (('start',st0),): o.append('/-- The claims of the first registers of the part %d. -/\ndef %s.%s_%d : List Cl := [%s]\n'%(j,name,nm,j,', '.join(cl(c) for c in l)))
        done=set()
        for j,A,st0,tags,fin,en in s.notes:                    # the stored first registers have no other digits
            st,ops,_=s.parts[j]; mm=max([op[6] for op in ops if op[0]=='st']+[len(s.regs[i][0]) for i in st]); N=1<<max(1,(mm-1).bit_length())
            for c,r in zip(st0,reversed(st)):
                if c[0]!='start' or r in done: continue
                done.add(r); o.append('/-- The bits that must be zero in the register `r_%d` are zero. -/\ntheorem %s.clean_%d : clean %d (bad %s.%s %s) %s.r_%d = true := by decide +kernel\n'%(r,name,r,N,name,'FY' if c[2][0]=='one' else 'FX',tl(c[2]),name,r))
        o.append('collect_run %s %d %d\n/-- The table of the scalar products has the right form. -/\ntheorem %s.gram_ok : PackedSound.okGram %s.products = true := by decide +kernel\n'%(name,m['runparts'],m['parts'],name,name))
        o.append('/-- The claims and the tags lead from the registers `r_%d`, `r_%d` to the labels in `r_%d`. -/\ntheorem %s.labels_ok : PackedSound.okLab %s.par_0 %s.table %s.FY %s.FX %s.labels %d %d %d = true := by decide +kernel\n'%((m['Y'],m['X'],m['end'])+(name,)*6+(m['Y'],m['X'],m['end'])))
        return ''.join(o)
    def write(s,fn,name):
        cs=s.pack() if s.items else []; o=[]
        def nx(*a):
            for x in a:
                while x>31: o.append((x&31)+32); x>>=5
                o.append(x)
        def ms(l): nx(len(l)); [nx(*z) for z in l]
        def tree(R):
            if len(R)==1:
                c,mu,sz=R[0]
                if c<1<<40: nx(0,c,mu,sz[0])
                else: nx(1,sz[0])
                nx(len(sz)-1,*sz[1:]); return
            tot=sum(sum(r[2]) for r in R); a=0; i=0
            while i<len(R)-1 and (i==0 or 2*(a+sum(R[i][2]))<=tot): a+=sum(R[i][2]); i+=1
            nx(2,a); tree(R[:i]); tree(R[i:])
        def bt(R):
            if len(R)==1: nx(0,R[0][0],R[0][2][0]); return
            tot=sum(r[2][0] for r in R); a=0; i=0
            while i<len(R)-1 and (i==0 or 2*(a+R[i][2][0])<=tot): a+=R[i][2][0]; i+=1
            nx(1,a); bt(R[:i]); bt(R[i:])
        ds=[six(c[2]) for c in cs]; nc=len(cs); swc=sum(map(len,ds)); nx(nc,*[z for c in cs for z in c[:2]],len(s.regs))
        for rec,b,D,hd in s.regs:
            if not rec: nx(b,D,0,0,0,0,0,0); ds.append('0'); continue
            if hd=='target': nx(b,D,len(rec),0,1); ds.append(six(b''.join(r.to_bytes(32,'little') for r in rec))); continue
            (n,w0,p,vs,ks,of),x=s.dense(rec); nx(b,D,n,w0,p); ms(vs); ms(ks); nx(of); bt([[c,0,[m]] for c,m in hd]); ds.append(six(x))
        nx(len(s.parts))
        for st,ops,en in s.parts:
            mm=max([op[6] for op in ops if op[0]=='st']+[len(s.regs[i][0]) for i in st]); nx(1<<max(1,(mm-1).bit_length())); nx(len(st),*st); nx(len(ops))
            for op in ops:
                if op[0]=='rel': nx(0,op[1]); ms([(m,1 if sh>=0 else 0,abs(sh)) for m,sh in op[2]]); continue
                _,g,b,D,R1,terms,m,it,R=op; nx(1,g,b,D,R1,len(terms))
                for p,q,ins,i in terms:
                    nx(p,q,i); k=['one','vec','opn','cls','mon'].index(ins[0]); nx(k)
                    if k==1: nx(len(ins[1]),*ins[1]); nx(len(ins[2]),*ins[2])
                    elif k==4: nx(*ins[1:5])
                    elif k: nx(ins[1]); [nx(len(l),*l) for l in ins[2:]]
                if not R: nx(0); continue
                nx(1)
                if it: nx(len(it['sh']),it['c']); [nx(e,b+W_*a) for e,a,b in it['sh']]
                else: nx(0)
                tree(R)
            nx(len(en)); [nx(*z) for z in en]
        t=(np.array(o,np.uint8)+48).tobytes().decode(); nts=s.lean_notes(name); L=4000
        cut=lambda x:'\n'.join(x[i:i+L] for i in range(0,len(x),L))
        open(fn,'w').write(HEAD%(name_[2],name_[3],'trace_text %s r"%s"\nr"%s"\n\n'%(name,cut(t),cut(' '.join(ds)))+wrap(nts),name_[3])); print('notes',len(nts))
        print('text: program',len(t),'switches',swc,'registers',sum(map(len,ds))-swc,'records in registers',sum(len(r[0]) for r in s.regs),s.sizes,s.info,flush=True)
name_=['','','','']
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedReader

/-!
%s
-/

set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.%s.Runs
open QED.FourLoop.LineTrace QED.FourLoop.LineTrace.PackedTest
open QED.FourLoop.LineTrace.PackedTest.Lab

%s
end QED.FourLoop.GroupV.%s.Runs
"""
SETS=['','SetOne','SetTwo','SetThree','SetFour','SetFive','SetSix']
SET={l.split()[0]:SETS[i] for i in range(1,7) for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/set%d.lst')%i)}
def wrap(t):
    """lines of at most 100 characters; breaks only at spaces"""
    out=[]
    for l in t.split('\n'):
        ind=len(l)-len(l.lstrip())+2
        while len(l)>100:
            i=l.rfind(' ',ind+1,101)
            while l[i+1]=='+': i=l.rfind(' ',ind+1,i)   # `decide +kernel` stays together
            assert i>0,l[:120]
            out.append(l[:i]); l=' '*(ind+2)+l[i+1:]; ind=max(ind,2)
            if len(l)-len(l.lstrip())>8: l='        '+l.lstrip()
        out.append(l)
    return '\n'.join(out)

def word_file(rep_,F,fn,name,J,g,A,iY,iX,ie,k,n):
    """W_*.lean: the theorem (link/p2/pm/word/W377.lean) for this word: from the accepted parts to the labels"""
    pr=lambda l:'['+', '.join('(%d, %d)'%tuple(x) for x in l)+']'; w=J.word; ln=[]
    for i,c in enumerate(w):
        ln.append('.ph %d'%(ord(c)-65))
        if i==g: ln.append('.probe')
    kv={}
    for m,l in zip(J.act,J.li):
        q=tuple(i+1 for i in range(4) if m>>i&1); assert kv.setdefault(q,l)==l
    kv=[('[%s]'%', '.join(map(str,q)),l) for q,l in kv.items()]
    st=[c for _,A_,st0,_,_,_ in F.notes[:1] for c in st0]; FY=next(c[1] for z in F.notes for c in z[2] if c[0]=='start' and c[2][0]=='one'); FX=next(c[1] for z in F.notes for c in z[2] if c[0]=='start' and c[2][0]=='opn')
    qs=sorted({q for z in F.notes for c in z[2] if c[0]=='start' and c[2][0]=='opn' for q in c[2][1]}); cq=next(c[2][1] for z in F.notes for c in z[2] if c[0]=='start' and c[2][0]=='opn')
    import json,os
    F.meta=dict(claims=[int(F.regs[ie][1]),int(F.regs[ie][2])],records=len(F.regs[ie][0]),rep=rep_,set=name_[3],name=name,word=w,place=g,line=ln,num=kv,M=[pr2 for pr2 in A.G],FY=FY,FX=FX,Y=iY,X=iX,end=ie,runparts=k,parts=n,cleanY=F.cleanN(iY),cleanX=F.cleanN(iX),ls=A.ls); json.dump(F.meta,open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/text/meta/%s.json')%rep_,'w'))
def word(F,rep,job_,lim,ev,tag=''):
    w,g,st,rv=job_.split(':'); g=int(g); t=time.time(); J=job(w,g); B,X,Y,log=build(J,g,int(st),int(rv))
    B.hint={0:None,**{j+1:h for j,(_,_,h) in enumerate(B.steps)}}
    ids=F.program(tag+'r',B,[(j+1,'st',g_,prog,h,B.M[j][0]) for j,(g_,prog,h) in enumerate(B.steps)],{0:F.reg((tag+'r',0),B.regs[0],*B.bd[0])},[Y,X],lim)
    print(rep,job_,'run lanes',B.st['m'],'%.0f s'%(time.time()-t),flush=True)
    if not ev: return
    with ProcessPoolExecutor(2) as ex: one=lambda r:B.regs[r]; A,starts,end,lines,pos5,stat,inf=labels2(J,g,one(Y),one(X),B.bd[Y],B.bd[X],ev,ex)
    print('labels',A.st['m'],stat,'%.0f s'%(time.time()-t)); kk=[k+(c<<EX) for c,l in A.regs[end] for k,_ in l]; assert all(k>>p&31<16 for k in kk for p in pos5) and all(k&(7<<40)==0 and k<1<<79 for k in kk),'a field of the last register is 16 or more'     # Low, for the sum over a host
    print('largest field of the last register',max(k>>p&31 for k in kk for p in pos5)); print('bare list:',compare(rep,J,g,A,end,A.T,lines,pos5),flush=True)
    st={r:(prog,h,A.M[i][0]) for i,(r,_,prog,h) in enumerate(A.steps)}; A.hint={r:h for r,(_,h,_) in st.items()}
    F.program(tag+'l',A,[(r,'rel',*A.rel[r]) if r in A.rel else (r,'st',0,*st[r]) for r in range(len(starts),end+1)],{starts[0]:ids[Y],starts[1]:ids[X]},[r for r in (A.zero,end) if r is not None],lim)     # the relation is an empty register at the end of its part
    word_file(rep,F,name_[0],name_[1],J,g,A,ids[Y],ids[X],F.id[(tag+'l',end)],sum(1 for z in F.log if z[0]==tag+'r'),len(F.log))
if __name__=='__main__':
    # textgen4.py FOLDER LIM EVALS REP=JOB : FOLDER/QED/FourLoop/GroupV/Set*/Runs/Run*.lean and text/meta/REP.json
    import os; root,lim,ev,z=sys.argv[1:5]; t=time.time(); F=File(); rep,j=z.split('='); w,g=j.split(':')[:2]; name='run'+rep[1:]; fn='%s/QED/FourLoop/GroupV/%s/Runs/Run%s.lean'%(root,SET[rep],rep[1:]); os.makedirs(os.path.dirname(fn),exist_ok=True)
    name_[:]=[fn,name,"""# The run of `%s` with the external vertex in line %s

`%s` is a run of the packed test: the trace of the word and the change from scalar products to
labels. The first text has the program and the hints, the second one the registers and the switches;
`PackedReader` describes the form. The kernel accepts each part (`%s.part_j`). The claims `start_j`
and the tags `tags_j` say what the registers of the change to labels mean; the kernel accepts them
(`%s.labels_ok`). Written by a program."""%(w,g,name,name,name),SET[rep]]
    word(F,rep,j,float(lim)*1e6,int(ev),rep)
    print('parts (tag, operations, lanes, million lane-stages)',F.log); F.write(fn,name); print('%.0f s'%(time.time()-t))
