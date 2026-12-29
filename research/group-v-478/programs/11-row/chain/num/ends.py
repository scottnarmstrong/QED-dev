"""ends.py inf|0 : the weights of the further rows at the end (EndData), with an exact copy of the Lean tests of RowEndTest, RowEndLimit. -> row/trial/end_inf.pkl, end_sh.pkl"""
from cfg import *
import sys,json,pickle,re,time; from fractions import Fraction as Fr; from flint import fmpq,fmpz,fmpz_poly,fmpq_poly; t0=time.time(); say=lambda *a:print(*a,'%.0f s'%(time.time()-t0),flush=True)
END=sys.argv[1]; far=END=='inf'; sub,ch0,LEG=(NA,'B',CF['rows']['above']['end']) if far else (NB,'A',CF['rows']['below']['end']); V='row/trial/'; ch=json.load(open(V+'changes.json'))[sub]; N=json.load(open(V+'sys_%s.json'%sub))['N']
FN=lines(); num=[int(f[1]) for f in FN]
tab={int(k):v for k,v in json.load(open(CF['numbers']['exponents'])).items()}; conv=[tab[i][0]=='true' for i in num]; rate=[10**6 if tab[i][2] else int(tab[i][1]) for i in num]; unk=[bool(tab[i][2]) for i in num]
S=[{int(i):[Fr(x) for x in c] for i,c in r.items()} for r in ch['S']]
if far: P=[min(rate[i] for i in r) for r in S]; con=[any(unk[i] for i in r) for r in S]; P=[p if p<10**6 else 16 for p in P]; pf=rate
else:
    g=[0 if c else 1 for c in conv]; pf=[4 if c else -1 for c in conv]; assert all(all(c[0]==0 for c in [r[i]]) for r in S for i in r if g[i]); P=[min([pf[i]+16*g[i] for i in r]+[16]) for r in S]; con=[any(r[i][0]!=0 for i in r) for r in S]
    assert all(conv[i]==con[j] for j,r in enumerate(S) for i in r if r[i][0]!=0)
R=pickle.load(open(V+'rows_%s.pkl'%ch0,'rb')); X={(i,k):(lead,row) for i,k,lead,row in R['rows']}
pr=pickle.load(open(V+'pairs_%s.pkl'%LEG,'rb'))['res']; EX=V+'extra_%s.pkl'%LEG; import os
extra=pickle.load(open(EX,'rb')) if os.path.exists(EX) and len(sys.argv)>2 else {}      # rows theta^0 F_i: {s: {(i,0,k0): {log: value}}}
if extra:
    os.environ['TRIAL']=V; sys.path.append(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import gen; so=gen.bases(*gen.changes(sub),None)
    for s in extra:
        lp,sol=pr[s]
        for u,v in extra[s].items():
            w=sol.setdefault(u,{}); l,r=so[u[0]]; X[u[0],0]=(gen.L(l),{j:gen.L(x) for j,x in r.items()})
            for t,x in v.items(): q=lp.index(t); w[q]=w.get(q,fmpq(0))+x
use=sorted({(i,a) for s in pr for (i,a,_) in pr[s][1]}); assert all(u in X for u in use),[u for u in use if u not in X]; T_=[(pf[i] if pf[i]<10**6 else 16) if a else ((0 if unk[i] else rate[i]) if far else (0 if conv[i] else pf[i])) for i,a in use]
L=pickle.load(open(V+'leg_%s.pkl'%LEG,'rb')); T=json.load(open(V+'sys_%s.json'%sub)); d=max([len(x)-1 for u in use for x in [X[u][0]]+list(X[u][1].values())]); say(LEG,'rows',len(use),'degree',d,'con',sum(con),'P',sorted(set(P)))
def cv(l,Q,Rr):
    return fmpz_poly([0]*(d-len(l)+1)+[c*Q**i*Rr**(d-i) for i,c in reversed(list(enumerate(l)))]) if far else fmpz_poly([c*Q**(d-i)*Rr**i for i,c in enumerate(l)])
val=lambda p:next((i for i,c in enumerate(p.coeffs()) if c!=0),10**9); lcm=lambda a,b:a*b//fmpz(a).gcd(b)
def sinv(p,n):  # 1/p up to the order n, p(0) != 0
    c=[fmpq(int(x)) for x in p.coeffs()]; q=[1/c[0]]
    for k in range(1,n): q.append(-sum((c[a]*q[k-a] for a in range(1,min(k,len(c)-1)+1)),fmpq(0))/c[0])
    return q
heads=[]; miss={}; out=dict(use=use,Xs=[(X[u][0],sorted(X[u][1].items())) for u in use],P=P,T=T_,con=con,d=d,blocks=[]); dl=d if far else 0
raw=[]
for B in L['blocks']:
    s,a0=B['s0'],B['a0']; lp,sol=pr.get(s,([],{})); Q,Rr=B['Q'],B['R']; rx=fmpq(Rr,Q)            # x = z R/Q in both cases
    CV=[(cv(X[u][0],Q,Rr),{j:cv(p,Q,Rr) for j,p in X[u][1].items()}) for u in use]; qq=(Rr if far else Q)**d; om=[]
    for e,u in enumerate(use):
        ld,row=CV[e]; v0=val(ld); ws={}
        c={}
        for (i,a,k0),v in sol.items():
            if (i,a)==u:
                for q,x in v.items(): c.setdefault(lp[q],{})[k0]=x*rx**k0
        if not c: om.append({}); continue
        # weight = c(z) * z^dl * qq / ld(z); allowed: (exponent + s/2) + P_j/16 > 0, or > 0 for con
        need=max((Fr(0) if con[j] else -Fr(P[j],16))-Fr(s,2)-val(p)+dl for j,p in row.items() if val(p)<10**8); kt=int(need//1)+1      # exponents < kt are needed (kt excluded only if > need)
        kt=int(need//1)+1; n=kt-(min(k for c1 in c.values() for k in c1)+dl-v0)+1
        iv=sinv(fmpz_poly(ld.coeffs()[v0:]),max(n,1))
        for l,c1 in c.items():
            for k,x in c1.items():
                for m,y in enumerate(iv):
                    o=k+dl-v0+m
                    if o<=need: ws.setdefault(l,{}); ws[l][o]=ws[l].get(o,fmpq(0))+x*y*qq
        om.append({l:{o:y for o,y in w.items() if y!=0} for l,w in ws.items()})
    raw.append((B,CV,qq,om))
M=max([0]+[-o-B['a0'] for B,_,_,om in raw for w in om for c in w.values() for o in c]); out['M']=M; m=M+dl; say('M',M)
b0=lambda f,n:all(f(i) for i in range(n))
for B,CV,qq,om in raw:
    s,a,PP,Q,Rr=B['s0'],B['a0'],B['P'],B['Q'],B['R']; nt=len(B['u'][0]); den=1
    # w: (o, lists) with omega = 1/(den 2^P) z^(-M-a) sum log^t z^o u_t
    W=[]
    for w in om:
        if not any(w.values()): W.append((0,[])); continue
        lo=min(o for c in w.values() for o in c); W.append((lo+M+a,[[(w.get(t,{}).get(lo+i,fmpq(0)))*2**PP for i in range(max(w[t])-lo+1)] if w.get(t) else [] for t in range(nt)]))
    for o,l in W:
        for t in l:
            for x in t: den=lcm(den,x.q)
    W=[(o,[[int((x*den).p) for x in t] for t in l]) for o,l in W]; den=int(den)
    # the polynomials of the row
    D=B.get('D') or None; ok=True; bad=[]; KK={}; wt={}
    E=[B['q'][j] if far else 0 for j in range(N)]; KM=len(B['u'][0][0][0]); 
    ej=[fmpz_poly([int(x) for x in T['cols'][j]['e'][0][0]] if isinstance(T['cols'][j]['e'][0][0],list) else [int(x) for x in T['cols'][j]['e'][0]]) for j in range(N)]
    comb=[[fmpz_poly([0]) for t in range(nt)] for j in range(N)]
    for (o,l),(ld,row) in zip(W,CV):
        for t,u in enumerate(l):
            up=fmpz_poly([0]*o+u)
            for j,p in row.items(): comb[j][t]+=up*p
    mx=0; cn=0
    for j in range(N):
        # row component: 2^-P x^? sum z^-a sqrt(z)^s log^t z u e_j ; exact series of lambda_j * z^a / sqrt(z)^s = 2^-P * sum_k r_k z^k
        dg=ej[j].degree(); c=ej[j].coeffs(); 
        # e_j(t): t = Q/(R z) far, R z/Q near. Times t^-q far.
        ser=[(E[j]-k,fmpq(int(ck))*fmpq(Q,Rr)**(k-E[j])) for k,ck in enumerate(c)] if far else [(k,fmpq(int(ck))*fmpq(Rr,Q)**k) for k,ck in enumerate(c)]
        num_=(2*16*(a+m)-16*s-2*P[j])//32+1; num_=max(num_,0); cnum=a+m-s//2; hasC=s%2==0 and s//2<=a+m
        for t in range(nt):
            up=B['u'][j][t][0]; n=num_; isC=con[j] and hasC and t==0
            if con[j] and hasC: assert num_<=cnum
            if isC: n=cnum+1
            # compare up to total index i < n in the scale of comb: lambda z^(a+m) den 2^P qq
            for i in range(n):
                o=i-m; r=fmpq(0)
                for k,ck in ser:
                    if 0<=o-k<len(up) and ck!=0 and up[o-k]: r+=ck*int(up[o-k])
                r=r*den*qq; k=comb[j][t][i] if i<=comb[j][t].degree() else 0; cn+=1
                if isC and i==cnum:
                    y=(r-fmpq(k))/(fmpq(den)*fmpq(2)**PP*qq)
                    if y!=0: wt[j]=y
                elif r!=k: ok=False; miss.setdefault((s,t,i-m-a),{})[j]=(r-k)/den/fmpq(2)**PP/qq; bad.append((j,t,i-m-a,float(Fr(int((r-k).p),int((r-k).q))/den/2**PP/qq)))
    # further rows
    for e,((o,l),(ld,row)) in enumerate(zip(W,CV)):
        n=max((32*(a+m)-16*s-2*T_[e])//32+1,0)
        for u in l:
            p=fmpz_poly([0]*o+u)*ld
            if any(p[i]!=0 for i in range(min(n,p.degree()+1))): ok=False; bad.append(('row',use[e]))
    out['blocks'].append(dict(den=den,w=W,wt=wt,s=s,a=a,PP=PP)); say('block s=%d'%s,'conditions',cn,'all satisfied' if ok else ('NOT satisfied %d'%len(bad),bad[:12]),'bits of den',den.bit_length(),'largest number',max([abs(x).bit_length() for o,l in W for t in l for x in t]+[0]),'length of u',max([len(t) for o,l in W for t in l]+[0]),'numbers',sum(len(t) for o,l in W for t in l),'constants',[(j,'%.8g'%float(Fr(int(x.p),int(x.q)))) for j,x in wt.items()][:8])
# what is missing, in the functions F
for (s,t,o),r in sorted(miss.items()):
    z={}
    for j,x in r.items():
        for i,c in S[j].items():
            for k,y in enumerate(c):
                if y!=0: z[i,k]=z.get((i,k),fmpq(0))+x*fmpq(y.numerator,y.denominator)
    z={u:x for u,x in z.items() if x!=0}; say('missing: block',s,'log^',t,'order',o,'functions H',len(r),'-> functions F',[(i,'t^%d'%k,'P',pf[i],'con' if (unk[i] if far else conv[i]) else '') for i,k in sorted(z)][:30],len(z))
ex={}
for (s,t,o),r in miss.items():
    Q,Rr=next((B['Q'],B['R']) for B in L['blocks'] if B['s0']==s)
    for j,x in r.items():
        for i,c in S[j].items():
            for k,y in enumerate(c):
                if y!=0: w=ex.setdefault(s,{}).setdefault((i,0,o+(-k if far else k)),{}); w[t]=w.get(t,fmpq(0))+x*fmpq(y.numerator,y.denominator)*fmpq(Q,Rr)**o
for s in ex: ex[s]={u:v for u,v in ((u,{t:x for t,x in v.items() if x!=0}) for u,v in ex[s].items()) if v}
if miss and len(sys.argv)<=2: pickle.dump(ex,open(EX,'wb')); say('rows of the functions themselves:',sorted({u[0] for s in ex for u in ex[s]}))
# weights of the functions of the path
wF={}
for b in out['blocks']:
    for j,x in b['wt'].items():
        for i,c in S[j].items():
            if c[0]!=0: wF[i]=wF.get(i,fmpq(0))+x*fmpq(c[0].numerator,c[0].denominator)
wF={i:x for i,x in wF.items() if x!=0}; out['wF']=wF; say('weights of the functions',len(wF),[(i,num[i],'%.12g'%float(Fr(int(x.p),int(x.q)))) for i,x in sorted(wF.items())][:9]); pickle.dump(out,open(V+'end_%s.pkl'%LEG,'wb'))
