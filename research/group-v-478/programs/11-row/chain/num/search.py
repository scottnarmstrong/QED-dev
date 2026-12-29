"""search.py OUT: the row at its two starting points (1 - X and -1/XI), found by a fixed rule -> row/row_OUT.pkl, log of all decisions -> row/search_OUT.json.
Unknown: the row lam at 1 - X, the row mu at -1/XI, the number v. All conditions are linear. The rule:
1. Needed conditions: `constants` (the row gives the target for every solution that is regular at the end), `z=1` (exact class at the shell), `-inf` (class at infinity, the files in `infinity`, the smallest poles first; the first consistent one is taken), `inner` (the row does not see the singular solution at the inner points). They must be consistent, otherwise there is no row of this form.
2. Wished conditions, in the order of `wishes` in the set file. Each entry is a list of choices, the strongest first; the first choice that is consistent with all accepted conditions is taken, the others are not tried. If none is consistent, the wish is left out.
3. Consistent: after the elimination the right sides of the equations without pivot are below 10^LOW; not consistent: above 10^HIGH. Anything between stops the program: the precision is not enough for a decision.
4. Of all rows that satisfy the accepted conditions the one with the smallest sum of squares is taken.
The number v is printed at the end. It decides nothing and is compared with nothing."""
from cfg import *
import sys,pickle,time,json; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import arb,arb_mat,ctx; ctx.prec=330; t0=time.time(); OUT=sys.argv[1]; Q=CF['numbers']['search']; X,XI,hy,hn,m=Q['X'],Q['XI'],Q['height'],Q['height_far'],Q['constants'] or pickle.load(open('w/W0_%s.pkl'%open('w/sol_above.txt').readline().split('z = ')[1].split()[0],'rb'))[0][1]; n=NALL; LOW,HIGH=Q.get('low',-45),Q.get('high',-10); PIV=1e-38
say=lambda *a:print(*a,'%.0f s'%(time.time()-t0),flush=True)
def rd(fn,n):
    b=open(fn,'rb').read(); assert len(b)==n*m*80,(len(b),n); return [[dec(b[80*(i*m+j):80*(i*m+j)+40]) for j in range(m)] for i in range(n)]
def loc(fn,n):
    c=[]
    for sp,w,v in pickle.load(open(fn,'rb')): v=[arb(x) for x in v]; c+=[[v[i*w+j] for i in range(n)] for j in range(w)]
    return c
def two(fn,n):
    b=open(fn,'rb').read(); k_=len(b)//n//80; assert len(b)==n*k_*80; return [[dec(b[80*(i*k_+j)+k:80*(i*k_+j)+k+40]) for i in range(n)] for j in range(k_) for k in (0,40)]
tr=lambda A:arb_mat(A.ncols(),A.nrows(),[A[i,j] for j in range(A.ncols()) for i in range(A.nrows())]); mx=lambda l:max([abs(float(x)) for x in l]+[0.])
Z0=open('w/sol_above.txt').readline().split('z = ')[1].split()[0]; S0=[arb(x) for x in pickle.load(open('w/W0_%s.pkl'%Z0,'rb'))[0][2]]; SP,ix=pickle.load(open('row/clo.pkl','rb')); nn=len(ix); NP=len(SP); NU=NP+nn+1
Ur=rd('w/U_%s_%s.bin'%(X,hy),n); Nr=rd('w/UN_%s_%s.bin'%(XI,hn),nn); q=pickle.load(open('w/N_0_%s.pkl'%Z0,'rb'))[0]; S1=arb_mat(nn,m,[arb(x) for x in q[2]]); R=arb_mat(nn,m,[S0[i*m+j] for i in ix for j in range(m)])
sc=arb_mat(m,m,[int(a==b)/arb(mx([S1[i,a] for i in range(nn)])) for a in range(m) for b in range(m)]); T=S1*sc; G=(sc*((tr(T)*T).solve(tr(T)*R))).mid(); Nr=(arb_mat(nn,m,[x for r in Nr for x in r])*G).mid(); us=[1/arb(mx([S0[i*m+j] for i in range(n)])).mid() for j in range(m)]
Lz=lambda g:g+[arb(0)]*(nn+1); Rz=lambda g:[arb(0)]*NP+g+[arb(0)]
def group(w):
    """the equations (row, right side) of one condition"""
    k=w[0]; o=[]
    if k=='constants': return [([Ur[i][j]*us[j] for i in SP]+[Nr[i,j]*us[j] for i in range(nn)]+[-S0[TAD*m+j]*us[j]],arb(0)) for j in range(m)]
    if k=='z=1':
        D1=pickle.load(open(Q['shell'][0],'rb')); W1=loc(Q['shell'][1],NP); assert len(W1)==len(D1['vals']); return [(Lz(c),arb(p)/q) for c,(p,q) in zip(W1,D1['vals'])]
    if k=='-inf': return [(Rz(c),arb(0)) for c in loc(Q['infinity'][w[1]],nn)]
    if k=='inner' and Q.get('local'):          # files of local.py: column 0 is the solution without a turn
        for sub,Z in ((NB,Lz),(NA,Rz)):
            for p in json.load(open('row/points.json'))[sub]['points']:
                if 0<float(p['s'])<1 if sub==NB else float(p['s'])<0: c=pickle.load(open('row/sing_%s_%s.pkl'%(sub,p['name']),'rb'))['cols'][0]; o+=[(Z([arb(x[a]) for x in c]),arb(0)) for a in (0,1)]
        return o
    if k=='inner':
        for s in Q['inner_below']: f=pickle.load(open('row/wend_%s_%s.pkl'%(s,X),'rb'))['F']; o+=[(Lz([arb(f[i][a]) for i in SP]),arb(0)) for a in (0,1)]
        for s in Q['inner_above']: f=pickle.load(open('row/wendN_%s_%s.pkl'%(s,XI),'rb'))['F']; o+=[(Rz([arb(x[a]) for x in f]),arb(0)) for a in (0,1)]
        return o
    if k=='0+':
        G0=two(Q['zero_below'],NP)
        if w[1]==0: return [(Lz(g),arb(0)) for g in G0]
        X1=[x for x in pickle.load(open('row/np_%s_pole%d.pkl'%(NB,w[1]),'rb')).values()]; assert len(X1)==1 and X1[0][0]*2==len(G0)
        for a in range(X1[0][1]):
            for k_ in (0,1):
                g=[arb(0)]*NP
                for (i,j),(p_,q_) in X1[0][2].items():
                    if j==a: g=[x+y*p_/q_ for x,y in zip(g,G0[2*i+k_])]
                o.append((Lz(g),arb(0)))
        return o
    if k=='0-': return [(Rz(g),arb(0)) for g in two(Q['zero_above'],nn)]
    if Q.get('local'): C_=pickle.load(open('row/sing_%s_%s.pkl'%(NB if k=='lp' else NA,w[1]),'rb'))['cols'][:w[2]+1]
    else: C_=pickle.load(open({'lp':'row/lpe_%s.pkl','ln':'row/lpe%s_%%s.pkl'%NA}[k]%w[1],'rb'))['cols'][:w[2]+1]
    return [((Lz if k=='lp' else Rz)([arb(x[a]) for x in c]),arb(0)) for c in C_ for a in (0,1)]
def clean(g):
    o=[]
    for r,b in g:
        s=mx(r)
        if s<1e-50: assert abs(float(b))<1e-50; continue
        o.append(([(x/arb(s)).mid() for x in r],(b/arb(s)).mid()))
    return o
ech=[]; kept=[]; allr=[]            # echelon form [(pivot column, row with right side)], the original rows with a pivot, all accepted rows
def attempt(g):
    """elimination of a group behind the accepted ones: (new echelon rows, numbers of the rows with a pivot, largest right side without pivot, smallest pivot)"""
    B=[r+[b] for r,b in g]
    for j,p in ech:
        for a in range(len(B)):
            if B[a][j]!=0:
                f=B[a][j]; B[a]=[(x-f*y).mid() if y!=0 else x for x,y in zip(B[a],p)]; B[a][j]=arb(0)
    act=list(range(len(B))); new=[]; num=[]; small=9.
    while act:
        p,i,j=max((abs(float(B[i][j])),i,j) for i in act for j in range(NU))
        if p<PIV: break
        small=min(small,p); act.remove(i); num.append(i); iv=1/B[i][j]; P=[(x*iv).mid() for x in B[i]]; P[j]=arb(1); new.append((j,P))
        for a in act:
            if B[a][j]!=0: f=B[a][j]; B[a]=[(x-f*y).mid() if y!=0 else x for x,y in zip(B[a],P)]; B[a][j]=arb(0)
    return new,num,mx([B[a][NU] for a in act]),small,mx([B[a][j] for a in act for j in range(NU)])
dec_=[]
def test(w,need):
    g=clean(group(w)); new,num,rest,small,zero=attempt(g); e=float(math.log10(rest)) if rest else -99.; ok=e<LOW; dec_.append(dict(condition=w,equations=len(g),new=len(num),rest='%.1e'%rest,smallest_pivot='%.1e'%small,largest_entry_below='%.1e'%zero,accepted=ok)); say('needed' if need else 'wished',w,'equations',len(g),'new',len(num),'smallest pivot %.1e, next %.1e'%(small,zero),'right sides without pivot %.1e'%rest,'ACCEPTED' if ok else 'not consistent')
    if not ok and e<HIGH: raise SystemExit('no decision: %.1e lies between the two limits'%rest)
    if ok: ech.extend(new); kept.extend(g[i] for i in num); allr.extend(g)
    return ok
for W in ([['constants']],[['z=1']],[['inner']],[['-inf',a] for a in range(len(Q['infinity']))]):      # any() stops at the first consistent choice
    if not any(test(w,True) for w in W): raise SystemExit('the needed conditions have no common row: '+W[0][0])
for W in Q['wishes']:
    for w in W:
        if test(w,False): break
A=arb_mat(len(kept),NU,[x for r,_ in kept for x in r]); b=arb_mat(len(kept),1,[x for _,x in kept]); At=tr(A); s=(At*(A*At).mid().solve(b).mid()).mid(); left=mx([sum((x*s[k,0] for k,x in enumerate(r)),arb(0))-c for r,c in allr]); lam=[arb(0)]*n
for a,i in enumerate(SP): lam[i]=s[a,0]
mu=[-s[NP+i,0] for i in range(nn)]; v=s[NU-1,0]                     # the row above is v e - mu: the sign is changed here
say('unknowns',NU,'conditions',len(kept),'left over in all accepted equations %.1e'%left,'largest entries %.3e, %.3e'%(mx(lam),mx(mu)))
f_=[x.str(80,radius=False) for x in lam]; g_=[x.str(80,radius=False) for x in mu]; pickle.dump(dict(X=X,XI=XI,lam=f_,mu=g_,v=v.str(80,radius=False),sign='mu changed'),open('row/row_%s.pkl'%OUT,'wb')); json.dump(dict(decisions=dec_,left='%.1e'%left,largest=[mx(lam),mx(mu)],v=v.str(75,radius=False)),open('row/search_%s.json'%OUT,'w'),indent=1); say('v =',v.str(75,radius=False))
