"""ver.py: the polynomials of cls.pkl on two other lines (M=2777, h=987654321012345); polynomials that are not determined by the first two lines are fitted again with all four; -> cls2.pkl"""
import pickle,collections
from flint import nmod_poly,fmpz_mat,fmpz_mpoly_ctx,Ordering
C=fmpz_mpoly_ctx.get(('h','M'),Ordering.lex); P=2**61-1; q=pickle.load(open('cls.pkl','rb')); ex=pickle.load(open('vex.pkl','rb')); Id=pickle.load(open('Id.pkl','rb')); LN=[((0,1388),(1,1234567890123457%P)),((0,2777),(1,987654321012345%P))]
def at(p,w,v):
    c=[0]*20
    for (i,j),x in p.items(): c[(i,j)[w]]+=x*pow(v,(j,i)[w],P)
    r=nmod_poly([x%P for x in c],P); return r*pow(int(r[r.degree()]),P-2,P)
D={}
for nm in ('vL','vR','vS'):
    dp=[nmod_poly(list(map(int,l.split())),P) for l in open(nm+'.dp')]
    for l in open(nm+'.dn'):
        a,b,c=l.split(' | '); a=a.split(); b=list(map(int,b.split())); c=list(map(int,c.split()))
        if min(b[2],c[2])<6: print('not resolved',a[:2]); continue
        D[a[0],int(a[1])]=(dp[b[1]],dp[c[1]])
def test(p2,only=None):
    bad=collections.Counter(); good=collections.Counter()
    for k,(dh,dm) in D.items():
        for w,d in ((0,dh),(1,dm)):
            r=nmod_poly([1],P)
            for c,e in ex[k].items(): r*=at(p2[c],w,(2777,987654321012345%P)[w])**e
            for c in ex[k]: (good if r==d else bad)[c]+=1
    return good,bad
g,b=test(q); never=[c for c in q if not g[c]]; print('items',len(D),'classes confirmed on the new lines',len(q)-len(never),'not confirmed',len(never))
# fit the rest again: remainder of an item after the confirmed classes
for rnd in range(4):
    prog=False
    for c in list(never):
        its=[k for k in D if c in ex[k] and not any(x in never and x!=c for x in ex[k])]
        if not its: continue
        k=its[0]; e=ex[k][c]; R=[]
        for w,d in ((0,D[k][0]),(1,D[k][1])):
            r=d
            for x,y in ex[k].items():
                if x!=c: r2,rm=divmod(r,at(q[x],w,(2777,987654321012345%P)[w])**y); assert rm==0; r=r2
            fs=nmod_poly([1],P)
            for f,m in r.factor()[1]: assert m%e==0; fs*=f**(m//e)
            R.append(fs)
        a=nmod_poly([1],P); bb=nmod_poly([1],P)
        for x,i in Id.items():
            if i==c:
                w,f=x; pf=nmod_poly([(-f[0]*pow(f[1],P-2,P))%P,1],P) if f[0]!='deg' else nmod_poly(list(f[2]),P)
                if w==0: a*=pf
                else: bb*=pf
        cond=[(0,1388,a),(1,1234567890123457%P,bb),(0,2777,R[0]),(1,987654321012345%P,R[1])]; da,db=a.degree(),bb.degree(); mon=[(x,y) for x in range(da+1) for y in range(db+1)]; n=len(mon); eq=[]
        for w,v,p in cond:
            dg=p.degree(); rr=[nmod_poly([0]*x+[1],P)%p for x in range((da,db)[w]+1)]
            for t in range(dg): eq.append([int(rr[m[w]][t])*pow(v,m[1-w],P)%P for m in mon])
        K=2**90; m=len(eq); B=[[int(i==j) for j in range(n)]+[K*eq[t][i] for t in range(m)] for i in range(n)]+[[0]*n+[K*P*int(t==d) for d in range(m)] for t in range(m)]
        Rm=fmpz_mat(B).lll(); v=[int(Rm[0,j]) for j in range(n+m)]; w2=[int(Rm[1,j]) for j in range(n)]; assert not any(v[n:]); q[c]={k_:x for k_,x in zip(mon,v) if x}; print('again',c,'deg',da,db,'largest',max(map(abs,v)),'next',max(map(abs,w2)),'items with it',len(its)); never.remove(c); prog=True
        ff=C.from_dict(q[c]).factor()[1]; print('   ',' | '.join(str(f)[:300] for f,_ in ff))
    if not prog: break
g,b=test(q); print('after the new fit: confirmed',sum(1 for c in q if g[c]),'items with an error in some class',sum(1 for c in q if b[c]),'left',never); pickle.dump(q,open('cls2.pkl','wb'))
print('fewest confirming tests of a class',min(g[c] for c in q))
