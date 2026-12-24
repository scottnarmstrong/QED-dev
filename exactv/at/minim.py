"""cost of the order checks of an exported family, and the reduced certificate:
 hot = monomials of a term that have order 0 on some non-flat ray, cold = the rest.
 Dominance: (i) monomial M = S * (atoms that are >=0 on all non-flat rays of the term) needs no own test; (ii) a ray whose (base,atom orders) is componentwise >= that of a tested ray needs no own test."""
import json,sys
def load(fn): return json.load(open(fn))
dt=lambda a,b:sum(x*y for x,y in zip(a,b))
def analyse(J):
    P,A,T,R,NU=J['P'],J['atoms'],J['terms'],J['rays'],J['nu']; out=[]
    for i,X in enumerate(T):
        at=sorted({a for _,m in X['num'] for a,k in m}); M=[tuple(dict(map(tuple,m)).get(a,0) for a in at) for _,m in X['num']]; nf=[]
        for r,Q in enumerate(R):
            oP=Q['oP']
            if any(oP[a]<oP[b] for a,b in X['ex']): continue
            nf.append((r,dt(NU,Q['v'])-2*oP[X['u']],tuple(Q['oN'][a]-oP[A[a][1]] for a in at)))
        O={r:[b+dt(m,o) for m in M] for r,b,o in nf}; assert all(min(v)>=0 for v in O.values())
        hot={j for v in O.values() for j,z in enumerate(v) if z==0}; crit=[r for r,v in O.items() if min(v)==0]
        pos=[k for k in range(len(at)) if all(o[k]>=0 for _,_,o in nf)]
        def skel(js):
            S=[]
            for m in sorted({M[j] for j in js},key=sum):
                if not any(all((m[k]>=s[k]) if k in pos else m[k]==s[k] for k in range(len(at))) for s in S): S.append(m)
            return S
        def minv(V):
            V=sorted(set(V),key=lambda z:(z[0]+sum(z[1]))); W=[]
            for b,o in V:
                if not any(b>=b2 and all(x>=y for x,y in zip(o,o2)) for b2,o2 in W): W.append((b,o))
            return W
        cold=[j for j in range(len(M)) if j not in hot]; Sc,Sh=skel(cold),skel(hot); Vc=minv([(b,o) for _,b,o in nf]); Vh=minv([(b,o) for r,b,o in nf if r not in crit])
        ev=lambda S,V:all(b+dt(s,o)>=1 for s in S for b,o in V)
        okc=ev(Sc,Vc); okh=ev(Sh,Vh)
        G={}
        for j in range(len(M)): G.setdefault(tuple(r for r in crit if O[r][j]==0),[]).append(j)
        c1=c2=0; okg=True; gl=[]
        for rs,js in sorted(G.items()):
            S_=skel(js); V_=minv([(b,o) for r,b,o in nf if r not in rs]); c1+=len(js)*len(rs); c2+=len(S_)*len(V_); okg&=ev(S_,V_); gl.append(dict(rays=list(rs),mon=js,skeleton=[[[a,k] for a,k in zip(at,s) if k] for s in S_],vectors=[[b,list(o)] for b,o in V_]))
        out.append(dict(groups=len(G),eq0=c1,dom=c2,okg=okg,_g=gl,_at=at,_pos=[at[k] for k in pos],i=i,name=X['name'],n=len(M),atoms=len(at),nf=len(nf),before=len(M)*len(nf),hot=len(hot),crit=len(crit),skc=len(Sc),vc=len(Vc),skh=len(Sh),vh=len(Vh),okc=okc,okh=okh,scan=len(hot)*len(crit),after=len(hot)*len(crit)+len(Sc)*len(Vc)+len(Sh)*len(Vh),div=len(M),_hot=sorted(hot),_sum0=sum(z==0 for r in crit for z in O[r])))
    return out
if __name__=='__main__':
    J=load(sys.argv[1]); S=analyse(J); tot=lambda k:sum(s[k] for s in S)
    print('term monomials hot groups | before | scan+dominance | grouped: equalities + inequalities')
    for s in S: print(s['name'],s['n'],s['hot'],s['groups'],'|',s['before'],'|',s['after'],'|',s['eq0'],s['dom'],'ok',s['okc'],s['okh'],s['okg'])
    print(J['family'],'monomials',tot('n'),'hot',tot('hot'),'| order evaluations before',tot('before'),'after',tot('after'),'(of which scans on critical rays',tot('scan'),') + one division per monomial',tot('div'))
    print('grouped: equalities',tot('eq0'),'inequalities',tot('dom'),'groups',tot('groups'),'max groups',max(s['groups'] for s in S))
    if len(sys.argv)>2: json.dump(dict(family=J['family'],terms=[dict(name=s['name'],atoms=s['_at'],nonneg_atoms=s['_pos'],groups=s['_g']) for s in S]),open(sys.argv[2],'w'),separators=(',',':'))
