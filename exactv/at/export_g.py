"""JSON with the content of he6's Data and Ray (SetEThmRDefs): P, atoms, nu, terms ; rays v,oP,ms,oN,rep,cls. All coefficients integers (global factor SCALE)."""
from build2_g import *
import json,math
def export(P,AT_,TERMS,NU,RAYS,fn):
    use=[]
    def pi(k):
        if k not in use: use.append(k)
        return use.index(k)
    ORD=list(AT_); T=[]; L=math.lcm(*[c.denominator for t in TERMS for co in t[3].values() for c in co.values()]); ai={a:i for i,a in enumerate(ORD)}
    for nm,U,ex,N_,s in TERMS:
        num=[]
        for m,co in N_.items(): num.append([[int(co.get(k,0)*L*s) for k in range(max(co)+1)],[[ai[a],k] for a,k in m]])
        T.append(dict(name=nm,u=pi(U),ex=[[pi(a),pi(b)] for a,b in ex],num=num))
    atoms=[[sorted([list(e),c] for e,c in AT_[a][0].items()),pi(AT_[a][1])] for a in ORD]; PL=[sorted([list(e),c] for e,c in P[k].items()) for k in use]
    ld=lambda p,w:lead({tuple(e):c for e,c in p},w); R_=[]
    for w in RAYS:
        lp=[ld(p,w) for p in PL]; la=[ld(a[0],w) for a in atoms]; ms=[sum(1<<i for i,(e,c) in enumerate(p) if sum(x*y for x,y in zip(e,w))==lp[k][0]) for k,p in enumerate(PL)]
        rep=[]; reps=[]
        for i,a in enumerate(atoms):
            if la[i][1]==lp[a[1]][1]: rep.append(0); continue
            for r in reps:
                if pmul(la[i][1],lp[atoms[r][1]][1])==pmul(la[r][1],lp[a[1]][1]): rep.append(r+1); break
            else: rep.append(i+1); reps.append(i)
        cls=[]
        for i,X in enumerate(T):
            if any(lp[a][0]<lp[b][0] for a,b in X['ex']): continue
            nu_,de={},{(0,)*len(w):1}
            for a,b in X['ex']:
                if lp[a][0]==lp[b][0]: nu_=padd(pmul(nu_,lp[b][1]),pmul(lp[a][1],de)); de=pmul(de,lp[b][1])
            for c in cls:
                if c[0]==lp[X['u']][1] and pmul(nu_,c[2])==pmul(c[1],de): c[3].append(i); break
            else: cls.append([lp[X['u']][1],nu_,de,[i]])
        R_.append(dict(v=list(w),oP=[x[0] for x in lp],ms=ms,oN=[x[0] for x in la],rep=rep,cls=[c[3] for c in cls]))
    json.dump(dict(family='f3g',scale=L,Pnames=use,atomnames=ORD,P=PL,atoms=atoms,nu=NU,terms=T,rays=R_),open(fn,'w'),separators=(',',':')); return L,len(PL),len(atoms)
if __name__=='__main__': print('scale, #P, #atoms',export(P,AT_,TERMS,NU,RAYS,'f3g.json'),os.path.getsize('f3g.json') if (os:=__import__('os')) else 0,'bytes')
