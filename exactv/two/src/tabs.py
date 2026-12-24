"""ray tables (as in exp2.py)"""
from van import lead
from pol import pmul,padd
def rays(P,AT,X,n,rf):
    RR=[]
    for w in [tuple(map(int,l.split())) for l in open(rf)]:
        lp=[lead(dict(p),w) for p in P]; la=[lead(dict(a[0]),w) for a in AT]; dt=lambda e:sum(x*y for x,y in zip(e,w)); rep=[];reps=[]
        for i,a in enumerate(AT):
            if la[i][1]==lp[a[1]][1]: rep.append(0); continue
            for r in reps:
                if pmul(la[i][1],lp[AT[r][1]][1])==pmul(la[r][1],lp[a[1]][1]): rep.append(r+1); break
            else: rep.append(i+1); reps.append(i)
        cls=[]
        for i,x in enumerate(X):
            if any(lp[a][0]<lp[b][0] for a,b in x['ex']): continue
            p,q={},{(0,)*n:1}
            for a,b in x['ex']:
                if lp[a][0]==lp[b][0]: p=padd(pmul(p,lp[b][1]),pmul(lp[a][1],q)); q=pmul(q,lp[b][1])
            for c in cls:
                if c[0]==lp[x['u']][1] and pmul(p,c[2])==pmul(c[1],q): c[3].append(i); break
            else: cls.append([lp[x['u']][1],p,q,[i]])
        RR.append(dict(v=list(w),oP=[z[0] for z in lp],ms=[sum(1<<i for i,(e,_) in enumerate(p) if dt(e)==lp[k][0]) for k,p in enumerate(P)],oN=[z[0] for z in la],rep=rep,cls=[c[3] for c in cls]))
    return RR
