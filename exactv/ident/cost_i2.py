from cost_i import *
def g5(nm,D,vsR,vm):
    R,a=st(lambda:expand(T,iNuL,D,vsR)); info('integrand '+nm,R); by=[]
    for j in range(max(m[9] for m in R)+1): by.append(sum(1 for m in R if m[9]==j))
    G={}
    for m,v in R.items(): G.setdefault(grade(m),{})[m]=v
    print('   expansion steps d symbolic',a,'| terms per power of d',by,'| multidegrees',len(G),flush=True); return R,G,a
def best_order(G,cands):
    big=sorted(G.values(),key=len)[-6:]; r=[]
    for vm in cands: r.append((sum(st(lambda:mean(p,vm))[1] for p in big),vm))
    return min(r)[1]
import random; random.seed(3)
for nm,B,w in (('k1,k12,k13 shift 1,1,1',[[1,0,0],[1,1,0],[1,0,1]],(1,1,1)),('k1,k12,k13 shift 0,0,0',[[1,0,0],[1,1,0],[1,0,1]],(0,0,0)),('k1,k2,k3 shift 1,0,0',ID,(1,0,0)),('k1,k2,k3 shift 0,0,0',ID,(0,0,0))):
    D=basis(B,w); vo=min(((st(lambda:expand(T,iNuL,D,v,5))[1],v) for v in [VS]+[random.sample(range(9),9) for _ in range(12)]))[1]; R,G,a=g5(nm,D,vo,None)
    c=[[8,7,5,2,6,4,1,3,0]]+[random.sample(range(9),9) for _ in range(40)]; vm=best_order(G,c); tot=t5=0; mx=0; mx5=0; Q={}; deg=collections.Counter(); part=[]
    for k,p in G.items():
        q,s=st(lambda:mean(p,vm)); Q.update(q); tot+=s; _,s5=st(lambda:mean(fixd(p,5),vm,5)); t5+=s5; mx=max(mx,s); mx5=max(mx5,s5); dg=max([m[9] for m in q] or [0]); deg[dg]+=1; part.append((k,s,s5,dg,len(q)))
    info('mean',Q); print('   orders expansion',vo,'mean',vm,'| mean steps: d symbolic',tot,'largest',mx,'| one d',t5,'largest',mx5,'| nodes deg+1 per component',sum((x[3]+1)*x[2] for x in part),'| 11 nodes',11*t5)
    half=[x for x in part if x[0][1]>=x[0][2]] ; print('   half by k2<->k3 (valid when the basis is symmetric): components',len(half),'steps',sum(x[1] for x in half),'| largest component terms',max(x[4] for x in part),'| empty components',sum(x[4]==0 for x in part),'degrees',sorted(deg.items()),flush=True)
    bins=[];
    for x in sorted(half,key=lambda x:-x[1]):
        for b in bins:
            if b[0]+x[1]<=max(mx,150000): b[0]+=x[1]; break
        else: bins.append([x[1]])
    print('   checks of at most',max(mx,150000),'steps, half:',len(bins)); print('   MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,flush=True)
