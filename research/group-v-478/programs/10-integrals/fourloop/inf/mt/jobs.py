"""jobs.py : samples for each function at M = -49/20 from the errors of the pilot; batches with own seeds"""
import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/inf/mt')); from joint import *
D=load(['mt/p1']); T='-0.896088'; X,G,H,vG,vH,c=data(D,T); e,z,ch,s,E,P=joint(X,G,H,vG,vH,c); rel=E/abs(H); med=np.median(rel); L=[l.rstrip() for l in open('c857.in')]; assert [l.split()[0] for l in L]==cl
k=np.clip(np.round(4*rel/med),3,24).astype(int); k[0]=1; print('batches of 300,000 samples',k.sum(),'samples %.3g'%(k.sum()*3e5),'per function min/median/max',k.min(),np.median(k),k.max(),'largest deviations of the pilot',[(cl[i],'%.2f'%z[i],'rel %.3f'%(e[i]/abs(H[i]))) for i in np.argsort(-abs(z))[:5]])
J=[(b,i) for i in range(857) for b in range(k[i])]; J.sort(key=lambda x:(x[0]*1.0/k[x[1]],(x[1]*7919+x[0])%857))
for q in range(8): open('mt/job.%d'%q,'w').writelines('300000 %d %s\n'%(1000+b,L[i]) for b,i in J[q::8])
