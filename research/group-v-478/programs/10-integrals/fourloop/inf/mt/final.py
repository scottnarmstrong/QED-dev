"""final.py FILE.. : evaluation of the main run at M = -49/20; writes mt/ROWS.txt (one line per row)"""
import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/inf/mt')); from joint import *; from scipy.stats import chi2; import collections
F=sys.argv[1:]; T='-0.896088'; D=load(F); miss=[c for c in cl if (T,c) not in D]; print('functions',857-len(miss),'missing',miss[:5],'samples %.4g'%sum(r[0] for r in D.values()))
# batches against each other: are the error bars right?
B=collections.defaultdict(list)
for f in F:
    for l in open(f):
        t=l.split(); B[t[0]].append([float(x) for x in t[3:8]])
c1=c2=0.; n=0
for c,v in B.items():
    if len(v)>1:
        a=np.array(v); c1+=(((a[:,0]-a[:,0].mean())**2)/a[:,2].mean()).sum(); c2+=(((a[:,1]-a[:,1].mean())**2)/a[:,3].mean()).sum(); n+=len(v)-1
print('batches: chi2/dof of F %.3f, of D %.3f, dof %d (one error %.3f)'%(c1/n,c2/n,n,math.sqrt(2/n)))
X,G,H,vG,vH,cv=data(D,T); e,z,ch,s,E,P=joint(X,G,H,vG,vH,cv); r=H-X@G; a=np.diag(X); al=np.sqrt(np.maximum((X**2)@vG+vH-2*a*cv,0)); za=r/al; rel=e/abs(H); ra=al/abs(H); can=np.max(abs(X*G),axis=1)/abs(H)
print('chi2 %.1f of 857, probability %.3f, largest singular value %.2g'%(ch,chi2.sf(ch,857),s.max()))
for nm,q,w in (('joint',z,rel),('row alone',za,ra)):
    print(nm,'error/|G\'|: median %.3g'%np.median(w)); 
    for lab,m in (('clear <=5%',w<=.05),('weak 5-25%',(w>.05)&(w<=.25)),('no answer >25%',w>.25)): print('  ',lab,m.sum(),'| |z|<2:',(abs(q[m])<2).sum(),'2-3:',((abs(q[m])>=2)&(abs(q[m])<3)).sum(),'3-4:',((abs(q[m])>=3)&(abs(q[m])<4)).sum(),'>4:',(abs(q[m])>=4).sum())
t=abs(X*G); nz=X!=0
for f in (1,.1,.01): print('entries whose change by %g %% of themselves gives more than 4 errors: joint %d, row alone %d of %d'%(100*f,(nz&(f*t>4*e[:,None])).sum(),(nz&(f*t>4*al[:,None])).sum(),nz.sum()))
print('largest deviations',[(cl[i],'z %.2f'%z[i],'alone %.2f'%za[i],'rel %.4f'%rel[i]) for i in np.argsort(-abs(z))[:8]]); print('302398 (pilot -4.00): z %.2f'%z[cl.index('302398')])
rows=[i for i in range(857) if rel[i]>.25]; print('no clear answer:',[(cl[i],'%.2f'%rel[i],'cancel %.3g'%can[i]) for i in rows])
print('rows without a visible entry',int(((nz&(t>4*e[:,None])).sum(1)==0).sum()))
o=open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/inf/mt/ROWS.txt'),'w'); o.write('# id | G\' | joint: error/|G\'|, deviation in errors | alone: error/|G\'|, deviation | largest term/|G\'|\n')
for i in range(857): o.write('%s %.8g %.3g %.2f %.3g %.2f %.3g\n'%(cl[i],H[i],rel[i],z[i],ra[i],za[i],can[i]))
o.close()
# controls: one entry changed. (1) row without strong cancellation; (2) random entries
def change(i,j,f): d=-(f*X[i,j])*G[j]/E[i]; return d            # r_i/E_i changes by d; new z and chi2 through P
def test(i,j,f):
    d=change(i,j,f); zz=z+P[:,i]*d/np.sqrt(np.diag(P)); rr=ch+2*d*z[i]*math.sqrt(P[i,i])+d*d*P[i,i]; return zz,rr
rng=np.random.default_rng(5); ok=[i for i in range(857) if can[i]<3 and rel[i]<.01 and nz[i].sum()>20]; i=ok[rng.integers(len(ok))]; js=[j for j in np.where(nz[i])[0] if t[i,j]>.05*abs(H[i])]; j=js[rng.integers(len(js))]
for f in (.01,.05,.2,1.): zz,rr=test(i,j,f); print('CONTROL row %s (largest term/|G\'| %.2f, %d entries), entry of function %s (term/|G\'| %.3f) changed by %g %%: z %.2f -> %.2f, alone %.2f -> %.2f, largest |z| in row %s, chi2 %.1f'%(cl[i],can[i],nz[i].sum(),cl[j],t[i,j]/abs(H[i]),100*f,z[i],zz[i],za[i],(r[i]-f*X[i,j]*G[j])/al[i],cl[int(np.argmax(abs(zz)))],rr))
I,J=np.where(nz); q=rng.choice(len(I),3000,replace=False)
for f in (1.,.1,.01):
    n1=n2=n3=0
    for k in q: zz,rr=test(I[k],J[k],f); n1+=abs(zz[I[k]])>4; n2+=abs(zz).max()>4; n3+=int(np.argmax(abs(zz)))==I[k] and abs(zz).max()>4
    print('CONTROL 3000 random entries changed by %g %%: noticed in their own row %d, anywhere %d, largest deviation in the right row %d'%(100*f,n1,n2,n3))
