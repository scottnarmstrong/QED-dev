import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/inf/mt')); from joint import *
T='-0.896088'; m=['mt/m.%d'%k for k in range(8)]; R1=['mt/rep.%d'%k for k in range(8)]; R2=['mt/rep2.%d'%k for k in range(8)]; A0=load(m); N=load(R2); new=dict(A0); new.update(N)
for nm,D in (('main run',A0),('second repeat replaces the older samples (%d functions)'%len(N),new),('all samples',load(m+R1+R2))):
    d=data(D,T); e,z,ch,s,E,PP=joint(*d); print(nm,'chi2 %.1f'%ch); [print('   ',c,'z %.2f  deviation/G\' %.5f +- %.5f'%(z[i],z[i]*e[i]/d[2][i],e[i]/abs(d[2][i]))) for c in ('700118','107676','102456') for i in [cl.index(c)]]; print('    largest',[(cl[i],'%.2f'%z[i]) for i in np.argsort(-abs(z))[:5]])
