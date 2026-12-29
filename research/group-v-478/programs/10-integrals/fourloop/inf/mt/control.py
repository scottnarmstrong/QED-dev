"""control.py : full calculation with a changed matrix (main run only): entry (302318, 100811) times 1.05; and once an entry of the matrix over Q itself (one coefficient of a numerator + 1)"""
import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/inf/mt')); from joint import *
D=load(['mt/m.%d'%k for k in range(8)]); T='-0.896088'; X,*q=data(D,T); i,j=cl.index('302318'),cl.index('100811')
def show(n,X): e,z,ch,s,E,PP=joint(X,*q); o=np.argsort(-abs(z))[:2]; print(n,'chi2 %.1f, row 302318: %.2f, largest: %s'%(ch,z[i],[(cl[a],'%.2f'%z[a]) for a in o]))
show('matrix as it is:',X); Y=X.copy(); Y[i,j]*=1.05; show('entry times 1.05:',Y)
n,d=A[ln['302318'],ln['100811']]; print('entry',n,'/',d); n=list(n); n[0]+=1; M=Fr(-49,20); f=lambda c:sum(Fr(x)*M**k for k,x in enumerate(c)); Y=X.copy(); Y[i,j]=float(f(n)/f(d)); print('ratio of the changed entry %.4f'%(Y[i,j]/X[i,j])); show('one coefficient + 1:',Y)
