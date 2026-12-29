"""matref.py : MATRIX884.pkl against my two references Apath.npy (M=83/71, 65521) and Aref2.npy (M=97/59, 65519), own code"""
import pickle,numpy as np,hashlib
F=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/chain/path/mat/MATRIX884.pkl'); b=open(F,'rb').read(); print('sha256',hashlib.sha256(b).hexdigest()[:16]); A=pickle.loads(b); print('entries',len(A))
for fn,q,M in (('off/w/Apath.npy',65521,(83,71)),('off/w/Aref2.npy',65519,(97,59))):
    R=np.load(fn); m=M[0]*pow(M[1],-1,q)%q; X=np.zeros((884,884),dtype=object); bad=0
    def ev(c):
        r=0
        for x in reversed(c): r=(r*m+int(x))%q
        return r
    for (i,j),(n,d) in A.items():
        e=ev(d); bad+=e==0; X[i,j]=ev(n)*pow(e,-1,q)%q if e else -1
    R=R.astype(object)%q; print(fn,'shape',R.shape,'different places',int((X!=R).sum()),'denominator zero',bad,'nonzero in the reference',int((R!=0).sum()),'nonzero in the matrix',int((X!=0).sum()))
n,d=A[862,42]; print('(862,42): numerator mod 65519 at 97/59',sum(int(c)*pow(97*pow(59,-1,65519),k,65519) for k,c in enumerate(n))%65519,'degree',len(n)-1)
