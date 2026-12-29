"""closset.py: closed systems per set in the basis with few lines first (w/Apath.npy, w/Bpath.ix), from the functions with nonzero coefficient at d=4 (../log/solve.ch4a, list with the exchange)"""
import numpy as np,collections
A=np.load('w/Apath.npy')!=0; T=[l.split() for l in open('w/Bpath.ix')]; pos={int(t[0]):i for i,t in enumerate(T)}; nm=lambda k:109398 if k==211 else 700000+k
def closure(S):
    S=set(S)
    while True:
        U=S|{int(j) for i in S for j in np.nonzero(A[i])[0]}
        if U==S: return S
        S=U
c=collections.defaultdict(list)
for l in open('../log/solve.ch4a'):
    t=l.split()
    if t and t[0]=='x' and t[3]=='0': c[int(t[1])].append(pos[nm(int(t[2]))])
R={k:closure(v) for k,v in c.items()}
for k in sorted(R): print('all 518' if k==1 else 'set %d'%(k-1),'nonzero',len(c[k]),'closed system',len(R[k]),'entries',int(A[sorted(R[k])].sum()))
print('sets 1 and 3 together',len(R[2]|R[4]),'; 2,4,5,6 together',len(R[3]|R[5]|R[6]|R[7]),'; without 3',len(R[2]|R[3]|R[5]|R[6]|R[7]))
s3={(t[2],t[3],t[4],t[6],t[7]) for t in (l.split() for l in open('w/s3_B1.ix'))}; k=[i for i in R[2] if (T[i][2],T[i][3],T[i][4],T[i][6],T[i][7]) in s3]; print('functions of set 3 (434) in the closed system of set 1',len(k))
