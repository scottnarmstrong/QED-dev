exec(open('fin2.py').read().split("\nif __name__=='__main__'")[0])
import math
from flint import fmpz
s,L=base(); g=s.A['G']; Ks=[('b16',0),('b4',0),('b17',0),('b20',1),('b54',0)]
TOP=[('b50',2),('b55',2),('b77',2)]
M=fmpq_mat(3,3,[g[t].n[d] for d in range(3) for t in TOP]); print('det',M.det()); w=[x for r in M.solve(fmpq_mat(3,1,[fmpq(1),fmpq(0),fmpq(0)])).tolist() for x in r]; print('w',w)
# resparsify with everything
for rnd in range(3):
    R=tomod(s,L); reach=np.array(R.any(0)|np.eye(len(L),dtype=bool))
    for _ in range(7): reach=(reach.astype(int)@reach.astype(int))>0
    lv=reach.sum(1); ok=[[(bool(reach[i,j]) or lv[j]<=lv[i] and not reach[j,i]) and not (L[j] in TOP) and (L[i] not in Ks) for j in range(len(L))] for i in range(len(L))]
    R2,ops,c=sparsify(R,ok)
    for i,j,c in ops: a,b=ratp(c); s.add(L[i],L[j],q(fmpq(a,b)))
    print('round',rnd,len(ops)); show(s,L)
    if not ops: break
pickle.dump((L,{i:{j:(list(map(str,x.n.coeffs())),x.d) for j,x in s.S[i].items()} for i in L},{j:(list(map(str,x.n.coeffs())),x.d) for j,x in s.A['G'].items()}),open('st3.pkl','wb'))
