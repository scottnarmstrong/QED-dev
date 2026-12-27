import sys,pickle; 
from recF import *
import re
def unp(R): return {i:{j:RF(fmpq_poly([fmpq(*map(int,(c.split('/')+['1'])[:2])) for c in x[0]]),x[1]) for j,x in r.items()} for i,r in R.items()}
def loadF(o):
    O,F,Pr=pickle.load(open('F_%s.pkl'%o,'rb')); return O,unp(F),unp(Pr)
def scc(A,L):
    adj={i:{j for j in L if (i,j) in A} for i in L}; re_={}
    for i in L:
        s={i};st=[i]
        while st:
            for j in adj[st.pop()]:
                if j not in s:s.add(j);st.append(j)
        re_[i]=s
    seen=set();out=[]
    for i in sorted(L,key=lambda i:(len(re_[i]),)):
        if i in seen: continue
        c=[j for j in L if j in re_[i] and i in re_[j]]; seen|=set(c); out.append((c,len(re_[i])))
    return out
if __name__=='__main__':
    O,F,Pr=loadF(sys.argv[1]); A=matrix(F,Pr); stat(A)
    for c,r in scc(A,list(F)):
        print(['%s:%d'%x for x in c],'reach',r)
        for i in c: print('    ',[str(A[i,j]) if (i,j) in A else '0' for j in c])
