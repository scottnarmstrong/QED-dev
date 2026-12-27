"""Fits the sampled entries by rational functions of K."""
import pickle,glob,sys
from rational_fit import ratrec,small,fs,p
from closed_system import nmx
S={}
for f in glob.glob('samples_%s_*.pkl'%__import__('os').environ['TAG']): S.update(pickle.load(open(f,'rb')))
ks=sorted(S); print('samples',len(ks))
def table(ix):
    T={}
    for x in S[ks[0]][0]:
        ms=set().union(*[S[k][ix][x].keys() for k in ks])
        for m in ms:
            n,d,g=ratrec(ks,[S[k][ix][x].get(m,0) for k in ks]); T[x,m]=(n,d,g)
    return T
