"""exact: the rays positively span R^n, i.e. sum s_i v_i = 0 with all s_i >= 1 rational"""
import json; from compl import solve; from fractions import Fraction as Fr; import numpy as np; from scipy.optimize import linprog
D=json.load(open('../rays.json'))
for k,x in D.items():
    V=np.array(x['rays']); n=V.shape[1]; r=linprog(np.ones(len(V)),A_eq=V.T,b_eq=-V.sum(0),bounds=[(0,None)]*len(V),method='highs-ds'); I=[i for i in range(len(V)) if r.x[i]>1e-9]
    for j in range(len(V)):      # complete to a basis
        if len(I)==n: break
        if j not in I and np.linalg.matrix_rank(V[I+[j]])==len(I)+1: I.append(j)
    u=solve(V[I].T.tolist(),(-V.sum(0)).tolist()); s=[Fr(1)]*len(V)
    for i,z in zip(I,u): s[i]+=z
    print(k,'min s',min(s),'sum zero',all(sum(s[i]*int(V[i][j]) for i in range(len(V)))==0 for j in range(n)),'photon mixed rays',sum(1 for v in V if v[0]*v[1]<0))
