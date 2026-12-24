"""O3 for the insertion Delta (row of A): lower bound for the order on the soft faces of the remaining photons 0,1.  Critical weight = sum nu_e - 2|X|."""
from exact import *
W2=['x','3','y','4','','4','x','5','y']
CS=dict(b=(['x','3','y','4','x','5','','5','y'],(1,1,2,2,3),{3:{0},4:{0,1},5:{1}}),g=(W2,(1,1,2,3,2),{3:{0},4:{0,1},5:{1}}),j=(['x','3','y','4','','4','y','3','x'],(1,1,3,3,0),{3:{0},4:{0,1}}))
for f,(w_,nu,cov) in CS.items():
    Dl=two(w_,'p',(0,1),nu)
    for X in ((0,),(1,),(0,1)):
        lines=[l for l in cov if cov[l]<=set(X)]; hard=[] if len(X)==2 else [(1-X[0],q,{X[0]:-y if 5 in cov or X[0]==1 else -q},w)]
        print(f'f3{f} Delta soft photons',X,'order >=',2*len(X)-sum(nu[l-1] for l in lines)+wt(chain(list(X),hard)(Dl),SW)[0],flush=True)
