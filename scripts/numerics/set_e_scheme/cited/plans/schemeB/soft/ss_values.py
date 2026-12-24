"""P-d1 per family against the hand proof (PROOF-TWOSOFT): F2 two-soft face of family f = 16 F2_1(M) x (multiplicity of the skeleton with the hard photon around mu)."""
import random,sys,pickle
from face_ss import *
from face import Face
from two_soft_test import F21
seed=int(sys.argv[1]); random.seed(seed); d,M=random.randrange(P),random.randrange(P)
Fm={k[0][1]:v for k,v in F21(Face(d,{'h1':M}),M).items()}
per=pickle.load(open('QED-he6/plans/schemeB/soft/ss_test_%d.pkl'%seed,'rb'))['per']
want={'b':1,'e':1,'g':2,'h':2,'j':1}   # engine sums both label assignments of the two soft photons (g is symmetric: 2)
for fam,t in per.items():
    for k,v in sorted(t.items()):
        v={i:x%P for i,x in v.items() if x%P}
        if v: print(fam,k,'= 16*F2_1*%d:'%want[fam],all((v.get(i,0)-16*want[fam]*x)%P==0 for i,x in Fm.items()) and set(v)<=set(Fm))
