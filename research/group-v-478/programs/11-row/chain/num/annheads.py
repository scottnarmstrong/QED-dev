"""annheads.py EC P: heads of the F annihilated by the class with poles up to P, for endgen.py -> EC_annP.pkl; values lam.F in entry vals"""
from cfg import *
import sys,pickle; sys.path[:0]=['src','row']; from nphead import *
fn,p=sys.argv[1:3]; D=pickle.load(open(fn,'rb')); R=D['res'][int(p)]
def M(s):
    m=fmpq_mat(s[0],s[1])
    for (i,j),(a,b) in s[2].items(): m[i,j]=fmpq(a,b)
    return m
keep=[]; vals=[]
for sg,g,P,KS in D['F']:
    if sg not in R: continue
    N=M(R[sg]['ann'])
    if N.ncols()==0: continue
    keep.append((sg,{m:[S(M(x)*N) for x in xs] for m,xs in g.items()},N.ncols(),KS)); vals+=R[sg]['vals']
pickle.dump(dict(keep=keep,vals=vals),open(fn.replace('.pkl','_ann%s.pkl'%p),'wb')); print(fn,p,'columns',len(vals))
