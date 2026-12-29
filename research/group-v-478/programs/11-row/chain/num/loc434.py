"""loc434.py POINT: exact local solutions of the full system of 434 at 0 or 1 -> w/loc_POINT.pkl"""
from cfg import *
import sys,time,pickle; sys.path.insert(0,'src'); from blk import *
t0=time.time(); pt=int(sys.argv[1]); n=NALL; E=sub_(range(n)); print('entries',len(E),'%.0f s'%(time.time()-t0),flush=True); O=Local(E,n,pt); print('local system',max(O.v),'saturated',O.nsat,'radius',O.rad,'degree',len(O.N),len(O.D),'%.0f s'%(time.time()-t0),flush=True)
shell=[t[8]=='1' for t in L]
if pt==0: O.exact(4); w=O.select(lambda i,k,l:k<0 or l>0 or k.q!=1,4)
else: O.exact(0); w=O.select(lambda i,k,l:k<0 or (k==0 and l>0 and shell[i]),0)
print('exponents',O.ex,'sum',O.total,'allowed',w,'%.0f s'%(time.time()-t0),flush=True)
S=lambda M:(M.nrows(),M.ncols(),{(i,j):(int(M[i,j].p),int(M[i,j].q)) for i in range(M.nrows()) for j in range(M.ncols()) if M[i,j]!=0})
pickle.dump(dict(keep=[((int(sg.p),int(sg.q)),{m:[S(x) for x in xs] for m,xs in g.items()},c,KS) for sg,g,c,KS in O.keep]),open('w/loc_%d.pkl'%pt,'wb')); print('stored %.0f s'%(time.time()-t0),flush=True)
