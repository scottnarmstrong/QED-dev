"""The 54 functions at the matching point of an end (no error bounds).  usage: end_start_vector.py AT LB   Writes Z_AT_LB.pkl."""
import sys,os,pickle;sys.argv=['x',sys.argv[1],sys.argv[2]];LB=int(sys.argv[2])
src=open('end_functions.py').read();exec(src)
b=arb(1)/2**LB;ctx.prec=600;Z,_=st(b if AT==0 else 1-b,150);Z=arb_mat(n,1,Z);print(max(float(Z[i,0].rad()) for i in range(n)));pickle.dump([Z[i,0].mid().str(120,radius=False) for i in range(n)],open('Z_%d_%d.pkl'%(AT,LB),'wb'));print('ok')
