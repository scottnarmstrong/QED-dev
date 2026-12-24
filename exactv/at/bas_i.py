import sys; X=sys.argv[1]
src=open('basis_g.py').read().split("if __name__")[0]
import data_g as DG
from gauss import *
exec(src)
n=len([v for v in FX(X)['L']]); FD=FX(X); DG.n=n
