import time
from ibp import Family
from flint import fmpq
d=fmpq(37,10)
f1=Family(1,[[1,0],[-1,1]],[0,1],d)   # A1=k^2, A3=(P-k)^2-1
r,ns,nr=f1.reduce([(0,1),(1,1),(0,2),(1,2),(-1,2),(2,3)]); print(r)
# check I(1,1) on-shell = (d-2)/(2(d-3)) T
print((d-2)/(2*(d-3)))
f2=Family(2,[[1,0,0],[0,1,0],[-1,0,1],[0,-1,1],[-1,-1,1]],[0,0,1,1,1],d)
for m in range(32):
    print(m, format(m,'05b')[::-1], f2.is_zero_sector(m))
