import subprocess,os
from drv import *
for x in 'jhgiacdb':
    F=setE(x);V,m2,nu,T=prep(F,4)
    s=' '.join(str(z) for r in V for z in r)+'\n'+' '.join(map(str,m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(4,len(T))+'\n'.join(' '.join(map(str,a))+' '+str(c) for a,c in T)+'\n'
    for o in '012345678 876543210 678345012 678012345 543210678 345012678 876012345'.split():
        r=subprocess.run(['./eng3'],input=s,capture_output=True,text=True,env=dict(os.environ,ORD=o,DBG='1')); print(x,o,r.stderr.strip(),len(T))
