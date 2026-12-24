import sys; fam,zf=sys.argv[1:3]
exec(open('zchk.py').read().split('r=[]')[0].replace('S_h','S_'+fam))
import subprocess; o=subprocess.run(['./idd',f'S_{fam}.txt'],stdin=open(zf),capture_output=True,text=True).stdout.split(); w=[]
for l,m in zip(open(zf),o):
    f=l.split(); e=mp.mpf(f[1])*dens([mp.mpf(q) for q in f[3:]]); w.append((abs(float(m)-e),abs(float(m)/e-1),float(e),float(m)))
print(fam,len(w),'max abs dev',mp.nstr(max(w)[0],4),'max rel dev',mp.nstr(max(q[1] for q in w),4), 'largest abs-dev case',max(w)[2:])
