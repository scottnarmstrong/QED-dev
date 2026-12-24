from tr import *
print(tgt('F1aS0'),tgt('F1aS1'))
for f in (1,-1,2,-2,4,-4,8,inv(2),-inv(2),inv(4),-inv(4)):
    print(f if abs(f)<9 else 'frac',fit('1a','S',0,4,'F1aS0',fac=f,pad=2)[0],fit('1a','S',1,4,'F1aS1',fac=f,pad=2)[0])
r={}
for n in range(3,9): r[n]=fit('1a','p',0,n,'F1aV0p')[:2],fit('1a','t',0,n,'F1aV0t')[:2]; print(n,r[n])
import time
t=time.time(); print(fit('2b','p',0,4,'F2bV0p')[0::2],time.time()-t)
