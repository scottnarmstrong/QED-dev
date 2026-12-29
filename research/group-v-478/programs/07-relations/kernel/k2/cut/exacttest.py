"""exacttest.py CERTIFICATE EXACT : does each line of exact.txt belong to its row? The certificate has each multiplier modulo 2^61-1 at one value d (first line). If the last two numbers of a line of exact.txt are 0, its Laurent series is nearly always finite, and then its value at this d must be minus the number of the certificate. If lines were exchanged, nearly all of these tests would fail. Error if the numbers of lines differ or fewer than 98 percent of the tests hold"""
import sys
P=2**61-1; f=open(sys.argv[1]); w=f.readline().split(); assert int(w[3])==P; d=int(w[5]); e=(d-4)%P; n=m=ok=0; ex=open(sys.argv[2])
for l in f:
    c=l[0]
    if c=='V' or (c=='R' and not l.startswith('REM')):
        x=ex.readline().split(); n+=1
        if len(x)>5 and x[-1]=='0'==x[-2]:
            v=0; m+=1
            for z in reversed(x[4:]): v=(v*e+int(z,16))%P
            ok+=(v*pow(e,int(x[3])%(P-1),P)*pow(int(x[2],16),-1,P)+int(l[l.rindex(' '):]))%P==0
rest=ex.read().strip()!=''; print('rows',n,'tested',m,'right',ok,'LINES TOO MANY' if rest else ''); sys.exit(rest or not m or ok<0.98*m)
