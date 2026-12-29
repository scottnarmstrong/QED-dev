"""rnd.py IN.d OUT.d : one target, the random combination of all targets of IN.d (for the search of the relations). Terms: coefficient * d^a, random factor per target"""
import sys,random
random.seed(11); o=open(sys.argv[2],'w'); c={}
for l in open(sys.argv[1]):
    t=l.split(); k=t[0]
    if k not in c: c[k]=random.randrange(1,2**31)
    # position of the number of terms: 2+N
    N=int(sys.argv[3]) if len(sys.argv)>3 else 14
    n=int(t[2+N]); out=['1']+t[1:3+N]
    for j in range(n):
        a,b,x=t[3+N+3*j:6+N+3*j]; y=x.split('/'); out+=[a,b,str(int(y[0])*c[k])+('/'+y[1] if len(y)>1 else '')]
    o.write(' '.join(out)+'\n')
