from j2v_mp import *; import random,subprocess,math
mp.mp.dps=120; random.seed(5)
for k,n in (('2bp',4),('2ap',5),('2bt',4),('2at',5)):
    d=D(k); pts=[[math.exp(-random.random()*(6 if i%2 else 30)) for _ in range(n)] for i in range(40)]; inp='\n'.join(' '.join(repr(x) for x in p) for p in pts)
    ex=[]; cm=0
    for p in pts: r,c=d([mp.mpf(x) for x in p]); ex.append(sum(r.values())); cm=max(cm,abs(c)/max(abs(v) for v in r.values()))
    for b in 'vw':
        g=[float(x) for x in subprocess.run([f'./{b}_{k}','p'],input=inp,capture_output=True,text=True).stdout.split()]; assert len(g)==40
        print(k,b,'max abs err %.1e'%max(abs(mp.mpf(x)-y) for x,y in zip(g,ex)),'max rel err %.1e'%max(abs((mp.mpf(x)-y)/y) for x,y in zip(g,ex)),'max sum c0 (exact)',mp.nstr(cm,2))
