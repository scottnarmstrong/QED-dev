"""all rays of (F): second random point (seed 2) and engine separation 64 instead of 24 (ADAPT=2); compare margins with the first run"""
import os,sys,json,time
F_,d,ik=sys.argv[1],sys.argv[2],sys.argv[3]; sys.argv=['marg.py',F_,d,'none']; p=os.path.abspath('marg.py'); s=open(p).read().replace("os.path.abspath(__file__)",repr(p)); exec(s[:s.index("t0=time.time()\nif mode=='list'")])
per=json.load(open(f'{ROOT}/log/m_{fam}_{d}_0.json')); i,k=map(int,ik.split('/')); t0=time.time(); df=[]; m=99; c=0
if fam=='h':
    al={l:random.randrange(1,P) for l in range(6)}; g=lambda w:min([q[0] for q in orderd(T['all'],{l:w[l] for l in range(6)},al)[0]]+[99])
else:
    forest.ADAPT=2; g=lambda w:mn([(q[0],q[1]) for q in value(fo,full(f.L,w),2)[0]])
for w in FR[i::k]:
    b=min(g(w),99); m=min(m,b); c+=1
    if b!=per[str(w)]: df.append((w,b,per[str(w)]))
print(fam,'d',d,ik,'rays',c,'min margin',m,'different from first run',len(df),df[:4],round(time.time()-t0),'s',flush=True)
