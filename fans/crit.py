"""rays missing from the old lists (bound 3): margin of the full sum, and the lowest order of any single term; and: which terms vanish identically"""
import os,sys,json
F_,d=sys.argv[1],sys.argv[2]; sys.argv=['marg.py',F_,d,'none']; p=os.path.abspath('marg.py'); s=open(p).read().replace("os.path.abspath(__file__)",repr(p)); exec(s[:s.index("t0=time.time()\nif mode=='list'")])
miss=[tuple(w) for w in json.load(open(f'{ROOT}/rays/missing_{fam}.json'))['3']]; per=json.load(open(f'{ROOT}/log/m_{fam}_{d}_0.json'))
if fam=='h': sel=[('T%d'%i,[t]) for i,t in enumerate(T['all'])]; one=lambda t,w:min([q[0] for q in orderd(t,{l:w[l] for l in range(6)},al)[0]]+[99])
elif fam[:2]=='j2': sel=[(t,[x for x in al_ if x!=t]) for t in al_]; one=lambda t,w:mn(MRG(w,t))
else: sel=[(q,[t]) for t,q in zip(fo,names)]; one=lambda t,w:mn(MRG(w,t))
def go(L):
    c={}; zero={q for q,_ in sel}
    for w in L:
        for q,t in sel:
            m=one(t,w)
            if m<99: zero.discard(q)
            if m<=0: c.setdefault(w,[]).append(q)
    return c,zero
cm,_=go(miss); ca,z=go(FR); print(fam,'d',d,'missing',len(miss),'min margin on them',min(per[str(w)] for w in miss),'| no term of order <=2 on',sum(per[str(w)]>=99 for w in miss),'| missing rays with a term of order <=0:',len(cm),[(w,len(q),per[str(w)]) for w,q in list(cm.items())[:12]],'| critical rays in (F):',len(ca),'| terms never seen at order <=2 on any ray',sorted(z),flush=True)
