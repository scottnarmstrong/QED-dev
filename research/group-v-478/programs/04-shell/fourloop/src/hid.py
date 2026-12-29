import sys; sys.path.insert(0,'src'); from rdbin import rd
P=2**61-1; ms,R=rd(sys.argv[1]); piv={}
for t,r in sorted(R.items()):
    if t<1000 or not r: continue
    v={k:x[2] for k,x in r.items()}; n=len(v)
    while v:
        j=min(v)
        if j in piv:
            c=v[j]
            for k,x in piv[j][0].items():
                y=(v.get(k,0)-c*x)%P
                if y: v[k]=y
                else: v.pop(k,None)
        else:
            c=pow(v[j],-1,P); piv[j]=({k:x*c%P for k,x in v.items()},t); print('new relation from sector',(t-1000)//10>>12,(t-1000)//10&4095,'terms',n,[(ms[k][0]>>12,ms[k][0]&4095,'%x'%ms[k][1]) for k in v][:12]); break
print('nonzero combinations',sum(1 for t,r in R.items() if t>=1000 and r),'of',sum(1 for t in R if t>=1000),'hidden relations',len(piv))
