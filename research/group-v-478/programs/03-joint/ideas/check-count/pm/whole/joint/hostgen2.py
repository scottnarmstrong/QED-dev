"""hostgen2.py : hostgen.write with one change: the split into parts also keeps the bound of the packed sum,
(most lanes with one key + 1) * (largest factor * 2^claim) + 2^(claim of the result) < 2^31; if needed the target gets a part of its own."""
import re, collections
import hostgen as hg
src = open(hg.__file__).read(); a = src.index('def write('); b = src.index("    rep=dict(parts=len(groups)")
i = src.index("    est=0\n", a); assert i < b
NEW = '''    est=0; hit=collections.Counter(); lf=0; cum=collections.defaultdict(int); mu=0; pb=0; ok=lambda mu,lf:(mu+1)*lf+(1<<29)<1<<31
    for j,L in sources:
        z=cost(j,L); add=collections.Counter(); l1=lf
        for s,p in L:
            for a in pieces(p):
                l1=max(l1,sum(map(abs,p[a:a+2]))<<regs[j][1])
                for k,_ in regs[j][0]: add[k+s]+=1
        mu1=max(mu,max(hit[k]+c for k,c in add.items()))
        if groups[-1] and (size+z>lim or not ok(mu1,l1)):
            groups.append([]); keep={k:x%MOD for k,x in cum.items() if x%MOD}; size=len(keep); hit=collections.Counter(keep.keys()); pb=1<<claim(list(keep.items()))[0]
            l1=max(pb,max(sum(map(abs,p[a:a+2]))<<regs[j][1] for _,p in L for a in pieces(p))); mu1=max(hit[k]+c for k,c in add.items())
            assert ok(mu1,l1),('one source is too large for a part',j,mu1,l1)
        groups[-1].append((j,L)); size+=z; hit.update(add); mu=mu1; lf=l1
        for s,p in L:
            q=ev(p)
            for k,x in regs[j][0]: cum[k+s]+=q*x
    if (size+len(rows)>lim or not ok(max(mu,max(hit[k]+1 for k,_ in T0)),max(lf,m<<23))) and len(groups[-1])>0: groups.append([])
'''
new = src[a:i] + NEW + src[b:].split('\ndef ')[0]
new = new.replace("rep['left']=max(rep['left'],left); rep['lanes'].append(n)", "rep['left']=max(rep['left'],left); rep['lanes'].append(n); rep.setdefault('same',[]).append(mu)")
exec(compile(new, 'hostgen2.write', 'exec'), hg.__dict__)
write = hg.__dict__['write']
