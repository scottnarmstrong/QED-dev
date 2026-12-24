import re,collections,math
r=collections.defaultdict(list)
for l in open('prod4.out'):
    m=re.match(r'integ4 S_(\w+).txt.*value (\S+) \+- (\S+)',l); r[m[1]].append((float(m[2]),float(m[3])))
for f in ('2b','a','h','j','i','g'):
    v=[x for x,_ in r[f]]; k=len(v); s=1/3 if f=='2b' else -1/3; m=sum(v)/k; e1=math.sqrt(sum(e*e for _,e in r[f]))/k; e2=math.sqrt(sum((x-m)**2 for x in v)/k/(k-1)); print(f'| f{"3"*(f!="2b")}{f} | {m*s:.3f} | {max(e1,e2)/3:.3f} | batch {e1/3:.3f}, scatter {e2/3:.3f} |')
