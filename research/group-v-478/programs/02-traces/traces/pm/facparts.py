# facparts.py [N]: the parts of the factor runs: whole rows in the order of the list, about N lines with three photons in a part -> facparts.lst (PART ROW...)
import facmap,sys
N=float(sys.argv[1]) if len(sys.argv)>1 else 16; o=[]; c=[]; w=0
for r in facmap.rows():
    if r.sets==[3]: continue
    p=r.lines[0][0]; x=len(r.lines)*(1 if r.kind=='pauli' and sum(z.isdigit() for z in p)==6 else .08)
    if c and w+x>N: o.append(c); c=[]; w=0
    c.append(r.n); w+=x
o.append(c); open('facparts.lst','w').write(''.join('%02d %s\n'%(i+1,' '.join(map(str,x))) for i,x in enumerate(o))); print(len(o),'parts',sum(map(len,o)),'rows')
