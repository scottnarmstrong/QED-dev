import sys
d=sys.argv[1]; sys.argv=['x',d,'1','all']; exec(open('hs.py').read().split("import ser; from ser")[0])
rd=lambda o:{m:q for m,q in ((tuple('F' if x=='K' else x for x in m),red(p)) for m,p in o.items()) if q}
def norm(o):
    r={}
    for m,p in o.items(): r=oadd((r,1),({tuple('F' if x=='K' else x for x in m):red(p)},1))
    return {m:{k:v for k,v in p.items() if v} for m,p in r.items() if any(p.values())}
diff=lambda a,b:norm(oadd((a,1),(b,-1)))
print('d',d,'DA terms',{m:len(p) for m,p in DA.items()},'T_C(DA)-DA = 0:',diff(TC(DA),norm(DA))=={}, '| control T_C(Dl)-Dl = 0:',diff(TC(Dl),norm(Dl))=={})
