exec("def solve"+open("dbg2.py").read().split("def solve")[1].split("rng=random.Random(3)\nfor")[0])
exec(open('chk2.py').read().split("rng=random.Random(3)")[0])
# brute-force one insertion of f3j: naive product vs line()
F=setE('j')
V,m2=geom(F); print(V)
M=merged(F)
# highest total pole parts: which labels have max exponents
for l in [(1,1,1,3,2,2,0,0,0),(1,1,1,2,3,2,0,0,0),(1,1,1,2,2,2,0,0,0),(1,1,1,3,3,1,0,0,0),(1,1,1,3,2,1,0,0,0)]: print(l,M.get(l), ev(M[l],4) if l in M else None)
print(sorted([(l,ev(c,4)) for l,c in M.items() if l[:3]==(1,1,1) and min(l[6:])>=0 and ev(c,4)],key=lambda t:-sum(t[0]))[:12])
