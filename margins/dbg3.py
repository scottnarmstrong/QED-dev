exec("def solve"+open("dbg2.py").read().split("def solve")[1].split("rng=random.Random(3)\nfor")[0])
src=open('chk2.py').read().split("rng=random.Random(3)")[0]
src=src.replace("y2=tr(mm((mm(H,B,g[a])-mm(g[a],B,H))%p,V0[mu]))","y2=tr(mm(mm(H,B,g[a]),V0[mu])); y3=tr(mm(mm(g[a],B,H),V0[mu]));k0=(mu>0)")
src=src.replace("res[0]=(res[0]+y1)%p; res[1]=(res[1]+y2)%p","res[k0]=(res[k0]+y1)%p; res[2+k0]=(res[2+k0]+y2)%p; res[4+k0]=(res[4+k0]+y3)%p")
src=src.replace("res[2]=(res[2]+tr","res[6+(mu>0)]=(res[6+(mu>0)]+tr")
exec(src)
for fi,x in ((9,'j'),(8,'i'),(2,'c')):
    F=setE(x); rows=[]; rng=random.Random(3)
    for t in range(12):
        res=[0]*8; lab=one(F,fi,rng); rows.append(res+[lab])
    pv,sol,ok=solve(rows,8); print(x,pv,[(v+p//2)%p-p//2 for v in sol],ok)
    # pole structure in D3: evaluate degree via label data
