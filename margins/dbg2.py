src=open('chk2.py').read().split("rng=random.Random(3)")[0]
src=src.replace("res[0]=(res[0]+y1)%p; res[1]=(res[1]+y2)%p","k0=0 if mu==0 else 1\n                res[4*j+k0]=(res[4*j+k0]+y1)%p; res[4*j+2]=(res[4*j+2]+y2)%p").replace("res[2]=(res[2]+tr","res[4*j+3]=(res[4*j+3]+tr").replace("V0[mu])))%p\n    lab","V0[mu])))%p\n    lab")
exec(src)
def solve(rows,n):
    A=[r[:] for r in rows]; piv=[]; r0=0
    for c in range(n):
        q=next((r for r in range(r0,len(A)) if A[r][c]),None)
        if q is None: continue
        A[r0],A[q]=A[q],A[r0]; iv=inv(A[r0][c]); A[r0]=[z*iv%p for z in A[r0]]
        for r in range(len(A)):
            if r!=r0 and A[r][c]: f=A[r][c]; A[r]=[(z-f*w)%p for z,w in zip(A[r],A[r0])]
        piv.append(c); r0+=1
    return piv,[A[i][n] for i in range(r0)],all(A[i][n]==0 for i in range(r0,len(A)))
rng=random.Random(3)
for fi,x in ((9,'j'),(7,'h')):
    F=setE(x); rows=[]
    for t in range(24):
        res=[0]*20; lab=one(F,fi,rng); rows.append(res+[lab])
    pv,sol,ok=solve(rows,20); print(x,pv,[(v+p//2)%p-p//2 for v in sol],ok)
