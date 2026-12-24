import subprocess,sys,json,pickle
from gauss import AN
P=(1<<61)-1; inv=lambda a:pow(a%P,P-2,P); T=pickle.load(open('terms_g.pkl','rb')); FD=pickle.load(open('../gx/fam_g.pkl','rb'))
def ev(D,v):
    s=0
    for e,(p,q) in D.items():
        t=p*inv(q)%P
        for n,i in zip(AN,e):
            if i: t=t*pow(v[n],i,P)%P
        s+=t
    return s%P
def gauss(V,m2,al,loops,ext):   # block Gaussian: inverse matrix, U, mean on p
    n=len(loops); M=[[sum(al[l]*V[l][a]*V[l][b] for l in ext)%P for b in loops] for a in loops]; b=[sum(al[l]*V[l][a]*V[l][3] for l in ext)%P for a in loops]
    aug=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]; det=1
    for c in range(n):
        p=next(r for r in range(c,n) if aug[r][c]); 
        if p!=c: aug[c],aug[p]=aug[p],aug[c]; det=-det
        det=det*aug[c][c]%P; iv=inv(aug[c][c]); aug[c]=[z*iv%P for z in aug[c]]
        for r in range(n):
            if r!=c and aug[r][c]: f=aug[r][c]; aug[r]=[(x-f*y)%P for x,y in zip(aug[r],aug[c])]
    I=[r[n:] for r in aug]; return I,det%P,[sum(I[i][j]*b[j] for j in range(n))%P for i in range(n)]
for d in (4,987654321):
    ref=json.loads(subprocess.run([sys.executable,'scanval_g.py',str(d)],capture_output=True,text=True).stdout)
    for z in ref:
        al=z['al']; V,m2=FD['f']['V'],FD['f']['m2']; v=dict.fromkeys(AN,0); v['d']=d; L=range(7)
        I,U,m=gauss(V,m2,al,(0,1,2),L)
        for a in range(3):
            v['m%d'%a]=m[a]
            for b in range(a,3): v['r%d%d'%(a,b)]=I[a][b]
        UA=(al[2]+al[5])%P; v['q']=inv(UA); v['x']=al[5]*v['q']%P
        B2,U2,mm=gauss(V,m2,al,(0,1),(0,1,3,4,6)); v.update(e00=B2[0][0],e01=B2[0][1],e11=B2[1][1],f0=mm[0],f1=mm[1])
        def one(e,l): u=(al[e]+al[l])%P; return u,inv(u),(-V[l][3]*V[l][0 if e==0 else 1])*-al[l]*inv(u)%P
        res={}
        def cmp(name,val,key,i=1): r=z['r'][key]; res[name]=(r is None and val%P==0) or (r is not None and r[0]==0 and r[i]==val%P)
        cmp('1',ev(T['1'],v)*pow(inv(U),2,P),'1:lead')
        cmp('A',ev(T['A'],v)*pow(inv(U2*UA),2,P),'A:lead')
        cmp('A:I',ev(T['I'],v)*pow(inv(U2),2,P),'A:I')
        for nm,lp,ln,o in (('P',(1,2),(1,2,4,5,6),(0,3)),('Q',(0,2),(0,2,3,4,5),(1,6))):
            B,u,_=gauss(V,m2,al,lp,ln); uo=(al[o[0]]+al[o[1]])%P; w=dict(v); w.update(s11=B[0][0],s12=B[0][1],s22=B[1][1],r0=inv(uo)); w['n0']=gauss(V,m2,al,(o[0],),o)[2][0]
            cmp(nm,ev(T[nm],w)*pow(inv(u*uo),2,P),nm+':lead')
            la=(1,4,6) if nm=='P' else (0,3,4); B,u,_=gauss(V,m2,al,(1,) if nm=='P' else (0,),la); w['t11']=B[0][0]
            cmp(nm+'A',ev(T[nm+'A'],w)*pow(inv(u*uo*UA),2,P),nm+'A:lead'); cmp(nm+'A:I',0,nm+'A:I')
        # lifted soft terms: c(x,q,d) * w0 w1 (w0+w1)  ->  c/(-8) * E_block[D3 D4 D6]
        from gauss import stein,toX,Dpol,scal,a_
        if 'Ldd' not in globals():
            D=[Dpol(V[l],m2[l]) for l in (3,4,6)]; L346=scal(stein(toX(D[0]*D[1]*D[2]),(0,1),{0:{'p':-a_['f0']},1:{'p':-a_['f1']}},{(0,0):a_['e00'],(0,1):a_['e01'],(1,1):a_['e11']}))
            Ld={tuple(map(int,e)):(int(c.p),int(c.q)) for e,c in L346.to_dict().items()}; Ldd=Ld; print('lift E[D3 D4 D6]: atom monomials',len({e[1:] for e in Ld}))
        for k in ('D','AD'):
            c=ev(T[k+'raw'][(0,0,0,0,0,0,2,1,0)],v)
            for sg in (-1,): cmp(k,sg*c*inv(8)*ev(Ldd,v)*pow(inv(U2*UA),2,P),k+':lead')
        cmp('AD:I',0,'AD:I'); print('d',d,res)
