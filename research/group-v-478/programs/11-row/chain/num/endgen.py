"""endgen.py THREADS full|SUB[adj] POINT X HEADS OUT: values near a point (0, 1, inf; x = z, 1-z, -1/z) of the local solutions stored in HEADS -> OUT (list of (s, columns, matrix as text))"""
from cfg import *
import sys,time,pickle,math,subprocess,struct; sys.path[:0]=['src','row']; from blk import *; from fxio import *; from flint import arb,arb_mat; from multiprocessing import get_context
ctx.prec=330; nt=int(sys.argv[1]); sub=sys.argv[2]; PT=sys.argv[3]; X0=sys.argv[4]; HF,OF=sys.argv[5:7]; x0=arb(X0); t0=time.time(); AD=sub.endswith('adj'); sub=sub.replace('adj',''); ix=list(range(NALL)) if sub=='full' else pickle.load(open('row/clo.pkl','rb'))[0 if sub==NB else 1]; n=len(ix); from nphead import place; PT={'0':'0+'}.get(PT,PT); EE,pt=place(sub_(ix),PT); EE={(j,i):(-a,b) for (i,j),(a,b) in EE.items()} if AD else EE; O=Local(EE,n,pt); D=pickle.load(open(HF.split(':')[0],'rb')); D=D[HF.split(':')[1]] if ':' in HF else D; L0=x0.log()+(arb(sys.argv[7].split('/')[0])/int(sys.argv[7].split('/')[1])).log() if len(sys.argv)>7 else x0.log(); # logarithm of (Q/R) x
if 1:
    i8=lambda *a:struct.pack('<%dq'%len(a),*a)
aq=lambda q:arb(int(q.p))/int(q.q); R0=arb_mat(n,n,[aq(y) for y in O.R0.entries()]); I=arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)]); rat=float(x0)/O.rad; add_=int(190/-math.log(rat))+8
def inv(a):
    ctx.prec=330; m,sp,sq=a; s=arb(sp)/sq; M=(I*(arb(m)+s)-R0).inv(); return b''.join(enc(y) for y in M.entries())
res=[]
if __name__=='__main__':
    print('radius',O.rad,'orders',add_,'numbers in N',sum(1 for M in O.N for y in M.entries() if y!=0),flush=True)
    for (sp,sq),g,w,KS in (D if isinstance(D,list) else D['keep']):
        if w==0: continue
        s=arb(sp)/sq; m0=min(g); J=max(len(xs) for xs in g.values()); deg=max(len(O.N),len(O.D))-1; fn=OF+'.s%d'%sp; f=open(fn+'.in','wb'); m2=KS+add_; f.write(i8(n,w,J,deg,m0,KS,m2,sp)) # half = 2 s
        for k in range(deg+1): f.write(enc(aq(O.D[k])*x0**k if k<len(O.D) else 0))
        for k in range(deg+1):
            nz=[(i,j,O.N[k][i,j]) for i in range(n) for j in range(n) if O.N[k][i,j]!=0] if k<len(O.N) else []; f.write(i8(len(nz))+b''.join(i8(i,j)+enc(aq(y)*x0**k) for i,j,y in nz))
        for m in range(m0,KS+1):
            xs=g.get(m,[]); px=x0**(arb(m)+s)
            for l in range(J):
                a={}
                for j in range(l,len(xs)):
                    c=px*math.comb(j,l)*L0**(j-l)
                    for key,(p,q) in xs[j][2].items(): a[key]=a.get(key,arb(0))+c*p/q
                f.write(b''.join(enc(a[i,j]) if (i,j) in a else bytes(40) for i in range(n) for j in range(w)))
        with get_context('fork').Pool(nt) as P:
            for b in P.imap(inv,[(m,sp,sq) for m in range(KS+1,m2+1)]): f.write(b)
        f.close(); print('s',sp,sq,'columns',w,'logs',J-1,'start orders',m0,KS,'input %.0f MB'%(f and __import__('os').path.getsize(fn+'.in')/1e6),'%.0f s'%(time.time()-t0),flush=True)
        r=subprocess.run(['./frob',fn+'.in',fn+'.out',str(nt)],capture_output=True,text=True); print(r.stdout.strip(),r.stderr,'%.0f s'%(time.time()-t0),flush=True); assert r.returncode==0
        b=open(fn+'.out','rb').read(); __import__('os').remove(fn+'.in'); res.append((sp,w,arb_mat(n,w,[dec(b[40*q:40*q+40]) for q in range(n*w)])))
    Ti=arb_mat(n,n)
    for (i,j),r in O.Tinv.items(): Ti[i,j]=flint_eval(r,x0)
    pickle.dump([(sp,w,[y.str(85,radius=False) for y in (Ti*M).entries()]) for sp,w,M in res],open(OF,'wb')); print('done %.0f s'%(time.time()-t0))
