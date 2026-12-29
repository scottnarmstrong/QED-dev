"""endsub.py: as endpt.py for the closed system of 142 functions; POINT 0 (x = z, may be negative) or inf (x = -1/z) -> w/N_POINT_X.pkl. (from endpt.py)  values near z = 0 (point 0, x = z) or z = 1 (point 1, x = 1 - z) of the selected local solutions of the full system -> w/W0_X.pkl or w/W_X.pkl. usage: endpt.py THREADS X POINT"""
from cfg import *
import sys,time,pickle,math,subprocess,struct; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import arb,arb_mat; from multiprocessing import get_context
ctx.prec=330; nt=int(sys.argv[1]); X0=sys.argv[2]; PT=sys.argv[3]; x0=arb(X0); t0=time.time(); ix=pickle.load(open('row/clo.pkl','rb'))[1]; n=len(ix); O=Local(sub_(ix),n,PT if PT=='inf' else int(PT)); D=pickle.load(open('w/loc_%s.pkl'%PT,'rb')) if PT=='inf' else None; L0=x0.log() if x0>0 else arb(0); i8=lambda *a:struct.pack('<%dq'%len(a),*a)
aq=lambda q:arb(int(q.p))/int(q.q); R0=arb_mat(n,n,[aq(y) for y in O.R0.entries()]); I=arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)]); rat=abs(float(x0))/O.rad; add_=int(190/-math.log(rat))+8
def inv(a):
    ctx.prec=330; m,sp,sq=a; s=arb(sp)/sq; M=(I*(arb(m)+s)-R0).inv(); return b''.join(enc(y) for y in M.entries())
res=[]
if __name__=='__main__':
    print('radius',O.rad,'orders',add_,'numbers in N',sum(1 for M in O.N for y in M.entries() if y!=0),flush=True)
    if D is None:
        O.exact(4); O.select(lambda i,k,l:k<0 or l>0 or k.q!=1,4); S=lambda M:(M.nrows(),M.ncols(),{(i,j):(int(M[i,j].p),int(M[i,j].q)) for i in range(M.nrows()) for j in range(M.ncols()) if M[i,j]!=0}); D=dict(keep=[((int(sg.p),int(sg.q)),{m:[S(x) for x in xs] for m,xs in g.items()},c,KS) for sg,g,c,KS in O.keep])
    for (sp,sq),g,w,KS in D['keep']:
        if w==0: continue
        s=arb(sp)/sq; m0=min(g); J=max(len(xs) for xs in g.values()); deg=max(len(O.N),len(O.D))-1; fn='w/frs%s_%s_%d'%(PT,X0,sp); f=open(fn+'.in','wb'); m2=KS+add_; f.write(i8(n,w,J,deg,m0,KS,m2,sp)) # half = 2 s
        for k in range(deg+1): f.write(enc(aq(O.D[k])*x0**k if k<len(O.D) else 0))
        for k in range(deg+1):
            nz=[(i,j,O.N[k][i,j]) for i in range(n) for j in range(n) if O.N[k][i,j]!=0] if k<len(O.N) else []; f.write(i8(len(nz))+b''.join(i8(i,j)+enc(aq(y)*x0**k) for i,j,y in nz))
        for m in range(m0,KS+1):
            xs=g.get(m,[]); px=x0**m*(x0**s if s!=0 else 1)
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
        b=open(fn+'.out','rb').read(); res.append((sp,w,arb_mat(n,w,[dec(b[40*q:40*q+40]) for q in range(n*w)])))
    Ti=arb_mat(n,n)
    for (i,j),r in O.Tinv.items(): Ti[i,j]=flint_eval(r,x0)
    pickle.dump([(sp,w,[y.str(85,radius=False) for y in (Ti*M).entries()]) for sp,w,M in res],open('w/N_%s_%s.pkl'%(PT,X0),'wb')); print('done %.0f s'%(time.time()-t0))
