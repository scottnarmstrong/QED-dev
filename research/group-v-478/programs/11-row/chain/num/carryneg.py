"""carryneg.py: the 45 regular solutions of the closed system of 142 functions from z = -0.05 (w/N_0_-0.05.pkl) to z = -1/x -> w/UN_X_PATH.bin. usage: carryneg.py THREADS X PATH"""
from cfg import *
import sys,time,pickle,math,subprocess,struct; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import acb_poly,arb
ctx.prec=330; nt=sys.argv[1]; x1=sys.argv[2]; hy=float(sys.argv[3]) if len(sys.argv)>3 else .33; t0=time.time(); ix=pickle.load(open('row/clo.pkl','rb'))[1]; n=len(ix); E=sub_(ix); rows=[[] for _ in range(n)]
for (i,j),(a,b) in E.items():
    if a!=0: rows[i].append((j,a,b))
SY=[]; sing=[0j]
for i in range(n):
    D=P1
    for j,a,b in rows[i]: D=D*b//D.gcd(b)
    SY.append((D,[(j,a*(D//b)) for j,a,b in rows[i]]))
    for r,m in (D.complex_roots() if D.degree()>0 else []):
        r=complex(float(r.real.mid()),float(r.imag.mid()))
        if all(abs(r-s)>1e-9 for s in sing): sing.append(r)
print('singular points',len(sing),sorted((round(s.real,4),round(s.imag,4)) for s in sing if abs(s)<1.6),'largest degree',max(D.degree() for D,_ in SY),flush=True)
Q=pickle.load(open('w/N_0_-0.05.pkl','rb')); w=Q[0][1]; F=b''.join(enc(arb(x))+bytes(40) for x in Q[0][2]); z=acb(arb('-0.05')); end=acb(-1/arb(x1)); end=acb(end.real.mid()); path=(lambda w,o: o if not w else [acb(x,y) for x,y in w]+[end])(CF['numbers'].get('way_above'),[acb(-1,hy),acb(-5,hy*6),acb(-22,hy*24),end]); i8=lambda *a:struct.pack('<%dq'%len(a),*a); tag='w/cng_%s_%s'%(x1,hy); step=0
def go(z,h):
    X=acb_poly([z,h]); o=[i8(n)]
    for D,es in SY:
        q=acb_poly(D)(X)*X; g=q.degree(); iv=1/q[0]; o.append(i8(g,len(es)))
        for k in range(g+1): c=q[k]*iv if k else acb(1); o+=[enc(c.real),enc(c.imag)]
        hv=iv*h
        for j,a in es:
            p=acb_poly(a)(X); o.append(i8(j,p.degree()))
            for k in range(p.degree()+1): c=p[k]*hv; o+=[enc(c.real),enc(c.imag)]
    return b''.join(o)
print('path',path,flush=True)
for b in path:
    while True:
        left=b-z; d=float(abs(left).mid()) if left!=0 else 0
        if d<1e-60: break
        zc=complex(float(z.real.mid()),float(z.imag.mid())); R=min(abs(zc-s) for s in sing); last=d<=.42*R; h=left if last else acb((left*arb(.42*R/d)).real.mid(),(left*arb(.42*R/d)).imag.mid()); h=acb(h.real.mid(),h.imag.mid()); rat=float(abs(h).mid())/R; K=int(185/-math.log(rat))+10
        open(tag+'.sys','wb').write(go(z,h)); open(tag+'.st','wb').write(i8(w)+F)
        r=subprocess.run(['./tay',tag+'.sys',tag+'.st',tag+'.out',str(K),nt],capture_output=True,text=True); assert r.returncode==0,r.stdout+r.stderr
        F=open(tag+'.out','rb').read()[8:]; z=z+h; z=acb(z.real.mid(),z.imag.mid()); step+=1; print(step,'z=%.4f%+.4fi'%(float(z.real),float(z.imag)),'R %.3f K %d'%(R,K),r.stdout.strip(),'%.0f s'%(time.time()-t0),flush=True)
        if last: break
open('w/UN_%s_%s.bin'%(x1,hy),'wb').write(F); print('done',flush=True)
