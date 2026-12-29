"""carry45.py: all 45 regular solutions of the full system from w/W0_Z.pkl to z = 1 - x -> w/U_X_PATH.pkl. usage: carry45.py THREADS X PATH"""
from cfg import *
import sys,time,pickle,math,subprocess,struct; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import acb_poly,arb
ctx.prec=330; nt=sys.argv[1]; x1=sys.argv[2]; hy=float(sys.argv[3]) if len(sys.argv)>3 else .33; t0=time.time(); n=NALL; E=sub_(range(n)); KEEP=set(pickle.load(open('row/clo.pkl','rb'))[0]); assert all(j in KEEP for (i,j),(a,b) in E.items() if a!=0 and i in KEEP); rows=[[] for _ in range(n)]
for (i,j),(a,b) in E.items():
    if a!=0 and i in KEEP: rows[i].append((j,a,b))      # only the functions of the row below; their system is closed
SY=[]; sing=[0j]
for i in range(n):
    D=P1
    for j,a,b in rows[i]: D=D*b//D.gcd(b)
    SY.append((D,[(j,a*(D//b)) for j,a,b in rows[i]]))
    for r,m in (D.complex_roots() if D.degree()>0 else []):
        r=complex(float(r.real.mid()),float(r.imag.mid()))
        if all(abs(r-s)>1e-9 for s in sing): sing.append(r)
print('singular points',len(sing),sorted((round(s.real,4),round(s.imag,4)) for s in sing if abs(s)<1.6),'largest degree',max(D.degree() for D,_ in SY),flush=True)
Z0=open('w/sol_above.txt').readline().split('z = ')[1].split()[0]; Q=pickle.load(open('w/W0_%s.pkl'%Z0,'rb')); w=Q[0][1]; F=b''.join(enc(arb(x))+bytes(40) if k//w in KEEP else bytes(80) for k,x in enumerate(Q[0][2])); z=acb(arb(Z0)); end=acb(1-arb(x1)); path=(lambda w,o: o if not w else [acb(x,y) for x,y in w]+[end])(CF['numbers'].get('way_below'),[acb(.12,hy*.6),acb(.45,hy),acb(.8,hy*.7),end]); i8=lambda *a:struct.pack('<%dq'%len(a),*a); tag='w/c45_%s_%s'%(x1,hy); step=0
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
open('w/U_%s_%s.bin'%(x1,hy),'wb').write(F); print('done',flush=True)
