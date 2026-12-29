"""adj.py THREADS full|142 ROW Z1 Z2 ...: the row (solution of the adjoint system) from its start (z = 1 - X or -1/XI) through the given points -> row/adj_ROW_SUB.pkl {point: values}"""
from cfg import *
import sys,time,pickle,math,subprocess,struct; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import acb_poly,arb
ctx.prec=330; nt,sub,name=sys.argv[1:4]; OUTN=__import__('os').environ.get('OUTN',sys.argv[3]); t0=time.time(); ix=list(range(NALL)) if sub=='full' else pickle.load(open('row/clo.pkl','rb'))[0 if sub==NB else 1]; n=len(ix); E={(j,i):(-a,b) for (i,j),(a,b) in sub_(ix).items()}; rows=[[] for _ in range(n)]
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
st=pickle.load(open('row/row_%s.pkl'%name,'rb')); F=[acb(arb(x)) for x in (st['mu'] if sub==NA else [st['lam'][i] for i in ix])]; z=acb((1-arb(st['X'])).mid() if sub!=NA else (-1/arb(st['XI'])).mid())
if 'START' in __import__('os').environ: fk=__import__('os').environ['START'].split(':'); F=[acb(arb(x)) for x in pickle.load(open(fk[0],'rb'))[float(fk[1])]]; z=acb(arb(fk[1]))
path=[acb(arb(p.split('+')[0]),arb((p.split('+')+['0'])[1])) for p in sys.argv[4:]]; res={}; i8=lambda *a:struct.pack('<%dq'%len(a),*a); tag='row/ad_%s_%s'%(OUTN,sub); step=0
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
print('path',name,path,flush=True)
for b in path:
    while True:
        left=b-z; d=float(abs(left).mid()) if left!=0 else 0
        if d<1e-60: break
        zc=complex(float(z.real.mid()),float(z.imag.mid())); R=min(abs(zc-s) for s in sing); last=d<=.42*R; h=left if last else acb((left*arb(.42*R/d)).real.mid(),(left*arb(.42*R/d)).imag.mid()); h=acb(h.real.mid(),h.imag.mid()); rat=float(abs(h).mid())/R; K=int(185/-math.log(rat))+10
        open(tag+'.sys','wb').write(go(z,h)); open(tag+'.st','wb').write(i8(1)+b''.join(enc(x.real)+enc(x.imag) for x in F))
        r=subprocess.run(['./tay',tag+'.sys',tag+'.st',tag+'.out',str(K),nt],capture_output=True,text=True); assert r.returncode==0,r.stdout+r.stderr
        w=open(tag+'.out','rb').read()[8:]; F=[acb(dec(w[80*i:80*i+40]),dec(w[80*i+40:80*i+80])) for i in range(n)]; z=z+h; z=acb(z.real.mid(),z.imag.mid()); step+=1; print(step,'z=%.4f%+.4fi'%(float(z.real),float(z.imag)),'R %.3f K %d'%(R,K),r.stdout.strip(),'%.0f s'%(time.time()-t0),flush=True)
        if last: break
    if float(b.imag)==0: im=max(abs(float(x.imag)) for x in F); print('POINT',float(b.real),'largest %.3e'%max(abs(float(x.real)) for x in F),'imaginary %.1e'%im,flush=True); res[float(b.real)]=[x.real.str(75,radius=False) for x in F]
pickle.dump(res,open('row/adj_%s_%s.pkl'%(OUTN,sub),'wb')); print('done')
