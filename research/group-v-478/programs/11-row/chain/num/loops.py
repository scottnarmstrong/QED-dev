"""loops.py THREADS SUB START OUT P1 P2! ...: solutions F (columns of START: z, F or cols) along the path; at points with ! the values are kept as new columns of OUT (all such points must be the same point)"""
from cfg import *
import sys,time,pickle,math,subprocess,struct; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import acb_poly,arb
ctx.prec=330; nt,sub,SF,OF=sys.argv[1:5]; t0=time.time(); ix=list(range(NALL)) if sub=='full' else pickle.load(open('row/clo.pkl','rb'))[0 if sub==NB else 1]; n=len(ix); E=sub_(ix); rows=[[] for _ in range(n)]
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
st=pickle.load(open(SF,'rb')); z=acb(arb(st['z']),arb(st.get('zi','0'))); cols=st['cols'] if 'cols' in st else [[(x,'0') for x in st['F']]]
if len(cols[0])==NALL and n!=NALL: cols=[[c[i] for i in ix] for c in cols]
w=len(cols); assert all(len(c)==n for c in cols); F=b''.join(enc(arb(cols[c][i][0]))+enc(arb(cols[c][i][1])) for i in range(n) for c in range(w)); res=[]; i8=lambda *a:struct.pack('<%dq'%len(a),*a); tag='row/lp_'+OF.split('/')[-1]; step=0
def pt(p):
    k=max(p.rfind('+',1),p.rfind('-',1)); return acb(arb(p)) if k<1 else acb(arb(p[:k]),arb(p[k:]))
path=[(p.endswith('!'),pt(p.strip('!'))) for p in sys.argv[5:]]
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
done_={}
for keep,b in path:
    while True:
        left=b-z; d=float(abs(left).mid()) if left!=0 else 0
        if d<1e-60: break
        zc=complex(float(z.real.mid()),float(z.imag.mid())); R=min(abs(zc-s) for s in sing); last=d<=.42*R; h=left if last else acb((left*arb(.42*R/d)).real.mid(),(left*arb(.42*R/d)).imag.mid()); h=acb(h.real.mid(),h.imag.mid()); rat=float(abs(h).mid())/R; K=int(185/-math.log(rat))+10
        key=(z.real.str(85,radius=False),z.imag.str(85,radius=False),h.real.str(85,radius=False),h.imag.str(85,radius=False))          # a turn uses the same steps as the one before
        if key not in done_: done_[key]=tag+'.sys%d'%len(done_); open(done_[key],'wb').write(go(z,h))
        open(tag+'.st','wb').write(i8(w)+F)
        r=subprocess.run(['./tay',done_[key],tag+'.st',tag+'.out',str(K),nt],capture_output=True,text=True); assert r.returncode==0,r.stdout+r.stderr
        F=open(tag+'.out','rb').read()[8:]; z=z+h; z=acb(z.real.mid(),z.imag.mid()); step+=1; print(step,'z=%.4f%+.4fi'%(float(z.real),float(z.imag)),'R %.3f K %d'%(R,K),r.stdout.strip(),'%.0f s'%(time.time()-t0),flush=True)
        if last: break
    if keep:
        v=[[(dec(F[80*(i*w+c):80*(i*w+c)+40]).str(80,radius=False),dec(F[80*(i*w+c)+40:80*(i*w+c)+80]).str(80,radius=False)) for i in range(n)] for c in range(w)]; res+=v; print('KEPT at',complex(float(z.real),float(z.imag)),flush=True); zk=z
pickle.dump(dict(z=zk.real.str(85,radius=False),zi=zk.imag.str(85,radius=False),cols=res),open(OF,'wb')); print('done, different steps',len(done_))
for f in done_.values(): os.remove(f)
