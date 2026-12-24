import sys,os,pickle,time,subprocess
sys.path.insert(0,'../gx')
from en import *
P=(1<<61)-1
def evp(p,pt):
    s=0
    for e,c in p.to_dict().items():
        v=int(c.p)*pow(int(c.q),P-2,P)%P
        for k,x in enumerate(e):
            if x: v=v*pow(pt[k],x,P)%P
        s=(s+v)%P
    return s
def point(al,d):
    pt=[al[i]%P for i in range(9)]+[d%P]+[0]*NI
    for k in sorted(LEAD): pt[10+k]=pow(evp(LEAD[k],pt),P-2,P)
    return pt
def eng(fam,W,dimd='987654321',x='g',mu=None):
    code='''
import os,sys; os.chdir("../../fans/work"); sys.path.insert(0,"."); os.environ["DIMD"]="%s"
from sh import *
V,m2=geo("%s"); N0=numer("p",tokens("%s"),V,m2); f=lift("%s",N0,V,m2,nuof(N0))
print(repr(f.eng(%r,1,4)))'''%(dimd,x,x,x,W)
    return eval(subprocess.run([sys.executable,'-c',code],capture_output=True,text=True).stdout.strip().split('\n')[-1])
if __name__=='__main__':
    fd=pickle.load(open('fam_g.pkl','rb'))['f']; F=Fam(fd)
    w=list(map(int,sys.argv[1].split(','))); u=[0]*9; nu=fd['nu']; wn=sum(a*b for a,b in zip(w,nu))
    t0=time.time(); E,U0=F.EN(u,w); Lv=Levels(E,0)
    a,c,dd,al=eng(fd,w); print('eng4 order',a[3],'c',c[:3])
    iU=Inv(U0); n0=iU.n0; low=a[3]-wn+2*n0; print('n0',n0,'expected lowest E order',low,'lower bound',Lv.lo(0))
    for k in range(3):
        x=Lv.co(0,low+k); pt=point(al,987654321); print('order',low+k,'terms',len(x),'mod p',evp(x,pt),'eng4',c[k],round(time.time()-t0,1),'s',flush=True)
    for n in range(Lv.lo(0),low):
        x=Lv.co(0,n); print('below: order',n,'zero after clearing' if clear(x)==0 else 'NONZERO',flush=True)
