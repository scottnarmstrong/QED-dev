"""lead_A = w^.. [M f_d/2 + N((d+2)x-4)] ; find universal k1,k2 with M + c k1 G = 2 k2 I at random points, c=(d-2)^2/(2(d-1))"""
import sys; from sh import *
from fac import rank
def rr(x):
    for b in range(1,3000):
        a=(x*b+P//2)%P-P//2
        if abs(a)<3*10**6: return f'{a}/{b}'
    return '?'
fc=(DD*DD-4)*inv(4)%P; c=(DD-2)**2*inv(2*(DD-1))%P
def run(x,A,kind='p'):
    f,fi,fg=triple(x,A,kind); g,e=A
    EA=UVel(f,A); rg=random.Random(2); R=[]
    al=f.eng([0]*9,1)[3]
    for _ in range(8):
        mu=[rg.randrange(1,10**6) for _ in range(9)]; Y=[];X=[]
        for m in (2,3,5):
            m_=list(mu); m_[e]=m*mu[e]; r=raw(f,(EA,),[0]*9,1,2,m_)[0]; ag,ae=al[g]*m_[g]%P,al[e]*m_[e]%P; W=(ag+ae)%P
            Y.append(r[1][0]*pow(W,3,P)*__import__('math').prod(pow(al[t]*m_[t],2,P) for t in f.tads)%P); X.append(ae*inv(W)%P)
        a1=(Y[0]-Y[1])*inv(X[0]-X[1])%P; a0=(Y[0]-a1*X[0])%P; assert (a0+a1*X[2]-Y[2])%P==0
        q=4*inv(DD+2)%P; M=(a0+q*a1)*inv(1+q*fc)%P
        tf=lambda F:__import__('math').prod(pow(al[t]*mu[t],2,P) for t in F.tads)%P
        gt=lambda F: raw(F,(),[0]*9,1,2,mu)[0][1][0]*tf(F)%P
        R.append((M,gt(fi),gt(fg)))
    # solve M = 2k2 I - c k1 G from two points
    (M1,I1,G1),(M2,I2,G2)=R[:2]; dt=inv(I1*G2-I2*G1); u=(M1*G2-M2*G1)*dt%P; v=(I1*M2-I2*M1)*dt%P
    print('d',DIMD,x,A,kind,'k2 =',rr(u*inv(2)%P),'k1 =',rr(-v*inv(c)%P),'holds at',sum((u*i+v*g_-M)%P==0 for M,i,g_ in R[2:]),'of 6 further points',flush=True)
for a in (('2b','A','p'),('2b','A','t'),('j','A','p'),('g','A','p'),('b','A','p'),('e','B','p'),('h','A','p'),('h','B','p')): run(a[0],SE[a[0]][a[1]],a[2])
