"""Taylor coefficients of the 54 functions on all panels from the values at u = 1/3 (no error bounds).  usage: chain.py BITS STARTFILE"""
import sys, json;from base import *
PB=int(sys.argv[1]) if len(sys.argv)>1 else 700;sf=sys.argv[2] if len(sys.argv)>2 else 'start_u13.json'
J=json.load(open(sf));assert J['order']==order;V=[(lambda f:(2*f.numerator*2**PB+f.denominator)//(2*f.denominator))(Fr(v)) for v in J['values']];d=pad(Dl,Nl)
rows_=[[] for _ in range(n)]
def series(c,r,V,terms):
    """coefficients in X=(u-c)/r from the values at u=c"""
    m=math.lcm(c.denominator,r.denominator);g,D,N=codes(int(c*m),int(r*m),m,Nl,d);R=[[] for _ in range(n)]
    for (i,j),l in N.items():R[i].append((j,l))
    P=[[v] for v in V];D0=D[0];mm=len(D)
    for k in range(terms-1):
        new=[]
        for i in range(n):
            s=0
            for j,l in R[i]:
                q=P[j]
                for t in range(min(k,len(l)-1)+1):
                    if l[t]:s+=l[t]*q[k-t]
            q=P[i]
            for t in range(1,min(k,mm-1)+1):s-=D[t]*(k+1-t)*q[k+1-t]
            q_=D0*(k+1);new.append((2*s+q_)//(2*q_) if q_>0 else (-2*s-q_)//(-2*q_))
        for i in range(n):P[i].append(new[i])
    return P
at=lambda P,x:[sum(q) if x==1 else sum(c if i%2==0 else -c for i,c in enumerate(q)) for q in P]
def T(ratio):return int(PB/-math.log2(ratio))+12
def move(u,V,v):
    r=abs(v-u);P=series(u,r,V,T(r/min(u,1-u)));return at(P,1 if v>u else -1)
if __name__=='__main__':
    ks=PANELS.index(START);out={}
    def panel(k,u,V):
        a,b=PANELS[k];c=(a+b)/2;r=(b-a)/2;P=series(c,r,move(u,V,c),T(r/min(c,1-c)));out[k]=P;x=(u-c)/r
        if abs(x)==1:q=at(P,x);print('panel',k,a,b,'terms',len(P[0]),'closure at the start point 2^%d'%(max(abs(s-t) for s,t in zip(q,V)).bit_length()-PB),'largest value 2^%d'%(max(map(abs,V)).bit_length()-PB),flush=True)
        return P
    P=panel(ks,Fr(1,3),V);L,R=at(P,-1),at(P,1)
    for k in range(ks-1,-1,-1):L=at(panel(k,PANELS[k][1],L),-1)
    for k in range(ks+1,len(PANELS)):R=at(panel(k,PANELS[k][0],R),1)
    pickle.dump(dict(PB=PB,P=out),open('chain.pkl','wb'))
    v=out[ks][1];print('check: L at the centre 7/16 minus -log(7/16):',v[0]/2**PB+math.log(7/16),'function 0 constant:',all(P[0][0]==2**PB and not any(P[0][1:]) for P in out.values()))
