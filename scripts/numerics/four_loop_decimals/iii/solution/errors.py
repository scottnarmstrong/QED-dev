"""All errors from T = 4 to T = 40 and T = 3/8, in the integers of the Lean tests (ColumnTest.lean, ColumnEnd.lean), from disc<disc>.pkl
(gen_discs.py) and cert_sixteen.pkl, cert_one.pkl. Writes errors.pkl with everything that the Lean files need."""
import sys,pickle,math
from fractions import Fraction as Fr
from place import STORE; OUT=STORE+'disc'
ceil=lambda a,b: -((-a)//b); R=lambda d: pickle.load(open(OUT+d+'.pkl','rb')); lg=lambda x: float(math.log2(x)) if x else -1.
rnd=lambda a,b: (2*a+b)//(2*b); bits=lambda E: ' '.join('%d'%int(x).bit_length() for x in E)
def vals(x,u): return [[sum(c*u**k for k,c in enumerate(f)) for f in col] for col in x['sol']]
def step(x,E): return [ceil(x['fn']*(e+2*x['len']*d),x['fd']) for e,d in zip(E,x['dn'])]
def inner(end): # rows as in EndRows/Inner.lean: entries q_i(1) for the functions 1..49, |Y_i| <= wt_i/2^40 M -> |sum| <= Delta 2^-beta M
    B=pickle.load(open(STORE+f'cert_{end}.pkl','rb')); return B['w'],[([0]+[sum(q) for q in Q]+[0],Dl) for Dl,Q in B['q']]
def endpoint(x,u,E,V,us):
    v=vals(x,u); N=x['N']; g=lambda c,i: V[c][i] if V[c] else 0
    return dict(v=v,V=V,u=us,s=[max(ceil(abs(v[c][i]-g(c,i))+x['W'][i]*E[c],us[i]) for i in range(N)) for c in range(26)])
def cond(x,P,E,m,eps):
    N=x['N']; g=lambda c,i: P['V'][c][i] if P['V'][c] else 0; a=[sum(m[i]*(P['v'][c][i]-g(c,i)) for i in range(N)) for c in range(26)]
    nw=sum(abs(m[i])*x['W'][i] for i in range(N))
    h=max(0,min(nw*e+eps*s for e,s in zip(E,P['s'])).bit_length()-7);   # the rounding costs at most 2^-6 of the error
    M=[rnd(y,2**h) for y in a]
    return dict(m=m[:N],r=0,eps=eps,h=h,M=M,d=[ceil(abs(y-2**h*k)+nw*e+eps*s,2**h) for y,k,e,s in zip(a,M,E,P['s'])])
def join(a,b,E,rel=(),piv=()):
    A=vals(a,a['c1'][0]); B=vals(b,b['c0'][0]); N=a['N']; wa,wb=a['W'],b['W']; assert a['q1']==1 and b['q0']==1 and N==b['N']
    X,Y=(1,1) if wa==wb else (max(ceil(x*1000,y) for x,y in zip(wa,wb)),1000); K=len(rel); t=0; Q=[]; q=[]
    if K:
        G=[[Fr(r['m'][p],2**r['h']) for p in piv] for r in rel]   # the vectors are the columns of the inverse, at the pivots
        I=[[1/G[0][0]]] if K==1 else (lambda D: [[G[1][1]/D,-G[0][1]/D],[-G[1][0]/D,G[0][0]/D]])(G[0][0]*G[1][1]-G[0][1]*G[1][0])
        t=max(abs(m) for r in rel for m in r['M']).bit_length()+8
        for k in range(K):
            v=[0]*N
            for j,p in enumerate(piv): v[p]=round(I[j][k]*2**t)
            Q.append(v); q.append(max(ceil(abs(y),w) for y,w in zip(v,wb)))
    eps=[max(ceil(abs(2**t*(A[c][i]-B[c][i])-sum(r['M'][c]*v[i] for r,v in zip(rel,Q))),2**t*wb[i]) for i in range(N)) for c in range(26)]
    E2=[ceil(2**t*X*e+Y*(sum(k*r['d'][c] for k,r in zip(q,rel))+2**t*z),2**t*Y) for c,(e,z) in enumerate(zip(E,eps))]
    return dict(X=X,Y=Y,eps=eps,t=t,Q=Q,q=q,K=K),E2
def chain(path,end,piv,beta):
    E=[1]*26; out={}
    for n,d in enumerate(path):
        x=R(d); E1=step(x,E); out[d]=dict(E0=E,E1=E1); print(f'{d:>6} start {bits(E)}\n       end   {bits(E1)}')
        if n+1==len(path): break
        y=R(path[n+1]); rel=[]
        if n==1:
            w,rows=inner(end); us=[2**200]+w+([2**200] if x['N']==51 else []); P=endpoint(x,x['c1'][0],E1,[[] for _ in range(26)],us); out['end']=P
            for (m,Dl),be in zip(rows,beta): rel.append(cond(x,P,E1,m[:x['N']],2**(Dl.bit_length()+40-be)))   # Delta = 2^r, the test in EndRows/Inner.lean
            print('       sizes',bits(P['s'])); [print('       relation M',bits(r['M']),'\n                d',bits(r['d']),'h',r['h'],'eps bits',r['eps'].bit_length()) for r in rel]; out['rel']=rel
        J,E=join(x,y,E1,rel,piv if rel else ()); out['join',path[n+1]]=J; print('       jump ',bits(J['eps']),'weights %.3f'%(J['X']/J['Y']),'t',J['t'],'q',[k.bit_length() for k in J['q']])
    return out
if __name__=='__main__':
    # usage: errors.py [beta at 16] [beta of the two rows at 1]: errors 2^-beta of the relations
    b=[int(x) for x in sys.argv[1:4]]+[279,279,280][len(sys.argv[1:4]):]
    r=dict(up=chain(['4','59','16','63'],'sixteen',[35],[b[0]]),down=chain(['4down','31','1'],'one',[29,26],[b[1],b[2]])); pickle.dump(r,open(STORE+'errors.pkl','wb'))
