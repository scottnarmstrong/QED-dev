from gen import *
s=B('i'); specs=json.load(open('specs_i.json')); at,U,F=s.atoms(s.V); u={k:v[2][:7] for k,v in s.FD['els'].items()}
G=s.graph(s.V,(0,1,2),range(s.n),'full graph'); N=s.subst(s.full(s.V),AN[1:10],{k:(v,U) for k,v in at.items()},{k:(['r',G,int(k[1]),int(k[2])] if k[0]=='r' else ['m',G,int(k[1])]) for k in at}); T={():(N,U)}; s.how['1']='unsubtracted term (iTerm .one false): Gaussian mean over the full graph of the lifted label numerator, collected in the atoms of the full graph'
for nm,fr,e in (('A',(),'A'),('B',(),'B'),('P',(),'P'),('PA',('P',),'A'),('PB',('P',),'B')): T[tuple(nm)]=s.derive(*T[fr],u[e]); s.how[nm]='order-0 part along u_%s=%s of term %s, atoms replaced by their leading parts (iTop %s)'%(e,list(u[e]),''.join(fr) or '1',nm.lower())
L=s.EL((0,),(0,3),(3,)); l=s.leadE(L,u['C'])
U03=upoly(s,(0,3))[0]; ld=lead(U03,u['C'])[1]
for k in list(T):
    n,Uk=s.derive(*T[k],u['C']); q=s.Px.from_dict({e:fmpq(v) for e,v in Uk.items()})/s.Px.from_dict({e:fmpq(v) for e,v in ld.items()}); Uq=pmul({tuple(map(int,e)):int(c) for e,c in q.to_dict().items()},U03)
    T[k+('C',)]=(s.mul(s.div(n,l),L),Uq); s.how[''.join(k)+'C']='soft letter C on term %s: order-0 part along u_C, divided by the leading part of E[D3] over the soft block (0,3), times E[D3] (iSoftNum)'%(''.join(k) or '1')
print({''.join(k) or '1':len(v[0]) for k,v in T.items()})
order_=[tuple(t['f']) for t in specs]; TT=[(''.join(k) or '1',T[k][1],'lead',k,T[k][0],(-1)**len(k)) for k in order_]
if __name__=='__main__': print(write(s,TT,specs,'f3i.json'))
