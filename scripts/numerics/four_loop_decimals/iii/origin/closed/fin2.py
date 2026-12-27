import sys
exec(open('sparse.py').read().split("if __name__=='__main__'")[0])
P=[(4, '-1/2', 3, '1/2', 0), (4, '-1', 3, '1/2', 0), ('oo', '1', 3, '1', 0), (4, '1/2', 'oo', '-1', 0)]
def base():
    n,path,L,ops=pickle.load(open('sp_8.pkl','rb'))
    s,bl,log=run((fmpq(0),H),(fmpq(0),-H),path=path); assert not log and [x for c in bl for x in c]==L
    for i,j,c in ops: a,b=ratp(c); s.add(L[i],L[j],q(fmpq(a,b)))
    k=lambda x:(x,{'b20':1}.get(x,0))
    for t,d in (('b16',{'w.Lg':-4,'M8':-10,'b27':16,'b41':-2}),('b4',{'w.Lg':fmpq(-8,17),'M8':fmpq(-16,17),'b27':fmpq(32,17),'b41':fmpq(-4,17)}),('b17',{'w.Lg':-16,'M8':-2,'b24':-1,'b19':1}),('b20',{'M8':-1}),('b54',{'w.Lg':-12,'M8':8,'b27':-16,'b41':2})):
        for m,c in d.items(): s.add(k(t),k(m),q(c))
    return s,L
def show(s,L):
    A_={(i,j):x for i in L for j,x in s.A[i].items()}; stat(A_)
if __name__=='__main__':
    s,L=base(); show(s,L)
    for x in ('b16','b4','b17','b20','b54','1','w.1','s.1','b1','b2','b58','b37','b36'):
        i=next(l for l in L if l[0]==x); print(x,{j[0]:str(y) for j,y in s.A[i].items()}, 'column',sum(1 for l in L if i in s.A[l]))
