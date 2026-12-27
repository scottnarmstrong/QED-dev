"""Left inverse for the equations at y = 0 (lead_0); argument: shift."""
import store,sys; import flint as fl; from math import lcm,factorial
sh=int(sys.argv[1]); d=store.load(open('nf_0.json','r')); n=30; Q=fl.fmpq
def fq(z): a=(z+'/1').split('/')[:2]; return Q(int(a[0]),int(a[1]))
ev=d['ev']; U=[[fq(z) for z in X] for X in d['U'][:28]]; L=fl.fmpq_mat(n,n,[fq(z) for z in d['nil']])
for k,v in d['N'].items(): L=L+fl.fmpq_mat(n,n,[fq(z) for z in v])*Q(1,2**(sh*k))
pw=[fl.fmpq_mat(n,n,[Q(int(i==j)) for i in range(n) for j in range(n)])]
for k in range(1,5): pw.append(pw[-1]*L)
def row(i,a,k):
    r=[Q(0)]*n
    for l in range(n):
        t=a-ev[l]
        if 0<=t<28 and U[t][i*n+l]!=0:
            c=U[t][i*n+l]*Q(1,2**(sh*t))
            for j in range(n):
                if pw[k][l,j]!=0: r[j]+=c*pw[k][l,j]/factorial(k)
    return r
eqs=[];rows=[]
def add(q):
    r=row(*q); M=fl.fmpq_mat(len(rows)+1,n,[x for y in rows+[r] for x in y])
    if M.rank()==len(rows)+1: rows.append(r); eqs.append(q); return True
    return False
order=[(0,a,k) for a in range(-3,21) for k in (4,3,2,1,0)]
for q in order: add(q)
print('equations from V alone',len(eqs),'largest order in V',max(a for _,a,_ in eqs)-4); print('J at y^0 independent',add((29,3,0)),'number',len(eqs))
print('other equations of J that would be needed for logs, all dependent:',[ (a,k) for a in range(-3,4) for k in (4,3,2,1,0) if (a,k)!=(3,0) and fl.fmpq_mat(len(rows)+1,n,[x for y in rows+[row(29,a,k)] for x in y]).rank()>len(rows)] if len(rows)<n else 'full rank')
M=fl.fmpq_mat(n,n,[x for y in rows for x in y]); K=M.inv(); hb=lambda X:max(max(abs(int(z.p)).bit_length(),int(z.q).bit_length()) for z in X.entries())
dn=1
for z in K.entries(): dn=lcm(dn,int(z.q))
print('exact over Q: rank',M.rank(),'bits of the matrix',hb(M),'of the inverse',hb(K),'common denominator bits',dn.bit_length(),'nonzero of K',sum(z!=0 for z in K.entries()),'integer inverse max bits',max(abs(int(z*dn if False else z.p*(dn//z.q))).bit_length() for z in K.entries()))
print('equations (component, order in V or J, log):',[(i,a-(4 if i==0 else 3),k) for i,a,k in eqs])
store.dump(dict(sh=sh,eqs=eqs,K=[str(z) for z in K.entries()]),open('lead_0.json','w'))
