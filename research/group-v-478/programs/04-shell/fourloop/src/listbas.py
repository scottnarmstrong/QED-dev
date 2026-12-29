"""listbas.py PICKFILE OUT [SOLVELOG TARGET] : writes OUT.ix and OUT.d in the format of basis/set3v, the 123 labels of set3v first with their numbers unchanged; last columns: number in the source list, text key host:powers/v/w, and for the target of SOLVELOG order of its coefficient in d-4 (z = zero)"""
import sys,re,hashlib
pick=[l.split()[0] for l in open(sys.argv[1])]; out=sys.argv[2]
no=dict(l.split() for l in open('w/F.d.no')); inv={}; old=[l.split() for l in open('basis/set3v.ix')]; ix={}
for l in open('w/pw.ix'): x=l.split(); ix['F'+x[0]]=x
for l in open('w/B.ix'): x=l.split(); ix[x[0]]=x
src={p:('F'+no[p] if p in no else p) for p in pick}; key=lambda x:(x[2],x[3],x[4],x[6],x[7])
o3={key(x):int(x[0]) for x in old}; first=[None]*len(old); rest=[]
for p in pick:
    k=key(ix[src[p]])
    if k in o3: assert first[o3[k]-1] is None; first[o3[k]-1]=p
    else: rest.append(p)
miss=[i+1 for i,p in enumerate(first) if p is None]; print('labels of set3v in the basis',len(old)-len(miss),'missing',miss,'new',len(rest))
order=[p for p in first if p]+rest; pos={p:i+1 for i,p in enumerate(order)}; open(out+'.ord','w').writelines(p+'\n' for p in order)
co={}
if len(sys.argv)>3:
    pk={i+1:p for i,p in enumerate(pick)}
    for l in open(sys.argv[3]):
        t=l.split()
        if t[0]=='x' and t[1]==sys.argv[4]: co[pk[int(t[2])]]='z' if t[3]=='999' else t[3]
def tkey(x):
    s=x[2]+':'+x[6]
    if x[4] in 'CQ': v,w=x[7].split('.'); s+=('/'+v+'/'+w)*(2 if x[4]=='Q' else 1)   # (v.w)^2 : v/w twice
    else: assert x[4]=='0',x[4]
    return s
D={}; need=set(pick)
for f in ('w/F.d','w/B.d'):
    for l in open(f):
        a,b=l.rstrip().split(None,1)
        if a in need: D.setdefault(a,[]).append(b)
with open(out+'.ix','w') as f, open(out+'.d','w') as g:
    for p in order:
        x=ix[src[p]]; print(pos[p],*x[1:8],x[0],tkey(x),co.get(p,'-'),file=f)
        for b in D[p]: print(pos[p],b,file=g)
import collections; print('kinds',collections.Counter(ix[src[p]][4] for p in order),'rows',sum(len(D[p]) for p in order)); 
if co: print('orders of the coefficients',collections.Counter(co[p] for p in order),'new ones not used',sum(co[p]=='z' for p in rest))

keys=[tkey(ix[src[p]]) for p in order]; assert len(set(keys))==len(keys); open(out+'.keys','w').writelines(k+'\n' for k in keys); print('sha256 of the sorted keys',hashlib.sha256('\n'.join(sorted(keys)).encode()).hexdigest())
