import sys; x=sys.argv[1]; seed=int(sys.argv[2]) if len(sys.argv)>2 else 1; sys.argv=['scan.py',x,'1','0/1']
exec(open('scan.py').read().split("t0=time.time(); ps,specs")[0]); sys.path.insert(0,'../t2lean'); import leanside as Ls
al=f.eng([0]*9,seed)[3]; print('f3'+x,'d',DIMD,'nu scan',f.nu,'al',al,flush=True)
Lt,gam=getattr(Ls,'dens_'+x)(DD,list(al))
can=lambda s:''.join(sorted(s.replace('1','')))
def coll(L):
    g={}
    for v,k,u in L: g[(k%P,u%P)]=(g.get((k%P,u%P),0)+v)%P
    return {k:v for k,v in g.items() if v}
Lc={can(k):coll(v) for k,v in Lt.items()}; ref=None; ok=True; seen=set()
for t,nm in zip(fo,names):
    q=[]
    for v,ser,ph,(lead,_) in pieces(t,[0]*9,seed): assert v>=0,v; q.append((ser[0] if v==0 else 0,ph,lead))
    S=coll(q); L=Lc.get(can(nm)); seen.add(can(nm))
    if L is None: print('  ',nm,'not in Lean; scan',('zero' if not S else 'NONZERO')); ok&=not S; continue
    if ref is None: (k,v),=S.items(); ref=v*Ls.inv(L[k])%P; print('   scan * prod alpha^(nu-1) / Lean from forest 1 =',ref*Ls.pre(list(al),f.nu)%P)
    eq_=S.keys()==L.keys() and all(S[k]==L[k]*ref%P for k in S); ok&=eq_
    print('  ',nm,'pieces',len(S),len(L),'keys equal',S.keys()==L.keys(),'EQUAL' if eq_ else 'DIFFERENT '+str([(S.get(k,0)*Ls.inv(L.get(k,0)*ref) %P) for k in set(S)|set(L)]),flush=True)
print('f3'+x,'d',DIMD,'seed',seed,'Lean terms',len(Lc),'all in list',set(Lc)<=seen,'RESULT','ALL EQUAL' if ok and set(Lc)<=seen else 'MISMATCH')
