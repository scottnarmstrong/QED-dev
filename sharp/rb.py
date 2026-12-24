from res2 import *
b=load('2b','F2bV0p',SC2b); uA={1:1,3:1}; uD={0:-2,2:-1}
fb=dict(A=Term(b,-1,[uA],[(1,3),(0,2)]),D=Term(b,-1,[uD],[(1,3),(0,2)],soft=1),AD=Term(b,1,[uA,uD],[(1,3),(0,2)],soft=1))
def allb(ev,dv):
    n=8*(dv-1)*(dv-2); return {k:-T.sign*face(T,ev,dv)/n for k,T in fb.items()}
if __name__=='__main__':
    ep=mp.mpf('1e-10'); dv=4-2*ep; f=allb(EV_dr(dv),dv); q=oneloop(EV_dr(dv),dv)
    F2b=piece=None
    print('DR faces',{k:mp.nstr(v,20) for k,v in f.items()},'sum',mp.nstr(sum(f.values()),20))
    for ep in (mp.mpf('1e-8'),mp.mpf('1e-9')):
        dv=4-2*ep; f=allb(EV_dr(dv),dv); s=sum(f.values()); print('faces DR: finite parts; eps*sum',mp.nstr(ep*s,18)); g2=mp.gamma(1+ep)**2
        print('  bare f2b - faces ->',mp.nstr((14/ep+39)*1-s/g2,15),' expected 9')
