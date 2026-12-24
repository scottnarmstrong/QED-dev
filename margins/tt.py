import forest; from run2 import *; from final_fo import FO
for mm,xx in ((48,12),(200,50),(400,100)):
    forest.MM=mm;forest.XX=xx
    f,e=setup('c',False); fo=named(e,FO['c']); w=[0,2,4,3,3,3,0,2,0]; t=time.time()
    o=ordphi(f,fo[0],w); print(mm,[ (r and r[:1]) for r in [term(f,q,[a-ordphi(f,q,w) if i<8 else 0 for i,a in enumerate(w)],1) for q in fo]],value(f,fo,[a-o if i<8 else 0 for i,a in enumerate(w)])[:2],round(time.time()-t,2))
