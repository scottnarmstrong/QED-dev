from final_fo import FO; from run2 import *
x=sys.argv[1]; cap=int(sys.argv[2]); f,e=setup(x,False); fo=named(e,FO[x]); rs=[w for w in enumrays(fanpolys(f,fo),len(f.L),cap) if max(w)>=6]; t0=term
import forest
forest.term=lambda f,els,w,seed,k=4,cut=2: t0(f,els,w,seed,k,4)
print(x,[( [w[i] for i in f.L],value(f,fo,w)[0]) for w in testvecs(f,fo,rs) if max(w[i] for i in f.L)-min(w[i] for i in f.L)>=6],flush=True)
