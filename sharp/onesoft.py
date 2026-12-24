"""min order of UV terms (UV first, exponentials outside) on faces with a given set of soft photons, over ALL subsets of soft electron lines"""
import sys,itertools
x,ufs=sys.argv[1],sys.argv[2].split(','); sys.argv=['scan.py',x,'1','0/1']
exec(open('scan.py').read().split("t0=time.time(); ps,specs")[0])
def expo(s,w,al): return 0,[0]*K
def ordspec(s,w): return 0
for ph in [(0,),(1,),(2,),(0,1,2)]:
    r={}
    for t in ufs:
        els_=() if t=='1' else tuple(e[c] for c in t); best=(99,None)
        for n in range(1,7):
            for E in itertools.combinations(range(3,9),n):
                w=[0]*9
                for i in ph: w[i]=-2
                for l in E: w[l]=-1
                v,_=value([els_],tuple(w),1); m=min([99]+[z[0] for z in v])
                if m<best[0]: best=(m,E)
        r[t]=best
    print('RES f3'+x,'d',DIMD,'soft photons',ph,r,flush=True)
