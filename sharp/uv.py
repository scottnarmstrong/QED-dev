from forest import *
import resource
UVS=dict(a=dict(A=(2,6,7),B=(0,3,4),P=(1,2,4,5,6,7),Q=(0,1,3,4,5,6)),
 b=dict(A=(2,6),B=(0,3,4),P=(1,2,4,5,6)), c=dict(P=(1,2,4,5,6,7),Q=(0,1,3,4,5,6)),
 d=dict(A=(2,5,6),P=(1,2,4,5,6,7),Q=(0,2,3,4,5,6)), g=dict(A=(2,5),P=(1,2,4,5,6),Q=(0,2,3,4,5)),
 h=dict(A=(1,4),B=(2,5)), i=dict(A=(2,5,6),B=(1,4,5),P=(1,2,4,5,6)), j=dict(A=(2,5),P=(1,2,4,5)),
 e=dict(A=(2,5,6),B=(1,4),P=(0,1,3,4,5)), f=dict(A=(1,4,5),P=(1,2,4,5,6,7),Q=(0,1,3,4,5,6)))
IRS=dict(b=dict(D=((0,1),(3,4,5)),E=((1,),(5,))),g=dict(D=((0,1),(3,4,6))),i=dict(C=((0,),(3,))),
 h=dict(D=((0,1),(3,4)),E=((0,2),(3,5)),C=((0,),(3,))),j=dict(C=((0,),(3,)),D=((0,1),(3,4))),
 e=dict(D=((0,2),(3,5,6)),E=((0,),(3,))))
def els(f):
    e={k:UVel(f,v) for k,v in UVS[f.x].items()}
    for k,(s,q) in IRS.get(f.x,{}).items(): e[k]=IRel(f,s,q)
    for k,v in e.items(): v.name=k
    return e
def uvforests(f,e):
    U=[e[k] for k in UVS[f.x]]; U.sort(key=lambda z:-len(z.set)); out=[]
    for k in range(len(U)+1):
        for c in itertools.combinations(U,k):
            if all(a.set>=b.set or not a.set&b.set for a,b in itertools.combinations(c,2)): out.append(c)
    return out
def nm(c): return ''.join(x.name for x in c) or '1'
if __name__=='__main__':
    f=Fam(sys.argv[1]); e=els(f); fo=uvforests(f,e); print(f.F['name'],[nm(c) for c in fo],flush=True)
    study(f,None,fo,'UV')
